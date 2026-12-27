import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s27499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035937878814244998) (lf 90169483231246) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941613)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987412501) (lf 7379562406379015110684) (lf 64324987412501) (lf 64324987412501)) (node (lf 663629) (lf 129755526299716) (lf 663629) (lf 663629)) (lf 16443662549)) (node (node (lf 7896026202252887867526) (lf 810743601377476654) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 9371864829330008408128) (lf 35737953542169) (lf 35737953542169)) (node (lf 5704851481) (lf 6494001593950499291158) (lf 5704851481) (lf 5704851481)) (lf 9335178535360133824700)) (node (node (lf 1026915284114751620) (lf 116558702215196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523358271) (lf 1130511268542185492) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 8707691961886615994416) (lf 1925351) (lf 1925351)) (lf 3506477))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 138553498501216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114362699792580) (lf 108861718052886) (lf 114362699792580) (lf 114362699792580)) (lf 1067481769849749676)) (node (node (lf 14161436819) (lf 864774695835664408) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 918829986595848232) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 130857453863016) (lf 16309215443) (lf 16309215443)) (lf 69826975031351)) (node (node (lf 101165338640532) (lf 918839882200670272) (lf 101165338640532) (lf 101165338640532)) (node (lf 516157) (lf 16845537300) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 8560181045397803286550) (lf 2056415) (lf 2056415)) (lf 17249067233)) (node (node (lf 1035927981061849222) (lf 17046683688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 1130534359360454692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 1153052358302613552) (lf 7315693605) (lf 7315693605)) (lf 3309881))) (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 1008889885857480728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 135250937036836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449976913)) (node (node (lf 117110136283283) (lf 878307490923020316) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 9297969755648862617644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 8707691942095406694412) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577896633)) (node (node (lf 188431) (lf 963886881576763476) (lf 188431) (lf 188431)) (node (lf 1466523) (lf 16846028880) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 8781442902787499622436) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 7181033515) (lf 112161863598126) (lf 7181033515) (lf 7181033515)) (node (lf 614467) (lf 1130531062167699512) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1153052359779008582) (lf 7449944167) (lf 7449944167)) (lf 3342661))) (node (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879694508) (lf 7379562404179991855128) (lf 11879694508) (lf 11879694508)) (node (lf 8707800064226900869260) (lf 127555160834096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852679251)) (node (node (lf 3691192343) (lf 139648916504616) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322663) (lf 9371954891426951331886) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 9076689875064563744782) (lf 135804653068487) (lf 135804653068487)) (lf 2072827)) (node (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 1130500272888872972) (lf 8389107741) (lf 8389107741)) (node (lf 794705) (lf 7674638259462424887334) (lf 794705) (lf 794705)) (lf 3293473)) (node (node (lf 90673421184014633310388236) (lf 109963377180726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125908377247941) (lf 1130531063778312272) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 116561923440716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899528773) (lf 130851414065166) (lf 4899528773) (lf 4899528773)) (lf 8389500973)) (node (node (lf 9597698182) (lf 16912449603) (lf 9597698182) (lf 9597698182)) (node (lf 64324987297813) (lf 8265006121918684200988) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 114362497499206) (lf 6510223437) (lf 6510223437)) (lf 16980549845)) (node (node (lf 1677910037) (lf 1144009973803499566) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710483300376) (lf 9298167925027583557696) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1549291054145536024) (lf 6789194535126662774806) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 1720444884832075838)) (node (node (lf 30239724216359) (lf 139648446742556) (lf 30239724216359) (lf 30239724216359)) (node (lf 516143) (lf 1130538756333289492) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 8560172052492199690288) (lf 1990891) (lf 1990891)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221931) (lf 6346382606463792283672) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663051) (lf 135249997512726) (lf 1663051) (lf 1663051)) (lf 1040495)) (node (node (lf 29139004497941) (lf 954846689523949592) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 819754091852234792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933445) (lf 134156257230956) (lf 5704933445) (lf 5704933445)) (lf 16577880247)) (node (node (lf 1286299) (lf 1008911880586788928) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 16845668388) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 9076734915458884042774) (lf 1728667) (lf 1728667)) (lf 17249050817)) (node (node (lf 57727112241189) (lf 105564659515436) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 1062940781927301158) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 8707800052675719594040) (lf 15906709733) (lf 15906709733)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 9297933715856727310360) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 107763280150566) (lf 114912724082829) (lf 114912724082829)) (lf 7449747505)) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 7527172396562072010796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 9076870017950147264524) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248985321)) (node (node (lf 794653) (lf 1135024762163740739) (lf 794653) (lf 794653)) (node (lf 2056347) (lf 16846258284) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 8707691955289546227748) (lf 16980386013) (lf 16980386013)) (lf 3277077)) (node (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 140749837656120) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 8781695128555888640080) (lf 7986864231) (lf 7986864231)) (lf 3293511))) (node (node (node (lf 95118293049483) (lf 13422362691) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 7449747527) (lf 107764488110136) (lf 7449747527) (lf 7449747527)) (lf 16577880275)) (node (node (lf 5838921751) (lf 819749701120606252) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1153052356020912142) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701)) (node (node (lf 1466531) (lf 117657945423896) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 1130534357749841932) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095056) (lf 1153018272770555942) (lf 123709958095056) (lf 123709958095056)) (lf 3260709)) (node (node (lf 97318390292621) (lf 123157516910646) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412634141899923931268) (lf 1130537662458789992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908841) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416069) (lf 127553281785876) (lf 5436416069) (lf 5436416069)) (lf 139104127639725)) (node (node (lf 95667109314694) (lf 17047249022) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025196665124454420) (lf 9298059818845317169180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15034097868) (lf 135253218738246) (lf 15034097868) (lf 15034097868)) (lf 16443416757)) (node (node (lf 3825410071) (lf 1144013272338382900) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719513) (lf 9298113886230101524552) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558312547454173258) (lf 7305739397988488773654) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 9445881521099734106334)) (node (node (lf 88859811120682653817520134) (lf 12214255656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 1130494776941264932) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 8707800048277673082928) (lf 1990819) (lf 1990819)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 105015240155279) (lf 7895909108658213191704) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 101166076067876) (lf 13758980235) (lf 13758980235)) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 1134990677303123992) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1008911876090232872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 17181818990) (lf 64327135043605) (lf 64327135043605)) (lf 16577781975)) (node (node (lf 1946329101) (lf 954873085252239432) (lf 1946329101) (lf 1946329101)) (node (lf 1548459) (lf 16845766704) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1153056754604359702) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 31339370061861) (lf 117659287601196) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194305118384) (lf 828759098861748272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 9076689904751377694788) (lf 16443613413) (lf 16443613413)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 9297942723055982067736) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323589) (lf 129753513033766) (lf 130306155323589) (lf 130306155323589)) (lf 7047094321)) (node (node (lf 117110136348821) (lf 94568939094056) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505339063) (lf 9371765740242601426990) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667591) (lf 6494001589552452780046) (lf 7986667591) (lf 7986667591)) (lf 140753999134952)) (node (node (lf 4362313753) (lf 1144052854756982908) (lf 4362313753) (lf 4362313753)) (node (lf 4362575917) (lf 16846323828) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 8781541981979301953572) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 26941055131685) (lf 109963242962996) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 1062957274601717828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 1153052362329145452) (lf 7986798631) (lf 7986798631)) (lf 3457357))) (node (node (node (lf 112710479093893) (lf 13691805772) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 783712100156768284) (lf 16308936883) (lf 16308936883)) (node (lf 7449665551) (lf 129754720993336) (lf 7449665551) (lf 7449665551)) (lf 2007157)) (node (node (lf 100615582834823) (lf 918841537910636588) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 9298113875234985246772) (lf 1515577) (lf 1515577)) (node (lf 6510272597) (lf 8707655917696434176020) (lf 6510272597) (lf 6510272597)) (lf 14020088513050138345532)) (node (node (lf 55528894341157) (lf 10469310492) (lf 55528894341157) (lf 55528894341157)) (node (lf 12684992669) (lf 936833944174329870) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 1153022670817132582) (lf 140752589652176) (lf 140752589652176)) (lf 3211559)) (node (node (lf 103915728511141) (lf 112163071557696) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839069255) (lf 1130534364192292972) (lf 5839069255) (lf 5839069255)) (lf 15638241481) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3309943) (lf 1204363) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 139652204838996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 90170020102166) (lf 128106595147973) (lf 128106595147973)) (lf 130307497500845)) (node (node (lf 10134659219) (lf 783715955561054232) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 864785690750451752) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 130855843250256) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 466969) (lf 1008906383028650038) (lf 466969) (lf 466969)) (node (lf 12953526453) (lf 16845471756) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 1153022669743390742) (lf 2056413) (lf 2056413)) (lf 9408965512754617893054)) (node (node (lf 127005875298439) (lf 14227767336) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325167) (lf 1130531060825522212) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1153049059767681072) (lf 7852597349) (lf 7852597349)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 819738698689347608) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 127554355527716) (lf 59928820162573) (lf 59928820162573)) (lf 131407344877742)) (node (node (lf 99516071190675) (lf 774708756574732316) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 1135019264605519912) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 8707529812508821061644) (lf 134705007206597) (lf 134705007206597)) (lf 140204310192311)) (node (node (lf 990878240020267148) (lf 1008918479804039244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 16845930564) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 8707610890496253411364) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119024) (lf 1130533260654116912) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 9076734941847163109446) (lf 16443547813) (lf 16443547813)) (lf 3178821))) (node (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 9371756720948718764056) (lf 3288703017) (lf 3288703017)) (node (lf 121509793800333) (lf 101166881374256) (lf 121509793800333) (lf 121509793800333)) (lf 1657385143260282928)) (node (node (lf 7822230218758660702340) (lf 116561319460904) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 9371810776238875213870) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419007622332438) (lf 8781442890692871716878) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140753999036600)) (node (node (lf 1297089473536032792) (lf 94568200896536) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4094074909) (lf 2097403) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 9003074047650059616292) (lf 15101321431) (lf 15101321431)) (lf 3473695)) (node (node (lf 59926672416781) (lf 123157382692916) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907840344261) (lf 140750642962500) (lf 125907840344261) (lf 125907840344261)) (lf 15638257863) (lf 3408207))) (node (node (node (lf 918820095354028164) (lf 14362001443) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 954848888546983964) (lf 1482805) (lf 1482805)) (node (lf 1504262753647902734) (lf 17181376568) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 13724936101522781667380)) (node (node (lf 118209782145159) (lf 1008913530458210348) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558569) (lf 7896107283534492270646) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272537) (lf 6493992586751244533782) (lf 6510272537) (lf 6510272537)) (lf 9445872513900345131228)) (node (node (lf 99517413499013) (lf 100066027552796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 1130534357884059662) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8707908129171172032550) (lf 1925349) (lf 1925349)) (lf 3375405)) (node (node (lf 130304812916909) (lf 138551351017536) (lf 130304812916909) (lf 130304812916909)) (node (lf 127007083520135) (lf 127552744914956) (lf 127007083520135) (lf 127007083520135)) (lf 15906726091) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8486466154191170060422) (lf 91268994875406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389501035)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 7527136358968959959068) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 130855037943876) (lf 663625) (lf 663625)) (lf 16443662517)) (node (node (lf 963870386017198214) (lf 819750800632234030) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339638497305) (lf 7896161332227578953792) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510157849) (lf 6789149499130388987926) (lf 6510157849) (lf 6510157849)) (lf 2089087)) (node (node (lf 1026919682161262724) (lf 117658213859356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309039) (lf 1044920335634071572) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 8781478938181588418608) (lf 1990887) (lf 1990887)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 139653010145376) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 127556839325892) (lf 127553416003606) (lf 127556839325892) (lf 127556839325892)) (lf 1135037413930401964)) (node (node (lf 7748434236364146507923) (lf 918823944382414872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1008901980485435432) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 134155988795496) (lf 14430134419) (lf 14430134419)) (lf 13798700558169410289718)) (node (node (lf 101165338640532) (lf 954868679756505152) (lf 101165338640532) (lf 101165338640532)) (node (lf 499763) (lf 10403102742) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 9002902903167637831702) (lf 1826971) (lf 1826971)) (lf 17249067201)) (node (node (lf 8486322024707295297670) (lf 95669054717996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 1130500274633703462) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564549) (lf 1153056756349190192) (lf 7852564549) (lf 7852564549)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 6641602569237720039448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 17181212708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976881)) (node (node (lf 86321931657349) (lf 900805692213452828) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 9371756731943835041836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 1153030365653811212) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249001705)) (node (node (lf 157234323701774) (lf 1008922875703066708) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056371) (lf 15570526312) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 9002803831672416895012) (lf 8389369885) (lf 8389369885)) (lf 3244301)) (node (node (lf 11745468587) (lf 116559910174766) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 1130533261190987832) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 9076897071433748742214) (lf 7986815079) (lf 7986815079)) (lf 3162439))) (node (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 7822284261949826400280) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132620) (lf 129754184122416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577896691)) (node (node (lf 5838675991) (lf 783720904101576748) (lf 5838675991) (lf 5838675991)) (node (lf 135801968320663) (lf 9372080992216517935150) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 8781587005880947834894) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 1130511268005314572) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 8560081975002093977638) (lf 141302345490641) (lf 141302345490641)) (lf 3178789)) (node (node (lf 90673421238059478307651596) (lf 112162400469046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747289221) (lf 1130533262801600592) (lf 117111747289221) (lf 117111747289221)) (lf 16577781959) (lf 3211609)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 82473304375316) (lf 57729259987013) (lf 57729259987013)) (lf 7315497005)) (node (node (lf 95667109314694) (lf 16913031292) (lf 95667109314694) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 9298023790048298139676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 127556637229126) (lf 123709085556937) (lf 123709085556937)) (lf 16980549813)) (node (node (lf 1677910037) (lf 819754099167117364) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719541) (lf 9372081002112122585152) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054011318296) (lf 7305703369191469744150) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 14093884496544902529086)) (node (node (lf 25841275035655) (lf 11543085096) (lf 25841275035655) (lf 25841275035655)) (node (lf 8523341871) (lf 140747891441684) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 9076689893756261417008) (lf 1925315) (lf 1925315)) (lf 3506479))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155303) (lf 6420169582758764707864) (lf 105015240155303) (lf 105015240155303)) (node (lf 630859) (lf 17181098006) (lf 630859) (lf 630859)) (lf 8523735087)) (node (node (lf 46731190542357) (lf 963853888912908312) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 864790088797028392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 135255768875116) (lf 7852433477) (lf 7852433477)) (lf 17114783975)) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 11585104751533025017898) (lf 11141341222) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 9076843001849941131286) (lf 2056395) (lf 2056395)) (lf 141304224555201)) (node (node (lf 31339370061863) (lf 109962706092076) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197728441) (lf 1130533259983028262) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 8707908139066776682552) (lf 16443580645) (lf 16443580645)) (lf 3522875))) (node (node (node (lf 11208351879) (lf 1335336) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365801) (lf 9371720692151699734552) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871749) (lf 108862791794726) (lf 130305886871749) (lf 130305886871749)) (lf 7315726417)) (node (node (lf 117108257235077) (lf 1134996726765027356) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 7822320301741961707564) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 8781316789903305113614) (lf 1761367) (lf 1761367)) (lf 17248985273)) (node (node (lf 532505) (lf 1144031961552699459) (lf 532505) (lf 532505)) (node (lf 9224227824150015983770) (lf 15973179502) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 8781478931584518651940) (lf 15101304989) (lf 15101304989)) (lf 3277079)) (node (node (lf 15772016811) (lf 139649654702126) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 936856482887630916) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 8781713142954398154832) (lf 7449927751) (lf 7449927751)) (lf 3342663))) (node (node (node (lf 112710479093899) (lf 13423370312) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 9298059816646293913624) (lf 3691421747) (lf 3691421747)) (node (lf 5436399631) (lf 108863999754296) (lf 5436399631) (lf 5436399631)) (lf 16577880243)) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 9298023803242437673012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 8707538824106122330132) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020088513050675347548)) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 140747891376140) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 8560118003799113007142) (lf 140752589668572) (lf 140752589668572)) (lf 3309861)) (node (node (lf 130304007577771) (lf 138550679928886) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 1130538761970434152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047028777) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 117661971955796) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028805) (lf 129752305074196) (lf 7047028805) (lf 7047028805)) (lf 130307900154029)) (node (node (lf 1543675923) (lf 734172511369134104) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 7896161312436369653788) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097864) (lf 17181491270) (lf 15034097864) (lf 15034097864)) (lf 139104664461493)) (node (node (lf 3825410069) (lf 864791194952532022) (lf 3825410069) (lf 3825410069)) (node (lf 12953526455) (lf 9372081008709192351820) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 8707691947592964833302) (lf 1827037) (lf 1827037)) (lf 9445881521099734106302)) (node (node (lf 88859811120685952352403462) (lf 12885426216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114341567) (lf 1130500274499485732) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 8781587024572645507120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 131404458762415) (lf 8264843990133075312664) (lf 131404458762415) (lf 131404458762415)) (node (lf 1053954476615417994) (lf 107763145932836) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140203773452463)) (node (node (lf 83418980840614172431630340) (lf 1144003925751349272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 1144019866924613672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 17181868148) (lf 134704470319301) (lf 134704470319301)) (lf 16577781943)) (node (node (lf 10478164998020038557708) (lf 963880277192015939) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1548443) (lf 12349300792) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 6494001601647080685604) (lf 6510321749) (lf 6510321749)) (lf 3285391)) (node (node (lf 57727649128485) (lf 123156845821996) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 1130511270421233712) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 1153030369411907652) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 6715425574329711493144) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 134151559610406) (lf 114912724033677) (lf 114912724033677)) (lf 1657385143260479568)) (node (node (lf 6641530511650192507012) (lf 95668450738216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7822284274044454305838) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 8781397854696597929998) (lf 5839052823) (lf 5839052823)) (lf 1153056760913526968)) (node (node (lf 6509797401) (lf 1144052852273938499) (lf 6509797401) (lf 6509797401)) (node (lf 4362575901) (lf 16510050422) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 9076689887159191650340) (lf 16980353229) (lf 16980353229)) (lf 3522845)) (node (node (lf 24741897609229) (lf 112162266251316) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 1130533261996294212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1153055660864077932) (lf 6912794663) (lf 6912794663)) (lf 3490125))) (node (node (node (lf 112711552835717) (lf 14228414548) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 810733698323644444) (lf 12282388627) (lf 12282388627)) (node (lf 1504262754050588742) (lf 130854232637496) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 68727329415221)) (node (node (lf 118207768879239) (lf 954857689941966892) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 9371900851529957670964) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167561) (lf 8781442893991406600212) (lf 5839167561) (lf 5839167561)) (lf 114852565098911132447113276)) (node (node (lf 88255274378863047984037892) (lf 94568469331996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 1062934733740933134) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 8560172046994641551398) (lf 942181) (lf 942181)) (lf 3260711)) (node (node (lf 97318390243469) (lf 116561118134336) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 1130537662727225452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108541542600) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3342711) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 123159664394326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 91269531746326) (lf 128107132035271) (lf 128107132035271)) (lf 139104127393965)) (node (node (lf 12013707411) (lf 810737553325326360) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 918828887084204072) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 135253889826896) (lf 14430150867) (lf 14430150867)) (lf 69826975260759)) (node (node (lf 101715094462613) (lf 1135007172595253302) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 10403037198) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 7305793441184017317910) (lf 1810587) (lf 1810587)) (lf 17249067261)) (node (node (lf 819750800901554310) (lf 14362001448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1144019871287656622) (lf 1062939682415673380) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258181) (lf 8781713125362212110384) (lf 7047258181) (lf 7047258181)) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 864774695634141208) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 129753378816036) (lf 59928551661581) (lf 59928551661581)) (lf 139654017663150)) (node (node (lf 117108257235091) (lf 878296495806578716) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 1144031961552699432) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 8707538819708075819020) (lf 121510330671253) (lf 121510330671253)) (lf 9372058511608756486326)) (node (node (lf 990895282651873428) (lf 1135019264605519939) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 13288824902) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 6789194542823244169252) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 3154485291) (lf 100067235512366) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 1130534360165761072) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 9076843028238220197958) (lf 15369543845) (lf 15369543845)) (lf 3195205))) (node (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 4362477613) (lf 7084369463003828371480) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 107763951239216) (lf 130305886822541) (lf 130305886822541)) (lf 1657385142991847472)) (node (node (lf 7822230220957683957892) (lf 117660831105064) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 7822338317239982850094) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1153018271159943182) (lf 135804116164807) (lf 135804116164807)) (lf 140753864818872)) (node (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 698136016963354636) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 1153051257985663012) (lf 17114603743) (lf 17114603743)) (lf 3490079)) (node (node (lf 59926403915789) (lf 138550545711156) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 140754334285892) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 3457359))) (node (node (node (lf 918828891447050372) (lf 14362001475) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 7084324429206577840156) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 108864805060676) (lf 1712209) (lf 1712209)) (lf 13724904574675183108148)) (node (node (lf 819738705199775878) (lf 1135001675037114412) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35737953558553) (lf 9371909859828724056118) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839069209) (lf 7305649325995941199894) (lf 5839069209) (lf 5839069209)) (lf 9445872513900345131196)) (node (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 1130494775867523092) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 7305739412282139934768) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 130304007577741) (lf 139650862661696) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023044231) (lf 129751768203276) (lf 127008023044231) (lf 127008023044231)) (lf 15906726059) (lf 3260771))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 138551887888456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035945575395639430) (lf 96766553096206) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389501029)) (node (node (lf 385039) (lf 15033983072) (lf 385039) (lf 385039)) (node (lf 64325255864357) (lf 7822284264148849655836) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 135253084520516) (lf 794705) (lf 794705)) (lf 139104664576181)) (node (node (lf 963870385950048390) (lf 1008901984982138926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953443865) (lf 9371900858127027437632) (lf 35737953443865) (lf 35737953443865)) (node (lf 1549291054145634328) (lf 7305658333195195957270) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1720444884832141422)) (node (node (lf 8412526040113556504708) (lf 123155772080156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516151) (lf 1130531059751780372) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 9076626843361478115376) (lf 1892547) (lf 1892547)) (lf 3408175))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 97318524510375) (lf 139654889193596) (lf 97318524510375) (lf 97318524510375)) (node (lf 127557309112518) (lf 129752439291926) (lf 127557309112518) (lf 127557309112518)) (lf 1135037413527748780)) (node (node (lf 1220629) (lf 918817891968114712) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1135002771930857512) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 135255500439656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114783987)) (node (node (lf 12349284502) (lf 963875879145463872) (lf 12349284502) (lf 12349284502)) (node (lf 499755) (lf 16845553686) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 1153030366324899862) (lf 1728715) (lf 1728715)) (lf 141304358772929)) (node (node (lf 26940786663461) (lf 98967589650476) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744825) (lf 1130504672680280102) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 9076689898154307928120) (lf 7852564517) (lf 7852564517)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 7084324427007554584600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 96768163708966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449944145)) (node (node (lf 99516339658901) (lf 918820090991370268) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 8265006130714777223212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 8781713105571002810380) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249001657)) (node (node (lf 237593) (lf 1135023662652096579) (lf 237593) (lf 237593)) (node (lf 1400987) (lf 16846225512) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1153018272636338212) (lf 15101305045) (lf 15101305045)) (lf 3358995)) (node (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 1071957876786708536) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1153056757825585222) (lf 7047274567) (lf 7047274567)) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 13087801408) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886352046) (lf 7896071238244798824472) (lf 12886352046) (lf 12886352046)) (node (lf 8707854107422429315212) (lf 135251742343216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662547)) (node (node (lf 47832447000599) (lf 878297596391964716) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 8781713106670514438158) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056435)) (node (node (lf 1368227) (lf 112160387203096) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 1044920335097200652) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 8707655927592038826022) (lf 141302345474257) (lf 141302345474257)) (lf 3195173)) (node (node (lf 90673421238059478307602444) (lf 116560447045686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172896167502018) (lf 1071971070926241872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 26941189349391) (lf 123158993305676) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436416071) (lf 101165002326036) (lf 5436416071) (lf 5436416071)) (lf 68726792233005)) (node (node (lf 11678113930) (lf 17046986878) (lf 11678113930) (lf 11678113930)) (node (lf 93091568025198314593337380) (lf 9371810766343270563868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 129755660517446) (lf 123159329734856) (lf 123159329734856)) (lf 16443547861)) (node (node (lf 3825410071) (lf 1008905283517022260) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 7822338331533634011208) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 8707655918795945803798) (lf 761931) (lf 761931)) (lf 141304358953199)) (node (node (lf 56628003282983) (lf 11677319208) (lf 56628003282983) (lf 56628003282983)) (node (lf 1040447) (lf 140754333892628) (lf 1040447) (lf 1040447)) (node (lf 1925283) (lf 1153030368069730352) (lf 1925283) (lf 1925283)) (lf 3522863))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 7084252369413516525592) (lf 97318524477583) (lf 97318524477583)) (node (lf 876619) (lf 91270471270436) (lf 876619) (lf 876619)) (lf 909359)) (node (node (lf 46732801155093) (lf 1008895936929988632) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 954862082686615592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 17181802604) (lf 5704818709) (lf 5704818709)) (lf 17114783959)) (node (node (lf 1269899) (lf 1135012667535679552) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 16845684774) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1153051257046138902) (lf 1663131) (lf 1663131)) (lf 17248821441)) (node (node (lf 57727649128487) (lf 112161729380396) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728433) (lf 1071947981182058534) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241477) (lf 8781695115361749106744) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 1597480) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 7822203197156533583896) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 114360350015526) (lf 112713566560397) (lf 112713566560397)) (lf 7315726385)) (node (node (lf 117110136316053) (lf 1134992876326379548) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 7084369475098456277038) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839151175) (lf 7305586271203111387150) (lf 5839151175) (lf 5839151175)) (lf 16443580601)) (node (node (lf 794649) (lf 1135030262339436640) (lf 794649) (lf 794649)) (node (lf 1548349) (lf 16846274670) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1153022670682914852) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 8633859947400709554314) (lf 100067638165556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 8781713156148537688168) (lf 7449927719) (lf 7449927719)) (lf 3375437))) (node (node (node (lf 112711552835723) (lf 13691543628) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 9371846792941266337816) (lf 12282405043) (lf 12282405043)) (node (lf 7449747471) (lf 114361557975096) (lf 7449747471) (lf 7449747471)) (lf 16309182643)) (node (node (lf 100615582834835) (lf 878307491996762156) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 9371864822732938641460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 9002686729286012026900) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14020088513050675347516)) (node (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058205) (lf 747682759824424974) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 8707691956389057855526) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326245)) (node (node (lf 95119232770189) (lf 139650191573046) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 140754334580840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282128667113555558440) (lf 3473755)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 123159530176596) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047094345) (lf 134150351650836) (lf 7047094345) (lf 7047094345)) (lf 139104127590605)) (node (node (lf 5570224147) (lf 89620398538776) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 9298113862040845713436) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734856) (lf 127557308317776) (lf 123159329734856) (lf 123159329734856)) (lf 139104664330421)) (node (node (lf 204821) (lf 963870386754863158) (lf 204821) (lf 204821)) (node (lf 12416639129) (lf 9372081013107238862932) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 8781478923887937257494) (lf 1810643) (lf 1810643)) (lf 9445881521099733975230)) (node (node (lf 100617059360903) (lf 13422362664) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 1130504672546062372) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 8707908134668730171440) (lf 1876069) (lf 1876069)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221903) (lf 9297861658262689251352) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 108862657576996) (lf 1679437) (lf 1679437)) (lf 139654017663206)) (node (node (lf 83418980840616371656237060) (lf 1143997876692082712) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 954873077803057192) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 17181884534) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871)) (node (node (lf 121506572181645) (lf 1144024264971190339) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 16845832248) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 6789149506826970382372) (lf 6510321741) (lf 6510321741)) (lf 3293443)) (node (node (lf 57728185999397) (lf 138550008840236) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151800) (lf 1130517867491098672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 8781713136357328388164) (lf 15906676901) (lf 15906676901)) (lf 3522881))) (node (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (node (lf 4362477615) (lf 7084360455804573614104) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323533) (lf 135251071254566) (lf 130306155323533) (lf 130306155323533)) (lf 1657385143260479536)) (node (node (lf 7822122132367603810436) (lf 98966985670696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 6789194530728616263694) (lf 7986667543) (lf 7986667543)) (lf 140753999134904)) (node (node (lf 6510092317) (lf 85772107743256) (lf 6510092317) (lf 6510092317)) (node (lf 8389140541) (lf 16846340214) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 1153030367264423972) (lf 14832738461) (lf 14832738461)) (lf 3359007)) (node (node (lf 26941055082509) (lf 116560312827956) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943859833552900) (lf 1130534361507938372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040927463) (lf 3539277))) (node (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 864776894657396764) (lf 16308953267) (lf 16308953267)) (node (lf 1504262754050588686) (lf 134152767569976) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 68727329169461)) (node (node (lf 118209782161559) (lf 963877534184423468) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 7379562420672666271798) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839167513) (lf 1153051256911921172) (lf 5839167513) (lf 5839167513)) (lf 141304224719085)) (node (node (lf 88255274414891845003001860) (lf 95667980976156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091037) (lf 1071941932995690510) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 8781541983078813581350) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 130304007577765) (lf 117660629778496) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 1130537662861443182) (lf 127008023060679) (lf 127008023060679)) (lf 1925227) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 91277957880799342247591950) (lf 138552827412566) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035269) (lf 101165136543766) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598604)) (node (node (lf 14161191059) (lf 819744752580083736) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 1135001672419213352) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 17181573200) (lf 16309199059) (lf 16309199059)) (lf 69826975260727)) (node (node (lf 101165338640532) (lf 1144014371850010678) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 16845488142) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 9076680872263355498518) (lf 1827027) (lf 1827027)) (lf 141304359002337)) (node (node (lf 1035927981531652258) (lf 15033172008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581121) (lf 1130533259848810532) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1153051258790969392) (lf 7047258149) (lf 7047258149)) (lf 3506487))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 954846689523728408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 130852890460196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139654017630382)) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 7895990184446622285868) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 8781325796003048243212) (lf 134704470204565) (lf 134704470204565)) (lf 17249001717)) (node (node (lf 990895282651873420) (lf 1144026463994478659) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 16845946950) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 8560081973902582349860) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 7181017131) (lf 105564793733166) (lf 7181017131) (lf 7181017131)) (node (lf 565315) (lf 1130511270958104632) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 8781713137456840015942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260741))) (node (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (node (lf 4362477609) (lf 7822239225953552613400) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 108863462883376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657384043480219696)) (node (node (lf 7822230220957885309060) (lf 123156241842216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 7896161322331974303790) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 8781532962685419290638) (lf 118211661586583) (lf 118211661586583)) (lf 1024123)) (node (node (lf 319523) (lf 98966247473176) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 738675560435449868) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1153052357497307172) (lf 17114587351) (lf 17114587351)) (lf 3522847)) (node (node (lf 90671650296583557193433100) (lf 139650057355316) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125908377215173) (lf 936857584546742342) (lf 125908377215173) (lf 125908377215173)) (lf 16577847527) (lf 3539279))) (node (node (node (lf 918828892453707914) (lf 14362894422) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864371) (lf 8264916049926136627228) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 114362363281476) (lf 5436448841) (lf 5436448841)) (lf 13724936101521842143284)) (node (node (lf 963853893275631750) (lf 1135014320024813612) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772715033) (lf 7822338327135587500096) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510256201) (lf 8560027923010472411158) (lf 6510256201) (lf 6510256201)) (lf 9445872513900345000124)) (node (node (lf 810742502000967812) (lf 109961632350236) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592303) (lf 792718756500865044) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 7674674293757002055728) (lf 1876163) (lf 1876163)) (lf 3440941)) (node (node (lf 130303739076749) (lf 112163608428616) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575462789314) (lf 17181016076) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040943819) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 139651399532616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 127552879132686) (lf 1646665) (lf 1646665)) (lf 8389501005)) (node (node (lf 95667109314694) (lf 16912769148) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 7896071240443822080028) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 17181474884) (lf 5436448841) (lf 5436448841)) (lf 16980549861)) (node (node (lf 1253401) (lf 1135002774548742190) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617616408) (lf 9371909865326282195008) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1549285556453179416) (lf 9002758787979561713686) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 1720444884832141374)) (node (node (lf 1368103) (lf 138548935098396) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 1130534358286712852) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 1153022671488221232) (lf 1892515) (lf 1892515)) (lf 3440943))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 97318524510351) (lf 702645107438092312) (lf 97318524510351) (lf 97318524510351)) (node (lf 127557309112516) (lf 130851950936086) (lf 127557309112516) (lf 127557309112516)) (lf 1957999)) (node (node (lf 29139004465171) (lf 954852741401444376) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 1144009971319816232) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 17181769832) (lf 1744981) (lf 1744981)) (lf 16577880279)) (node (node (lf 12349284500) (lf 963877535526600768) (lf 12349284500) (lf 12349284500)) (node (lf 516139) (lf 11007123492) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 8781587010278994346006) (lf 2056403) (lf 2056403)) (lf 17249050849)) (node (node (lf 31338833174565) (lf 100067101294636) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744817) (lf 1130531060959739942) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 1153030368606601272) (lf 6778560549) (lf 6778560549)) (lf 3473723))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 7379472332187444281368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 101166210285606) (lf 114912724082885) (lf 114912724082885)) (lf 7449944113)) (node (node (lf 117108525703317) (lf 1008895937198424092) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730988573316399126) (lf 9371810775139363586092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 1153051256375050252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577798329)) (node (node (lf 532509) (lf 1144030862041055299) (lf 532509) (lf 532509)) (node (lf 2056363) (lf 15838961772) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 8560118002699601379364) (lf 15101305037) (lf 15101305037)) (lf 3195157)) (node (node (lf 15772000427) (lf 123156980039726) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 1130534360702631992) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8707908152260916215888) (lf 7047274535) (lf 7047274535)) (lf 3260743))) (node (node (node (lf 9887797121270128132100) (lf 13423108168) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12886352044) (lf 8265006119719660945432) (lf 12886352044) (lf 12886352044)) (node (lf 8707854109071898083468) (lf 17181311024) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515)) (node (node (lf 5838659603) (lf 810742501865848876) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 9371765743541136310324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 9076870019049658892302) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056427)) (node (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 1062934733606715404) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 9076590809066900946982) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227941)) (node (node (lf 97318390292645) (lf 117659958689846) (lf 97318390292645) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 1130533264412213352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15503777959) (lf 3293529)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 61026184060971) (lf 138552156323916) (lf 61026184060971) (lf 61026184060971)) (node (lf 7047028807) (lf 108861583835156) (lf 7047028807) (lf 7047028807)) (lf 139104127639757)) (node (node (lf 11678113926) (lf 17046683715) (lf 11678113926) (lf 11678113926)) (node (lf 93091568025198314593337364) (lf 7527172387765978988572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027423944) (lf 130855172161606) (lf 14027423944) (lf 14027423944)) (lf 16443547829)) (node (node (lf 204823) (lf 1135006073083625524) (lf 204823) (lf 204823)) (node (lf 12416639157) (lf 7896161336625625464904) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 9076590800270807924758) (lf 680011) (lf 680011)) (lf 141304358887615)) (node (node (lf 88859811084653856798556166) (lf 12080021544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 1130504671606538262) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 8560226095687728234544) (lf 1990851) (lf 1990851)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 7379400274593406222360) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 96768029491236) (lf 15772262603) (lf 15772262603)) (lf 8523735087)) (node (node (lf 29139004465157) (lf 1134996726496591896) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 864791188308672552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 135255903092846) (lf 7852433429) (lf 7852433429)) (lf 17114783927)) (node (node (lf 1286173) (lf 1144019866924638272) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 11812429872) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 9076897045045469675542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564759124213952)) (node (node (lf 57728185999399) (lf 116559775957036) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197695665) (lf 1130534359494672422) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 1153051259327840312) (lf 15638241445) (lf 15638241445)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 3288719405) (lf 7895990173451506008088) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 127554489745446) (lf 121510062301381) (lf 121510062301381)) (lf 7315529777)) (node (node (lf 99516339626117) (lf 1144000075715338268) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 7896026214343152943150) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667603) (lf 9076473702282449567758) (lf 7986667603) (lf 7986667603)) (lf 17248886969)) (node (node (lf 794689) (lf 1144037461594194016) (lf 794689) (lf 794689)) (node (lf 4362575925) (lf 16375832692) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 8560172045895129923620) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 1130531062973005892) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 9003083094431732973676) (lf 7986798663) (lf 7986798663)) (lf 3391821))) (node (node (node (lf 95118293049477) (lf 13690830915) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 7896161310237346398232) (lf 12148170899) (lf 12148170899)) (node (lf 5033746447) (lf 127555697705016) (lf 5033746447) (lf 5033746447)) (lf 9224480056519836713138)) (node (node (lf 118207768879251) (lf 918828892922937388) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7896161325630509187124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 6493992585651732906004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675216444)) (node (node (lf 29139809902597) (lf 139648178307096) (lf 29139809902597) (lf 29139809902597)) (node (lf 16980091061) (lf 882790748645785614) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668560) (lf 8781478932684030279718) (lf 140752589668560) (lf 140752589668560)) (lf 3162407)) (node (node (lf 130303739125901) (lf 109964048269376) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 1071986464089030764) (lf 1630279) (lf 1630279)) (lf 15638257865) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3277175) (lf 1597575) (lf 1597575)) (node (lf 61026049810447) (lf 138552693194836) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614661) (lf 17181081620) (lf 114912455614661) (lf 114912455614661)) (lf 139104127590573)) (node (node (lf 10109185075051545919507) (lf 774708756306296856) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 99517816152213) (lf 810742494416699432) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 129756331606096) (lf 1728595) (lf 1728595)) (lf 9298262528114529304756)) (node (node (lf 3825410069) (lf 963877534855512118) (lf 3825410069) (lf 3825410069)) (node (lf 106115288703129) (lf 10403020812) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 9076626829067826954262) (lf 1810635) (lf 1810635)) (lf 9445881521099197104318)) (node (node (lf 127005875364007) (lf 13690830888) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 882795697320525860) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 8781695110963702595632) (lf 7315726437) (lf 7315726437)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 810731499300388888) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 114360215797796) (lf 44535388872717) (lf 44535388872717)) (lf 1144045712696983726)) (node (node (lf 86321931657363) (lf 89620666974236) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 954875276826345512) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 6493920523659648335884) (lf 134704470319253) (lf 134704470319253)) (lf 140204310421687)) (node (node (lf 846763051944411276) (lf 1008918477656555596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 13154607172) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 8560036937906308562980) (lf 8389402717) (lf 8389402717)) (lf 3326211)) (node (node (lf 57728186064937) (lf 139649520484396) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027620231151792) (lf 1130531061630828592) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 8781587036667273412678) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 5033517067) (lf 12080930868) (lf 5033517067) (lf 5033517067)) (node (lf 35737416605737) (lf 7896017195049270280216) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629957) (lf 17181229094) (lf 130306960629957) (lf 130306960629957)) (lf 13577299093589848621104)) (node (node (lf 7822230220957885309074) (lf 100066497314856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 8265006131814288850990) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 8707655914397899292686) (lf 65426780905495) (lf 65426780905495)) (lf 135256306679992)) (node (node (lf 6510092313) (lf 10200875032) (lf 6510092313) (lf 6510092313)) (node (lf 4094074925) (lf 2097307) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 8707908128071660404772) (lf 16980353181) (lf 16980353181)) (lf 3408159)) (node (node (lf 59926672416805) (lf 117659824472116) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747322053) (lf 1130538759554515012) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3359055))) (node (node (node (lf 774704907278172292) (lf 14228676692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 900805692213231644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262754050555918) (lf 135252279214136) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 13724936101522781798484)) (node (node (lf 118209782145171) (lf 1008900885470511148) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 9371810780636921724982) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272585) (lf 6125057705276382412822) (lf 6510272585) (lf 6510272585)) (lf 139104664527037)) (node (node (lf 88255274414894044026257412) (lf 98966515908636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808193998979228) (lf 1071934784895041550) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 8560226090190170095654) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 103915728511117) (lf 123158187999296) (lf 103915728511117) (lf 103915728511117)) (node (lf 118210990497927) (lf 91268860657676) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235) (lf 3162467)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 139652339056726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747652) (lf 107762206408726) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1135037413930598572)) (node (node (lf 14161207443) (lf 864780748853870616) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 900815587817930792) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 129757942218856) (lf 14295916691) (lf 14295916691)) (lf 69826975162455)) (node (node (lf 10268885140) (lf 900825483422752832) (lf 10268885140) (lf 10268885140)) (node (lf 864792845495992472) (lf 10403086356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 7674737329858134196246) (lf 1827019) (lf 1827019)) (lf 141304359002305)) (node (node (lf 1035923583015338118) (lf 16912449576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362543153) (lf 1071946881670430756) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 9003083061446384140336) (lf 7315693637) (lf 7315693637)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 963853888912687128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 134151425392676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449976937)) (node (node (lf 117108525670547) (lf 864776894858919964) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 7084360466799689891884) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 8707655913298387664908) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577896681)) (node (node (lf 8117414155484147122316) (lf 963886874261880899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 13959913552) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 8707655926492527198244) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 3154468875) (lf 109962840309806) (lf 3154468875) (lf 3154468875)) (node (lf 581699) (lf 1130512370469748792) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1153051260267364422) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 7896026202248525037592) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 114361021104176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395)) (node (node (lf 1237015) (lf 138549404860456) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9371909855430677545006) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 8781541969884674048014) (lf 135804116164759) (lf 135804116164759)) (lf 1040507)) (node (node (lf 352291) (lf 100065759117336) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 747682759690207244) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 6789194543922755797030) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 90673421238059478307651620) (lf 105565330604086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111478853765) (lf 1062958374113345606) (lf 117111478853765) (lf 117111478853765)) (lf 16040911047) (lf 3359063))) (node (node (node (lf 7527046286980775231620) (lf 15033172003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 7379508363183486566428) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 127556503011396) (lf 6510223437) (lf 6510223437)) (lf 16980549875)) (node (node (lf 963870386017198226) (lf 1144008874291871788) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953542185) (lf 9298077853035035983936) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510256153) (lf 9076536757075279380502) (lf 6510256153) (lf 6510256153)) (lf 9445872513899808129212)) (node (node (lf 1026919682631049378) (lf 112160655638556) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 532543) (lf 1130504671472320532) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 8560118009296671146032) (lf 1876131) (lf 1876131)) (lf 3457325)) (node (node (lf 6936768500368374268044) (lf 116561655005256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 963880284776317062) (lf 82472901722126) (lf 963880284776317062) (lf 963880284776317062)) (lf 9224444023324234301610) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p27499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a942c942db85b60b841a5481b883217ca3fcc7ad10351bde41087f90ae907ae30e86210dee07aa0d0c16503413b262e88ec89e2317dc3104f0f85aa0682786c5f70c713c2e0e5834a9e1305742e882bf03213c1e0ae85d303213c162ed8e8a9e07082c04845cf877e173c26883f29e0308bc7414235846a023277fc1f703d20d2a3e2ce450f893bf63f987748b2f165c2f64efb8426063a276c3bd0b4612ac1e944eb89d614742764df380a637ca77cc49b09d13bde25683d28c7b0f1431e42ed8b9e135c1f942eb85d60cdc1764ef58016001c07d4ef3800e03f23b9c5c7008606421fec3c707f91d2e3b988070e951006026840085671ab435780fe855f0acc19782ae9de31514721c5590ad12bae0298e42957f031c2a884c28c4b122c312410382062bac1af8abe82070d541a78351158103fe081801301fd3a263578e889ddf058c019817c94b70c0c17a82ff14b53bb604c80d28c4b15142b446238c4a15e43114eeb90561dfe407877e9dd317142f64ee78376087a772c5bb03093b8e25a852e85a31b7c3148e9a859b0b44166834a9dc30e541724edb813203f26fac21f0dbe37d23bdcedb0ef53b7e2d98e3282e7056c01381db02e53b7604c80d8810f01640434d9380b201ea6c8cd911b2618fc6c74eb786563adc4114edb904e20d2769c0bf1da53b66396856e888b0e442224571878a15142a383ec8adf15c4289856e9daf20f43d5c32b0f6e1eaa76ac8370f3320743cc4ed38aa2376209ec12902791c3e38783910c6d3b46096812900f13b3e02c80889d9b1c3431a4ecb82ce07140114ec985720642763c39107613b1600a85928ed31da4408c80710213b0e136834a9d8300e406a4ebf82ca17842c94ebd8c76200275dc1c30479379e36e8de69d7325c40a389929d6f20cc3d14eb586fa0e82759c3550dd93ac629b86ea87a30ef41e8481f903e1f0a757c51b0a5a117a540c15b02e528be540814b145d1bb636e86ec9d5b051c4b046eb8dba1baa755c96901d2257a754c6dd06b61bb2332c6e50cc907ae0f5834a8ccb19942974ea78b36104c2f64ea581320352040c42b0a6a10fa03ec07d00120202751c54d07ae117a750c3930dc61a9439187149d3f0d7c30686f08dff156c37f44458386097c1214441888214342224e9d8dc2153c34487009d3714fc3038de68dff1b8c392866387261c5a1ddc5530dfd037637086fd0dfe198c2d8859281af035c00580dc87730eec19683b89d3300e41f34e978032004c0444e958bfa10ca224c05d089201ea202c05108093a4e37186a50e2a14743374e1984be3862202c3c709c6178c2024e9187321c62747c5ad07c93a362d785f29d17059416981a09d130e5c3894e87896612e42974e858bb60682741c1650bb6067a740c275069539fe2a684629cfb1a4436b4e7b84da0b9a73cc03901b11f9640f88008e671ccc3f285068e331b8c38c479f900e1e7a5bcc3c502c600ec0114747893614ba001c5b308ae0fb2000c00300021d1a5bacb7916ea14ba73bc5bb00760fa23a3c0b30e8e141a73ac7e30ecb20843b24e738996141a738c2f3146d39be20d8e6d8bb239923b6c09b06951ce639c876c80c304b40304e6b845608941a54e69900e1f92733c05f01110ffe1e383fe9ccb0f1c2004e618bbe179c11f4df3878e39823acc73d0eb11f6e6f987da9cc717dc31a4e618bce100272fc5e50341068e0b281a29cbb026407d4e5b891615a26edc54b1bb539661b8813a9caf02ec06580228277154409d4e558a9a1302729c5e31ca30f1c2024e4f878e179c2024e4182523902726c1650bce068a40ac5470916117a3a1c8150e85392e1b483b69c93154406384c88f7f04a43df47d790661f5a3a4c8070e9138ee2a3845e8e8f38ec3a347a18f420c22723c6e10dfd391641087ba9c87179c0d047df90661f7a39ec73d0fb51f86413877a8e771cec3f04e35825238d2720c5550f7f0d9c09e476b8f7e1fcc3b54e3f8a0e38f63dd8e3b90421f8a6eec5551bb938d62ab8e348e271b8c3894e398f7620844014e37825a022271ac375027938ce2fb861e9c6320c432c4e2f8f2620744144e2d838608fa715c5830b1218d2714c5770af218d2713c73f1059389631487051c47196c418c83110662022710c6df0c52387e70186091056387632c880d8e7a2032701c35d1c05386e6f188228e0b1b7c31487049c330d941d84e1785de385619f82469c27059c0b4834a9c23070c1024e0f8662091a706c4310a5d1fde36e87f69c17047c14a81249c1301240444df786f637da3a6c8270e99381e6fe83a08f23209c3c8480b87920f2c297465d90161972702c60903c5380e2a186090de138061368dff83860dac1a54dfd904a1ec26fdc36d018a37626fcc13d02720db406c4df784d60b123fbc5430ddd18f62db83ea8c77207c3b7408f8c76160431e408d811a004404747b5907a0e843a0c7410f691e363a0878c8e131b7c38447318e621fdc2ba4df59bde1c226f9c80f107137c607881249bdf20e43c4c80f0f1137b606681208f0720cc3c14deb8132008a6f4c49b0985379e32c86f11017202c412c82710491d5641987549bcb20ec3adc7f50eb5378e41988309bc30d8c1d84ddf86d608026eec12900ea376e1b8813c8e7f1cfc3a8413b8252031c09d4dd9825204ea6ebc42f08b937562ff83450a5d) (q (ReplayFast.packedGroup 6 0xdc2dc82a703053ec601a83e69f5f16747c44fad8b7600ec1f6405d80ba3a527d5c5c10bd93ea615081829f4f00ec1f54fa5882e1fe27d1c3af04cd3e862d6841d0ff13af601c8ebc8ff300d43fc4efb88861f443f445cd8b9a3bea7cfc5af1f3b0a7c0c14f99850a3e627cdc0511cd93e662d281749f2f10bc2ff4f9584da0ba27c9c5d90be53e460278f749f1f106c2f94f8d8bce067a7c5c36d026d3e2601381d515013e1e2dc81829f0b144c2744f838aee39927c0c36b1c213dfe07780a29efb16bc0c04f7b8a3a15a23e0c02f0b4e3de414187c10e7205d27bcc4ad07a50fce269840d07e53dde2d38a810ed60f4a7bac5db0b5e3dce0d0819f03061ea40c04f718b76060a7b7ca0101c6258a7b6c36507620ce41024f6b8b7606027b4c1f303013ca602284d30e671ccc3e340b58f7a1d2409880b488cf03141b685551bb11186230851708cd28ce11c8a3299ff134c67f4045808a3ca23f7c67f0b251a8e32f84ed0d461fbc3de41ef86220ec20e6c34b03de17ec0e64f67871e0eca7b2c26d05513d8e0e585929ec316c436d4f5f897a0fb26a9c5810c39073602d81cc99f7354c67d47f583561fd27aec691097d3d6e2ea8f0c9eb314742604f57872e0d2a6a3c5cf09a2351a7aace2b0d753d4e2a486f89ea30a8c25f4f4f87220ed278ccf190f6d3d362ef8e509e9715142604f498a8a14ba7a3c59b0bd93d162a3845c9e8703040514f418b3217b279fc211031d3cf619682ee9e7716b41f44f398292053c4be89ef1e6f0d9c6ec4cff89a233fa6a3c7c71cd2142269bc273014534d669b8d471a6a06b469d4f358aaa04e2799c51f0ad1354e26984d51aa53af625e863c9d3f10c40304e17872a385a74dc0050ee938f62d485f29c3f01742268e949c0b17542f987211c51380e7148f249c031cb41dc4df98baa398a6fbc7210add37562a581389a7b14742614d379baa34f40d58d369bab06bc0db8d3294cf08bc519c5e1033d20ce53381471465209e36483b8903b179c20141eb8b6207aa04fc80b013d205e36e8e9a901f04a46fc48078dba387a3ffc5c71d791ff63738dd48ff70d7c70247f9878a38f2176c04705d91fd602387f88fe71b7474f408188fe0202379c6dd0de505de0ad817682eb056c0ba43d5877a0f523f8c2f31bed064e0ae819287e70efc1f9418f82ba063a385c6df0e151c1e36f87068fa71b7470146ef8dba1bba378c6dd0de11ede2098e008ebb1edc3ae47538f6e1d4a3d2c7f50f491eb63fa87d28e6f1eb439b40058fe600123e4c7f30f911d863f987608fa3203c3e84793903a1e4a3a2c8270e891cd641387348f9f209c3e747a790661e9a04bc833012d1e5e41987968fdf201c40b45758ffe15d23f6c7fd0ae91fae3fd85748a231fc428847e98fda14423d3c7e90a211e963f785108e8b1fac288432b8f4e0caa39ac7a50655025e3a28096800b1cd400247378e6e0012798c5890c3d3c7e0948f1e9e5f177c1fe4f07808e3c1a200c3c708013b960b18ee482e716840b94e9587923a521ddc6e107753a661e28e989c330e4470c46638dc6198a001c3c500053a3e1e28e8e9d17013c7454f058bb63a326edc1291bb5028e09580a28cdf1b9433741cd82ce0732388c6e30e211c5637187148e2f1b8c38b419f82ca067a0cec165033910ce1e48432826f04a409b4139825204e209fc129027d06160b181848307058c0c1417f82c605fa0c0c1630301066e0b2819a87cf0f141f343ed878a0fb22ffc6e70bfd1bf637086fc8df71b8437d46f98dc21be2201c3c7080509de0b48276894b0f2c252417d82c605f2380c6e10e011fde1b087f687d30f141f443e5878a0f9272fc04f1cbd138e2f184e29def013c7824e4d80a6393273bc3c51ced38f622983e89c730cfc19c82e68ee7008c2c2819e8e97126c2724209882638e2101c20306620822285c4ed1c7a142a049c04302ba024c3a587729c0300b477b47e58bbe39923e1c5f70c3906462e281910fca3ba214ec5b305391ea61ca8e008ea31d4419587f50f511dde3d687768edf1454272419182ba0efc3b787c303220fcc15a84cb02013b26218846285930b241a54e918aba3a42753c5dd0bee164a71cc02d1d4e38e477b4ebd835e3b2475e85ec9cbf05941718e5e85ab059416a85e503393b360b28ecc9def0ef42cd8ef69e530efc794409f8cca14bc04f84a49e5b014c7274ee3813a14ba25dc4bb1dc50f4e1de83d29e5717747864aeb82ca2baa794c4d307e53bee0ae8efa95d70b4c5754f0f809a3942766c5e51e1d17e62fb8ecc81d717e429740938126042c07544db89c2136a271c3c700a2138c2014f278a9a130a792c5d50be512c62d184b10cf51e8e41987a3065502ce049810b095a00b40594f2384520d2a742c07501a920862d48f109033162431c47f9856e3c1a283c3bd022e141a3f3c16515d51f8e35187f90eed1eee35a82ea8993059474244c5898a14542644507895a00b428387e30fce20843f987bb10320f4c2b986a29e431ad427543eb878a0faa78fc55102713c762bc86389e370cfc11e4f15866208f214ec3c5006a3c5214ac29d052a0d2a764c15d1d913c663dd84ad10421f8c2854efd8b0a161c01142ed877e0afc1768f071dfa1f2278bc3c70b5200d420c8f1588b60fa222cc459089a14ba26dc4db0a5d3c4e07a812485c3) (ReplayFast.packedGroup 6 0x42ac3958a04a16b14fc37850b383763ef2334c669094942c61279022a15f19ac7e5509986c60ed26f2ced50e1529b6074870b148f37940a1421990ce0864394872d0e46291c0a68a0294d7018c84c4a698f461de40ef4a47948e29ac5348a6d21530d7c29b90a18c12258e1c690748433265443389ab04b2258c8508367202242a410c89e0a15b0e24042862d085612043ac421986ce04f48558dd9014a018c17e80e1214e08644df89d107221e1e18c83b484330e140dd81890f0e0862855c6010c12391c5024219810a08623c3c7850f0e1f843cc908b06460b02854c14d0a96280a853c35704d60bd40b6828b0efa0792852c5b502fd428e3578714a143258c0a2897ca13f1d6c3c54e2f9c5e0a32713d0891c4e04ca84ec5451fd5426e12c816d03be0ca41465099814a04da84bc7d3212b208c6f19093870e40ea848c3670769423e193903a8f031e0439f8132a11b16e42da8700a11706ec12781e2a113183429f86f2a10f0dd472350858c1241da841c55b0e4215aa3f9c53f0fe542061ba813a8efb1e4c3be507f8856110a83ec5590ad941ee3938ff8a0f316c478850778702417a83ac6f120af415c4115073814a412a770c1951dc141c617f8eb4a0df17dc2d8861c83df0e3c0f74e01863a3802836c35b0cea1bba835c3651c3a408253bc3650e523872433ca7710ce27ba834c0f30249419e41190659bc64182831c42b0f4d41861c6903a90cf051c433897ca0bb0bfc82e505987421ebc82bcde32075410628f8462a05b118c22f85b307d528be3d2882c90cf051c1b890550a96404c6ec9061018a415c43389e104d60bcc82c902d1409219e517905520260dc42a5886710d641046f89012a0af19c482b90531409417612e83a0a0ab053c5014a2fa0aa053c5178a0294ff09ac8254a2fa0aa404c82a8147145e41741359061063629fa830c3710a96376406289d0a0bb0c6c82e4dfd874237f4378505da0aa051c82e897d140a0dc4816505f8c5238c282ec2f120ae416282dc6070dd941664be89d106e2377472c854b1bb227f44ff80a50a72402282bc97d13a2396433a89fea0ab29dc4f7505386e61c9c2a486fca0a31bc4827cfe108790b1635082c50e0f3b54383502d8e4e40b2826c42b0879412e33a9008a093033426148319062194a823c54b208141162ad871d0ad5410e303843ca083376c6ec803100d202dc011500986b640243774af58bc206723ebc8230fae11d2530c04b048528be53b8a2f14c2404c18a89e094c32bd4530503f9bc61c2281ec49f014540ee314870895eb0c5457a501b8726156c1da86c10e2929de80d8a77140e40e61c98723206540de32e86eaa0670d94817c31d07692a461c983650e3e38741db4a77a0360d9481790331c3229dc1248a910e523874758ca03029225f270ece350aae07ec7234a9194060e340a489bf140a25f43158ddd0e1227f441c84890c0e387253bce19137e0ee4394838d0c561c2441a88251406052481b8a771522281430389fc95230ee43948a03140a0d941d883370a6e3ac4378867106b640d44e84a8f8b6a060a53bc62b15222a3c244860714ee38c281bc1491bba25f281ac0c5055940ce18e901a9fe70d9412f8ff2a063126c27342c383120b0a817d01b0e5a0e3418e836506220ee470c8249137e26544f0862b03121c2441c8789010a0882816c5491c8e186c80e502b8a923faa814c42b08e9409e7998462a04b033415650238c5638c2810c31d0771407e396901d891e15ba80dca2f12c51e7680d879c94ef094c53b501b8eb640660428142a02b0e4c7b7c723076d349e0288e5c945f041c517814d028a052c4be8a0313de37742a58ddb1a4e27f47b7824903f6097c4df9015140e1c942b550158712152c315872d0ada391c23d8a050c0e38c671887089edf05144be814d1406376c0838a2f0a96018c6ee814b13de349c8018a07071a27f4247842b0c5212042b6872b0e12281441a853f0c0e1f3c2214d278ab615647b79015202e03fc5008a0713c21a844fe848f0c5212046948d271eab17747aa5017871e0c4c1d85015940e27f412f808f091e18a404689bf0902021467150138296258a517c36506e228bc0a3814514c140461c783130769403e2f183fc8fb71f6c239500d8e5a0eda805c42b200d400680084728eb31d6423a50099c5e0a3a803c7090fb611d2802c49b097d400e1c98725076d3ff63968ffca0031f6c3854fff81a237627fec31907713fee70d86ee8f5b1eb441d4ff98d161bf27fbc7a510753fd634486fc9fe70e441db4ff18a963cda7f7c6a10e0d3fb63968fe49fd715642b54fe986ae14e40328fe7816204ca7f2c5450ad51d663ac81429fc71e343ee4fe18f5a20b27efc82b0fa2110a6f0c38f061637827eec03702f93f6e1898e009fb316bc0bf4fd78a961efa7eac54b02793f4e02883fe86230e3c18883b49fa30e5416482469f13169c7c44e3f822e12b40168e3f07a53f3e0d88f88826b00c406d8129026a14ba6f5c0491bd53f362e9818e9f97026c13b432b843e1e241954fc9806201ea7e3c55b0e293f1602687e49f8717547464fc18e7a1fa2519c04b14653efe042895a9f7b1e8c3bc81e29033160c40c4fbb806606027dcc5b902fd206e2d6881a9f4f16ec7d34fb7806e3e7a7dac0070305199e33382769ee716ec01d8f729f67))) (q (q (ReplayFast.packedGroup 6 0x3a3c47284c280ab1dcc0eb8333068a081458b84390fca2cec0ec8025025a23b445d8b3700722c7c2d087670e8601540448b1a80ab015403348ed8a5a146c1e6840908ca2b2221ccb17087214b428d8ac1079a10ec23288ec95832cdc20e88fd8c9a2d0a476c333068a081458b81d9135910e60ec8333068a0814296851b08c62cfc21c89ac8b4316840ec817302ee3f3c0d9828916662d0c3668b4e91cb10d474783330d921b343488e9d11ca2f241418b8a91cb181c56048bb966e00ec59347738c862d2a0ebc333068a081447688bb06660d14102812b067604b459781d70ee608fc0b2802311f221423b9c8f9025604b447288fd17de084c5d481650ee523f6472812d012204ac09688f102ca008c1e28b6e91f323e488d8b6683af2cbc45d8333068a0814296812b0676146c0968465078a008c0b2823f11de23c447288f903ae2d9a47cc1d503b22e6a478c8f1042a08445d648f18a5a148c28d852916da084c5ba48ef825a024245dc8bb165d075e5af8b5b16ba08440eb88e491db04ac09688ec91772dac1998345040a04ac09688bb03ae07645ae88ed8302058c2be802291770ccc1a2820516d62d9428d852d08ca23bc09583330252146c09688f1004616142c588bb0c6a181c47e8e470e3e1c74476815511f123c619981290a36161c2c688b90c6a181c47d8e470e3e1c745b988ea91df04ac09688ef11e2008a5b7c8f1010a2dbc21d8b5a979b2c9c0d28b2a96cb0ccc1a2820516ca2f325ecc6ad09c92f460a488f6979b04b409583c5004616342c38345067618e45cbce3704792dce0aa88f696d70ccc1a2820516ca04ac0968b6717522dac0118163173607540d288d096d70ccc1a2820516ca2ea45b3812d078a0f1c5e88bdf0052174c0238b73173607542d381a515022dac3b14b738afa06025b5c63b1e7e063c7818b7296cb04ac096816500462d1c28d852d078a11945cb81d711e22f345b2851b0a5a0f1423281d711e22f341998607223a2daa5e6c1d7078a0ccc28d843b0c9a2f343038bd9223b23f43648700972f15f41e2911d03b223c421d8181172d44760c08b5c96cb19345b248e5825604b447288e30045446e0eb8b5c8e67134439985ce9ee7179c0298f72a2330a840bf51178b6616c425f51158dce17f4297511382ce059411e51119c6a00c4874510f82aa055c4aa50fd854e43f2886c1c90485442e1e283c908b91a4e29a907e8d0b1a1434985929b530e2c6d451098b6e3af41f58071027d0796292851f09d107860f2832503c1404e0a4897a90cf1544884421990ce404c10c51098e4e1a2488249ab8dba26aa10cc21913dd441e2a5856aa20b0dd437e5065a0ca1f32881c24f220318ac6cd50558a7e3f7c8444a47871a291a433c21910ce41544f750878aae421a874c55721d1426e1a8824d213543fe2d8861f0b121a5a87ec5b9030943b62ab90eca1f70e64122c6ad0aba1c52120c24506720902873c0c71e3d43161b690c4a13706ec0f148678432219c4f74a058f4a20b483649ff893210ac3d248678432426c433854b2106281a221c539088526ae51786f090cf086443389ab140a27fa842c0c70981281623d825b210a439c50249ff90ce26ac87789d106fe152c2b4856f0a3a1c9c5028609207620d44128ea90ce219d455f89fe895312a43d350f98c12096c83b50f784b6182c87ac48120ed43ce2ad872121e30e6438b50ef8a9637ea876c0c521d143ae393856e8adb15242ad871d0ad943a61ba8dd8a1cf1c9c84d901d21730dd471a8455077542ae3d68442843f18bc10f509b92fa051c4f74f3987261c948684eb18a9242e26fac39321bd12562f2819c84330864433909b092936a63158df493fb0ee44f0c39104c126fe18e89958e520ed224ac4951d620d9c4d58a050aae265439490aa932b3ac450185571e7203144e880a51c6a018c1b3899504b2429c4f087290621125675883670dba1ba418e8a03135614dc304835f0de2208c415877f21ce26fc1c4824f0376422c3d181df00c604dc72080c5092a188c4fe89d1091209ec6d450e7940614dc4d5835f0c121bc44118de3063a3ac41b38391076a1c8c8308a06a137426c39290830ade151c247501b8e4a0da42a4901b0df9426e84d8a06a1c30e3c86f509b8432426c1c790e10432426c8738867135625f483387d2a1cf2814872c3690e560c4284dc9e10c52426a871c39121c30d9c86fc31d0e5a0ed286ec31d2121436622a856ea137219c10c90d9213542de1b48e46a13726ac86e90cb106a1f843c88825137e426c4be83670a963f5c6ec8063216e029406289d1214e265284dc39106ba1f4c50283690a921cac72386fd076a4344300867105e2274484d8994a1bb092470050db8e5a15aa86cc867135643640428a6d14014366127838d0ab2436439590cb140a20d4304835f104a38c4378847b0a6215a286cc56b0ade152c2a4847b12fa201c50250d7871a37d2536c38d0d4229b286ac54b21a71c9486450d186c60c5c1da50cf8376021410f50cd8c56432e1c68708a193156c2b550c787261c7c1da50c5818a04da861c607091238c285fc60b217d43062da8180a17f12248584759871218b421580850eb13f8e1c481bb0c5a10ac0428475843e3f8c23a50bd86ba3fa433a8753105e422285dc08519b142e63958e46a16f152c1b389ab0c12) (ReplayFast.packedGroup 6 0xd1419d8a93169608fc10987c709ad2a4e022804111e22c6c0258b2b165e2a4c0d5818f16652a4e022804111e22c6c0c780491646012c595833b06822ccc17282b7132124e60a38978831f005400b85d515b9011602088f11636012c5958b2f008a084c5a5820b168606b40248b23009a063c3268b46831f2cec49c85f705da18e42ee8b52808b2c6c0258b2b165e2d0c0d6804d1676174c0248b23007a063c3ba87c9008a24e62078b3a89af2c8c5958b3b0a460cec1a0852916a60bbc27784d7057e2b3a478c04111e224ae59d805111e923f62ef8f0c91e3020c58b8b2f0082001c1a28129067623d40278b2b047a08444788975179a06b40d5813116862ccc7cf8b1e91eb050459148f1810601040c3833b068a08f459782110ba600f479f877508e21f245a588f10b9e2d4c047870d16ad23c61f78b17165e0d1419985230a52103c1f88b430baa023c7868205168e07645ec8abc8bf304a4424814710c9117e2098218854f1ca41db41d78bb638f20eac31501ea1ad41744055829224aa020c345067604b402081d703aa2f7402a8be5054e08fc048847116e10a9e1538b430bb601541a2833b1525015602a85f7054e2d0c2ea8639068a0cec5cb8055054e01040eb8b43068a0ccc22f88fd03fd117e2fb85a91042187c4788eae83ab120402a82a70082075c5a1852d0256146c09681d5164e2de422f8aef0baa058c2d485f891e706ac59945f98bee18d430e83410a5212145ab86f50bf21c7433789390b2507565978b1703ae2cec1538b4300aa0d1419985230a5205ac0ea81ff11e606c45e68b3302ca176c77b8ecd164613bc5a984d711ea2b7456d48f386660d140b581ff162e2cbc0ea8055054e01040eb8b43025604b44798b1f15de208475783c5007223440114aef95b62cea479c1d7167623cc56dc469169523ce199834502d607fc58b8b2f03aa01541538041168616a4296812b025a17dc2ea88210c3e3abc1e285f31d460f6c01188f3095e2d5c37a8b4e91fb04b40958b7908423c12478c3c50666146c1a0852911e23afa0ebc2a703ae2d0a2d0c67f0df9075e0eb804100aa1684577481b8cfe19ba2d0c5a9078e17dc75f85e70a5a146c1a085290fce206c354845f0cde19fc30e443782ca2b720ebcadb00822cfc58b83c70a5a04ac28d8529025a16840b18b790046117c59b8037086e075c58f45a180aa23f457785f7008216a429683450666146c0ff88ef0b412bbe0208b3f165e19245a54adb9656010459f8b1711fa176402a83c7165e14b41a2812b0676146c294812d03562f34599816316f23edc22f8b37163e130421b84ad15ba08fc5a5821315b52b762d483410a5217dc2c986cd0d8e19ba478c67f0cde1b0c37e48ef8bb2206a020c2a7168601045978055068a0ccc2d488f103fe2c5c56e8f8f16762d2c2e5812d02562de459b8029068a0cec2388b1b11de08fc0d082b515de1f1c5a94aef8be6101c26886a3169e1b347d98b330a0e2c7a56ecb4b025a04ac5bc83450676176c2ec85d708722cac11f803704262c7c5a98b3b166e148c28d852909ca130425684d115b923c602088f0958b2b140a48a7a91e338dc59783450676090c5778e8311e12bbe4d1825913192b262388e6f16752a4e71b8243033d249e18782ac808301542fb804111fa16a430f85d50666148c19d851b0c6a1c6c37e86bf0e2923f61538b4291b300dc87e481f88460862183c5d50c69010659782a700aa17dc199834503fe16d440f812d02562de40b1851b0a522cdc5a185d51cde2cec18380230b2600dc0bc8b1f098212b40208b2b008e1f1c59d81290a4614a45a984e511b1010659d81290a4614a40d08a330d522c6c5a984e500822366268873315de02a454943079cde2cec2ea812d02562de42da800f11b22cac0d0818314660c3c13c8b1b00820c1c3e3c6c316ad0c1e59982b5167604ac291833b068214a45a984e505d213442e780fd11b61f1c083825d0f3e0c1a46cc00f167616d42918529030623645a984e509a2236c12e81ab124e0c6459948d9966e146c29486c70d7e2ccc25f8b4f035612ac46c481f825a04ac5bc84070fca2cec2048b36854f01541a2812b066604b415388fd15922bac5bc81ff103d2bae20387e51676102c59b4ac9854e105459f4ac180ca268a40fc5b3103d23f65a58647165d1d963238b4a8b3b0ec41cf813114e90a9e597812b025a0a9c58b8b3716f22c9c0d98faf0c8e1d945a58803025a04ac5bc8b27036616747748651167623f459f4ab780723bb247ec4170fc9207e2288f10854f2cbc02a82a7162e2ccc01488fd036606b45938b2b103e1edc2768b1f1f662d3a40fcecd16a6170c29185290f72207c3238b4b0bc23a2c59184e9008a394459d48fd91fa170c2e38b531d9a2caa47ec0290b3604ac09485ed0412200c58f8e450eca0f4c2768f89094e2d3c59382a3006e036a153c59b025604a40db88fd0bda08244018e450eca2c5c58f80291f120f4c2768b27094e2d3c01b82a701b523f62e185c10b7e2d2c5a985f916ad23b62fb8ebe91cb0f141e384228ee70b4c0828aeb09c91d9e09581290a3614a406a8f5101a51d0e2c086208b43117c3104439825604b477e41d7898212b455b406785722aa202acb2f168e0ccc1a2820503ae2c5c0ec843900aa10ec45d8b37007223f421a851b0a52)) (q (ReplayFast.packedGroup 6 0x29867038ea88e930d9c09d46398b6a1d2214cc2990c71174e2db85d292570f1c549492780763daa48ac3691d6123d62ab9104903b014c40e48e580763b92331c3930cc63a9c38a48bb890a417a410c13d222201ea40fc26d01a2249a3e5c55b072e1c523e4c3e50aaa44223e0c0d10f7b1a44261477786e2411a3bac3810c56095471847738a26147434890488ecf1a2c37d47658d5a1b523b1c61b07750b8635582e08e9300cc0fe818488af112c22b852e8c73026c33345d380723d7a2e6c02f0b4e0f4a283cc03180a06b4603446d825604b43b943f3809a38da176c5f7042b177c31a4135828a05344c240b3800e399203fc3d7084d00fe228861c804b2d1c1a2833b05da2c6c0128b3f007e01fc59d85d9016608f42368f0d169502ce0128b3f007e01145a3807f16763c5c59b8411078e00b4549810b00622c9c58f87c101662cca03fc025167e0bb45b9403f804a2cfc5a18651165d00961768045005a2d1c1a281290676115403f803f047a090c09a8b43042a2cec1e38a930ece00940188033166e2bac58f8b2700fa12b40e78f76842b04d45a182ed067600fc889807f008a0fbc2078215006a207a10ac12b025a008c4728218826b2d1c1768345067600fc12185f700fe011422a802d069214b409585230a5216a40858fa11cde208430e8b27166e2cec0e7802f08123ddc25384ab095a2d3c58f868b026900fe03f82ed168e00fc10a85db1e1a2c6c5648b4a842b2cbc5a18765007e2dc45a3403f80fe0bb458d8b2f005a2d1c5958211007e085459d8fcd0eea1f241f98b43081e11c42e78b4b1e562d4a1f9cb4700fe0bb458d8215167611c47ad8b4a842b2cbc3a48b4b0c8e1ef45a1407f808a2d1c22a82ed165e00b41a28129067604b400b8007007a01fc0e781fd164e0854203829d166e102420988c116762d0c3b18a930c762cac11e85cd11762d2a10ac2ed163624ac1768b1b068a0cec10a823d009e23d210acb47165e0bb458d8215007a00b447a804f165611c47e68b4b0eea17dc3e486390b9e2d4a10ac20b042a08445a58b7116550bb60228b47122a001c5b38915009a2cec0248b2300962cac2e9803d005a2d1c59f840d08d20fcc1768b4b0f962d4c3bb85dd1f9a082c2838b56922b3b3c02248fd820a0482460c02f0b4e2a0245dc5d91e191f1e00b8ec4886f10dc4ae80ab12ed10de05880ad12a902ce29480070bb2003c5a385231dee10dc05984e91c9d1ef62ec841b1c791dce0b1803300451d9e2d98fa48e930d1419d8b9711f919de213821887a3166c1e845078bee1c3431b44b1882e02d62288e76805b2d1c01680b5008a2cbc5a1810b03662c9a0c7c30f063603fa05ac0b5008a042e01988c0816b2cbc59381b109622cca059c34506760b545308ecc81232f34597402d968e02cc258802d03ae024458d85230a5202d4591804f1cbe3c045a5810b09ca106c2368b3e82172c6c2ed8e511e022d2c2388b3a816b00b42ed8091163602d43f3819d16d62cea05ac0df06760d043e382e8805b0cec28d83410a522cac0168b23016a2c7c085818f16662dd41728123034e0adc56d82d7117613042568a5c831f2c8c58f810b1656148c19d83410a521b1c27482ef16a60afc26a811f14bd02d60168b231656148c19d83410a5219dc5ba86c709d20bbc5a985d1057e135405a8915031e2d2c38c862915f502d63638b53004a00e459b80b50e9100b6595802d0a0e2dd433bc03715b5141e09586c71f6e046c5a98b270ba2141c15a8677166e1d9c05a802f000e03f426587498d9a1a8c5a74677825604a401c830f01a5141e29185291cba03fc02884e4805b00b416b8b7509631b3c5ab42d780762b6a016cb1f166e02d401686cd16ea2b6c00386bf16662cac095833b06820b9c5a98105057217442658506805b02d458f84ad005a0ef4595815d0b522d3c2d184ed0f721ef440882d70d8e2d4c2e8865f096219dc39882890dd217d45b68b2685af0ccc1a08b75055a07d47ec40b5880e10245ad8b3a81672d1c09580b50ee605ac2da8adb03ea00dc88c8007004a05fc13c88bb16862c7c5a7859b08263de425687bd0e9239a440880b309622c8c32f8b5305ae03ec08281071ce51dce05a891701222c6c3b988f4919307ec22a807c8ee704ac2918529009e397c3b940b5816a2ccc4648b42816b05ac2da8adb03ea00dc019802502fe09e445d8b33163e2c5c5a181170f6e12b405a4b8b96862cac0d78b3296eb2c9c59581a716652dce2358b1a922f245c5a14b6b845e2daa5b8c5e11e192dbe2f5821896db07d430f4b6b88e22d2a48bcb2b03522c9a464c1b5164d23062da81fd0301015602a8147029e232202ac05511812456095812d122a245c0114b6788aa3b425b2c31503412d7e207821896bb0ebc2b54b5b8b523e4a577cead12a918e62ee863895bb102410c4adb83ea4302567c5b91f512af61a28333025204b403c807d00660802549c12b025a0594029802291e30804116c52d0252146c096807d00ee00d422e4091845a04b402580908feb05144c247b38a860d8437844d780a63e320b9c77f0f6501160208007165e23c458d804b008a0ccc1a284d7040a2a4c5a38b17009a2cec595804916463df459381730ec618ec3fa8f0716660afc3638b5295273df45e644d7808a01044788b1b009a012c5958049165e) (ReplayFast.packedGroup 6 0x3162809c14f20252a668d28a989d17384c745834a953326f48d191ad153146ce0248122a363053444f51af829e264a8d6c24b132546ae0a6814f12c146a618282fb132146968d289a304ae26328d3c35106aa26d282ac60d06be41528d2c24d04a2262a8d1c24b135144ee009800701b544a607481428d031a04894477ba1161dec866454f8a9e44ea83cc8f520f2421a8d0c5b10c41467e0b6825919dd467672b8126a33705b412c8d44a333182c03281e0a32f43348cace1b16e5464e70d86f0a32309ac8b1518f81e20654175518d9dde3f7409b477d8efa0a2a369c5a90b621b4a719c5a91c652cce2a88b32a317154409e518986ce3d6a8c3c04901f9068e02781a288bb23940c285b508b9461603780c3026d305633a80b11829426e004800701113b5630b86870df519ae335827685870e1c350909b1daa0b0a0ccc0f1062a16845a7859303320baa7f3c3590a7a3f9a8c1c35704d63ef28c0c5b10d2d45b62aa80c322d945fe3da8b1e9bdf37bc10e517d8d2240928bdc835219945e607480ae9d070dc474151779d9e411a8bac1a9192944d61c3909a93c327841da41d386ae074c142827b22691e563ca81b90efe077a8b9c6b501f945c622d84c487670da41c783b2a2df0da47fa428f869e0a3a8b6c071027145ae0fd8262a2d31ebc8b3cde3224145961aa86f0a21b38d488888211b2644328b1c1bb06ae1cd28b0c35b0de5457e874911101b109fe3f0873504fe077a8aece290f85456e33286968ec70dcc3b145a186e61682249c3730695017e02f854d08ca124c231515983fe17dc8abc5b50c394556357871889270f5c249515381e20b928a8c66d094609da8a7c27505cd0a36135828ca29b0e547164de5870e3794163468d8982130c34683e8a297161c2c68634a01319d429d80ad2011452617b828a9fdf3fbc3fb514786b62dca1d9c72906260eca7fac54f1fe92b86314862d15c1451625b80d6a2870394057514184e60ba23f8c6a10fe12c6e1df8b1a8fdf154c3f7513f8d121b523f7c6150d0e1be235cc3970d710eee2a983bb0dfa183c30a87eea27b17642c9513b8d121be274dcde321992c6e0238e9b163544e61cb86af0e461c5289bc187010608f20e8c1d10f450b160dd87fa815f0e1c16240a7814e02bc39b51358f5620bc3764e39838638441008033064f16bc0c14221844a38e210ec221064e0872899c6b501ea1eec26b84eaa2631a343408bd8a25f1a3436d504b8a8602c4825512d80763dc23a7c74f0f260a2a895c39104be0eca894c68d0b2535c617a8d70a24f0814100912580663e1a7fcc36f1ff13e3e0198031055119f61b78f8f076919e61b78319132915ce33e85730cf1448e1c889bea2430e0481d4bd98c622f6288fc00701a94476121823f00963b3a88dc011000e01ea88cc36f0d2a153c3804fbb86da03147dd90c4a22711047f087f2a0eb14ec83a510987ea1092882c1c900d63a7a87ec5af0b560aba72ac3d71ca9431e2d8861ea16b013c12050b19dd61bb2851c5b50c3d426e350870a8d0709b4347868316cd3c2e3738f0aa113126c2a683d7097d41b62c0861ea0bf378c8655049a08e013c11e5047848608f42f081a08e8f15343a34f8f9f1e23d2822c68b0e3623d2820c4a30a5d3f2634885511f913eee7ff8fbb055140d61cb90a29fff0aa42dc82ac9fdf19c436d4fcf86be078c7e6ceeb0de53f260688de89f5f0aac2da8ea69f5316d4719421f8716087a6b1c1b51ac53e7e6238c2d036a313a7c9c5270a3213027c7c2a321d13e367c68c609dc303c47704f8d985e06a46224f8983563122138c4a10d4e1a0c1384f79994e06cc6214f7798ae319c0d68ca6819f0dac067806f026d3dae4118de3163d3da65988b35036e2d1278ecf1d18ad2e5e2a88b969ec712942974f5f852e0d2a7adc393076917b620385ec97bf15445ef4f1d988606a46534efd84da3bf43d486e51e393d463b4867a9e7f0d5437746b98d721c62795c6990e093c7613687a9072a1b9c5b34f198d2203341574f178672081a786c0f307ee13aa783c1691d153c0e28990409e031b9c0e3834a9dfb0dac0bd868f05553a0e03a8e82957f126c55f4dff825609bc6ff4ee98be21a3c36b4ee582f203241574087810e001c6c9419f809e067a5f2c54d17c93b4600e80889d9b06841234ec58bee0802758c06321353abe2bb8f1c9d0b00c47424ead867e0cc41a28e4e9d530224123427184e219ba753c2ab055a00dc0c04e918d5a3a42745c26f00453a0e2aa813e980b08fc6028242845b146c296822d08c539ce6ec8fc90279393e7098f63069539260198f7c9c3b01342114c05809606823e3c13d1bb200c46c9408b8f8e164c00e808a97df00d41f64be587ae1172149c29306952f7e068813e97bb0d545b94bd98c66164a5e6c3d71c912f260e38f969753071c2ff4b9b80663da2549c36d15252e5e1b580d100ea04fa5b9c60721692dc606684c496db070c6ef4b6b87ae13125b3c593169e065c1734b538406081c0e18264969f1aa4359859296970e2c8584b3b88263c6240fc691103d1f262db87c88f8315443e049bf86d226fa599c49b21091a4e23f8692964f0db481a4b2386e6387258fc3871fdd1d9e1b787669637011c7e64b178b72446257dc53b20d92bae1b490c695930d7c8444a938aa23ffa540c5492089)))) (q (q (q (ReplayFast.packedGroup 6 0xcd425881b717022ef408b82790002171428c8dd908762f4c2cb88050f3e39a4184815517b6142435e84d117ad10ee5de8335067a042c8518b630b3a2eca045cb39011612ac5a8408b8a4e146425f81b701160fbc258843a800306dc04583ef096214642938bcf000212fc5f484ab0877108c55a4001811612c437286e10b723ecc7c9869704f20a8400041b781162d1459c81b70dca1b8459a843b0b723ecc1508f930d2d10ee04583ef084612c437285190a4e12fc21d86010b6a2d443de84ab035a24c459688ed0c8e2d3221dc43b16921934598443b9692149c28c84bf01160fbc2118b51096214ac28c86e109562c4430486071596250458641b78b8a022c1f78423096214ac28c82f1035e06dc7b48b39165a1ef485187330b723ecc5cd8f931642119458c84ad08762c32399cb3905e22d442558a9f164a397c36b4001979e2e145e084ad17d6045c26880010e652a7e0888f288fff011c3ff494183e611923decb4921462cc2351c0371f39172e5fa8fb3170d167e31483078cb6417c40442139116181c438408b8b3e428c08586e70dc62ce458c8213060e00a42d784b10dce0d1c372833d02c62d342e58471163a17bc0458c05056a2d6436186c916aa2d4426886a284272cc42d784b1068e0cf47928f05169a2cb411f8213153e06ac71f459f96922ce42cf87bd24362d4459c85af07de12c437386e50a42146429381630d3212fc27284ab09a22c3c4a085ef0b2538fe59a8a5f8d9e2d623decb3909623ecc59086cd0d7e2cd45aa84d11c7d12c68e4910f1e82175c2ed912d080e3e9c2588521067a0d0c29387bd1f6e033417384e5167a2d5459a8b2d09a2046415c8a5ea21f12c488747bd8a32149c3de51c9968a12c42078b3c8feb04d43fa896a963746ac4b5814b13ed05760ae8b1a8963472459c8f410bbe2d34203913d168a19145a08f410bbe2d3449385bb227a2d141a3833509621fe490a8204a393104c5a2913d82c616bc89e4be38c9a2f8a5f6c6e70dca0f1c8e44beb97d61af45f6521f8dce1b84328864d168200fc5a4521d882a2d0290dcb550d862d6289ec6e70dca0f1c89e41918092064290cd2151699428e37386e12145485e37386e30429485637386e10c7e2d24851c1f52145443e59c840916792a2680989f7028e2612419d10f1066052c0a28a8897ab2f545d952138d6213927a3c08d00c13d0637386e502c60f142dd85928b8f0f1c37386e502c6171c2c985bf0bbe3d1c5eac64717a92fce3238bf08b8f16d42dc8bf30b8e19345d54bf38c9a3d045f952119f4e122c7d651eb86d247aa907c5b71bd1035606a90d101b548363058609141d482e1b38136a3e712ac2d1867a8b2b47cc2ca507b86de152483d4177805616940bb51afa35e2672892c2a122493e667cc8c9289c313848075209880e481e1ea8594a3f7315c0d38c429f3310246434e49885e118a460c1f31c9116562eb85f28ae70e4484c43d5a3f616b42d485af0b2a1b1c35f86c307aa23046598c4318f200bc25582850ae63e62460c6c30b5a321a1eaccad0c12181c6218cb3190e12ac460802f07a947ee8f985ad0b5e17c436385d70d86481c643840923f6310c35a81a718ae324c02981a0a40f1b1c3618c78a40b043c60e5203805e05da900c5471fd547fe2a3908298eb31a42558c74a3fb069c62651fba3f6310c0d38c78a3f7315c643881d0812324a8fcc367231540c62ac9030a3ef14742b351f5987631c40d38c50a3e717c410c450b8956142a88fc013223d1dae27e821887ab1dac1ea51f186c647141da51ef8a8a401254ec54523dd1da63058a9c8ae71da42b951ef897e14742b546fb86d21bea530c34f04b6182453051ed8e4e23d28f5c72b0df937a62a28de8a33b0024003919c81d7445c30e86e701d5450e1359142a3d30da439583b6a04b09b41869024a16f1ca485b51e784b60e828f2c2f3074145be394916e8e270e6438951e382da30da8f0c5d907f9477e3078f969daf1b7c0dd8ed7219947761c681429f6b06740cd85771f69476e0be817f000e15dc0d050858aa2421276ac3731da944a61c29128903f0db440f51d9868a0094300833304090646023819093570d544d54acd870e2b326bbc1b3034a35da8ebc6b509c92b461c0837d06f62b428eac35f0ddd46c60a791b0a3a703d47904f1986363c627bfc0b91efd3e267c48c68a3a3013c76d51cf8fe626a28e6c0510805472e008800700ed47262f385928d6f116c35b45bd9cbe13920bdc68f02f616f28e3c7b10741471619b832d0555470e00c800b00f5470604e80d4a347058c8e04ec78aae1c025efc3631d8d127e1b68bde826b157c09a426f893e09ba637cc6f234547060b38200a37f18040124f7f89463dfa8dec5350a6628228ddc5571c6a016441051b98b5616bc15551b78b5a0faa383c3870e0e0b1a581ca6514c613e45814a6589fe13c453251b59f5a0aaa09ac135029225528d2c14d12dd1a161b786850e013d0e0a6895698df31bc0d681b7188d31be62781ab18dd09be1378f429eff09bc7bf415582aa25c253ac14f14e92a0e0a78149150529d60a48a7497df16cc1f246b78b662fba14dc3970d6e453a149c29b05253d5e371826d1ead3e7e8d291ad186206a47cf51ada34a06bc7cf51a5987231bc0d38f9ea21f443c4bd815312c1468e6228c61035e) (ReplayFast.packedGroup 6 0x16948f988130e721824901485186c20194713484d8076249c7c08f7090870f542f9405580aa2b140a38a7c815b05b40f040ab815a02aa236c00f08da01023b3c00b1de50a6e007829b17b101560a4814f14f500861a7905c801f003c0108865110900762ad8710802f1ca4810400f801e00844428055002e00742428089088a2154520862d19c612443b3855500ea29ca401c7290ec51d9e0108843110915f61c7857c8b7f0c2c73d458f8722097c716458b8e521d9a2bec30b1f29142661d8c710362318a007c00f0b7d0f1669a83c5036206cc0d28d6a878b24c40d38d62801f00844428843100600844428843078a1d2444588510afa163c34b800f0302162c426887710b605b433a861f0a123562401c00f003a200a4f0c9e107710f161e2800f003a38d42ab807b08aa42da4fec38b1dad172e4df831d0e5227f22dfc0210b7e22121e3c36703dd0f162e583c7078a1082539c021110a1efc4214871868e21c2520c08510a925060d281b3189d24c66af81a91afd13b61b184ec91b70d7c448d193219521f638f8e4a90e30004100486b84be0602190c3210de116160008347066a097c10040558b16161402a863490cb053c43245c584be1712424c7292021210e0a4884890170d9c1d840558042221402a85bf829a210a02ac14f00aa2194109c39310150156381855f0b7e0154391821290171c8c86e42138292219418e8212900b018c34944c78a9a131a401c46700f643123ffc48108563f7a3dbc68b0e5223d23cfc69116e1095e0b682571a751d0e03185f9890241fa2cdc2531f1904fe1ba813e89db0c2c7b3443b86c610ea220cb730c0e20ac3e8844089730dbc15644b186b6381c57d443b84da0c2c15643cb84da0c2c1e4c38f05c9084e424918911210586291856a80430084370821307921cac2fc8160879300842a483c90666391c300802d10990f262cd82130f3e007400b8021011211ec2a486e10e8617a42c5858507920f2c21d852f0c6a22442ac8629097221942df9121210e20e430084b0897321f444886290e86162c2be83c7122a02d431086bf088a21540428cdf09a2339a109d0eb004312e46fb84b923fe12e4276858b0afa1874007874304261b8c5a38161109210ec2a2855b004216fc0a2886510860e4c06a87150d8e049a276c1290a9610ea25cc8910b16161431a84b909da15f430e88030c521ffc2b182130f6e2d1c40548038aca224431487ff842637423dbc629169913b63db84b99116162c2c286350afa1ffc27684b90c3a0f1c40182131b9636f42358ce48973162c2be84b91bba187a3ffc7ff0972180442487b31046378c8308890900718a444847ff9db22134432825d10e2224410990f48f7b156427247b78916172a3cfc48b10d51d0e1e383c50846172a399c55909cd172e2cd82188b8f0c5c5ef45c587223aea2dfc147109116e62ae852e8b3b10242078c7e8b3715f42c28407078e166c20484130be6322a2cdc3c5078e101c2c2857d18f6103c2f98c7e8b2f104c64545099116182442844ed802e3b4225cc547221505861e483cb0ac61594297415f82be058439a44b38a86413c3d944b1901a194a246c363076d10ee371855b10150b3e7c48c5a85930b3c16443d18aee1d0a056c0ad015229e2055caad14e602ac51b420986be182429b86f0832311442d883e5097212cc37a80eb0ac61232060c253204502d62a491ea811700ec000892b1ee50006000808b168100060008191016a105c06040b5800244b405a84510d223eb2060c3d104120304000912d016a0a847d98f41124e16ec1e286e7068e1b9419a85210a4e1a447d68453040a484c21d81af165a3afc90c443b9332266c27a84f1024e29020c8c0b50002064489643d180020f447d3841d16890f46000912d0d2202d2104c001225a02d41508b3483231a447d340c1800244b405a8691242102d6000912d124e02d42dd86a30a32149c26192111f5a3a0c18c831b106502d600080b51f4e10745a28001124e02d47d68453068e0cd4228820504923e9c20e8f410f7a1b5c2ee83d0816b2cd400080b5082e107419a912d06860ab406080cd094e3d042df84b1041217742f28b4516a22cf45a68b2d0b322a7c0d78471164a064458e4209800202d420e820886132d542688b3c816b00048968309168a39f40008f410bba249c05a8347066a16ec3fc921904090f4631f8b4c861300047a084b1227a2cd41a1833d0bae176c17385210a4e13945968b55167a0ae42688af8836f15a4397408b8612022c0db430980023d042dd8b31243e19245a285d51699022e04580011e8244f42ea8b3d08d22d32104ce7d2259022e3258b44800300040458b45227a2cf2045c08b0412000459e4209a42e2d32045c63f00022cf489e8b450dce1b8c10a808b036f428c5a4408b82c6022c0db8bed0b6a2d220dbc7bd02ab06b4596408b97aa12c40b1808b02aa2fcc2da8bed0b8d05562cd84b11f562eea045c4b1100639140aa8bb902162d8401483d1086a022a0aac8031c8a12c43238bf102162da401487b709da172a045c6e70dc2455a000c4b10dca1b840db80010b8a022c2dc8fb31f261a5c15081550b3608245bf830917121af45c6430987de1b9c37285210dc6149c34c84d10ffe139446d8abb16f63afc3148b8682ab022c2dc86e50dc23ecc7c986970542)) (q (ReplayFast.packedGroup 6 0xf2403b8391071e0e4c47b894f12322414486894d04d60d6c4fe4155879219c403b8391071e0e4c1bc832d0e5245bc37e88f50aa6055447b894f1232241448688c7128624dc36f826b03760d5c3a88fe882ab19c439488f5029240840a6889280ef01dc19a83b703660c741d583c900ee1b3c0aa88dd029a22520d9c077066a0ec20aac16502c605545db8b9303522e8a0aac16502c605540d98b98875701dc19a8319076101de0b3816900ee0da41a5851b15e2009203bc8a300ee0d8c1b383ab0882228c03b83ab204101de0b3816900ee0d2a220c3c90881228e1d8836711460ee445c872d17a122be0b2816316c5228e1d888a306ce0ee430488cb0e5a05244a648a78c12246a451c0251c260d9c1b188a307560f248108441914e110445e48a7914e007c00680d302c622bc45688dd118e02a48cf48af915e054c55d88b6915f058c8cd8894914f22e447b8153112d1106220890c914705940b481630772215c42588a3078a0bd442f86c305cd228e451858d0afe05940b1861f1a9235b40d28d80914722dc1e485918292237203bc00d002a006c0948077008111c60b3816906ca468c8df834a8883054c44d43c991be11042bf85910eea11c434b800d003e03641e4889b114e22bc33a88a30a8e3cdc60a8892914722bc2c6857f0c3a228c3038ca88793237c2208471001a007c06c83c8822b045408c8c0c87932f8400a801f07922f8e18980fa8793005400f83c901f62f82238c4410e5a237c2c38015003e151484e908301fa394441f914b002a006c044810f184e2ffc2388c2097c304540878c0a88832f6c0a58860879f0f3c2204bdb91be20fa5eccf9904312f5e18e836713c12aee2c6857f0c3e058c45e8abb117205b46ad4bd58a8e409a5dec58d0afe37741b8861d23452aee46586091171237e42588df10c23b6423d8e0104920c743ba888710ae0d6c2c3857f02ca058c0938f9f157617cc841848b111a0b444364abb801a007c5de48df95761dd4487834f06fe237c17f825d17aa152c0a388ca97ab420c82c8950977b15142a580da95772aec42b82ff10952aee1ce8857176a152c841888d06fe0d540b2800d02ce05a400d884b04ba417425887af10e6378c09d90e72196433419683351576189c11f88529703151484143c982ca005400f8169071e2e040b28169079120862a285668eeb1c9c2a48bbd06ea421c5ea90830ade04f423d845506ea152439390870c02059400a801b011220848a58b2304824084430888d0eea214a5eacbbd10ce007c8af4bbd977a21140a2883e97a7122c2b34bbd977a43945da4bbd8e4e15247f59083177a0c745da4bcf87e208625e0ccff19f52ef62c3800d002a007c2c881050d76048489f80da976b21845d9c14710891eee07a87ba974f14e45d2c42b1df52e5641d903a97231c9c8154b8d82ca058c7cf88b69713122c2b74b8782521b841ba8e12970b18244874b7b82522dea5c0d17305cd2dfe19682e496f70e3c1b38e1296e312048144b69a41a26b430389b496cf167463d4b63878a234203cc011000e01e25b0c26d061a0ab25aac6dd0a761d1223bc3f108ed2d460e591de969f093475a4b4d8e422b2a5a0c559163b1c9c2b54b198932418a588c06715f52c3e13f9160961b0c6c09047158ab61c941c98714956f130c55b84be95f3155c84388f5156a4682578c601216d2b7e2a58fea81bb156c2a4871501ba1c5a565c54b21910aee2ad808e856f0aec15b8d668573343c15c8d00958b120440b4abb86663bfc133836700ed003e02c8031001d2ad61b985a11daa391c308828481bb177472385f701b91f2e35787ca955b070c716832d04012a7e02683fe952f17dc2ef82848ccb199474386968e9715643a542a786d20a9a53ecd3d1fc929e601a86b707da16dc380400f801e37aa539c00f23391a16007868494bf003c7834a41801e3a2a340c00f0d01066600781988777003c1dd4683801e1a0a498c00f17b123b600791309117003c7274885801e3ab243bc00f1df90b8600782e090e3003c4764777801e1dda42dc00f16cd1fe60078b4e8cc7003c3314739801e395a2c9c00f1d95138e0078ebe81bb003c06e4285801e164a011c00f0045075e7328581086506462ae86ad0e21019e74d8822807f08640eb803f081e37cc59e403f83ae00fc5ac8001068e0d2419a83430e72086490e8b2d166a019c5948b5108262ce42db8ebd03221fe41548b2116922c64103828303b62a5a033c00106860cd433882ab0e720cf45948285081e019c59e84e305ca2c9415b8aa88e73000442d87391729216e00081b5035e2e4239cc1b503522e920ebcb4516b200fc00083350a321b841a18527166a2ca490386c916aa0aac5a8828500ce176c0eb85f3169216b425f8b3909561ce4578406796aa00045948b35067a0d0c59682e7034e019a0dbc001166a06c4594403f807e297c5a2403f836e086437386e1081e104c59e8b39242e2d3431f8b490b6600fa0dbc21916b2297c42d8871036e2eda438cb5910b606dc20a8bb4836f148428c86e10dc60ebc0db41b3836606945d3485b94be216c438887717c2193c5f3487790e219445f14871849221c437386e10b66187a438c001068e0cd40ff829d10e1216e52f885b179e2f84432c4110431216e3288b4090ab069459648138c5a18a456f47398cbe) (ReplayFast.packedGroup 6 0x23543fa483f801a217c4254637801a05944258163078a1b0c4294441907e18dc220483f907e2114430483f801a2ed4700883e88830e7422041b1835606c4616485390a61dd642582590ee9059e425816712260bf444f485789a23632429c00d18cd213e2a58e42908b003446a801e907f2404440458d9876327c0d48c5082ab16348d881548e2f182424285371bcd18de1e490ef17650e8617c83a0843f02140dd821e8b231bf42a986208b1b46c44944587a3f631e22bfcbfd03b632b21d3c6091bcd059e17c83051139006e2458ed8802b0e6438b400d801a005443083a307520ebc5ac8e130a36148c0948845029215ac4404015801a0bc42c8824906fe221c1aa839d07421ec44128bb5110e0d545b9886d1bba213c304820922ca220429d887315260f22006c00d107e2ed2006c59112060eb41d3800d10ae212c00a825f10a6006c391888c803716342c3816502c61c0c31b862b0036384c5e28bad034e2e7a00dc8af178e069c5d74015910e16342bf861f109e18240b68b471166384a006c3a7075a1644443858d0afe05940068167002a006c482861f109e18245a38a4111662f0c5d581a7109524161d383ad0b1a161c0068167002a006c12f88530e46223431b862b120a2f145e38a40920b214c42581630b1a161c381862b0c6e24140d38c3c920b05940068167002a006c5d68baf1481240e4258c7902ca058c8fd49018292211241fc8610882052c5ed90ef107d217e42f8c5891ff249c01b84c48b7b1f9c2de48fb8e520da41dd48f78aa61c02388caf5092a1c423dac381207609743da42df8e4e3d4a16cc2df05b20d2a31cc2a10c7116262c486209197014c46548eb8b761a8a474c4170801239e354827505d1238e1ea912e8a2314fc215851091c3183488948df8daa482436d48dd86ea3b1a080c00b000e040246bc53f0c0e1ffc37844e39c52138a341c30f0d0523562c88bbc90a3150442848d385ee450a0dbc1b7166123460008f90919700047ba48c78a8a41f23ddc3150f7522f61b2912a8b7f0e3c2df4177851205da442c33911091f2e39087ca917305945f648b78c262f22459c001173922be0008ba0915b0004594427f86ae09fa0ccc0150331074e0ed81d290b70e5442d4683872a1a0a43bc30f10ed0a4e0008292914f0bc48d648a3863645f2442c3471109226e13a866e91331c6c7fa424587261c8c12248959e32249c3cf40dd8e3a03723bac591113222541248bbd176a1dd44294899912a226412a886091330d9412491a30c02009444c8591177a221c42287b31046378c866888c9133059c0b486e307260d2a249c6e109251dd60b2858f0eea1b8c8a5489787320d2a44ac249003e23ac12e88d0912709ac8bc485f82ca058c413cc31034a311a238c471003d164641388450b22052444048279126209c2c88880904f225444b8b870722214c1c9888d219a20d431586df0dc22dec42f83790aae43b442b826b22c6213c6ee886d0912209a44bc249002e22560a6883e91271644220428f85e609ac147482795e238c23bac39104be11c238bc55b0e2d1d461ca82ee8b2341ec1e444419102053c43043ab810a18b42408ce2874b312c0d48c8a85730c5489942b78e4209120b0c51b02c1083e0d48b2c836709ac8044155829622b209fccef196e076c67840778aae04fa00fc15506320ee400f8077065a05540b4816306320aac1c881650d920f14457824f11a5007e03b838f02aa0cb40b4816306320aac154801f0366059410786bd0771007e18c8165002a007c0b180fb1c02031481086c9078a16445c6420f841e0adc15c8d08856f0afc15b8d5e841f361415b8d0e836701dc0aa838f11ae0cb40b2816902c60c641558827078905560d986dd02aa01dc1c8839306f20f2444983ab11fe239c47188f711a20d6c135853703121bbc1d288231bc61e8c10787088757224c03b839107260eac3a88910875706cc1af88930792055403b839107562404469890504d605b417a8e2f0ee90eae44984410312092c1d2c07702ca35a41d283aa8883224c22088d48757224c0d9815500ee0e441c983790b1a161c31b83aa9127055403b8391071e05940b188e91216240c46b824b02da35146a183a50d920f121d5c58d0afe1ba430f889307562e1488043ab84d60eaa449c8af0c5636843648d9e87571b741d544418366110403b47758a6e47520d9c07707220e3c1c981b3122223fc48e8751921223840b28163049606240b68d32836701dc1c881b3120e005c1c88899029a1dd448241b3a2f61b7c0d9470f8c5e021453641b380ee0e3c1bc83c90ea206cc810872911f6464448d41b38366464438747518792243c4868729112d1c3e3a888f6836724640a6889c82ab01dc1c8838f072605540d988fb12a2243c48d890706ae22520d9c1b300ee0e4c38788932042053445948938e1e06cc03b889320420e440a688989127433438781b31126225e810814d1135224e36e8077071e217c41a807706f209ac8b190210ea3053444b470f909e16342bf81550c3e161c03b870f03660e441c98751122224045c291028ea301dc1c8838f07260de43a88892912b09ac4fe489386be1b7448e890904d608240dd8eb68ea316342bf861f0b0e01dc3878391071e1d44453910312051d4684a8208888309ac36e83790757458c8bd41b382aa))) (q (q (ReplayFast.packedGroup 6 0xdd42ab8e3510c642dc00b8729063a07ec4f040818e3a055c21f829d0a06251c27f84fd09e222d449a894b01020efc0a7886881030fdc24289470a66121c1de83c3078243a471a80b700c601c404084b909221f345e587a68a0710fc0ab829d0d6e140c2b0c71b0322421c2ef86828a07053c28185608d070dd438d8191077617dc34146b78e360efa281c7c910b10efe84383bd077e38d435b8db289f303cc71a807180d601c4011429d92a62514278814f1119055e21f829d02ae254c27c850311611fa603190e68a071d243f444f989f2052c446415786ea22648b7892f2102055a14ec4a7087e21bc8b7829d0e3a228214ec4f90a060dd474e868922de154471a829d120a422443d429d853a4014499487b92121c74490486f911e1d2438e892c90b3216427f84f9128e091449f4859916a22a412284f111551f262b08213129613c44a3443f887e21ec27c885910821d243e4485990f613c443a4561924a13c4491443f920e14dc36e83c3078210fc09d8abf069a19c451786ee887f241c43a85370dba0ef41e183c110b2119c86280630f4e15843e6843f10dd216629b86dd07860f045028858920f053442049058e3a2492447c14d116122364a48245125921a6394871b125d055e0ab88b481030ef4040893c8fd3053c49647c9829e218a38ec48510d112e61ba855714f201dc01c85d307da16cc46e430f861e12e2243c7e9090e1f2438e894b2036252437f8627111a223c1e183bf07822d543ec84728fd3223c3f488cf89e60862446c7c90e5a22323e4c88f090e1f2449287e909e6247a447c88f0f921c744978b811245223e38e8875111e22fe2ad8fec8e3b22fc3e487e90e3a247a45fc72d0ade11ec1df83c1120d1c761df83c10906241a2e6c72d220d024e15f8092896710bc0b144878e3a1564243854b0ad21fa424744878ab21c7445f87c90fd20ef41e183c10b9a12cc48f8921125e121c540892d0dba2412259c5590e3a1734122893d119e12cc48c895289671fa425989348b9b156438e85cc92331524395856a8b9b22fc3f485cc917f14c445f856a8b9b18a436f83bf078217343ec88ed88e623362418218917f1f24466872b117e150449048cd91da23342a0893a8e3b15642a3856b0f921cb4431456d8ada1c7485c49138ab23be20b3c16700460f8c2604911807e14ba485c7270ec521a61df83c112151f263f488690f920efc1e0886f0a8e420c4478483121523161fe83ff0aee001c1f448c380a23992452c3e707ca1f6e0038f828f930dfc3ed8481114a1f244a98b4d11851f264618375118a1fa41de83bf0e4e219c8f6867f210e1f242d88db30e72244400e8191201d24462a5894709e63fac4a548c58fd20862452c3bd07822292461c43511851f6e1df83c109021f6c81d44b38c0e12ca461c8c3118a051c46689091502233a462c1471189230e47683550fd20ef41e08147118623145b98607090e413a259c3bd0782121c259490f96e6459c411490d84aa0d54240862d102d22961aa853f114923562a583711bb6003c6ec48a58c0e4142443c481200d1fa63f488871502223a443c7e90e4e221c2b7848b10dd221e486856f0fd210d437483bd078211ec452891511aa221c30087d90a721f3c21e490d8e4e1fa2452c3bf0782218c452890b8fb64482484c3bf07821204483d0610fb718a43ed48a19142248c84088be8fd322243f4847b0916241c43747e98ade1cb43f4814b10c5227e2a58568913b151c5e947e9911222743f4848b1db2222444e87e91206156c21a86dd07860f04450892f071a40ec41a8b550b9a248c2a1889e8fd31fa4452c48110dd1fa61e183c1120e248445287e911aa21d45aa87d8920f1b741de83c3078214fc482c7a70f9a410a44ec889113a2e241e183c110de14fc30389aa9207151c72d489d8e42223c420814711120d541e183c1224220d44128b5516e62272480c721171123ee3138e908fd31d243f488ed8a8614fc46247e98dba0f0c1e087e90e7a23561df83c108e6189c37f8629111d22ce30387b2915f0e343d28b94913f227c46287491241227e245862507ae3b6428e9085117d2276423887510de031c312851d1ca903761cb80dc911b11ec2b74887911245bc43a47c586c63b0a03dc1ed00f512e613684b88b9f111c7718e788b9b0f041e1874488130dd42ab910c808f011c20485cf0f8a1732440c45117dd21de1a891e690e70dd48dd486d89aa1344688486184ba361a42fc02301a60364034918a90b700dc193485386e204f2425c1c3048d211619b8e14907f31ac0d58c4a90631c8400e47f9a07e20223bbc481224218a441847758bde0862144cd1109a2345a0bac2891ea205d2006c00d11f5003e006800e8e73003454b4685801a2ad2341c00d15f1037600680dc8537003414d4681801a29ca331c00d0d0918de0068680877700341dd4471801a1a0a220c00d12610f2600688ec878b003443b42e1801a0b82142c00d10b506de00687f882d300343314167801a1ce20b2c00d0eed058e006828480470034011404380863c220aac9f1003f051c4bf400d90a6007c367884b02c6059400687751f19007e31b8441109600340b28169003e0b9c41f8167036e11c200fc00d02ca212c0b183c510a61b2422091c50792055400681651096058c1e288530d9247141e48441003e) (ReplayFast.packedGroup 6 0x1b1c21147d7937a27c44fc89f3139e2bec042847f08561f5a455c0c51efe4314034802301e62c32454d0e91c6a02dc034802301e61586356856109d522861ad9196911f01a4030851710a506ce17b81b2911b0bcc4c8488989fa27ca43ec97512e225e44c4818904a643343158dee90f739cc02d834b0b130a647e588dd0af6162243cc013000e03622d0c5570b4121d68408165097215243938685203a1c062f787008ea3065c3a84841a17215ba389c48b07ae1082170c2e10e251aae03780228b4316841cc837502521b84822871b0d5623d4843867f0d0e0f44220888b1d120a6413b91c300ed1aae1ba871b11ea1fbc1dd867f0d55168638d8ed50d0a1684355c4410d561c4a352c6a50881204630b861102c51fee3168b708fdb0d8c86f47eb8af63cc23e4c5470ac6122c48845958daa237c2ca86da8f6309ac82547ab8c52087a3cec37123091d8e18e8e188ebf3bac3fd46eb9c362bea2e3c25f0b8d001600286ea83e344b423241e783ce07c41a54737818a0482398c0c300de482a38bc53b22c91a7631390f28cf719ec408869c814f1b9474040818102029a37bc0810e6d1bae04087ec8aeb02042ba469d81021faa2e4c0810e61001604080048b7f14ec33a9160892b19c4375427f904a1b7413f8eb2843f0d7c38b41bd8e463fca0b8c3930e461e1a0a9c171037a27d40a78a1b028e260c0a982490e4e421c565856f0c02287c85c90f5141506f60b88153037a087c50d814914ee260a10fc153037a097c4e2899b0f3a05c487289e70312406c50f862b0e561d8c2a4831d20f61a144eb8919203a17bc17a82bb0db212546b741bd936205c41b4879d02a60924394831d137e404457583790722279c50f89c5037a1b7c0dd8a1b0292260c8768e35210e275c0318601230506f60b8879d063a2bac50f86df137e0e444e2838502a6092483d89d704d6458c3c2821e82e31e740a98249143a05c450f81bd0b7e27d40a7814706fe286c4c190ef1cb2275c50987b1096116fe0de8a1d02e2287c3ce83651bea286c0a485be837b28740b88a1f037a27d40a7814714362d344c141bd943a26c40b88a1f07261e741098723130643440a481bd13ad16fe1098982837b286c2ad8fed2106284c2a390bd141505c63ce815304920e342df817113ea053c50d90ef13ae06f472c8a1310fa12c20dec17104ce054a0b8c5bf0f3a054c3a48a131082286c87789d715f6208c6f181711362097c3e4417181021e742df87491426210450d90ef13ae2bec4118de321961c142e488290f2620bc33a835b1fe202940978107073a05643af8367071a1b7443c90e113ce09ac34e87ab052206f40b886f6908316fc1c681530492210412f8ddd138a282c31590c2908326c41c681530492182445d47e982da0bd46a647c9a19a27122dfc79d1306051c4fa814914360d840a982491db20c7423d85bf1c32266c4e2862b060e205c2f58a0b091628022dfc983028e27d40a48a1b1db211ec0a982491c4226c22bec57d23a216fa3cec969029627d40a2898306ce053450d872d2022279c07f80e11855140e08c8d1882a7140c3ce89f5028e260c71a806310824204509837f02a61c9c8438acb0ade180450f847b08aa282c81d8539085642aa281c79d13ea054c420887521de275c43d8a1f0a061ec617987c88a072874420815310ea43bc4eb854b0a06279c13587e90f3a27d41bf87b08a07054c43d85029107378c795487b9082054c43a90ef13ae1e744fa887b10fb0bfc4cd487b8f3a27d41c08a1d1082054c43a90ef13ae152c43d89e704d61ec43f4cddd06e239645058dd9142614fc83947b1943a21040a9887521de275c3ce89f51362096c304887709621ec44cd8a130fc21fa4056487b943a21040a9887521de275c3ce89f5062a21ec72c8a13096209744cd487b943a21040a9887521de275c3ce89f51362096c3048a61096236043388a130c46439c063917090eb1e744fa81471305216682b8b7290831e744fa814b12d1206e1c081568ef718243bd479d82a638040a9879d103621023cec1531c0221644b488750f3a26c44eb896902a60d9c3969017076e279c07f839101c2266c8c689c502da092c67c479d90ea275c50f815310b20e341b3872d202e0ee47f989e705e22714070826b133606243ce82c090eb3ff40a9485982a63804420c983028a25a20a9ca1b10b221041c9815313060d9c7b7486f872621f20a9c8411436054c4b487232041210650d884110b121a633a8a6090c718343f98fe10d25210642089c5143e286c43789b110d228744318367202e266c4f3860904b20e1c45d4869908221a44e2486f943e21a450e88631bba282c29a83911016377450583670632405c4eb89e70c0e0d6c8c9909290d30e4415348638292260a420ca1b108221660a789f4908f18bc23f900a9083287c1c58a1b0292260c8668835104a210450e8209136237745058607091203044cd484194361ca4810814d12d1206e1b390028f931f2c4f3471d8e5a3fca380c3f908451ade0be8fb911fd1a0e12f831917bd140e3e58a1e890f1cb480843bd8b6e0f92040c08102920ef213ac275103510fe35886a702c50f0e30b8700878318b41c490ce877f03c4038408181020ef62438882853b13546d84157a2d221da040c847087e22240ab808110ea13fc42040818102)) (q (ReplayFast.packedGroup 6 0x6ec1268da891b706ec1268a3c8d3b3dac3f9444392d6110c34e48d78a922c72443c42b0c52221a221c96112ca2bbc6ed8063088625b41aa88d688872bbc6ed8063150225bc240842b224220d43e7872710ce421c4b38601088505ce0b9908a8d3b25ac566896512c21ba43118ba306aa256446d895b090243e440b869d12dd236e3748a0b0416236c131896f0e4236725dac62b1121236e29f86e9141618ac5da88db14892ed61aa9196959b25ac4b68abd15dd294e215848114a528f63178a3c82e705cc5664bb385023ef215ec2bd23b92ebe12980b119e5294e0429006946f120451b4a3994720be47384a3994720bfc5294bad8a8a130a288c75d0a212eae19881c91ce52e865d083fc957b1c9c55e4ba384b625625d0ca9f173d124e0e1839509252e7e2ef8df304812e764ad825512c12e664aa806512b12e562d782b097271c8487d4b8d8d5a20c255ac6ab1bb5169655a906082eb16940ba4b8780c62e1630482091dd602b25bdc36320212d8e1358638935726ac2c54639870618e25acc36520292b060e48ac0969f1db406c430f8d160c3a31cc2fd0c712cb61b48848815b09640564b2995fe23fa591c7291ff12bfe8d5824515fe05340678959026a469471a860b00c61a4a57fc14d019e25648d290a912d92bf612c816d1a7d2af61ba85571c6a44448748ff515792be68e789f895830e547614abb8c5a2aea524c1bb0c56093c51ec08521ad24d630586928f5b24d40114693a0c21eb43494a37849e3f8a513c361232d282e303860b149126ae19b8fae92a3289c51e80b1146d252e56089749257262403289b689af0dc44a841a389ae068a2c9c5931295144636e85108c9f193c4d5491f86e2282a152c2a5123d1cde18b873689f303bc27c47c5871e1f1213ac6a904e905c61b18170919724ac4654a139c32070c1c8825f23b20d9450946658b6e19920ccced50331074e36e81d281830e2c0604a7d8a8a29f2055c10701552bc606789ac8cd71ad43354ae98e360642528c065135122ce51588b314a12b361a88b4e957b3fe48e180d89577093c10f4ab586c2465223fc47f13e12a5e138868f02c506160c28037006601da53cc6c509d5253636284e88b7325342dc4a1b804a286c8ec4a77810a272a539d0cd13d9287e50f8c3692a33a0c03a8950948306246694a1f9aee35840d48d8e943b071c7624a1b8c022af2509c29303fd16e637185b88d73157435c4a0b9da61aaa030c1c500c106ae63681ab18bd281609385d30845280661b91fd18d9210e63a8843034e31242558c52908730fc2558c328d631ac442149fd9f3613924fac5130a3e11924f7c5771aa5279e294894c93af1b5c4e2c57b0b0617ca4d8cd911356371c3238dca9357190c3268dc88edb04ac3b6499b97f206b45fb41ab835631324c1c3dd084525a662f8c4d035a32524a9c5150c32349c272495183fe1a8c4a7c2050b6a07fa4a6c52722a20d2a4a5c0230d560182447c1c5111d19ae21f866b1e01135e26b85db033e3c820d1ce4d0d86176c0d184ea8827104c63e494989363d724a3c361102d251612a898c92873bd4752493f8bc6175c212493d893613940288ef88cc7154c331493b89d2139407987e4926f44ec091435386aa0d4c4c3493582564102499c039023d24c619681fe87870dcc34383c2915722ac0368022886f10dc4c089670152275244bc6e30386225a446c931111a263a498c2ff05f22732497cc95193218fc64b40f981e603bc49740f781f203dc011492f8d5638d2484c5570d622424342492d84ee160c0d04929a3a637cc3dd492593e627e457d89ce8c3314547c246138c32184c0b148ab9156008a491c5370a66285a0f8ca8f03e12486193912d08450a8e36882a30db1247e0008f5e923b0e041c58acc923717bc2f8816292131a9c35e8810920f128427448dda25a3e1c25f48b583ae14ba455c5931d3d19be6f98fc51c59185e46e86170c2210fc33781629023204446e466f894219ba43ec0690faf03cc3eb46ab80d21aaa249c27309251dae57f8afd15f62ba2067c55f019e2a24122855f019e2a243fa87630ed5216618b86790d16162c00b81f523891dae067814912ea157c3fa82b9010a21f231cc189058110a6214806300c112a60c48d70819f377406788ff0c7246ac12f8391048a1a0c15391a5116a05341c6896d06b62162067c6390ec60dc409d8ddd237a1e74067814f13e627c44e784a913f2155c8748e35016e01a43b588891142008c37e86c11e1912a624486dd0c0e2bec411882b0fa210f621584a9087922860118f0d0d8a22223ebc0ef004518e63eb88ab120a18e46ee88ff048a1edc8d2838b029a25b4244860701823d0a31cc8ab120a22d46ee88ff0fae0dc412291a511421ca48b7855721d238d480886fd1646421c1dc88790d9a18e40cd8f1d1e8522860a688a112d924160a6895a91ff05344b248b5829a2572423c389010a211a455c7d7063a22c43eb8731115601a444448b181de02dc09048ab8e62482c42980b70a2e22240e28f46819f033c45548a98e5241aa444d06900451f5e8d5879d115646ac44488a9029e1f5a454c79d11511f5e6ee8371235604ec4de862d0fad22260a791ab0f3a0dc409d8ddd137a27cc4e789fb111243344f78835104a2bec4fc90e91c6a12e405b8069004603cc78683f7024a) (ReplayFast.packedGroup 6 0x157c4198895150a015454684f1029e0524542855f10660c6c54388b309fa0d42459c38d1506182c53a82591175221e07489788eeb0e1c4434737818a0db4094826d072a2ac45b0460f8636031490584672236470c45981050e6d10fe48d86d686a309c4345836f06a223dc3078163087e1dd2319c31b04e21ab474886330c62110454b90fd0dad2f1e13886ad1d223ba42204bc58fce06842ed8424977b09b47708ac10ccd2ede02490b4958304b45604bb5834209025d7d0c508ce470c88d8104973f099c82346f98dae1be41f64b99885e246a1a8c5770af20d425b3ce97230d2d2e12e82591351167630385f88b2f2d9c2ce859695ff0fb42104af18df21b42558cf0b08e1135e0e184d694933de4633485790ae368a4b2c48912c91d7e4c88b1f13410306060814d026a2a4c27889668a2314443c246f98af615dc35d40c182a62ac448286f902920e2457f80cf048a1d7c87690c500c6033c21a8b690912292412789b70182262a524c9b5169628923afc973217e262237ccab1120a1d7c0a48245149225fc87686f89493119c0a480cf131229244b946f9941e25fc57886f9049d2dfe30488908ebf2ac448280cf048a05344ac8a4912dd093e0dd824f0ebe0822111d0cd106a20e441d87890eb6088a558c153029e2ac25b8d1b90dad2ac6558890496a346ac23390129563033c8d59013153243b45584ad78c120d7c5da4905937221664828ad700f61d244e188591647033c58ec4f102a5216656b807b018a482c0318467138205c44e5885916d21a4a42ccad710b219e256bc14f13791dd63ba86d6878f37ec28c80c502520c5c1b1838f04da0f1c0f38f6480f705244ba405b9f1e016c03d4a8b963e26ea51ac73d15ad19b63368276945328a455d8a3494f72a2c55d8a7a961f261c10f8972956327e455889a8927f24fc35d4af5930e08244b94ad7899a11ca55ec355102d07160e28e9e956318b410f4aa39a2a2bd4681427b86ae0e2413d470781d21a843834785871240620b3c54d02cd1d767e681de8d5f18b430481bb1dce1d743c24397872e1abc18a8a6981da45023aec35b0dba2094587427d8a76258a13dc1bb0c121b7413e827b03a61d7213ec6dd14d209f485881de8967118473f83e10965295e52b8c3e8817323c650840b190529be1978f3c94bb002c003810494af328c0d48c52947f28fc526ca4d036a069c6bc4a4d9aae06bc69c4a3f9b5635240d48d6c935731c464f81af18a1104e61d8c71036a327a208c41108263252208c411082a31fa207cc95081e322240cc03907d103f602880fc8c5f206475786968b9b154c85b42bd8b9a2b5c1298ab0820304047764299809e0492111c38d0dbe06ec31780850e6a0af411141cd853207323eecb9f1cc91f661978b7e84e709cc05d903c8cf30c641b486790d1626aa086cc73021a309a195c08506551f3e18a8f128f1b0c54092475d849e42ca23ac25908e91d3e24d8ab68cc7154c5914477890611da30ac0850c5a44a484f8ee687770e6438d87ef05c20eec197861508822d440b146158e3619fc74942e18b0218cc17043518c2a198a0b9c35102e506161ba8557211a0612385cfe901621d3a23cc42b0dbe150424c8745106a1f6438584d108f1198618688b284ff0d54179827f238d168e303896288eb05b46a043258dbe12647fb913483830e048bf414384d60bcc8bc40958c5609546d04005810a094c31684810856181c29f86dd07122dc423a87d90fba0c940df81c10f9e20943a2875d0f1a17e4826905b0286087401485a30cc202540c5818d000909d638d8274944f0e5c8aa48d7a2ca097417c8e06874309741d048bf89024132459c26d1f7521267ee81268df3018c86246d3810a1fea333c0b90192008a310ce890d5e0c541e486d484eb40d43578e89062a147428986330c6209d40b186870da61be22e6c25d04aa2a8a221c96b088605a64b285cd02d21884527896d0c0e14fc4aa836112c518860b4824512dd17360b483a38ab217320f5c62914d905a64b2816903d61884333896d0c0e1cb41d18ff31165199e0f581690c422a4c4b6853f0c0e25741ad89628c4322fc4b7416983d605a4396862112da181c1d18ff312aa289c4ad462183d6054c0b486df1fae018c4b6853f0c0e120451e896682d307ac39685f712de259c4b6855b0e2a44e475081710c0e0acc06b8eab086e18840b48cea8c43035c755895d086e33ac33a85b119d917de86a896e8747188c03e8b99198d07ae4b2916f122a180439580b520360da4526896f0d16212406b85f71fe6259c46b8481011a023c31481eb23d20ee419c86cd12ae28fc52b806303fe3ed47df850683d7148c2a4872b0d0a24543088ff306d2212405a901b12de1b840fa895703d61cac310901c83d70bc41d181eb04d2054c4af82c312b518862f786d90bca3e7a2fbc369109203fc52680b50d16035c33f901b12de24542d883d10c4201f45cc86bb0bf617dc46b85230cce09843148cbd1992135451f466787223c2c33380131d2e3b32526c9150c021cac80d83691fae054c0318abd10923fcc2b7847b12de295c526870f14b9295e24c85390dbe2e92529c36106be28a2527c559123128fe5188a4f14ae28fc5d78a6e916718a41c690cb106a209452988b2959b14fc4b14a3d89322e923ffc53f0ffd05e60bc80229417))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dac02f80bb0b2e1c3c4bc438b837a211c4c44211830a1c7c10881d11bba3964067815309120e2a108c1d11bba3964067815304220e2e2788a088423074472c818500aa033c0a981bd09fe24144378a1913aa181c8cb862b07160f1c811832313ca1c1c1088a6c90df2c8c0e844ff83a2033c0a981bd06b613c450c8485a32e270a0c2c8b312f5015602a898700aa0614242895522de13fc4c0448583a2033c0a984f122de26020c2c97b00ab01540c28485029a25b2242c1d10e92033c58e8a16830b27e402ac8bb10de23840a980cf00aa0614106814d12ba1ca485c84851e85238643784f122de13f245dd1ab1167074472c80cf163a27ca437c8a903a11c7e3b181d08e1705340de896e89270dc43558e10861b27ac5ee89e282f30dac1868ac1092609b47b28ee102f106f638581bd2025017e0e2805900bd1c2e0a781bd0e16033c0e891aa8e1706f40a991ab03a2396427889f28a6b096c4d7420d9652033c0e841bd841a06f429a814d0d6f074402a895c8a6b083429a871f1fe607442d08134890b113c24291e28a6b053413c820d0abe1c8c7f981d1026a25b424283671e8646342278b8502da018c61b8e410921113e0e88958841b083443786e907261c2c29a420d829a22cc4ad86b71176033c0a988b301820d944b68ddd089e23fc30386dd12ba0d6c8a3882310561c8c4069011041a257a45dc135116740e435b468b87261c8c817424f83a225b44ac824f00c639048fc868b09f91ade39183930d6e0d9c13083b68d6f07440a486b6916302144ba48a3925a0d2a444d049126d201626a8c188fe71c3c4f147e9810a2722385ca9104c114d609a89bf0a691a4e04289bc82733bbc7ee813887370d5c0b68692839b0e6c0e646fd904616fa35bca2914551a4e13582f50e151a1e67c8cf7035a33f2336c0ed1a6d196628784728b9f20943a683610f6604cc30080631ed90e0e1b588a284a3247456c838315ed0646356893b0321085e1a7825120e108363aa838904d644a43d1820d042e19622a6c60705e637f2161c26b0585059e2a6816689270c345de44358a7629fa0b4c43502d10a361a7828c83cf00040f3444f92ca110a21ec12b0925030613c80c086df028433641c580da071218bc44f0b9d05d62898952805700ac0ba41d1862e07441b7874908790c5e0a481d1062e1c8c810824903a20c5c391836f0e9201544bb831d22de2c3c3138e8912f225c435b87e8862f0dbc0e8916f0e920c5a2cbcdf1004516262cb82188a6738a411f436f86de26bc2c4836f0a6607441098687136e11fc4da45898b1214ca343c055134914ce1b7843c88ff419c57d443d829225ca1b7c36f087a074423f805513aa285c491821314320d5c850447f887a05244c0443d88fe1a4c0e8831d0dfa13c40a988b10d0e182457d882b0fa2208c6f186dd042614cc3f9848908791fce8308a108dfb0d7c0e882130a66015485089dc8d2711fc1b781d104260c74512838d09e2054c458868716d2283c85f89c90722202c12488ba8d0f45b4720806b111111fe0e8847f048a2c7223fc05506de11fc1ab85330a6a05243048963131116260e8872917ad14d60a48986898309dc445447f829225da1b7c5cb03a10b860258bc484eb0c7409241d1829e26a413a84c1029e074480989f905c20dbc4f980c716663c7c1e6806308fe23821b7c1d1029e130413a89f90c1a1fcc41587d110461b7429a847f08790b86260814f04ea27e43f9882b0fa218348098b1d05c227ca13ad0131c6a018c260814f04ea0744305836f0d2627ea13ad0131c6a018c0e8908100aa13040a789350b1209d43438a3715a91a1e51b84f115a5162658284f1160d13060a781d113e1087e1ab816d043d0dbe574871b20f10b8606388051e3d09d62ab871b06ea1bf4343867f0dc604a413a839905c2222c2c490e8851b0dec8f241d183a20dba10fc2f50519082622984c083a3053c02a89cf2026157c45989f904121824415877f03a2018c05691ae83a32aec4de82091046378c83089fb073220a43c986dd06ae15548738f35027a27cc052832f0cea13c40a98e9103aa189c4ef821f070a09ac0e882909167053c02a89cf2026157c0c28267235e226612c816d185d09ce0768272912b090c0cb88848a9b04b42a6425785fe095a431c0db02563b8a42cc315231e0e5453480228a9b1534297843102cd1eae4958a108ecb34a42698db88cfb032c1f184c485870bd416141c1869e0bcc0e044fd829a259a1d3c467218a446c8e180c506361cdc31988fc81930324093435186be0e9a02ac149029a053c33e8055145a2d4454987aa80ab01541a8867d029e13f4862806316a2218c4f844fd8cfa0dbe0a789a880ab19f402a814f13f10d460a781490cfa2254542831b06de13f410c8765178e0d423b2c14f029219f402a8a7b10b119f60b8836f829e19f41b78b5115261d943d5cb2916051d961b7867d00aa43140318b51029e27e44f88863135119f602a814d04f20c6433e80c117be25b48d2895904921eaa345cb291639183e265860e8cfb0dbc0628319024d0dbe02a8149062f26248338af480ab01548228055062e0dbc0a781490abe20cc34588990e360c6c542876506a313c4543431787262bac38f83170cfa04d202ac14f029a19e402a8b5121da2a4c5948a6514c501560a781490cf2) (ReplayFast.packedGroup 6 0x1a5c36b82e3024908361068076851f1aa444d427f84ce264c57e89a8813f158c3e4809f0cd2275c252427b80e202dc093424f872a065478d8ee0849b45b448185970a3a02dc336415980ee08342a58315169a04e4133808793f626dc12b89a080ef01544ec805b00ee0e443a48159063a4374043880a842f1824853415980b61d8c03b4087849201541b38a15133a26cc0b683570e52288433a853b15f618243ae882910560ca43c9877f052229ac0f0407782b2053403b805513d20dec179826b06b6016c1098a0d0aaa021c0748a23073237744d9825b0c12298443b84b104fe19c43d78a1503721d543cb80c722520b0426284c30106061c1f0849d0882091a109c05506f6016c29f860717ba37f4411824904b61d546f1879713662c7c0e18a23073203a4108d129226e0b020acc14d00ee056402a831500b61ba46ee89b3042219c433a8a15018e2dac2628f2714060f8428e849d11be1cbc2208a26842301541bf8a6102e70bfc4ce4159829a01dc02a8a0d17ba0dfc0ac882e810f01540a189e880ef021c0b9814c8067060c01980c300ed05ce02a8381224220f40acc74100422672043c0551442016c02a85a11445016e043805b21de26e402d90ef010e08441b390df071e056402d82111c0209241b390df071e3f5c031874902e62d34877808715e62b9c53b849901d244a4288875715da1f846ee82c515850846108817300b643bc04389cf06aa021450589a502e6016c87780871bba465c4e9421180b62d3404390ef13b9083618a81d19be205920e6c7270d0905ce02d8b4d21de021c4ed89dd21021c9c71a86df13aa421c420856f00c6126430081cd13a5056638789cc80b701544e3808700b605cc109839d025e041c0a787b708ce066402a89e91446283407486a1232e18ac1918de502b245e40c487610f4106167b586ee82e70154043805b029e05cc26589f713d203a40c289b3049a01544d986e904c618242338baf0c4634320c2c05501d20db46ee8a0d0276285424c851082e743b40cc405b810e016c0a78135878e198202dc087029e0db4062881f16c20c3c338819900b601544fb8a23142a0d5409a405b86da031418a826d1eca04a47ab90c508ce016a0a7c05513b1048657d8a14818301541be835b141a27a412a853f0a99025671a83750aae04a443d408781820e740e881731cb2098c54c80c71baa2d340a780950dd2132c4e581c113760484043417380aa271c0a7c1d1012a03040b98e59073a098c54c80c71baa2d341bf86e90996021c090818511b6053a090c0c702423752043c62316d2470c043911b19ae05046868105062a049a090c315024105ce02a82551cb2439c4d9806304f618240b941d1812a08340e889cb08fe270a0e8c211041a030404a835b042e28640e88ddd11b626ba10bc09515f6208c6f180c106fe0e7410b8a990962433413d89b6842f2bec41487931046378c33a854b06fe0dc40b2879d1bb2004400980a5051e085c178859714e5085e12a84b0842301541068095142a271c5888a22841b01540608095169a28544e38055169a2bec108882e824309cc1df81208183083404a80c1137a0d9c3a490d51386272c57d872d10460c446f18a8a8183083404a835b071203041b38fd721aa018c700872d063a09241888217030a1dec0a7421786ce0c4486a87491bba074424c812501be085c28887f2842f144450841d19432465c50440c1841a02541ad80c1232e07444f8420d80aa02541ad89f7138e1d241098a15144619d409ac53b1ff6433204ac095139204d404a8199169a289431590cb107a1d0410b899e833301545104095812a06620e6c47b174d066606e8b4d13961b7c1ba8fd500c642044e184990e4e21042b79087138211ec3008ba681bb01544e34095826a08341ba8fd5073a0374393908722d6441c15d809481bb43a41ba8fd50dc20e7409480dd0e4e23d48438b4d039903761ba8fd500c60d3c06e82550e4e421c3008199136e422c3bc878307810666843855702ca18440cc420d826a083402a90cd107a08463a082171339083609a805504aa288c1ce8e350e36421c8b5808d010a336a0a7c70f134d04d609a814f041a06f41b389c90c561cb418889eb0586267a106c055029e04d4510836700aa271c39483110e1e27a20a7c135029e07466ee8a9904c60234381808f137a18a485d414f826a05344fc8e3521021c9c843860100c61b7c4f989f1093214e42b7847b174904d60a78135042601ec0a4872b21723b620c2c9b7139618544f6413580aa04d40a789fb0ada05320a7c185029e06140dec8a90b95053e3a4808d04262b8c589814f1629061602a8135210202340a68a8115b22c14580814f94ee023c31684990a7210ac3fd8b771f81053602a89f682930154511413596122d3458540c1969a27ea03dc055144a43545104055829e015202fc42b08e501560a4805f026a017c02a80c100f605347a181bd030a37747208b87089d06f635b868312b9061647f8607041a054c29b914709e220ac27e87d10e8647e2060c05f00aa030403d40cf85ea224a060c14d01821ba44ad824f1bba23fc385919706b6257203dd1ab00bf01540c2821103a21d8c03d81bd13120e2c4bf81d1019e054c29b855f063a433441a882509e213dc4c0897d07ae1a043cf897706b61bbc37886710c02)) (q (ReplayFast.packedGroup 6 0x27a418a87bb072e1ae42cb8a33220a0ae2067c055016e288403b89b3006a054c02a853f04b643dc486848106a2288c47d89c6816f015401a815300ee155c05b8b41144627644d98055070200d40a98557168205cc0ab40c7818e01aa060c077006a054c0948abf0276439c59983df066a112433240b795d2158438d84f920f101ae8b6811f1e6a01ac3eb408788a63ec203bc03502a600cc1d180330ec600d40a982451bba016e0468076806700d40a98ddd0f3a021c01a815306e204ec01986990d5a242402a89d91442288c50a86eb0e0900ce01a8153006603041b8813b019e016c05b80c38f3a0dc46ec813710fa186205bc0a500aa27644fb89e905e6040a02dc0c101f243a471a84eb03ca02dc35580c300b5033e01a8153006603040e1879d06e216842ae83991d22279c49d84e91e1a1f5c067888e81831e741b886b501ea216430c8069027900ce01a815300661ad4484879d1bba0304043c54b1c86059400880130ab215ac450848e8067023401a81530f3a0dc444787d709d6079430c8dd9010e3c341fd80530065040e02a89d9144227a421a8a14806700d40a989291bba123c72180c100aa0af413283c3006617cc7c691ae819f070c1b8803502a604a41cc8e911d2e3b3c7338631046a08e4249894f0f7618742aa85b8818703cc02684ea818301544ec89c713ee030451040af80aa27640908a2080ef023c2488076810f030c05b859280b7155c1e1801307f6014c3428087108a016c30b40878aae070c1e186e106e204a47158e6310221304119912680ef01544e383ab1419016e33f86f51752058a01ac05b006a01dc2e3860e80ef01540438077006a016c39b90ef136627a40578a230d3a119c50640af806a016c1d3808780aa00d40628e8300b601dc18d873721de27dc50689e906aa14fc0748087144606143388b27133a09a417c80ae810f015401a90ef00b627dc39b89e900ee03147418a0d06aa0db4094889704d2267417c821280ef01dc01a90ef033101de876803580b601dc871803500ee021c6ee80cf02062d344e789db13ba269404f86090906418431489d1106a2244412853b1d6627543388bcc819f1c9c42040878272033c01a808700ee2d344ee89d321ee2692043c077006a376c03189db13a6181c043413980ee1c9c43a824f0419033e01a89ce813f276c4ee90f91349021e4ed89d30ffe2f7201ac07700b6438c03b8b4d010e00d4883856f0a3a033c6ee90b902b204e40a1809e82b3152c063820921cd033e03b854b010e016c0678bab04f601dc0438035019e08341268b4d0382027a067c24d006a01dc2a5901d010e2d341b881651cb237640528159019e095a13dc13b21ce0cb488d826722ed083602d8e35210e41e4439911b07a2099c5da41598a96073425c8700806b01dc2a5803502b2031c873820d0d96049a106cf27098a1474229856882b301dc01a8ddd0e4e021c5a6809f02b2050e03b814307022d3413f415980ee2d340438727006a377409cc09f13be3dac492409f858227ea01ac08700ee152c02d809f0d9608345d582670272031c09d90e7098a0cb488d80351b26411a09cc0770a96083409c8727010e2d3413d8159070209fc0a1415980ee2d34043872702b109ee13382c10c462c2c13d8ab2841b01dc39380871cb2033c106427f858a2c7c3af825d04fd033e06781c186fe18a40e0420d80ee152c1b88dd9014a39643938087169a095c4fd409f80ee152c02d809f17561c9c0438b4d041a056413382c300b6049c09280b70702132c0e081050c4e2eda161c077169a021c393809f00b6152c5d5820d02b20b0651281d193da28644db82f306f621a20acc9fb13f2074470d8158841b04ec8738681065a446c6c98b9e83a32c7c4ef41c18e120b140a14159a28e1daa04fc0771cb2027c2a583711bb202946ed806302ca016c3938087169a0494126837f02b209240e0415986fe037c5db8627041a07440ac424d80ee021c5a6824c841b1c2441a8837104a1e643f8830c83a3281c23e8a108287050c4f54159869e281c5088a25079e286204fc0770f3a39640b28087169a132c092805103a208342f88aff099601dc5a680871cb21e740b2812500a2016c3938371009e248404f82490092152c6ec80a51bb6004c0e181290ac605641bc824d0383095c0e0827f93d6279444684b084af27b44468a25086a2862126c0cf13f5083637c842283a31b245024159848e3d54715805d1c5209dc8ad8f0b087d033e4ef80cf1325027e0e1820122ba2eda043c315041a01dc04f91070a3e15bc18a854b00b6021c6ee90b91712099c1268127024a003c2ca8ebd21fe1192043c077013e0c545a6854b03a2093c09c815904ce095c043427b958e2c043038afc849f016c1ca907904ce102204fc09f062a0836063812682b3188c5b4827e813f01dc39383150a96016c2658129041a37748b6815904ce093474b8127024a03c40078e67205a00fc04f424d862a2d3412782c104f60cc47ea415980ee08348b68ddd02b21c9c18a854b1206122c126851f08ba01ac40a8f031dbe099c16182578702095c89082c5906a20f4412874115f600844cc4257936a095c4cf42c384ce26a44c9862908e908360ac80770e4e0c542a5820d0c4604e41338b6904fe14244c590f7132d0b0618a8395047a090c7158e291c06) (ReplayFast.packedGroup 6 0xbf40a781c102e23c640a4820d070e41d20d9c1cd027e097c089800b072206cc84c81490412053c0b68d5b0c5202a47318d5c83970e441b1826d15620aaa0d9c16b039a04fc089800b0722097c10481990366072c84c814e839705b418182f5038209343108e89041a08bc33a8a4d053616ac6ac41b38ae6053c12f82f5049a072c744416b84be08240e68113001606cc0a7816d02d60eb46a64029805209ea0e5c7eb088238cc7b0416b827e044c005825f041207340d9814f02da35240e580a902d61c8c0a48e630c52352a0e5c113072226520d9c25f0016044c09f836303660d0c37086e71786431c15541b386c6073409f802d0226002c0d987290e4605240e5824d04da1f1415586bd0441072e12f81990412072c84b81d08397097c104819906be2a4c0dec27d041906ce1b1816b82263d3a09fc25f0412180402586090b9a0662089c319022504761ae878103c5044e189831d015a1fd2005c25f072209240008113075e0ea458b81cd023a00b400590a50b6a43041498007044e08a40e58591027d002e1c886fb03320c64104835f039a00b4000816b02fa05fc8c6814f001615ec0e88313063a09dc12681c106961e54160411d8c020472089c25f03663ee48528113023b0824025860903320da447b41138366053c0e6825f1f723f747ec90a5000226ac8ed8225022636bc67a82871ba5044e5a38249075a044c16c811d038106ce0b5825f072209240d981bd04120664304835f168e07740e88a93041a14ec378882b0efe07840ef806303720a9490541dd837a066412f82090366249c000816b049218245a3835f0f66208c4158de30efe07840ef919900c606e410987c508c227d4126847b100e189c84981490e4643c20dec58b0367097c33c825f0b6a18047d490c1000e00040e6802d213604fe1c887eb0152221412387c5034104ee32e87b2825701a43eb8b0c822f00d41d18152820702d483d8689037a457a055ccb9022e3302054c57720d902460a783030399012e5b489150426182c104402583660ccc1c883b1036600943008103068a0ccc0488a1b23b20804892846d00961a0c8ec8073004a18041a28333040204ac09485291c7244b4069813b098e02a40558950815300945be864d170502460d980250c02040c0958129063238dc003804b239605f4069809112e2262c4ab898f015223e409f41b38206148c28d81b316ba1cb412f833313c106ce09487f482070c74081413b812204ec003846c8207040c71b41ad868a0ccc012860111e1040e025800706660e440d6825f0206437c0e641ad86660ec209dc091064e2d0c59581ad165d040e5ba8f7d171502b60568199029e093408180dd072238d403190e9014a155c85b8729054e18047f981cd0492429c1044103839a02b40cc8e3500c643a4052824d029e09ac17a8103041201dc03a81c1042603845b1879b0e7a1b4a081c3570376092c0b6877d03b902b6126814f06ce02b40e08077027608241068675020618242df410390521e4c10f81cc815b09340a781b3041a15441c28103029240ec41a87e1104a451c3df821300c601d410481cd0c1202b2081c723029e0e4c12681b3041a154417b835b04d609140a981030f1e208c8a381cd04263cdc052828b02da37741044103836608342a882f701c20d6c36e826b070a1d543d18785037203740818ff30f7e3cdc1248209039a018c05282168227044c1d78c62822731c40898c12861b0664303821285c70b1408c84d118d50b1608c8c768587377441942c184d602a48a442bd9bba1fd2159c64f136219243288dcc84230d546fe4177895e05dc73a8210851b156c2b8856880ab0154570427f80aa110a13dc0550a15096e02a8d4684af015459d424f80aa21fa126c05513d1084e02a8a0c84230154282420d80aa2852104c0551365074602a8984839b01544ce41c180aa25aa0cec7271fc906162ac8fec82e70d841ad897682d301540a2844282cb070c8ac8e1082b31524393856682871b94373816281cb46a417e89de800b1c845658a810f9617bc2f88121033a240409087cb0e42050c0b28159000a25c44cf890d132605140b48393206500163e58159011a00140c480e504ca094c0428cd0800b217400289ea82cb04843e5898d138227244ba89bb0a7e0d84303838502ca235c4de4165824227244e086070f9626ec37f8715048a0e4c1b287c30d8e054c86f80e912b60acc17e8d1281cb01543e586ff0e2a09141c983650c4e1b1c072815282b302344cb89e30312094c316808519a20874132878b048a1d6c89481528287188c1308b69028605644cb816513c505660ac8165146e262a0b2c18904a635920acca37134d050e03e8261131a27044d1894b04b232fa072d0df08860acc07282fd154504863908121026d04e62a481cc826f0e647e341218d4a43ca081c0e90eaa1e5c10840f9a276047a060c04d1e99027e07c803502a6033c2ac854b1c8611ec5a680b700ee027c06080c7120624a408140c1819e152c01a81531c8611ec5a68077016e027c07c8559091e03043e78103a1f2074207cc03502a6033c2a58e4308f62d3405b807713b6289412d83810ab241dc0ab8b6905e6240c49489ea819f015405b8a21006a054c0678a0d018e285429d916d00ee26cc4ec825b0c124594411882f1bc61d04890828d1446))) (q (q (ReplayFast.packedGroup 6 0x1d9c0de40798bde067c39686d51f6600142f4809901be101c2b783b908f6106c124808f04c20d9480883b50382054c082803d00f203fc11381070c02037432b88090eaa07346578c7304b635440d38d74839b1e144c64079806206f401a8078838315641a840d58e5a38047d983911c3243744df90df0c4603540a9832f06623f9431b851f0bfe08bc173804b23ea32ac4d086a1132106f604c80ff02d615f406940e18c52268204ac0950e1e054a04ac1530d421cb408382b501fe038486a81bd03820e447f9809511a626944ed86091a62074469640958e5a3f5c7f886e1122a436404a41c1837a054c46989b8837b1cb408382b501fe038418c850282af17dc3148fd704fe3b6422a891508f6055c1c38ddd06ce25644b6835f0c12088c718895b04920e4480641998c1225b20abc3670e5a40444af414f893202b20a6c2b313620e2c4d886450c96366a0a4c5e700a615647284135825204760a5814512f50376314862d1395033e1438d4a818b049c08a827e8187043c61340af882219da040c0011cee3e9c223874680cf3cb4787823c80ab106c7464017884a0472005c06716360154005801707520872033c00b00aa09b400b836d02520e3c1858a931bc202bc106808102921edc09a81990a76433456b88350412209415e81e7061a125415540558016015403381710299019e033821d02960702033c00b00aa019c0cc8017048a1ab40a680cf0382031431980dd029e084c1868bdd10561dfc06190c51d6208220a7c00b019e07042338016819f0154122814b029902060b8800a80ab05240338199049a002c00b808106322a4c106853b015e2b5c8668209106e01546ee87990382084c0709197064618e40e640af875a002a040c14900ce06640a68355010202bc161890f042502be033819906aa09341c3800b002e0314741821316e620bc3a083a1039902060a6824d00ce066410480810382005c005821d041218241aa8fc90379019e00580170aae019c6fd8b1a8103053417d838702ad019e00b87b70017002c0a68017019e2c6a005c01701020d9c0a7901720222cb40058723033205241ad8067219a465c8fc88350426018c3f08ddd041218248454067802e02041b39017165a002c03380ae843b005c10dc03502a507be6ff817883a302a43f586ba837f1c9c80e41b98a2a47da0d7cc5509aa306a072c0e51325063617e8ae48317147c2b54033a1de00ca0c4c147130d039e169804f01ce06820c3c3e9241e0f9a073c0e71dee44242f3811c82df14d44f9412b93be27cc4fc897b0f62273a08ec29b0431039e7968ef7084a086477b829a815b1b742158a2f15910206056801680ab015400b405b8816086202ac73100ee00d406290c50256054a00bc1d10fea005c02a8a89010201f4040805b04260824032860b0416002c1d88623197e09640e64081863a386402d405580aa0e240e88017042615043fa8a8902e21a2c18e8723029e0d341b483650772066410482490dba019430681bb023a2ecc7e740558fea2a2418e872300160ee200bc01700aa1c8c54440559512005c3fa81d1063a0e4c81083b521a22bac124800b06ca053c0cc8389010a08242a186ae802f05243fa81d115120c7400b81990a860d8402a8e192142082202ac14901ba015412681cd219a20e43c4862b04a60624042821c80ab07443fa8149071a2a2400b80dd03320154866883510721e2410d81b9104a1fdc3388365063a0e3c04080af1dca09b421d82ab01720a940968596810307443fa81491512005c0cc80550572054c1b281ef049207341c780dd071a433441a88390f12086c0df8329104a1fdc338883b0eb620343c8874d0c560d842a188910c061814300831d049e409433e8273029e19cc140821d23ba061c0c6818b01be039c175857511ce1bdc359808102de04cc1458063035e12cc23d865a8503020c6f888aa8437066441287f70ce218ac1b08543063a1b7c39a8269055a053c057826b050219f412685cf071e09cc12490d70436020c0c3915311550ab631583651dca0ab40e680b904a6435c10d8083030e0624455824d01e20f2a02ac0dd0a862b5c104401782920e3436f8663002e26fc59688030762053c1248391049a082402a835904d606ec19543b18016005a1d6c0dd00162f7a1d5c8a3048d0ea606280f516190e9e2a28f591fc90e5e0a1888a871736543208d9686fb315c63381a518850dee523906086eb0dd43b48ab886eb18243038a9a8213305c0848c2a86bb32b431f8cb086a31dbc2b54345980e300c0d48c00861f17f423142c1986e45d4626429b881e10542068c8a850f36b40d48d6e84fb001479242178296085a137c5d3013609bc8da427b8a2a3dea13bca3914b62952125c86d1b4908a626884d31a55089e1968f16844b052c13f42218aee394210bc6290c5a2b620f1c5431121077e3658fe483bb145c79941b38c32390a0b6c3fd201e177c418416b86ce121a06cc49b094603620acc8350e9a20ec29e87a5085204ca09fc72d16f5044e245815881230a640d0400b81ba044c00581cd027e00b40b5816d2246070404882fd039609320b6c0dd001604fc0b5819904be08241af81b303ba073401681130492072c391814f012205240b681c103c6208c4158de30efe423c0ef41e3833202bc3e9874903a107760e6824d05ea) (ReplayFast.packedGroup 6 0x1c9c2b7872704fe0c2c05a86cd0d8224544ab87ef043a242c0bf848b08a21c9c13f901b076600342a982a7172215ac1c880ff05763efc04683450bce016c16988128617255c39383b904fe1c9c3f7821d121605fc180827f0e4e1fbc10e890b02fe0974617825d10c206d40d38d991ad2176c5c485f2860328ec522889914a90bf65d1896085f715648eb42f78eca13542688d1e85a70b4c26a84d119990b4e67084d3199d0636106818d155e0bdc555418d94b60632161cca708be321a15fcca5057b117c64242b99906117c65042b7994e2d7c64942b3854a036a158c62915650ab656e8c8485531b3c63342a198be094462e429b8e1a085214cc5590e8d0a36146800a85071b0c00b404380860afc3f141e186ae32fc0f08cc702660ebc1418cc085132dbc650424b8512134c125426d8ab215142b58de90d960312087c10f185104ee136813a83370a640cd428b8a9600d47f5815283df0e540f740b9855227e414d89cf06b6002c14589f3054215640a9855b13f6144c28e862920c220d441c88250e7a02e44bd8ddd1352182437886ed0a1a19c425f83d7179e23b205cc00b054215640a9814501722582154c00b051627cc15085130a3a1a24393854f097e11442b7429b851627cc28e87c1053625ea150c9f1051627cc150800b0856156c4fd86df0ab2054c151c6290902418441a8839146a1d12150c00b0a7e15044fc886712f50a6e14589f30ee605144b0428b801615640a984a70516258401a897b0a7a12642ad89fb0dbe02e44f8842b115d0a2e005855902a613d44f9428786ca0c42140c6191fd509f6362856a84ef0dac5a9426f8ab209ba139c5450d1909be273851514f23faa102c36b0409062e28b818a84db134c2688d2e84a7264c12989bc834b287c11488651ae636240d28d4e84b7101c1e9421989f60862128c40d043108a620a821881ab08a406a40679cc2019a127c09904dd012e300804a849b070c5d542458a7e16720b6c00502d901562ec805484472b44128421da0f6002a109c30506020bec554420d947209dc51d42098b5a20620e6c7671dd900160058b93171a1c8400286ad213a3fac6fb81c10c32014473786d1172218ba0dccddd04fd0016002800a83231a3c5b841759df2126c4fe41679bba098a002c55d0d5a1c843e58167054600140e68567037206440ba41cd8d5a1c840b382a3000a480424741678e42480435682450e422e4c15b8337065a099419c8b8d20f6073410486d10db21a3c0b387c31bbe2a62104c0050baa17cc3478b94839b0adc19c832d066e2e4c5c6907b0f961c842ae81cd05620aa434786cd0f861c446ef8f8d06ea318a0e6c2b7065a0cdc5c687210d5a059c7ff827d0db1059e39082a10da200147e140ef8a020862064c49b127a3be407781668173002c2a38035039a086448181171712147405c81d107ae12fc36484268173002c01a85472106072c0e682191712418441b873b106a1c9c31484990172079c3508a6d01d21364237832516aa14f44c340b9806a002c0e6821917121c9c2a390830396418441a8825094e082418d89030a4618a405c897b13f21f4c4d483c5057602344de82651326094c85d40b98192002c08b8147130e0d5429d88910dde1804304867117aa25cc036836b0b2e02e45b0420983a224940a3898715f625da0e8c981028e27ca0e6c00b006a120c1f885472106072c314838d20c220dc41c883d0e761cf43a0847708e60504042850f09e6136434c86a1039a3ae40e8812683cf24e44ef41d1810617ac183825d04b227cc4ef89bd1352032c0e28858839b0c5418d89cd13be00844c841cb9312051c4fd41bd8d4e241a0a7c4d309a2343a09dcdc31a4613ac26a8152822f122c00541019a1613546c540fb8a8e080c908846281ab348426a8dba80f3265c4d0898b21ee264a014c09901f61ad476d401b803600a403c80d38846005c24585d280f31cb404c840500a21b6418e8be280531cb436d831d06260c6408080d480371cb420385f1000a006c03c80d31db2058420e81170d7e1cb454e8e011db202d435f8e5f0d8e11ec124813b020e1a642f480df029e0d8c86891f113c20e440fa88c1011e03740e581bd1b9e33140148db48397389450841bd8c0e1d644e4414f8d8e397c35f85e90132037c42d80db14ba00c40a78365117a19ac1138601011e037432b88090eaa07344218c7313ca0bd44ea414f8c462da48fa899f12e226844c59097132104ee2f4831116f60d9442d862316d247d44cf813b12e1034e2f886c70d7e00143968101029e1ad416e81b70ece0e3c04c80d306c613b41558ea703ea22f40f3808f0a5a2ea20a7c1010e5a035407f89430a8a231c20e894882030e8c0b580fe80f301e418e831306321b3406a83a30379035606b81010a8a1d3a03cc01b0e5a01e41c89091117a01f436a8671000a17bc2f4809903963b6470089bf08f6106c1248623038203540a9868116d22fec0a781d10a7e150429c8a94829f0744104898112e6053c4c3420980ca04ec4da41d1941e04ec4bf41cb8e5a006c03c8391212206f41048ea500361cb403c88bd072242440de820901ae41ec311848d0daa15647d9800721363bd40e884710396299c294851b0a5a1ff2104c8c708361d2a0e8c5ef0be2050c8a78e7b05ce246c06b9145068221142fe8f48837b)) (q (ReplayFast.packedGroup 6 0x2c30390bd0b7e269c411836504be378c0688a7313750246032800b0e5a02548728033050e43fc0258091025e01f40988cc6812302541c7800b21be0cbc0ea81530e5a0a1c025806521ca00cc87f86711c02092476c847b06261f2c00f85410122025c46c86df015a214481b8d5b1b5e06d44c540ad825e007c2a08a17070628f204ac065025e035c21b809180161cb48088b2d06ca012c3118cf480cb025410e800b004e1cb400f89eb06c205a40058f3921a227b41c891971375009e0a2827f063a051413f8033004e174c093402780161cb4013901d028a09fc05683a6804f02440138a1900161cb400f806506c60c6410e83b5142e0e441b0848480cb0244005801f00ca0da45c88153028a03a413f90df072242b44e14065812227541ac80271432002c396801f0a8204bc50b91970c0e05144e18b7304fe3fcc415882d1c0200cc4d7807d21fe1dfc39f824900ca0782048c16900161cb4048901c812f26dc4288a248123024418c800b06c6437c1c88e0104923b6423d80bd043a009c00f808f01ba023404b8cdd095a332c056c01b0249025e4a387e88123009c15a800b003e05a4700831d0122152485b89bf149e06fc1c88153011e03740cd8261027207d42f780ad019e0bd404b89b8815b263404bc0e9215902460b4831d004e0ad4097801f00ae025c0258623109202444cf898b217a263a048c4130bde02448fa4097863a002c70082491db211ec15a872d1fe6066c04780dd012e05cc40b4097811a27244cf87e91481015e80f800a80670c74005872d024e049400d8594804f05a40b8812f004e0e4c005901b0ab6007c18e90df1fda0d944ea89af0096188c03e806519820bd44cc4027800a054c0b8800b0726406c15a801f0932009c0a2827f21be0d9402586230726002c86f8365063a380437f87150bba1cb42a088490122098409083d50db628fc33880ad1315009e0b883930016406c00f89db028a09fc86f8365136a0e6c4cf401f803e274c01389f1006605c45084033803e274c01389f100f625fc1b1800b063208743968a0f1ffa0ed412483911db2270423d90cd0c5620d418388250bd23fba013c39d003e274c0058155029643bc13f401f8016007c5078027203645bc1b48a11141200cc4f18b9102a613d413f90df07221c3c4e04033803e283c596802793e208944f8801f141e09e405b8154803f0e8c13f802713e2002c01989ad0786007a019c00b00660552013c0271422002c396831d00ae3fcc14389c1132e066c25489e280af002c145838d0dd209e44d6807d0096188c6638daf03a621246ad402786b61b74005855b0f9600145a689e302a625fc135838501d2150c0a389f107261c5486f8fed0d320d9450489ad009619d424c80b10de6208c414882d0f2e1f7c04b87a30f4e1e4c39f82c709b2015c0dd8291043e3f9c013815c87470e8c508814507950e8e1d1814b13e10e8e00583cf02a60e8c0a2897e879f002c469814513c605ac4bf43cb92fe0f1e5a6800a878743bc04f43c19a4a13546e243bf810a26ea1c1ca0f130e01944da4297823a09fa127c08512ea051c4de4185838619bc11e413fa1de01da081c9410d0d03463928f5a817b02f403d836301a203142e991c5049e3b043f6800a81a302f400580d10ba61cb48f840d1817a1a4415740bd817a0a5c06240bd9f5a002c0c289271c32002c7d6854521a6025404780dd017a0e0c07f40bd821a37b413f4095827e002a03dc00b21de09fc86a80951422002c7f880d121aa286405e836307461cb4081831902a601ec1da849901c60e4428889ca812b002c877827f012a05ac0058ff101a227941d184f502a5025600590ef04fe0e8c04a435180160db47ea806321de09fc2a5814b13e208744fc908306a227ea1dcd1210c52388a0dbc1b705dd053e6228c2f1f1a069c1548c588203053c08040e5a3520392109c58307f90636109818c80f3188c5b4850900f10ece2238039097646da1d8c11918b10eb64a2899284a7097412943a99976044466043a18a8e3b2200ec5d50be6380c70283d500390e2e0aa8607130e051c4fc40438ba2010a1c4cc7d15ba32221c3c4db201d0d5e2b28910803b007409b8eae86a34194122434f903212ec0f1c57703c60044732418fa40e05d2051c18f01450d0688f805117c10ce64669076866f37cc8078f2f1fa6385a136c55904da427424d811b12990cc664f8b5f19190cb62ac87e70b7a1cca195c6cf015d0ca6640832588be327a188cc8d15ba32020f1c57907c210ca0e7cc8710ca32720abc3250622002c0ab83010c12073c529862903c62552192c00d12d90c8e5e788cd1b6d0c4600589590e5a0b4a186c8ad10aa2cc2116d1bf045907fe0e183950f522d3a012c25f0722070c1b28445223a009484d8e1103fe0a4c54742d385a625bc15f8ff3011e3efc046862919d10c2e22384ba860325bc169c00b23fe09fa15fc27f1bba2bba153cadd18b502d642b815280b70cb478a400d92ae002c393821d04fe242c006805b122a45bc05a836902ae035c153848b119211444f083130d9a1b045c880ff16de0afc6088bf9184613540988a30854f43ac005405b801609fc006890b04cd0036005827f043a1c9c48587ef02fe0c2c1788957001a0c0418f87cb00b6296440d8a4280b709fc485834f05e222643da8a4a801b) (ReplayFast.packedGroup 6 0x1bc08d8079020e105c5a28b3904ae2c8203cc4e502b901be00580790a4214642b586cb0a4e0c7418a894d02a63ae4037800b0a420d2429585270a3215ac1ab86e50dce246c00084170fce295c0e884ab167101e600585210a3215ac36583490a56149c1ab87c904da12fc2618153082e046c03740538016013c29083490a56149c28c856b06ae1f24029800b0dca1b9c48d85210a3215ac19e8343024a049c05d80bf0d7a281431b807900a2029a05fc00b024a1b94373891b0a4214642b5872d00021b5c72f8f9f1d7101e650285e70c6d014e005804f0a420d2429585270a3215ac1ab87c900021b9c372833d06861cb448d8125024e02640298051080a1b5c03c8191028622e4053c3f505ce041203cc6e500020d1c37086e301b64604018820704ce01e2029c127024a02640178a0500720aac06d404f8016148428c856b0e5a14ac1a485270f920a5a014c0d50c3d0046005854b06e23764005813f009e014c00880d100520c7c0058371038604a4164813f1db6054c796806f964a134c59e40298016014c09f804f1db60dc400880d10386029c0378395032e00a405f40d58b5216c436b40298686050c17483d5007e00a4005813f07b2035205fc76d0d5600f2053c00b00a604fc0278edb06e2054c00881c302523cb412585e503420b6c5df84d3171d013e6ee800b027e09fc005813f01a200440ca831f009e01a2029c00b06e2152c6ec800b002204fc053800700a6013c06c8732814f002c55a80110026128c04c80a703421ad4005855909d1029e00585590bca179c27740299e5a00ba008c00b06e2152c6ec800b017e00a4068813f002201bc59a40118016029c07b80050ab202fc01480d1027e152c09480fd1dea397476e80d9002224f429781110d86377474a806f11ba3e7c639814b056104460058adf01ed043e63c8111185503f600580a7017e00a4068813f00de481203ec07d0a5d03de6ee800b005204fc07f80d1017e03dc005813f04fe038e071815281ef01bc60e40bf801604fc0688029063d029e005813f037101be0c6820c80bb08640a94029801604fc014843d10ce457a014c00b06e2152c0148dd8808f052c4c9402f88461622014c00b00de002c1ca813f06e204a401781310016376c00580a7005e00a402e80bf094e04fc2a580751fca42742b7827f0a3a3e8425f86bf05d603f402340a7801600bc014812903860e541b880a7027e1b6435988e3072e0b7407b405d90b63ecc36d4029801604fc0878edd005e00a419386c300ba12d447782fb02a63774171827e80bb002c36186c9094e026409f91ef01fa377413f80478232011a014c00b072a04fc1b881c30a9604a401482e70dae0d0c25e84b7015e158c6ee813d11aa14bc02e824680530e5405382dd00523c2c1a5828500a2260c01f410f801600bc09f80f79bba035613f80698232481201ecddb001500be00587cb072a0ad409f83710386152c094820b1bba09fc03480d503fe0d2c3b682cd094e0b2c489815302e21b3c365813d10be00f40b982191c3a3f4410c810f084603dc26a82150bea306460f815b005e169c12d87b90c7617240c9865f1a0d05ce0e181f30a66060a0b8c00b025204fc1b880d503fe070c166839506960b2c4898153094e1db40348ddd04fe0ad4105885f153a15bc01e86cd1f0e123c08780f7035e064c3b88e4509aa306460f802f0b4e096a07bc5c30ba2313a06ac00b00d20e5409f854b0a4e148406a81df097d0356373834310f23b740db82ef0aee0f5435a80d50806162206ace51084501a60058395027e0dc42a5812900d207fc76e83430a4209f41774069801644b46ee83950386035429080690d8a3f92034c00b02520dc405386e70a420d0c25a854b05de00fc07583dd040e058c034891f01ee0fe40aec30902a50356005912d1bba04a40e1839506e2029c068834b059a0b2c0ae80d50b661f0c8a681fb1bb5035600581c306e204a4166839506960b2c48984b5225a174c053820702e21b3c06a848f118a005a06ad12d06e2070c103817107ba03540b1417180161b447d0856e81ab002c2fa83dd225a0dc40e1820701a2244c0a9813f04fe152c09486cf02e23e942b18bc10276035408791150186056c2cc865f0b82172440085ed0c7e16320b8c00b04fe15a40b4c14b01710576005891302a6174c1b881290aee16041f4891b0da227bc5a98069123e0fe421984bb0ac60bdc0aac481003d04e6456820f168901be0378dda826307fc76e834305c904be389800a808f30c46238c6b18ee011c63440d18e3a002a067c37d0d9e02ae0678c2f01563162067c1b1104d02f65ec80b18d9e0b3c0568add107d02b61538c5c8157069c6224097a25a216c057409588d211ac6c18a3319a902460038f3a80fb0134733406584a2219463d4033967e08a45a14027803e1504005802700ca45bc5c0803313d627b41b085a28067002c032872d0ade11ec84e8153170245bc097801f06263f6c8088249069a0d94025809105a226dc3d5807d085609fc82a867100650246032916f009604bc005872d0ade11ec84e81531702007c2a08a2507060e3436f842b0c522e9426784cd200101f603e86230f5602ac1d4801b043101960b4802700ca02444e689e50016007c700831d012a27ac80d8b91137e27b40a9837907220efc06e8478812b)))) (q (q (q (ReplayFast.packedGroup 6 0x8a464b8b490bd22d1c32f802b01a2111c6f98c5105ee132c0b880810a5e163426e804318490bde0a98fd309aa3092015cb490bd22d1c73b8c3b114a129c6f9858d0056304c462817105eb0d3c74c42e984523292162cc9304a23272156c42f0c69010e32f8042853b0ca43218ca084c309741dc41859be60612112cc5d16be31820f1c0ad0622190c0e0cc8f15ba320a05fc0bf18c104b609684d109a63472096c29d1a35024609680911cd904b60e088c5007e126c0b8815d006614bc0f183e91032001c09641c19d1e0f941f385770166005a032c0650711062e1338ddd06a1047608e8aee810b054c014c2dd179e3702007c5d50bae09f4014847b001e17a4133813f04920b7418381ca8053003c2ea85d704fa175c13d804f02a6086c2ea82dd0645003e0c6831d00a616542eb82c5044a176c2ea8581024e3ecc247800f010a22f41c889bf00510216029831d0b2a049c7d9808d0109003e0688127024a062c232800f04c23fcc042c587131a03740428c08807b0ab401e81c1058b014c18e859505373af409341c1807a099c09f85d50bae09f416e8cae807b175c14d82ad1f420704133803d196a1b3c1628aee8383014c0e082e780ba055a171c1c31f42176c2ea8881236e3e9c0048007044e3aa2156c5d705590b7631481ca84c309844f083911c1d0ab61568c90853723342eb8c9a83eb07d408840f582e21f5c26f80f485230344139c17104db014c08241b5832606d424d848f088e0a42123c13f00160bcc4d3422383be04fc4d2800b139d07f635f86c9038107d60db80d1091d07964938fad00da0b9a0d9c1710a4a145c0f285fd09ce0a6c07541ab8d8613aa096c15d04e600cc00488b481eb03440968e0c80c3126c16e400383aa064c00182f5015e075406a80d10222188c136800304f607740b886cf0d8606cc27280f5044607d401b81fd11961f5c00f8061010606ac4c88775134106ae24081aa8447044436181b301ea000c0ea80d10d921b3c2f4818d03260bd430082c9003e09b40c9827b05c608444c987771341084642181d081cf0dec0e54003823e049c07a80e705ee0c6c0c981d50006034484d85b305e20354298860105920634136861d0f8617ec111824904ca091c1bc812b04220622111c24101ba04ac11182e919b208443f442fb8d9e044217bc1270656044217ac03900050bbe0b88e8685d716ac1ea86d485d3097412a8aa7154229c42d28aa480170f0c00542e78742002a00ec01d001504fe09f800a85cb0d5c00542e3865a002a145c28b001509be137800a85bf40c400542818502002a139c27300150b767a5800a85330a6400542dba1a6002a0a4c1490015006e00d800a81a7034c00540fb81f6002a168ce3b00150b3e7a2800a859b2eb4005418b8316002a0b0c16100150b2e44e800a838307040054187830e002a164c84f00150b1e7ed800a836706cc00542bb9042002a0b6c16d00150ae65c0800a856b41f4005416b82d6002a158c90b00150aae44f800a8227044c005427b84f6002a0eec1dd00150a9e5c8800a82430484005419d833a002a09bc13700150a5e879800a85231f240054287a20e002a142c901001509f6418800a84f32464005426d9bee002a135c9130015098e481800a84bf0b7c0054015802a002a12dcbd50015095e463800a847b1f2c00542258e2a002a10fcacb001508563a5800a841f29f4005420d8576002a105cb890015081e8f7800a840337a400541ff9fe2002a0fdd2110015078654e800a83bf43bc00541d59c86002a0e9c867001506fe829800a83773f5400541b99fae002a0dbcfeb001506d684e800a83633f9400541a1a03a002a0cdca810015065e700800a832b375400541939de2002a0c8c6250015063676c800a82eb1bfc0054173902a002a0b8c559001505762a2800a82b7156c005413d8e4e002a098c721001504462b7800a820b15ac00540fd8ad2002a075c567001503862b2800a81b3158c00540d58a92002a068c547001502fe22f8c5a817717a4194863f0571029e00585e10a8e21c4187816280f701ec3248651194101ee64a8647193101e60058559118e1b0c0ba406f8c520c02029c72d0015013e3de800a8063420c00540258016148428c856b0a560d2429387c9004a013c02987c700621cb4371808f04c62a6406e8bba8063002c19e85210a3215ac37383470dca1b8c7d1823d09c6090a012c00b00a614640278521069214ac293856b0f921b843718031002201bc2c2915d004901be00585210a3215ac1a4852b0a4e01e2018c00b0a32013c6ec813d006214ac1a485270a4215ac3e4813f04fe00041a386e100de099410080eb06a23b74371808f042e030a037c00b0a32148486d40538016148428c856b0e5a002c0378521069214ac29385190ad60d5c02986e70dca099448d8f6880df01bc02780111c3201ea037c00b0a3214841a4852b0a4e15ac3e486e10c462da45a4405380161b8c370833d0a4214642b5852b0692149c3e4804f1bb204f40188001068e014c037807b014e04fc100827f01d63b7403440a78dc2188c1ba8bc317720e7c4c9407b8016148428c856b069214ac293804f00f31f241a8406f84ce09941a8801080a7202c124807b003e263c4cf80e106b62b12027c04f00a6002c29083490a56149c28c856b06ae1b9c372891b0d8a) (ReplayFast.packedGroup 6 0x3dda040cdf3034a02fc1298081155a06140e184551261020605f861f01760a7202ac033001237cc732840100a20d140a081fc808b05b401980091be615dc1fe8401015e38a41948241017e094c0298f76806700246f991e10bb217cc2d78033019e16ac0b880d100aa0412019c00916b60b3a004c8ef001200cc2ef80c9008a020406580d108c61f9402881b31e5d032e01f8e1f1be6245c797817101a209ec29740818b763e9c5cd84b2808b1f940038f2f02e237cc02281fb01022e2c56788eb0401011690b84470fca001c7978df3122e0a641f580051c5100ce0048df300660114065900f1fa6054c02f81af0352201462040cb9be6245c7cf845308a2111c068817101b6089c06580b316a623a42bb833501a5036e13380cb875e0412022c033088e00040fd85bb007644b40c088b702c6178c0228171053224f421c404582a6011407a821902ad0116229849f019a0472019c009006601142dd8b9b04b501166f982c1008a03440ea40339be60b5c46682c0801337cc18680090c02114422585b3005a00cc01d81811f4e184c14c85e31fa6054c1748968806737cc0604009806600240a64045a01e3f4c1748152801301146f98c6f1f4a00240fd803b159e23ac4268201153e3f4c0a985070432047c7df4009808a3e9422383cd001237cc18689171f1a080c4cd81d901962e8412080d382e21d1c84d83ea8197166c4d140459be60c342bb85bb0b6e100448b8f8d04820534183825300a61b42019c0330af23cbc2ef80050c6900ce3f2800700263cbc0b88df3061a0fac0eb874700663e9402240c98b661ce2060c2c11f1a25043288c3880cb1084032409781a2050c7288163002610bc7b1407f822e02ba021c4d50085016e06085df1e9a023c31a91cb00b6287201bc2ad08c500ae19780cb02e20322014cb6f01ea00a4092811f02e209bc3e7831b0fce00ac4a686cb0946126c06d81d1126600dc52b84ab18fd00ae196811102c20a040c382c280532dbc0158125023e04b415c807f0d8a1b04014407f82a6017e61184d5194900a601f80f502a60c54088816106561b440d08f1d14920b0c16a8307045e00a2015c12501ea1b3c366802b02a604b402f82b903c223bc13a405f825a049402f86cf0d9a044420e81e080bf03d4092831502a604b415c81cb05ba040c41c873d023e032c18d807f01a6025c490811707de017c00f40d3825a01fc07a8125062a054c15c81cb05ba040c41c873d01a60fbc3f3813a80ff11ec03f815482770b0423981170856007a081d1352242277a069c12d057203d416e81cb02a6049418a831b05e2047c00b80d3025e0094081813b0d8a42bc16a8f5502c206c405c825d0f6a36841a68e6a82771b4409e829a8207005c23d80f505ba072c17b84d302063e34133838d037e0c7471841038492040a096c125062a0c6c178811f01ea074489d8331025a04ec19e8017005e034c08b893307da15dc2d98b6504be0e2c2c6433d81ea054c0e8849922760fbc7298f4d04fa072c16e86df025611ec08b801f085614e47e084728257044409e812b04430d4c3da413b8d4600dc1108920825b054c09286c70d9e1b342f781111ca2107409d84ab02590cc607a81d1119e054a074c0e913bd0cae7db8fb315e21a8a14dc0f50436072c00f810702aa0c2414d89f90b4a25ea18ec0f5071604fc5b442eb873e0ee214dc01f04ba2af40c442759c0600a20cbc0d101f903d618e805301ea065c195829a81eb0c7407a419784ea014c18e819705d6049c092801b001e17ca13ac2750836063213ac5d90656473413a432b863a0caa027c417009d0cbe0b8806107c60322195c29106550cb628c802503a90cae0c6848f01eb049c00d8124819303d406440cd819a0c6c0934025866a0092048c0af0122005a108c0d1020906f62c188c30379015600e8207000a014c36782671bba015416e81c080ab37cc02a821086530014068847b049206dc02982671bba072c5b7859e864f099c6ee811c859f0774167409b9dfe026c742432588ae0fb2191ca5112f50a6e36c86db201e0a6c01742e985d208a426a8c22862309446358c4b034e30d2187cc8f04a23262164c2c904350c2616e821b00dd0bde1d28c3485eb26243508978842f085c03742ef811e0374086420998222d7c60741fd983e117c61141f59686117c59b41d7885e10c40b183fb0045063e0b8818e836b009c458414584320466029820a8167099c4258264813b05144b84093828a2622034c069012632341288c96812701a419880930d9e32b2049cc71023201a4198831116922d1c04e812701260364656409d80d20cc41888b49191a2d1c5e7815302e206d40fe809312ce32a42578c1281270ecc10440798072027440791c080d301a4192800880d300240348865192d01a603c91e11f3611ec247816d054e00ac3678053023a3774034895912da258487c896e80f307d48f0402b824a1b1c3678280801300246408c9f0b5a176401580b307d100ae2d68b49168e4784736800707d60a64223807880132d1c2f48c81169208a464b802b19523af4609800901a2111c1838df31956314417b84cb02e20204297858d09ba024c61240098b6e0ef41f48009000e23140eb82ee805708a464b8b49168e00ac655818789c20c1c2f1900f05ea39940038186860f034422383868057)) (q (ReplayFast.packedGroup 6 0x15446887d70482054c7aa801880ab01540a9893f020101560d582b4807b034412e80b901f900d600783d70006249c896803b0b76045c00080231d2e02340bc81c3002e0b8401a81e50112382401e88c100aa08ec02dc5ef01750156164831b02460acc59588f3165d00f60e180d108c608142968231054a0a4c8d94035801e045c00189270046005c2f78612801f000c0118035005e16bc78285f3017a003c0174035a25a03347d3401998ba13446324003806a000c088401384820e5411f833f039238243a8400380aa008c01a80650b5a1b0c01e83db025e0b2414285ef12361b3c02d805f002622140018df9014e08e411b806d239601a426491d3003101b61648b6d00da21644448bc480d303d45a5401981ea054c01a8055007a246c02d805f004601942d6812f07b60a142f786c30026000c05381ad0d9e37e42848237047222140a1813d0d920b24080904910b203b416c806d094a0d341bb8459055e02940e581d109321b7c07a80b903124484304815912e5004e07a81a304a6067c08081528007017c45b822d004601942d681430d8617a44428f970c02000c0348325094a00640098859099101a616480f50172097416e81cb0caa0e043fc405f81ea0994133822f116d016e02a8023006a01942d6803d0bde050c09e86cf12360a1436183db025e0b2407a80ab16ea099413388b7015e08cc11a806d1dfe216402d8459039602e40c483550f6a051c17c897880b702842528f0d115500f602a8023006a01942d685f30bb604443678311140100d602a8023022e00f402d803502a624a407984c9022e2f6419480b0806b015408b9207004600f401a801d038209f407a82dc80b7045c00e803d0382481c13e80f5020e13ac184403d822e481c2d685f30bb6016c27581531782017c055824b007a135426881a71a09017e08b920700b613ac0a985ad0be6176c367837d007a13441e0405b822e034402d86cf062a1b3408d81b7041e29748db405b822e16b42f985db001e02aa02ac02300aa005c229802e80ab008c014c0f5002e045c017845100aa099c5a9836b066a0ccc0148017022e03d4133813f04ca08ac1178249005e111c068805b00be036403487191cbe047c499830b10c501a65b780f504ce04fc124801708f60ee40e5405f81ea06dc00a808480b7005c08b847b01ea2dbc2cf829713f5015607a82250067080c5a54029802e045c017845100d203d417b8b5f18722fe44a081db044a099c5a9836b06e62f3c07a8017022e0bdc5af8c3912820894133813f0272245c0178447020e03440a981710532199452b8177041200e443140238052045c019805b0046015402f80730bce0f6c1ec83d7114e3e7c16480f5051a0c5418d808a80e7016c07a802900be0f6401180550066045c0688163015e10bc039846300063cb202dc02900be0f641eb802300aa00cc08b807d015e016c0dc826302e239441a0815680fb00a408b818d0052008c02a80330bce045c03e807f0c3601ca03fc1171e06044a03ec0290046045c03e8f030556047203ec02301a202a4429811c80bf00a4011811703ba05ca02ac419173205ca011c029022e0154019802300be016e02d807384ce030202fc119005101560148117031a00a4011803304ce015402dc14904c5015608b82fb0155008e014802300aa1764309807c80ab008c03f8028804701b40398029022e03441ec8419089a01547968139006600a420c80d1022e01cc03683d9089a0154796891707ae008c02683f902c6025c0e388b702b6016c2e2808e80b7056c7968051122e01d408e805b04ca08cc0fb834b1c1603e2011c03308b600a420c80d1022e01cc03683d9089a0154796858d0582054c1eb80750046394c7a680811d2e05340f481f70196028c04c864b00bd032e07a814502ad028e28e8f4d004600cc7968f9f0196297c05140cb82b600cc4538f9f122e00a408b82651fa2022e09581ca8103098c014405582e244241fb81430f5900ce045892700520154019912d11d60c6404040af81a2058c3098e48811700a402a807e80fb045c167404581a2011202ac11701a2176420c85af02c601162178dd702160b42019c029022e02bc04583d907b631bc5cd8adb04b500a66f98033008a00a407a805518de01f40ba80cb07fe0ff47e98157000e15dc0c18b9b0302284c17740cb852200a2064c0d104d901f601480331be6011402a8c6f01a21f9400382db1c5221ac04740558052011401980d100aa0ebc03e8007159e1b440db900e8177058c45b818080fb0ebc06881b707fd0156014803300aa001c84d87e502ea37cc3ee850714ee2dbc3148ca080ab00a40198df300aa2d6403e85c5011e0374144407d9be63f142c7808c80ab0114014831902f900a60228033001200a46f98c6f015e099c0f9832907fe403c1fe8fd3000e1b5c2bb81831f6604947c5811c805301140008033001202bc02a80bb0192032c194805503ea034426b811d00fa00a2065c17f0fb605f2064c0d10636252414f80c904ce02fc17e80ef02dd0326741811c81770ffc1fe8ba1000e15dc13381830d460206741831b023901f60b8805109ba01f43ee405584ca094c05f404580660024022900f1fa6054c0fe805f09aa0af2022c0330012011419480ae808b01542ef858102e20114019800901a209b46f98081027a) (ReplayFast.packedGroup 6 0x3e2478007002200bc0078007002200bc01281fb091e114c068847b00523ae4018803a804b001c008802f091e114c22380d108f60f8c1f08121004a0c6c0f88029007900962478007002200bc007c025001e0472019c2031326268440d898a801f003c0b880d9000500760b3811c8013001c00880f504ca00d41124007807200cc00880070012010400e831f1742062c08e404184ca00d405f401d953e0cda004c0070022014c1614007807200cc003805306260022003c16d0066007401c81530086010440e8fd307fa123c1ff900f0aee114c00383eb093e0c7c53781ba8087010c10980008087086413f40419fa63cbc4ab82dd018500e6019801d01ea086c1fe8039091d00d612983ac803b00cc0088035043603d41fe801d0073160c00c4035802200cc01a830102ae3cbc01b8601119a258403d9076806f2334497403580ba00ce0198035007211ec029813d000a00dc01eceb9007704fc4cf8993134243e44c54039806600d423d86c500a604f40028011006e123c01c832712ae267c4c989a1017e43e40a88255131625c426b898c8073123c6f980e100a6114c2238957007601443f28038807705c4274826b00f22f8201cc17100a21374172833b07e602cc020403782e206f4000848e806b05c40cb8011012100ce0b8801104220076247809080231b3c00880f505162714088848f0033000475c40118022054c4e28219003100463678011091e1b3c01a401984fe00044ab400981fe0024008c2c5039e00446538229193900468f0817104ae03ac0688e8e8013004400482b716ae0b0c01f81868013006400882c3185632d426a815302e213ac2748ef9094207ec4408087001218f400387e506ba329a004ccb509aa0b0c0048cb31886305c2bf817680133a640048df31966010c62b401980220b0c01f81091d7a0adc5ab81870da1004600883ef1856134c00c81528023004400c801c804703d40ab40198d6213aa008c011000e39ba008c011236e006416f801d82a6481c1e040199e7646dc223803f23c22d5c14c4011891e2f6406881b723c1003e0948453037606541b6830b062d0036313811d02ea00343148092801b18a44b7400382a600bc00681fb010e220410c815305a6000a006c153005e0684228845304320b4c08e8153005e2a4c4728003979e36fc5e78d551986076c4ac4001801e00ec000825d0065000600c8023001e045c00b85ef002218a400e806501a200e40018d831af635f45d8808f1bf200dc235809519aa02ac02c823b124e44b40008b79078a012402a4003804600ec0078011025e000c00680338172098a006c305224200344b68967106a14ec41291650c120afc4ac40198046003c08b801712361b9c2f780650b5a04bc01d800304ca099c45b80af045e08cc46081f70032026c01982f1007a161c4b086c905fe0abc4ae403d85e2039418283031eca273a019c00f022e008c00b85ef00ca16b401d8267015e099448d88b700321b9c1198eff04d2000c097809b00ea23041588011044202e44bd89f913e60b2c82586cf0d920abc4e74011803a008c0078117002e00ec00180d112de27ec2f780331bf200dc01e826700ea004201ec00f022e008c00b801d000625bc01d89fb04ba0ec401cc11701a21b1c36782b5016900ce011800f022e005c48d801d000625bc01d89fb04ba22dc13382fb07610076142800e802305444c4400f800600ec00785e90046007423d8033240e03bc10c8153042a004412e89f2806725841308300803b0074903827d061e0b14367806f00660c1431489fa806731ac1288c6c8023008c0079207042a00ec00885ad03f617cc2ed814f04ca0b8c133401180460ca4056400f8046000c01d801708f6003c4b0825d16de0ee4180400f807600fc0118003001e005c017845108a6004c0088447026a0a6402e401384ce2d2c1124011805e005c0fd8b5306d6035c21b8208801f00ec0118039001e00bc2288453002607ec019826504ce09dc0084033802600e4011800f005e111c22984510076089407d8b4a802700e4011800f005e111c22984510076034402283e3093e08940f88032801f00e401d800300460344903801d04fa003c0c78153008a00f42ed801304a6040405680ff0ece114c223881f03e20aa405540138482004c0418b67020209744ef81eb13f501161328267172e0042007c03b001e3774133400f803a481c01c803b0006008c0228153007a176c007810104a6090484d91b7017900f600e803c808b007490380390076000c01184eb001e00f62f98e3d0b5a078a007c5db017a176c2bb801d03f646dc055909b1dea0aa40078252807300ec0118065002e01148db80391d06099c01e40458046005c03285ad0be6176c01d818f007a09941338b9701ed00f6011803b007a0a8201dc11901a209cc00182e6806b03440db4019800604a408e400f84820e5444a4001800244b46ff89268007008c001800f022e006420f80451235006600781170046005c00185bb124e003c00c81170bde02ba00cc00f050a006400781170046000c2dd80170076023c02d40198006249c0f685bb173600d489680d1001e045c00080f5004607bc00c90490486005c220803d00a9006600185bb1736003c08b8023002e0e6419d8003000244b449381ef006a071401d80d1001e045c07a8023007a))) (q (q (ReplayFast.packedGroup 6 0x2c4fc860712f60024002815302620e6400a81370242070c1ea801100c6003c0b2806706d6273c00989f30576260c24740138dba150458c86fc801f04c409b812107aa000c0058009038600541cc89f906c2001c00f86070dba15040028153047a1b8c4c9802d002641bc0fc86db0696003c4f98b190f9a208c45f84ab20b5003e2d9800f098a0a541b74013826204dc09083d50006002c004800502a6004c15c89f28027001c00f86070dba1504001800b16321f3441188bf0b7e0f340bd89ce802300140a980030016001c00f842b02aa0d8430386dd0a8217e477d87d5092e12643a989f30266004405282cc801304c4001821f000e007c00589a90c1625ec00485410bf21f440cd882b15f1002e000800b001b035409e81048017001c0a5827f003e00340ef807700160f1c5b491a7136a2b344db400d800e007c0a389870dba2f7429f882d001a00140a982b913fe2602006c007003e051c4c38bdd1046378c8908988800f006c0098017073a047400080190322004c0138019002e0e740068023224220f43a088390e7a20dc39d8835104a18a436f84a7007e23340038189024a0d5406f802b02a62f3c00e84730d3e1a6c286842d0de23cfc0af86050cf6008475c402380020672009c0190046005c012839d0052004a012c0c70435004e0008017073a0bf44ac82630026074c0cc4019802e00940138023003200c4017803312ce25748908835104a0a9c57d896c8067005c1ce80b7013e01ac11187cf136a26bc0528247086a269a017c031002e00bc000801704c624a40a3897712e625e4179881a8063005c1ce802903a2448441a8825028e25dc57d82b1031100be1ce811c805304fc15f40198046009c01280291bba005c1ce8271003100a6000801701a203f423d802912b2051c0ef8972805300a400590f9043a25b2014d0f9043a0622013c017073a00a44db81cb002e002c0134029802e0e746ee81ca804b00041318024804f052c4b74025802e051c0a98023004a086c4678980804b233c4b340238296005e00080d1020a0004001802302a604f4131803f000e005c10c8960802f005c001802513f618a44fc8023043604944bd80df01e203b4830854306c20dec41a889101061a4c41286090fee26a433881ef115619f4492402381a2008c00b8003004a00344fd80270c5211ec49482a713f204746ee89a90c1238c412c8992804f00040cb4025847a005e00180168047045c0ea4017802e27ec00dc0d10061005e0008703002e377400d80f504c6277c16e90cb106a20dc41c88250e761cf41588007024a037c0738083038a008c0a986a10039008e000812504c603d401f802b01e6049c3338924803b23345e7865909b1006e6ee80030239005e00080d10006098c07e8105135211ec09e90610c5227e441a883906be1824412873d101a194c378850d16be11ca009c339060100461e48296801f057488b400d871a0dfc4fd40098646007a001c00100a6000c18980f5000e0b2c13f800901fe038c6154009800203d4029828700060c6400680d7000e0b2c007801104f23fcc31180088023003400080f500060c640298287086d003e00080530006001c1658287036a00040468003000a03d402982870632003404780d701ba10dc665400d8002000c00380530576003477c82df0d82105c103400d8002126c02982bb02ba000c18c8007050e03d400d8ab700c21b04027400996d233d2001c0530006008c004801b021d002608a80228007015c064800180060634029800101ea056c29185210a26002400780dd001a0e447f981b906ce42443c38007022e1f1c8e1824d22360eaa007c1710006008c00480f501fe000406140098006014c0008171004603d4189816b16f6003408681cd02290006007815b1c5608340b88003004603d4029800920220c4c1638b7b045e02743ec8001039a0312004c00300a6008c004801104160862008c17102b63d54001820d00a63fcc0078e290012009c0258f1105ea32aa007c003041a0e440ad8e2b0a4614840ff836700a605ac3c383b71f963c8a004c17102a5000e00180b9001205c410d815302b6093c073814701be1e34443400982e2000c10d815b039605c4001821b0172448441e8741106a20940a3838d0a46148475c802112ee0874004822112e60be43d481e68013033410e81d10312182438b400382d205c40a9815b04fe25bc004820b02222f3c00388cd001e000c05c8da70bd20baa007c00702e213848f086d88013036400782830012003c15f82fd02e2054c13381008013003c13f817101fe036428e8009002e0004364828e801f02e415f82fd0026003c08e80d9027a09fc28f8e97009a01c47518010802703640ad896f02e23cbc19c91e10c0200da007c2bf0292003c00982670481004e0ad80d9027a09fc28f82ed17ca00460ad896f02e20c2415f895912c2469c4b3896d0a762dfa007c15b12de09fc046808f0c523efc5ce801d19b100260238956800f00440038017001e123c068800900a6004c1068104802700240038011001e05d406e80128013003c0048007002200940a9821906021c0c314808f002500960078009000e0044002808f042e004e6508b5f191d003e247800f00a603d406881b705cd003e0038011005e0bc4247845108a6003c10e82b10776239400982670065) (ReplayFast.packedGroup 2 0x2c0068153000a001c00f849b1526064c4bd848f0a8216944fc91190d2a180410383cd082e22fc27288830f990036003801f001600344fc853f000a1b7c21582a2801b00040064009854e27e2002c00b000627ec098819b043e000c0058009137a00140a9823d000e007c07490ac80130004003801f0006)) (q (ReplayFast.packedGroup 1 0x14fc1ad88908003002c0028007003e00044f98539001e27e430385a512f60db40dd8063048a1f343e88de310560c8481d400f801a0a9c0a940018002) (ReplayFast.packedGroup 0 0x6002c00681530012002c00089cf000a18a4003801f0c0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27499 : (runProg 6 (evenMask 217) (s27499,get4 s27499 0) p27499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h4 h8 h15 h16 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s27499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1143,(R (R Z4862 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1814 u103 103),(R (R Z6734 u4 4) u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2734⟩,⟨⟨(R Z299 u72 72),(R (R Z4030 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1317,Z5138,Z1317,Z1317⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6843 u4 4) u68 68),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z2975 124)⟩,⟨⟨Z562,Z4370,Z562,Z562⟩,⟨Z1425,Z5724,Z1425,Z1425⟩,⟨(R u44 Z2257 44),Z7320,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3209⟩,⟨⟨(R Z932 u84 84),(R (R Z4761 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1557 29),Z6196,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z7638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1173,(R (R Z4896 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6770 u4 4) u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z452 65),Z4079,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,(R Z5331 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R (R Z6870 u4 4) u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4519,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),(R (R Z5964 u4 4) u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z7364,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4798 u8 8) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1628 u64 64),Z6388,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),(R Z7684 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3975 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1197,(R Z4947 u84 84),Z1197,Z1197⟩,⟨Z1947,(R (R Z6804 u4 4) u68 68),Z1947,Z1947⟩,(R u56 Z2843 56)⟩,⟨⟨Z495,Z4148,Z495,Z495⟩,⟨Z1381,Z5441,Z1381,Z1381⟩,⟨(R Z2184 u108 108),Z6987,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4652,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1494 93),(R (R Z6000 u4 4) u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z7508,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R u29 Z1057 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7793 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3641⟩⟩,⟨⟨⟨Z244,(R (R Z4006 u8 8) u72 72),Z244,Z244⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5002,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1973,(R (R Z6823 u4 4) u68 68),Z1973,Z1973⟩,(R u49 Z2901 49)⟩,⟨⟨(R u15 Z518 15),(R Z4310 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z5580,Z1404,Z1404⟩,⟨Z2232,Z7143,Z2232,Z2232⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4740 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1510 29),Z6056,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7570,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3473⟩,⟨⟨Z1118,(R (R Z4839 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1755,Z6608,Z1755,Z1755⟩,(R u113 Z2614 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1147,(R (R Z4869 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u44 Z1820 44),(R (R Z6744 u4 4) u68 68),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 Z2749 56)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4043 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1327,Z5143,Z1327,Z1327⟩,⟨(R u56 Z2044 56),(R (R Z6848 u4 4) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u16 Z566 16),Z4418,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1439 u60 60),Z5745,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u44 Z2267 44) u60 60),Z7332,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z941,(R (R Z4767 u8 8) u72 72),Z941,Z941⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6228,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2515 113),Z7646,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1178,Z4906,Z1178,Z1178⟩,⟨Z1871,(R (R Z6777 u4 4) u68 68),Z1871,Z1871⟩,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨Z471,Z4095,Z471,Z471⟩,⟨Z1354,(R Z5340 u84 84),Z1354,Z1354⟩,⟨(R u44 Z2138 44),(R (R Z6875 u4 4) u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4534,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5976 u4 4) u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z7375,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z993,(R (R Z4802 u8 8) u72 72),Z993,Z993⟩,⟨Z1643,Z6430,Z1643,Z1643⟩,⟨(R u113 Z2549 113),Z7707,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3980 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z4964,Z1201,Z1201⟩,⟨Z1954,(R (R Z6808 u4 4) u68 68),Z1954,Z1954⟩,(R u56 Z2850 56)⟩,⟨⟨Z499,Z4172,Z499,Z499⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨(R Z2188 u108 108),Z7032,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4687,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1498 93),(R (R Z6012 u4 4) u68 68),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z7517,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3417⟩,⟨⟨(R u93 Z1082 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6530 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z7804,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3649⟩⟩,⟨⟨⟨Z281,(R (R Z4011 u8 8) u72 72),Z281,Z281⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨(R u39 Z1983 39),(R (R Z6829 u4 4) u68 68),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u15 Z531 15),Z4322,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,Z5599,Z1409,Z1409⟩,⟨(R Z2238 u108 108),(R Z7169 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4745 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z6088,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7577 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3493⟩,⟨⟨Z1124,(R (R Z4844 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1761,Z6664,Z1761,Z1761⟩,Z2628,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,(R (R Z4875 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u44 Z1829 44),(R (R Z6758 u4 4) u68 68),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2769⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4048 u8 8) u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1332,Z5155,Z1332,Z1332⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6854 u4 4) u68 68),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u44 Z575 44),Z4466,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1445,Z5772,Z1445,Z1445⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z7344,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3258⟩,⟨⟨Z960,(R (R (R Z4787 u8 8) u72 72) u84 84),Z960,Z960⟩,⟨(R u93 Z1581 93),Z6352,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z7662,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z4915,Z1182,Z1182⟩,⟨(R u109 Z1906 109),(R (R Z6795 u4 4) u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2828⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,⟨Z1358,(R Z5368 u84 84),Z1358,Z1358⟩,⟨Z2156,(R (R (R Z6880 u4 4) u64 64) u68 68),Z2156,Z2156⟩,(R u124 Z3033 124)⟩,⟨⟨(R u16 Z682 16),Z4564,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1486 93),(R (R Z5984 u4 4) u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z7397 u64 64),Z2329,Z2329⟩,Z3318⟩,⟨⟨Z1000,(R (R Z4807 u8 8) u72 72),Z1000,Z1000⟩,⟨(R Z1653 u80 80),Z6450,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),Z7739,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3992 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z4977,Z1206,Z1206⟩,⟨Z1962,(R (R Z6813 u4 4) u68 68),Z1962,Z1962⟩,(R u56 Z2859 56)⟩,⟨⟨Z504,(R Z4254 u84 84),Z504,Z504⟩,⟨Z1393,Z5531,Z1393,Z1393⟩,⟨(R u44 Z2197 44),Z7095,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u16 Z789 16),Z4730,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1502 29),(R (R Z6020 u4 4) u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z7535,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3456⟩,⟨⟨Z1096,(R (R Z4828 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1735,Z6550,Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R Z7845 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3675⟩⟩,⟨⟨⟨Z291,(R (R Z4016 u8 8) u72 72),Z291,Z291⟩,⟨(R u93 Z1287 93),(R Z5074 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1996 39),(R (R Z6834 u4 4) u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2946⟩,⟨⟨Z546,Z4336,Z546,Z546⟩,⟨Z1413,Z5636,Z1413,Z1413⟩,⟨(R u44 Z2243 44),Z7233,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3182 u64 64)⟩,⟨⟨Z901,(R (R (R Z4752 u8 8) u72 72) u84 84),Z901,Z901⟩,⟨(R u93 Z1534 93),Z6138,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7587 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3500⟩,⟨⟨Z1132,(R (R Z4850 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u39 Z1770 39),Z6676,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 Z2668 124),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3856,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1169,(R (R Z4888 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1847,(R (R Z6765 u4 4) u68 68),Z1847,Z1847⟩,Z2779⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5316 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R (R Z6859 u4 4) u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4494,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u124 Z1452 124),(R (R Z5956 u4 4) u68 68),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),(R Z7352 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3263⟩,⟨⟨Z982,(R (R (R Z4792 u8 8) u72 72) u84 84),Z982,Z982⟩,⟨(R u93 Z1594 93),Z6380,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R Z7677 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R Z4940 u84 84),Z1193,Z1193⟩,⟨Z1940,(R (R Z6800 u4 4) u68 68),Z1940,Z1940⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z488,Z4130,Z488,Z488⟩,⟨Z1369,(R Z5388 u84 84),Z1369,Z1369⟩,⟨Z2179,Z6912,Z2179,Z2179⟩,Z3044⟩,⟨⟨(R Z719 u80 80),Z4604,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5992 u4 4) u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z7496,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨Z1042,(R (R Z4813 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1657 u80 80),Z6476,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),Z7774,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3999 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1214 56),Z4990,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1968,(R (R Z6818 u4 4) u68 68),Z1968,Z1968⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z509,(R Z4288 u84 84),Z509,Z509⟩,⟨Z1400,Z5541,Z1400,Z1400⟩,⟨(R Z2215 u47 47),Z7114,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4736 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z6028 u4 4) u64 64) u68 68),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z7558,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3464⟩,⟨⟨Z1111,(R (R Z4833 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1750,(R Z6566 u64 64),Z1750,Z1750⟩,(R u113 Z2604 113),Z3682⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z4025 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,(R Z5081 u84 84),Z1307,Z1307⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R (R Z6838 u4 4) u64 64) u68 68),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R Z2969 u60 60)⟩,⟨⟨Z558,Z4352,Z558,Z558⟩,⟨Z1418,Z5666,Z1418,Z1418⟩,⟨(R u44 Z2249 44),Z7308,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3205⟩,⟨⟨Z926,(R (R Z4756 u8 8) u72 72),Z926,Z926⟩,⟨Z1553,Z6156,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z7618,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3527⟩,⟨⟨Z1136,(R (R Z4857 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1801,(R (R Z6725 u4 4) u68 68),Z1801,Z1801⟩,(R u113 Z2713 113),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1144,(R (R Z4863 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1815,(R (R Z6735 u4 4) u68 68),Z1815,Z1815⟩,(R u56 Z2736 56)⟩,⟨⟨Z300,(R (R Z4031 u8 8) u72 72),Z300,Z300⟩,⟨Z1321,Z5139,Z1321,Z1321⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6844 u4 4) u68 68),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z563 u79 79),Z4374,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1427,Z5732,Z1427,Z1427⟩,⟨(R u44 Z2260 44),Z7321,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3211⟩,⟨⟨(R Z933 u84 84),(R (R Z4762 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1564 29),Z6210,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z7639,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1174,(R (R Z4897 u8 8) u72 72),Z1174,Z1174⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6773 u4 4) u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R Z2784 u120 120)⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,⟨Z1349,(R Z5335 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R (R Z6871 u4 4) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4527,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u29 Z1469 29),(R (R Z5966 u4 4) u68 68),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z7367,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z988,(R (R Z4799 u8 8) u72 72),Z988,Z988⟩,⟨Z1637,Z6404,Z1637,Z1637⟩,⟨(R u49 Z2530 49),(R Z7687 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3976 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1198,Z4953,Z1198,Z1198⟩,⟨Z1948,(R (R (R Z6805 u4 4) u64 64) u68 68),Z1948,Z1948⟩,(R u56 Z2844 56)⟩,⟨⟨Z496,Z4151,Z496,Z496⟩,⟨Z1382,Z5442,Z1382,Z1382⟩,⟨(R Z2185 u108 108),(R Z7008 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4654,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1495 93),(R (R Z6006 u4 4) u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z7509,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3375⟩,⟨⟨(R u93 Z1070 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6516,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z7794,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3642⟩⟩,⟨⟨⟨Z247,(R (R Z4007 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1251 u72 72) u120 120),Z5005,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1974,(R (R Z6824 u4 4) u68 68),Z1974,Z1974⟩,(R u113 Z2921 113)⟩,⟨⟨(R u15 Z519 15),Z4314,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1406,Z5586,Z1406,Z1406⟩,⟨Z2235,Z7148,Z2235,Z2235⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4741 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z6064,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2469,Z7572,Z2469,Z2469⟩,Z3488⟩,⟨⟨Z1119,(R (R Z4840 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1756,Z6612,Z1756,Z1756⟩,(R u113 Z2615 113),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R Z4870 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1821,(R (R Z6748 u4 4) u68 68),Z1821,Z1821⟩,(R u56 Z2750 56)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1328,Z5146,Z1328,Z1328⟩,⟨Z2067,(R (R Z6850 u4 4) u68 68),Z2067,Z2067⟩,(R u124 Z2985 124)⟩,⟨⟨(R u44 Z569 44),Z4422,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1440,Z5752,Z1440,Z1440⟩,⟨(R (R u44 Z2268 44) u60 60),Z7334,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R Z3237 u47 47)⟩,⟨⟨Z942,(R (R (R Z4784 u8 8) u72 72) u84 84),Z942,Z942⟩,⟨(R u29 Z1568 29),(R Z6230 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z7658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1179,Z4907,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z6778 u4 4) u64 64) u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2796 56)⟩,⟨⟨Z472,Z4099,Z472,Z472⟩,⟨Z1355,(R Z5341 u84 84),Z1355,Z1355⟩,⟨(R u44 Z2150 44),(R (R Z6876 u4 4) u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4536,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5978 u4 4) u68 68),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),Z7386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3306⟩,⟨⟨Z994,(R (R Z4803 u8 8) u72 72),Z994,Z994⟩,⟨Z1645,Z6432,Z1645,Z1645⟩,⟨(R u113 Z2550 113),Z7718,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,Z4965,Z1202,Z1202⟩,⟨Z1956,(R (R Z6809 u4 4) u68 68),Z1956,Z1956⟩,(R u56 Z2852 56)⟩,⟨⟨Z500,Z4182,Z500,Z500⟩,⟨Z1389,Z5466,Z1389,Z1389⟩,⟨Z2189,Z7049,Z2189,Z2189⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4691,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1499 93),(R (R Z6014 u4 4) u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z7518,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3427⟩,⟨⟨(R u93 Z1083 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6539,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7808,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3651⟩⟩,⟨⟨⟨Z282,(R (R Z4012 u8 8) u72 72),Z282,Z282⟩,⟨(R u29 Z1255 29),Z5019,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1984 39),(R (R Z6830 u4 4) u68 68),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z536,Z4326,Z536,Z536⟩,⟨Z1410,Z5606,Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z7183,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z883,(R (R Z4746 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1531 93),(R Z6098 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7582,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3495⟩,⟨⟨Z1125,(R (R Z4847 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1762,Z6668,Z1762,Z1762⟩,(R u56 Z2647 56),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,(R (R Z4883 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u44 Z1832 44),(R (R Z6759 u4 4) u68 68),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2770⟩,⟨⟨(R u1 Z408 1),Z4050,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5172,Z1335,Z1335⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z6855 u4 4) u64 64) u68 68),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2990⟩,⟨⟨(R u16 Z577 16),Z4470,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1446 124),Z5816,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z7348,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3259⟩,⟨⟨Z962,(R (R (R Z4788 u8 8) u72 72) u84 84),Z962,Z962⟩,⟨(R u93 Z1583 93),Z6356,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z7663,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1183,Z4916,Z1183,Z1183⟩,⟨(R Z1920 u103 103),(R (R Z6796 u4 4) u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2831⟩,⟨⟨Z483,Z4118,Z483,Z483⟩,⟨Z1359,(R Z5372 u84 84),Z1359,Z1359⟩,⟨Z2170,(R (R (R Z6882 u4 4) u64 64) u68 68),Z2170,Z2170⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z696 u13 13),Z4567,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1487 93),(R (R Z5986 u4 4) u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z7489,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3324⟩,⟨⟨Z1002,(R (R Z4808 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1654,Z6456,Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R Z7740 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3994 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1208 56),Z4979,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1963,(R (R Z6815 u4 4) u68 68),Z1963,Z1963⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z506,(R Z4258 u84 84),Z506,Z506⟩,⟨Z1394,Z5535,Z1394,Z1394⟩,⟨(R u44 Z2198 44),Z7103,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z790 16),Z4731,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1503 29),(R (R Z6022 u4 4) u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z7537,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3458⟩,⟨⟨Z1101,(R (R Z4829 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1736,Z6552,Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R Z7847 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3677⟩⟩,⟨⟨⟨Z292,(R (R Z4022 u8 8) u72 72),Z292,Z292⟩,⟨(R u93 Z1292 93),(R Z5075 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z6835 u4 4) u68 68),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,Z2953⟩,⟨⟨Z547,Z4342,Z547,Z547⟩,⟨Z1414,Z5637,Z1414,Z1414⟩,⟨(R u44 Z2244 44),Z7234,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3183⟩,⟨⟨Z906,(R (R Z4753 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1535 93),Z6150,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),Z7591,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3503⟩,⟨⟨Z1133,(R (R Z4852 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1789,Z6680,Z1789,Z1789⟩,(R (R Z2677 u84 84) u120 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3857,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1170,(R (R Z4889 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1850,(R (R Z6766 u4 4) u68 68),Z1850,Z1850⟩,Z2780⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z5318 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2110 109),(R (R Z6861 u4 4) u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3011⟩,⟨⟨Z594,Z4506,Z594,Z594⟩,⟨(R u124 Z1455 124),(R (R Z5958 u4 4) u68 68),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z7353,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4793 u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1604 u79 79),Z6382,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2525 49),Z7678,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,(R Z4941 u84 84),Z1194,Z1194⟩,⟨Z1943,(R (R Z6801 u4 4) u68 68),Z1943,Z1943⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,⟨Z1370,(R Z5407 u84 84),Z1370,Z1370⟩,⟨Z2180,Z6927,Z2180,Z2180⟩,Z3051⟩,⟨⟨(R Z720 u80 80),Z4615,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5994 u4 4) u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z7501,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R u29 Z1044 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),Z6480,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),Z7785,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4000 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1216 56),Z4991,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1969,(R (R Z6819 u4 4) u68 68),Z1969,Z1969⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z510,(R Z4292 u84 84),Z510,Z510⟩,⟨Z1401,Z5552,Z1401,Z1401⟩,⟨Z2229,(R Z7117 u64 64),Z2229,Z2229⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4737 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z6030,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R Z7560 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3465⟩,⟨⟨Z1114,(R (R Z4836 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1751,(R Z6568 u64 64),Z1751,Z1751⟩,(R u113 Z2605 113),Z3684⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4027 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1309,Z5091,Z1309,Z1309⟩,⟨Z2030,(R (R Z6839 u4 4) u68 68),Z2030,Z2030⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z559 u79 79),Z4362,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1419,Z5697,Z1419,Z1419⟩,⟨(R u44 Z2251 44),Z7311,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3206⟩,⟨⟨Z927,(R (R Z4757 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1554 29),Z6184,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z7634,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩,⟨⟨Z1137,(R (R Z4858 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1811,(R (R Z6726 u4 4) u68 68),Z1811,Z1811⟩,(R u113 Z2714 113),Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,(R (R Z4866 u8 8) u72 72),Z1145,Z1145⟩,⟨(R Z1817 u103 103),(R (R Z6736 u4 4) u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2745 56)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4032 u8 8) u72 72),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1322,Z5141,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6846 u4 4) u68 68),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z2979⟩,⟨⟨(R Z564 u79 79),Z4402,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1430,Z5737,Z1430,Z1430⟩,⟨(R (R u44 Z2265 44) u60 60),Z7323,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z934,(R (R Z4763 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6212,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2513 113),Z7641,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3538⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1175,(R (R Z4903 u8 8) u72 72),Z1175,Z1175⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z6774 u4 4) u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R Z2786 u120 120)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,⟨Z1350,(R Z5338 u84 84),Z1350,Z1350⟩,⟨Z2133,(R (R Z6872 u4 4) u68 68),Z2133,Z2133⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4531,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R (R Z5968 u4 4) u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z7369 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3300⟩,⟨⟨Z990,(R (R Z4800 u8 8) u72 72),Z990,Z990⟩,⟨Z1639,Z6408,Z1639,Z1639⟩,⟨(R u49 Z2531 49),Z7703,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3978 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,Z4955,Z1199,Z1199⟩,⟨Z1950,(R (R Z6806 u4 4) u68 68),Z1950,Z1950⟩,(R u56 Z2846 56)⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,⟨Z1383,Z5459,Z1383,Z1383⟩,⟨(R Z2186 u108 108),Z7027,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4667,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1496 93),(R (R Z6008 u4 4) u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z7511 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3401⟩,⟨⟨(R u93 Z1076 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6518,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7796 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3644⟩⟩,⟨⟨⟨Z267,(R (R Z4008 u8 8) u72 72),Z267,Z267⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5006,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1975,(R (R Z6827 u4 4) u68 68),Z1975,Z1975⟩,(R u113 Z2927 113)⟩,⟨⟨Z522,Z4316,Z522,Z522⟩,⟨Z1407,Z5587,Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z7163,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4742 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z6078,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,Z7573,Z2475,Z2475⟩,Z3489⟩,⟨⟨Z1121,(R (R Z4842 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1759,Z6614,Z1759,Z1759⟩,(R u113 Z2616 113),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R (R Z4871 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u44 Z1823 44),(R (R Z6753 u4 4) u68 68),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2754⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4046 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1329,Z5147,Z1329,Z1329⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6851 u4 4) u68 68),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u16 Z571 16),Z4450,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1442,Z5754,Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z7338,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3242⟩,⟨⟨Z943,(R (R (R Z4785 u8 8) u72 72) u84 84),Z943,Z943⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6232 u64 64),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2517 113),(R Z7659 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z4910,Z1180,Z1180⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6793 u4 4) u68 68),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z475,Z4102,Z475,Z475⟩,⟨Z1356,(R Z5345 u84 84),Z1356,Z1356⟩,⟨(R u44 Z2151 44),(R (R (R Z6877 u4 4) u64 64) u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4547,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5980 u4 4) u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z7391 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z996,(R (R Z4804 u8 8) u72 72),Z996,Z996⟩,⟨Z1647,Z6434,Z1647,Z1647⟩,⟨(R u113 Z2551 113),Z7719,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z4972,Z1203,Z1203⟩,⟨Z1957,(R (R Z6810 u4 4) u68 68),Z1957,Z1957⟩,(R u56 Z2853 56)⟩,⟨⟨Z501,Z4183,Z501,Z501⟩,⟨Z1390,Z5521,Z1390,Z1390⟩,⟨(R u44 Z2191 44),Z7059,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4702,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1500,(R (R Z6016 u4 4) u68 68),Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R Z7521 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3452⟩,⟨⟨Z1091,(R (R Z4826 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩,⟨⟨⟨Z283,(R (R Z4014 u8 8) u72 72),Z283,Z283⟩,⟨(R u93 Z1281 93),Z5020,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1987 39),(R (R Z6831 u4 4) u68 68),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z541,Z4328,Z541,Z541⟩,⟨Z1411,Z5624,Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z7185,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z894,(R (R Z4749 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1532 93),Z6118,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),Z7583,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3496⟩,⟨⟨Z1127,(R (R Z4848 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1763,(R Z6672 u64 64),Z1763,Z1763⟩,(R Z2652 u60 60),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,(R (R Z4884 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u44 Z1835 44),(R (R Z6761 u4 4) u68 68),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2777⟩,⟨⟨(R u1 Z421 1),(R Z4058 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1336,Z5176,Z1336,Z1336⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6857 u4 4) u68 68),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z2991⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4490,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u124 Z1449 124),Z5852,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),Z7349,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3260⟩,⟨⟨Z979,(R (R (R Z4789 u8 8) u72 72) u84 84),Z979,Z979⟩,⟨(R u93 Z1590 93),Z6360,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7673,Z2522,Z2522⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,Z4919,Z1184,Z1184⟩,⟨Z1924,(R (R Z6797 u4 4) u68 68),Z1924,Z1924⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z485,Z4119,Z485,Z485⟩,⟨Z1360,(R Z5375 u84 84),Z1360,Z1360⟩,⟨Z2171,(R (R (R Z6883 u4 4) u64 64) u68 68),Z2171,Z2171⟩,(R u124 Z3035 124)⟩,⟨⟨Z715,Z4587,Z715,Z715⟩,⟨(R u93 Z1488 93),(R (R Z5988 u4 4) u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z7490,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3325⟩,⟨⟨Z1004,(R (R Z4811 u8 8) u72 72),Z1004,Z1004⟩,⟨(R Z1655 u80 80),Z6464,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z7759,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3996 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1210 56),Z4980,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1966,(R (R Z6816 u4 4) u68 68),Z1966,Z1966⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z507,(R Z4262 u84 84),Z507,Z507⟩,⟨Z1395,Z5536,Z1395,Z1395⟩,⟨(R u44 Z2199 44),Z7107,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u16 Z793 16),(R (R Z4733 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1504 29),(R (R Z6024 u4 4) u68 68),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R Z7538 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3460⟩,⟨⟨Z1107,(R (R Z4831 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1737,Z6556,Z1737,Z1737⟩,(R u113 Z2602 113),Z3679⟩⟩,⟨⟨⟨Z293,(R (R Z4023 u8 8) u72 72),Z293,Z293⟩,⟨(R u93 Z1293 93),(R Z5077 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6836 u4 4) u68 68),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,Z2965⟩,⟨⟨Z548,Z4348,Z548,Z548⟩,⟨Z1415,Z5653,Z1415,Z1415⟩,⟨(R u44 Z2246 44),(R Z7286 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3195⟩,⟨⟨Z907,(R (R Z4754 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1536 93),Z6154,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z7601,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨Z1134,(R (R Z4853 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1799,Z6692,Z1799,Z1799⟩,Z2681,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1171,(R (R Z4892 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1856,(R (R Z6768 u4 4) u68 68),Z1856,Z1856⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R Z5325 u84 84),Z1345,Z1345⟩,⟨(R u109 Z2115 109),(R (R (R Z6862 u4 4) u64 64) u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3012⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4510,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1458 124),(R (R Z5960 u4 4) u68 68),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z7360,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3293⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1606,Z6384,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z7681 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3578⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1195,(R Z4945 u84 84),Z1195,Z1195⟩,⟨Z1945,(R (R Z6802 u4 4) u68 68),Z1945,Z1945⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,⟨Z1374,Z5425,Z1374,Z1374⟩,⟨Z2182,Z6928,Z2182,Z2182⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z721 u80 80),Z4619,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5996 u4 4) u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z7506,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨(R u29 Z1051 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z7787,Z2574,Z2574⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4001 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1219 56),Z4995,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1971,(R (R Z6820 u4 4) u68 68),Z1971,Z1971⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z511,(R Z4294 u84 84),Z511,Z511⟩,⟨Z1402,Z5566,Z1402,Z1402⟩,⟨Z2230,Z7133,Z2230,Z2230⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4738 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z6046,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z7563 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3467⟩,⟨⟨Z1116,(R (R Z4837 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1752,Z6570,Z1752,Z1752⟩,(R u113 Z2612 113),Z3688⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z4028 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1311,Z5097,Z1311,Z1311⟩,⟨(R u39 Z2031 39),(R (R Z6840 u4 4) u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z560 u79 79),Z4364,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1421,Z5718,Z1421,Z1421⟩,⟨(R u44 Z2253 44),Z7314,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3207⟩,⟨⟨(R Z930 u84 84),(R (R Z4758 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),Z6186,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z7635,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3530⟩,⟨⟨Z1140,(R (R Z4859 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1812 u103 103),(R (R (R Z6730 u4 4) u64 64) u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2719 113),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R (R Z4867 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1818,(R (R Z6742 u4 4) u68 68),Z1818,Z1818⟩,(R u56 Z2748 56)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4042 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1323,Z5142,Z1323,Z1323⟩,⟨(R u56 Z2042 56),(R (R (R Z6847 u4 4) u64 64) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z2983 124)⟩,⟨⟨Z565,Z4414,Z565,Z565⟩,⟨(R Z1436 u60 60),Z5742,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),Z7329,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z936,(R (R Z4766 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1566 29),Z6220,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R Z7642 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1177,(R Z4905 u84 84),Z1177,Z1177⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z6775 u4 4) u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2787⟩,⟨⟨Z465,Z4094,Z465,Z465⟩,⟨Z1353,(R Z5339 u84 84),Z1353,Z1353⟩,⟨Z2136,(R (R (R Z6873 u4 4) u64 64) u68 68),Z2136,Z2136⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4532,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5974 u4 4) u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z7373,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z991,(R (R Z4801 u8 8) u72 72),Z991,Z991⟩,⟨Z1641,Z6428,Z1641,Z1641⟩,⟨(R u49 Z2532 49),(R Z7704 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3979 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z4956,Z1200,Z1200⟩,⟨Z1951,(R (R Z6807 u4 4) u68 68),Z1951,Z1951⟩,(R u56 Z2847 56)⟩,⟨⟨Z498,Z4170,Z498,Z498⟩,⟨Z1386,Z5463,Z1386,Z1386⟩,⟨Z2187,(R Z7030 u64 64),Z2187,Z2187⟩,(R u124 Z3087 124)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4671,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1497 93),(R (R Z6010 u4 4) u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z7516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3413⟩,⟨⟨(R u93 Z1077 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6520,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z7803,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3647⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4010 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5007,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1976,(R (R (R Z6828 u4 4) u64 64) u68 68),Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨(R u15 Z525 15),Z4318,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1408,Z5597,Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z7168,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4744 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z6082,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u108 108),Z7576,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3491⟩,⟨⟨Z1122,(R (R Z4843 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1760,Z6656,Z1760,Z1760⟩,(R u113 Z2617 113),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1152,(R (R Z4874 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u44 Z1826 44),(R (R Z6755 u4 4) u68 68),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2768⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4047 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1330,Z5148,Z1330,Z1330⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6852 u4 4) u68 68),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4462,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u124 Z1443 124),Z5768,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2306 45),Z7341,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3246⟩,⟨⟨Z959,(R (R (R Z4786 u8 8) u72 72) u84 84),Z959,Z959⟩,⟨(R u93 Z1580 93),Z6252,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z7661,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z4911,Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R (R Z6794 u4 4) u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u39 Z2807 39)⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,⟨Z1357,(R Z5352 u84 84),Z1357,Z1357⟩,⟨(R u44 Z2152 44),(R (R Z6879 u4 4) u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3032 124)⟩,⟨⟨Z671,Z4551,Z671,Z671⟩,⟨(R u93 Z1485 93),(R (R Z5982 u4 4) u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z7395,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z998,(R (R Z4806 u8 8) u72 72),Z998,Z998⟩,⟨Z1650,Z6436,Z1650,Z1650⟩,⟨(R u113 Z2552 113),(R Z7726 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3990 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1205 56),Z4973,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1961,(R (R Z6812 u4 4) u68 68),Z1961,Z1961⟩,(R u56 Z2856 56)⟩,⟨⟨Z502,Z4187,Z502,Z502⟩,⟨Z1391,Z5526,Z1391,Z1391⟩,⟨(R u44 Z2192 44),Z7066,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4706,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1501 29),(R (R Z6018 u4 4) u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z7525,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3454⟩,⟨⟨Z1095,(R (R Z4827 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1723,Z6548,Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z7843,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3672⟩⟩,⟨⟨⟨Z290,(R (R Z4015 u8 8) u72 72),Z290,Z290⟩,⟨(R u93 Z1286 93),Z5036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1990 39),(R (R Z6833 u4 4) u68 68),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2942⟩,⟨⟨Z542,Z4334,Z542,Z542⟩,⟨Z1412,Z5632,Z1412,Z1412⟩,⟨Z2241,Z7203,Z2241,Z2241⟩,(R Z3181 u64 64)⟩,⟨⟨Z897,(R (R Z4750 u8 8) u72 72),Z897,Z897⟩,⟨(R u93 Z1533 93),Z6130,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7584,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3498⟩,⟨⟨Z1131,(R (R Z4849 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1765,Z6674,Z1765,Z1765⟩,(R u124 Z2662 124),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1164,(R (R Z4887 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1845,(R (R (R Z6763 u4 4) u64 64) u68 68),Z1845,Z1845⟩,Z2778⟩,⟨⟨(R Z429 u13 13),Z4062,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1341,(R Z5314 u84 84),Z1341,Z1341⟩,⟨Z2083,(R (R Z6858 u4 4) u68 68),Z2083,Z2083⟩,Z2997⟩,⟨⟨(R u44 Z581 44),Z4492,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1451,(R (R Z5954 u4 4) u68 68),Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z7351,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3261⟩,⟨⟨Z980,(R (R (R Z4790 u8 8) u72 72) u84 84),Z980,Z980⟩,⟨(R u93 Z1592 93),Z6362,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),Z7674,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,(R Z4939 u84 84),Z1192,Z1192⟩,⟨Z1937,(R (R Z6798 u4 4) u68 68),Z1937,Z1937⟩,(R Z2835 u120 120)⟩,⟨⟨Z486,(R Z4126 u84 84),Z486,Z486⟩,⟨Z1368,(R Z5383 u84 84),Z1368,Z1368⟩,⟨Z2172,Z6905,Z2172,Z2172⟩,Z3038⟩,⟨⟨(R Z718 u80 80),Z4602,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5990 u4 4) u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z7495,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3327⟩,⟨⟨Z1007,(R (R Z4812 u8 8) u72 72),Z1007,Z1007⟩,⟨(R Z1656 u80 80),Z6472,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),Z7772,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3998 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1212,Z4985,Z1212,Z1212⟩,⟨Z1967,(R (R (R Z6817 u4 4) u64 64) u68 68),Z1967,Z1967⟩,(R u56 Z2863 56)⟩,⟨⟨Z508,(R Z4266 u84 84),Z508,Z508⟩,⟨Z1396,Z5537,Z1396,Z1396⟩,⟨Z2209,Z7113,Z2209,Z2209⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z6026 u4 4) u64 64) u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z7552,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3462⟩,⟨⟨Z1108,(R (R Z4832 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1749,Z6564,Z1749,Z1749⟩,(R u113 Z2603 113),Z3680⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4024 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,(R Z5078 u84 84),Z1304,Z1304⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6837 u4 4) u68 68),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R Z2967 u60 60)⟩,⟨⟨Z554,Z4350,Z554,Z554⟩,⟨Z1416,Z5662,Z1416,Z1416⟩,⟨(R u44 Z2247 44),Z7307,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3202⟩,⟨⟨Z908,(R (R Z4755 u8 8) u72 72),Z908,Z908⟩,⟨Z1552,Z6155,Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z7606,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨Z1135,(R (R Z4854 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1800,(R (R Z6718 u4 4) u68 68),Z1800,Z1800⟩,(R u113 Z2708 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,(R (R Z4893 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z1865 u108 108),(R (R Z6769 u4 4) u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R Z5330 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2116 109),(R (R Z6869 u4 4) u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3016⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4515,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R Z1460 u84 84),(R (R Z5962 u4 4) u68 68),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),Z7362,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3294⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4797 u8 8) u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u16 Z1623 16),Z6386,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2528 49),Z7682,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3974 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,(R Z4946 u84 84),Z1196,Z1196⟩,⟨Z1946,(R (R Z6803 u4 4) u68 68),Z1946,Z1946⟩,(R u56 Z2841 56)⟩,⟨⟨Z492,Z4147,Z492,Z492⟩,⟨Z1380,Z5432,Z1380,Z1380⟩,⟨(R Z2183 u108 108),Z6977,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z722,Z4651,Z722,Z722⟩,⟨(R u93 Z1493 93),(R (R Z5998 u4 4) u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z7507,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R u29 Z1056 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6500,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z7790 u64 64),Z2575,Z2575⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4002 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,Z4996,Z1229,Z1229⟩,⟨Z1972,(R (R Z6821 u4 4) u68 68),Z1972,Z1972⟩,(R u49 Z2895 49)⟩,⟨⟨Z512,(R Z4306 u84 84),Z512,Z512⟩,⟨Z1403,Z5576,Z1403,Z1403⟩,⟨Z2231,Z7141,Z2231,Z2231⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4739 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),Z6050,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z7567,Z2435,Z2435⟩,Z3470⟩,⟨⟨Z1117,(R (R Z4838 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1753,Z6582,Z1753,Z1753⟩,(R u113 Z2613 113),Z3716⟩⟩,⟨⟨⟨Z298,(R (R Z4029 u8 8) u72 72),Z298,Z298⟩,⟨Z1316,Z5117,Z1316,Z1316⟩,⟨(R u39 Z2032 39),(R (R Z6842 u4 4) u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z561 u79 79),Z4366,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1424,Z5723,Z1424,Z1424⟩,⟨(R u44 Z2255 44),Z7318,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3208⟩,⟨⟨(R Z931 u84 84),(R (R Z4759 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6192,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2510 113),Z7637,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩,⟨⟨Z1142,(R (R Z4861 u8 8) u72 72),Z1142,Z1142⟩,⟨(R Z1813 u103 103),(R (R Z6732 u4 4) u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2731,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27499 ok27499)
