import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s24784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900809546141335580) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 8265042170506912530496) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 891795195497594902) (lf 128107132035209) (lf 128107132035209)) (lf 16980549875)) (node (node (lf 1138699) (lf 1008911876090257472) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 891797948437413910) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 135252279214136) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513899808129212)) (node (node (lf 117108257235077) (lf 9298023787849274884120) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751533025017898) (lf 1044949473161969744) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14832803997) (lf 9002947964452679057476) (lf 14832803997) (lf 14832803997)) (lf 3408175)) (node (node (lf 10478164998020038557708) (lf 9298167905236374257692) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140750441922748) (lf 90169349013516) (lf 140750441922748) (lf 140750441922748)) (lf 16577847527) (lf 3285391))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 9372081006510169096264) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990906280788394124) (lf 127554355527716) (lf 990906280788394124) (lf 990906280788394124)) (lf 69826975162423)) (node (node (lf 10537246859) (lf 1144030864524427348) (lf 10537246859) (lf 10537246859)) (node (lf 65424767508503) (lf 882796796832153638) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 13959364688) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304359002337)) (node (node (lf 5838921751) (lf 6715389547731715719196) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 7674521149379438624776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668560) (lf 1153051260267364422) (lf 140752589668560) (lf 140752589668560)) (lf 3473723)) (node (node (lf 303139) (lf 7896161321232462676012) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 1044913185855569934) (lf 14295834821) (lf 14295834821)) (lf 15906726059) (lf 3391869))) (node (node (node (lf 11074183301) (lf 1008901980485607470) (lf 11074183301) (lf 11074183301)) (node (lf 1071952929991475342) (lf 882790748511567884) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1153055656032239652) (lf 1712209) (lf 1712209)) (lf 9372058511608756486326)) (node (node (lf 14026924169) (lf 6715317487938654404632) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925158) (lf 1269848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 17181769832) (lf 761931) (lf 761931)) (lf 3449251)) (node (node (lf 1677910037) (lf 6715425576528734748700) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 107761266884616) (lf 12685058221) (lf 12685058221)) (lf 1925283) (lf 3375433)) (node (node (lf 1026915284114751620) (lf 8265096203806836424750) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466154191170060422) (lf 130851816718356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927727) (lf 774708756306296856))) (node (node (node (lf 11208351879) (lf 864791194952532022) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 1071941932995690510) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1153030367398641702) (lf 1744981) (lf 1744981)) (lf 1024123)) (node (node (lf 29138736029715) (lf 8264925054926368129048) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288719541) (lf 891820488761327684) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 8560226100085774745656) (lf 2056395) (lf 2056395)) (lf 3408159)) (node (node (lf 5973155865) (lf 7822284264148849655836) (lf 5973155865) (lf 5973155865)) (node (lf 1040447) (lf 7674728314962298044424) (lf 1040447) (lf 1040447)) (lf 15906676901) (lf 3211609)) (node (node (lf 7046750245) (lf 9298122882434240004148) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745221) (lf 108861718052886) (lf 57730333745221) (lf 57730333745221)) (lf 1657385143260479568) (lf 1008889885857701912)))) (node (node (node (node (lf 1204357) (lf 954848888547205148) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8265096213702441074752) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 140747555405846) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16980549861)) (node (node (lf 11476770955) (lf 1144019869408149568) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 137998776336406) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 13154058308) (lf 1761367) (lf 1761367)) (lf 1720444884832141374)) (node (node (lf 6641530511650192507012) (lf 8265042148516679974936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 138004279394392) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 140750642413636) (lf 15101321431) (lf 15101321431)) (lf 3375413)) (node (node (lf 990895282651873420) (lf 7084360466799689891884) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 134149814779916) (lf 581699) (lf 581699)) (lf 16577781927) (lf 3482023))) (node (node (node (lf 2483134469) (lf 864785690951942188) (lf 2483134469) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 1130494775062216712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062970472298741900) (lf 135250937036836) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 13798732086115580952630)) (node (node (lf 1155205) (lf 1144031961552699459) (lf 1155205) (lf 1155205)) (node (lf 93696104730989123407855638) (lf 91269867700262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 134154378182736) (lf 48934106603593) (lf 48934106603593)) (lf 141304358772929)) (node (node (lf 100615582834823) (lf 7895981168451274506268) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 90169080578056) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 1107999865461997648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 1351843) (lf 9298122878036193493036) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 7674521155976508391444) (lf 14295801989) (lf 14295801989)) (lf 8389500973) (lf 3506557))) (node (node (node (lf 1006706695) (lf 1144009971319988270) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 698140415144149006) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 114360350015526) (lf 6510223433) (lf 6510223433)) (lf 17249001705)) (node (node (lf 114358739894408) (lf 7895909108658213191704) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653868811560468630) (lf 15838961772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 17181818990) (lf 1827037) (lf 1827037)) (lf 3383707)) (node (node (lf 3825410071) (lf 7896017197248293535772) (lf 3825410071) (lf 3825410071)) (node (lf 16980091053) (lf 127552476479496) (lf 16980091053) (lf 16980091053)) (lf 7852597349) (lf 3457359)) (node (node (lf 3691372583) (lf 8264961099116549947444) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964805) (lf 828743701202665492) (lf 48933166964805) (lf 48933166964805)) (lf 8523735087) (lf 819738699561877528))) (node (node (node (lf 13356032135) (lf 1008913531129298998) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 747682760227078164) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 140748629147686) (lf 64327403610133) (lf 64327403610133)) (lf 2056435)) (node (node (lf 46732801155093) (lf 7896017195049270280216) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 138001863344196) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 1098979471933505592) (lf 6510321749) (lf 6510321749)) (lf 3522847)) (node (node (lf 101715094446217) (lf 9371810766343270563868) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292335) (lf 1153029265873731592) (lf 12819292335) (lf 12819292335)) (lf 9003074085041038983332) (lf 3359067)) (node (node (lf 3825508361) (lf 8265006136212335362102) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852041) (lf 129752439291926) (lf 48933703852041) (lf 48933703852041)) (lf 202317522337872) (lf 1144003925751349272)))) (node (node (node (node (lf 1335431) (lf 1008892084880695324) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059404) (lf 9371909865326282195008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 8560036937906308562980) (lf 1925323) (lf 1925323)) (lf 16443547829)) (node (node (lf 1155085) (lf 1008916274136809539) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 11007123492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 17181474884) (lf 65426780905495) (lf 65426780905495)) (lf 141304358887647)) (node (node (lf 7822230220957683957892) (lf 8265096191712208519192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1130534363923857512) (lf 1564827) (lf 1564827)) (node (lf 6510321753) (lf 8560226107782356140102) (lf 6510321753) (lf 6510321753)) (lf 3506485)) (node (node (lf 532509) (lf 8264961094718503436332) (lf 532509) (lf 532509)) (node (lf 1630403) (lf 127552879132686) (lf 1630403) (lf 1630403)) (lf 860261) (lf 3342709))) (node (node (node (lf 4630814725) (lf 1135001675037114412) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 1130511267736879112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747471) (lf 1153022670682914852) (lf 7449747471) (lf 7449747471)) (lf 17114783975)) (node (node (lf 10537246853) (lf 1144037461594194016) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 12349300792) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 15838576728) (lf 48934106505241) (lf 48934106505241)) (lf 17248821441)) (node (node (lf 118209782145159) (lf 6641611578635998052380) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 1153011673687425032) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1153055658985029712) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 1351717) (lf 8264952088618760306734) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8707601874500905631764) (lf 56630687899719) (lf 56630687899719)) (lf 16980484325) (lf 3408255))) (node (node (node (lf 2617434119) (lf 900818892459933748) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 16845488142) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 130853024677926) (lf 15101206729) (lf 15101206729)) (lf 17248985273)) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 16375832692) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 882806687940509752) (lf 1810587) (lf 1810587)) (lf 3326217)) (node (node (lf 48932092846103) (lf 7084369465202851627036) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592303) (lf 17180983304) (lf 4362592303) (lf 4362592303)) (lf 7852564517) (lf 3391829)) (node (node (lf 127005875364007) (lf 7896071253637961613364) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1062930883168370708) (lf 57729796874311) (lf 57729796874311)) (lf 1144045712696983726) (lf 900809545872900120))) (node (node (node (lf 10268778631) (lf 900825489529700416) (lf 10268778631) (lf 10268778631)) (node (lf 93091568025196665124454420) (lf 891797948303196180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632852) (lf 107764488110136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347516)) (node (node (lf 99516071190675) (lf 7084369463003828371480) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 108862053744710) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 1153051259327840312) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 828746454143238280) (lf 9298059818845317169180) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 8707754990291166740488) (lf 1581121) (lf 1581121)) (lf 7449927719) (lf 3318163)) (node (node (lf 1333122668064718884) (lf 9371846809433940754486) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 99135754527527676485877768) (lf 7305739397988488773654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9224480056519836713138) (lf 783715955829489692)))) (node (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 8265096218100487585864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027366541) (lf 107763145932836) (lf 14027366541) (lf 14027366541)) (lf 134705544077493)) (node (node (lf 10537246859) (lf 963886881576763476) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796967) (lf 1130512369127571492) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 129755660517446) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099733975230)) (node (node (lf 5838675991) (lf 9371954879332323426328) (lf 5838675991) (lf 5838675991)) (node (lf 2056371) (lf 6051207670890045292552) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942032) (lf 1062958370959065158) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506487)) (node (node (lf 794689) (lf 7896071249239915102252) (lf 794689) (lf 794689)) (node (lf 11953868501719538221060) (lf 8560181040999756775438) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 128108541542600) (lf 3449251))) (node (node (node (lf 13221568645) (lf 819750800632234030) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 1130531058946473992) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504246260973486094) (lf 8781713118765142343716) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 16577781943)) (node (node (lf 11745222795) (lf 1144052852273938499) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 13288824902) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565912) (lf 129757942218856) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 7895990175650529263644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 8560036922513145774088) (lf 12953559221) (lf 12953559221)) (lf 1892547) (lf 3162439)) (node (node (lf 99517413499013) (lf 8265006131814288850990) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 114359142055956) (lf 127008023044231) (lf 127008023044231)) (lf 1135037413930598572) (lf 3539327))) (node (node (node (lf 10134560903) (lf 1135006073083625524) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 1130517865209397262) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 7674674288259443916838) (lf 14295916691) (lf 14295916691)) (lf 140753999134904)) (node (node (lf 12013723795) (lf 9297933715856727310360) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 2097307) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 8560181064089500958776) (lf 1826971) (lf 1826971)) (lf 3162391)) (node (node (lf 31337759285257) (lf 8264961085922410414108) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 8560117987306438590472) (lf 516151) (lf 516151)) (lf 15638241477) (lf 3424599)) (node (node (lf 1035927981061849222) (lf 9371846808334429126708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 90170020102166) (lf 57729259986953) (lf 57729259986953)) (lf 7449976937) (lf 954846689523949592))) (node (node (node (lf 13490004101) (lf 963875879145463872) (lf 13490004101) (lf 13490004101)) (node (lf 99517816152213) (lf 747682760361295894) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 127555697705016) (lf 121510330671253) (lf 121510330671253)) (lf 141304224719085)) (node (node (lf 86321931657349) (lf 7379562404179991855128) (lf 86321931657349) (lf 86321931657349)) (node (lf 499755) (lf 1071965573368102982) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 8707755023276515573828) (lf 16980386013) (lf 16980386013)) (lf 3375405)) (node (node (lf 1269907) (lf 9371900838335818137628) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 1044909887320686600) (lf 141300197728441) (lf 141300197728441)) (lf 16040927463) (lf 3514795)) (node (node (lf 3020251147) (lf 9298167919530025418806) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614601) (lf 8781478923887937257494) (lf 114912455614601) (lf 114912455614601)) (lf 68727329169461) (lf 819740898585133084))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213452828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 9298059838636526469184) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 936831191771381782) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662549)) (node (node (lf 1006739467) (lf 1008913531800387648) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 1130512368188047382) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098995421161226388) (lf 17181376568) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9335178535360133824700)) (node (node (lf 117110136316053) (lf 9371810764144247308312) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 1130531063778312272) (lf 1564861) (lf 1564861)) (node (lf 2072797) (lf 1153035866970128452) (lf 2072797) (lf 2072797)) (lf 3457327)) (node (node (lf 846763051944411276) (lf 9371954881531346681884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922744) (lf 1153011673955860492) (lf 140750441922744) (lf 140750441922744)) (lf 16040911047) (lf 3375473))) (node (node (node (lf 1409359877) (lf 810742501865848876) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 9371954912317672259668) (lf 1433647) (lf 1433647)) (node (lf 1062963874826322060) (lf 129753378816036) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 69826975031351)) (node (node (lf 11610988683) (lf 1144030862041055299) (lf 11610988683) (lf 11610988683)) (node (lf 65424633159703) (lf 891803996086911014) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 127557308317776) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304359002305)) (node (node (lf 84023517546404981246148614) (lf 7084324429206577840156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 675614716802023432) (lf 1548349) (lf 1548349)) (node (lf 140752589652176) (lf 1153055658313941062) (lf 140752589652176) (lf 140752589652176)) (lf 3522875)) (node (node (lf 319523) (lf 8265096202707324796972) (lf 319523) (lf 319523)) (node (lf 15369576645) (lf 140747018534926) (lf 15369576645) (lf 15369576645)) (lf 16040943819) (lf 3416479))) (node (node (node (lf 13221666949) (lf 1008913530592428078) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 891797947766325260) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 101166210285606) (lf 6510223433) (lf 6510223433)) (lf 17249001717)) (node (node (lf 14026907785) (lf 7084252369413516525592) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651925142) (lf 2056280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 130857722298476) (lf 680011) (lf 680011)) (lf 3482023)) (node (node (lf 13745439023113) (lf 7084360458003596869660) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 108860778528776) (lf 12685058205) (lf 12685058205)) (lf 1990819) (lf 3408201)) (node (node (lf 1026919682161262724) (lf 9371909855430677545006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575395639430) (lf 134150351650836) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1040495) (lf 783715955561054232))) (node (node (node (lf 13355835527) (lf 864791188510081078) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 1130534357884059662) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 8781587019075087368230) (lf 48933972369477) (lf 48933972369477)) (lf 1040507)) (node (node (lf 29139004497941) (lf 7084360455804573614104) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107974297) (lf 1130512371275055172) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 1153035866164822072) (lf 1663131) (lf 1663131)) (lf 3440927)) (node (node (lf 48932092846089) (lf 7896071240443822080028) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575607) (lf 882780299661443080) (lf 12953575607) (lf 12953575607)) (lf 16443547845) (lf 3277145)) (node (node (lf 3825524745) (lf 9298167918430513791028) (lf 3825524745) (lf 3825524745)) (node (lf 48933166948361) (lf 114359276273686) (lf 48933166948361) (lf 48933166948361)) (lf 202317522370664) (lf 1008913529116033048)))) (node (node (node (node (lf 1335429) (lf 963859940924637212) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 9298113881832055013440) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747592) (lf 8781695096670051434518) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16980549845)) (node (node (lf 11476787339) (lf 1144019866924638272) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1044920335768289302) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 127556503011396) (lf 65426915254343) (lf 65426915254343)) (lf 1720444884832075838)) (node (node (lf 7822122132367603810436) (lf 9298059816646293913624) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056381) (lf 138004682096728) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 9003074065242245660740) (lf 17114603743) (lf 17114603743)) (lf 3391797)) (node (node (lf 188431) (lf 7896017206044386557996) (lf 188431) (lf 188431)) (node (lf 614467) (lf 90169483231246) (lf 614467) (lf 614467)) (lf 15503777959) (lf 3195253))) (node (node (node (lf 4630618117) (lf 1008900885470511148) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 10402988040) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436432399) (lf 17181212708) (lf 5436432399) (lf 5436432399)) (lf 17114783987)) (node (node (lf 11611119757) (lf 1135030262339436640) (lf 11611119757) (lf 11611119757)) (node (lf 93696104703966975552176150) (lf 137999850078246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603545) (lf 135253889826896) (lf 48934106603545) (lf 48934106603545)) (lf 17249050849)) (node (node (lf 118207768879239) (lf 8264916049926136627228) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389140541) (lf 6789140484234552836104) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 8781695128555888640080) (lf 1892581) (lf 1892581)) (lf 3473729)) (node (node (lf 1368227) (lf 9298167914032467279916) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1153003977911222292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16980484331) (lf 3539325))) (node (node (node (lf 1543577607) (lf 819754099167117364) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 738675560569667598) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 11140792358) (lf 15101206729) (lf 15101206729)) (lf 17249001657)) (node (node (lf 13959807116) (lf 8264843990133075312664) (lf 13959807116) (lf 13959807116)) (node (lf 1515577) (lf 16846258284) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 17181868148) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 5972893719) (lf 8264952078723155656732) (lf 5972893719) (lf 5972893719)) (node (lf 16980091037) (lf 129751499767816) (lf 16980091037) (lf 16980091037)) (lf 7047258181) (lf 3490127)) (node (node (lf 3691307015) (lf 9297978767246163886132) (lf 3691307015) (lf 3691307015)) (node (lf 57729259987013) (lf 8707691946493453205524) (lf 57729259987013) (lf 57729259987013)) (lf 140203773485231) (lf 864780748853870616))) (node (node (node (lf 1122313) (lf 1135007172595253302) (lf 1122313) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 10403086356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1153049059096592422) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 46732801187861) (lf 8264952076524132401176) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639129) (lf 1044942876092203076) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 1107986671322464312) (lf 8389402717) (lf 8389402717)) (lf 3260709)) (node (node (lf 828746454143238280) (lf 7822320292945868685340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325175) (lf 7674737322161552801800) (lf 17114325175) (lf 17114325175)) (lf 7047274567) (lf 3391835)) (node (node (lf 7046897701) (lf 9298023804341949300790) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 130851950936086) (lf 57729796874249) (lf 57729796874249)) (lf 202317388120144) (lf 1143997876692082712)))) (node (node (node (node (lf 1597575) (lf 1008895937198424092) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 9298167925027583557696) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 8707610890496253411364) (lf 1663115) (lf 1663115)) (lf 16443416757)) (node (node (lf 24740957888517) (lf 1008916280780783688) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002839869819446395028) (lf 16845668388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 114362497499206) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 141304358887615)) (node (node (lf 7822230220957885309060) (lf 8265105198911463276568) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 5534689829625983565832) (lf 2056383) (lf 2056383)) (node (lf 6510288977) (lf 8781587036667273412678) (lf 6510288977) (lf 6510288977)) (lf 3359031)) (node (node (lf 794653) (lf 9297978762848117375020) (lf 794653) (lf 794653)) (node (lf 1663171) (lf 130851414065166) (lf 1663171) (lf 1663171)) (lf 860233) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1144008874291871788) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 1130512367248523272) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449698319) (lf 1153029267752779812) (lf 7449698319) (lf 7449698319)) (lf 17114783959)) (node (node (lf 11611119757) (lf 1144037459110920259) (lf 11611119757) (lf 11611119757)) (node (lf 105015777091751) (lf 16845832248) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 15972810840) (lf 53332287332425) (lf 53332287332425)) (lf 1157564759124213952)) (node (node (lf 819738705199775878) (lf 7084333436405832597532) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094009373) (lf 91268592222216) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1071984262045827160) (lf 1876131) (lf 1876131)) (lf 3195205)) (node (node (lf 3557138469) (lf 7896026214343152943150) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821732469624815622) (lf 91269397528596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104127590573) (lf 3441023))) (node (node (node (lf 4764917767) (lf 1008905283517022260) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 1130511268139532302) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 134151559610406) (lf 1728595) (lf 1728595)) (lf 16443580601)) (node (node (lf 1543675923) (lf 7379472332187444281368) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 16846323828) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 8560172056890246201400) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 1677893641) (lf 7379517370382741323804) (lf 1677893641) (lf 1677893641)) (node (lf 532543) (lf 7305739390291907379208) (lf 532543) (lf 532543)) (lf 6778560549) (lf 3424597)) (node (node (lf 819750800901554310) (lf 8265006135112823734324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 1071938082557329428) (lf 44535120453641) (lf 44535120453641)) (lf 131407344877742) (lf 900803493190197272))) (node (node (node (lf 13490004103) (lf 900825483422752832) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593222676) (lf 1130512368053829652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726246480931749908) (lf 108863999754296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14020088513050675216444)) (node (node (lf 117108257235091) (lf 7379517368183718068248) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526425) (lf 138001997561926) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 7674737355146901635140) (lf 8389369885) (lf 8389369885)) (lf 3326247)) (node (node (lf 101165338640520) (lf 9371846795140289593372) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575929) (lf 1153030365385375752) (lf 4362575929) (lf 4362575929)) (lf 7986798663) (lf 3375457)) (node (node (lf 1333122668064702472) (lf 8265105215404137693238) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 128106595147973) (lf 7674674279463350894614) (lf 128106595147973) (lf 128106595147973)) (lf 2007157) (lf 783712101566103580)))) (node (node (node (node (lf 1597587) (lf 1134992876326379548) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674276) (lf 9371900862525073948744) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906513037) (lf 108862657576996) (lf 15906513037) (lf 15906513037)) (lf 9298262528114529304756)) (node (node (lf 11610988683) (lf 1008922871206674499) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508531) (lf 11141341222) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116066455) (lf 130855172161606) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099197104318)) (node (node (lf 47832447000599) (lf 9372080980121890029592) (lf 47832447000599) (lf 47832447000599)) (node (lf 1400987) (lf 82472499068936) (lf 1400987) (lf 1400987)) (node (lf 123709958095056) (lf 1071965570348023878) (lf 123709958095056) (lf 123709958095056)) (lf 3359035)) (node (node (lf 4362313753) (lf 8265006130714777223212) (lf 4362313753) (lf 4362313753)) (node (lf 11953940559313576148996) (lf 936826793724870670) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315742763) (lf 3187075))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 131404458745999) (lf 1130534357481406472) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504262754050588686) (lf 9003074047650059616292) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 16577650871)) (node (node (lf 11745222791) (lf 6346382606463792283672) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 16845946950) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691760790363645214744) (lf 130857453863016) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326211)) (node (node (lf 963870386017198214) (lf 8264925057125391384604) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953559213) (lf 8707610875103090622472) (lf 12953559213) (lf 12953559213)) (lf 1892515) (lf 3211591)) (node (node (lf 125906229502117) (lf 9298023799943902789678) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 9932832788) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1957999) (lf 734172511369134104))) (node (node (node (lf 11208302727) (lf 1135006070465912884) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 85221681332238) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 8560118003799113007142) (lf 16309215443) (lf 16309215443)) (lf 135256306679992)) (node (node (lf 14161207443) (lf 9371720692151699734552) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 882806692436803640) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 9076689898154307928120) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 48929945329673) (lf 9297978754052024352796) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341879) (lf 8707691939896383438856) (lf 8523341879) (lf 8523341879)) (lf 15638241445) (lf 3473751)) (node (node (lf 8486322024707295297670) (lf 8265096207105371308084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 1153011674626949142) (lf 48933703852101) (lf 48933703852101)) (lf 7449976913) (lf 954870333587488792))) (node (node (node (lf 110511187370117) (lf 963877535526600768) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702322573461) (lf 10403102742) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 129754720993336) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131228)) (node (node (lf 99516339658901) (lf 7822284261949826400280) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 1130534361642156102) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1153030369411907652) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 1269899) (lf 8265105201110486532124) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 1062924286098604040) (lf 106115624304824) (lf 106115624304824)) (lf 16577798375) (lf 3228003)) (node (node (lf 7181017131) (lf 9371954895824997842998) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 9076626829067826954262) (lf 128106595147913) (lf 128106595147913)) (lf 13724936101522781667380) (lf 864780749122306076))))) (node (node (node (node (node (lf 1106053) (lf 900827138327379996) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 9371846814931498893376) (lf 11745452171) (lf 11745452171)) (node (lf 936859236700815496) (lf 9076734915458884042774) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443662517)) (node (node (lf 2885787659) (lf 1135012670153392192) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025301) (lf 936833944711200790) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 108864805060676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 117108525670533) (lf 7822320290746845429784) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 1130534362313244752) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 1044942872669519940) (lf 1810589) (lf 1810589)) (lf 3506479)) (node (node (lf 990878240020267148) (lf 9372080982320913285148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441906360) (lf 91268860657676) (lf 140750441906360) (lf 140750441906360)) (lf 16040911015) (lf 3408241))) (node (node (node (lf 4630585349) (lf 819749701120606252) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 9372081014206750490710) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298791052) (lf 130852890460196) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 13798732086116386258998)) (node (node (lf 10537246853) (lf 1008923970718318659) (lf 10537246853) (lf 10537246853)) (node (lf 93694038668630720082395158) (lf 1130512369261789222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 129756331606096) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249067233)) (node (node (lf 100615582834835) (lf 7379472334386467536924) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 1153003977105915912) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 1044949469739286608) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 352291) (lf 9298113870836938735660) (lf 352291) (lf 352291)) (node (lf 13490495621) (lf 8781695092272004923406) (lf 13490495621) (lf 13490495621)) (lf 9224444023324234301610) (lf 3441021))) (node (node (node (lf 13221798021) (lf 1135002774548742190) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 1130512367516958732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 663625) (lf 107763280150566) (lf 663625) (lf 663625)) (lf 16577896681)) (node (node (lf 9530605704) (lf 7379400274593406222360) (lf 9530605704) (lf 9530605704)) (node (lf 9076626847213796245654) (lf 15570526312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 17181802604) (lf 1007691) (lf 1007691)) (lf 3514795)) (node (node (lf 48929945346069) (lf 7379508363183486566428) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 114358336749576) (lf 16980091061) (lf 16980091061)) (lf 8929278100447367282850) (lf 3359055)) (node (node (lf 8412526040113556504708) (lf 9298167915131978907694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 135249863294996) (lf 1646665) (lf 1646665)) (lf 8523735087) (lf 810737553325326360))) (node (node (node (lf 11208417415) (lf 1008906383028650038) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 1107970730014720014) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 1153035864956862502) (lf 64327403610181) (lf 64327403610181)) (lf 2072827)) (node (node (lf 46731190542357) (lf 7379508360984463310872) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 1130517868833275972) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 1044936275599753272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473695)) (node (node (lf 84122774184073) (lf 8265006121918684200988) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 8560172030501967134728) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 3293529)) (node (node (lf 7046897703) (lf 9371954894725486215220) (lf 7046897703) (lf 7046897703)) (node (lf 57729259970569) (lf 10067050518) (lf 57729259970569) (lf 57729259970569)) (lf 1657385143260479568) (lf 1134996726496591896)))) (node (node (node (node (lf 1597573) (lf 963856087936163868) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 8265105220901695832128) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 91270471270436) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16980549813)) (node (node (lf 13624270987) (lf 963880282359513160) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 1130531059885998102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 129755526299716) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529086)) (node (node (lf 7822230220957885309074) (lf 9371846792941266337816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 138005219033176) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 1153051260133146692) (lf 17114587351) (lf 17114587351)) (lf 3424565)) (node (node (lf 157234323701774) (lf 8264952087519248678956) (lf 157234323701774) (lf 157234323701774)) (node (lf 680003) (lf 1153011674090078222) (lf 680003) (lf 680003)) (lf 9076870068535266164902) (lf 3277173))) (node (node (node (lf 2483200005) (lf 1008900880973979692) (lf 2483200005) (lf 2483200005)) (node (lf 11142328842320922066958) (lf 16845438984) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747527) (lf 8560118002699601379364) (lf 7449747527) (lf 7449747527)) (lf 16577880279)) (node (node (lf 1286285) (lf 1135030259721961539) (lf 1286285) (lf 1286285)) (node (lf 93696104730989123407757334) (lf 1130531060959739942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 17181573200) (lf 53332287348809) (lf 53332287348809)) (lf 17249050817)) (node (node (lf 118209782161559) (lf 9297933718055750565916) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 8560027915313891016712) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 9003074071839315427408) (lf 1925349) (lf 1925349)) (lf 3522881)) (node (node (lf 1400995) (lf 9371954890327439704108) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 90169885884436) (lf 1630279) (lf 1630279)) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 4764803079) (lf 864790095440904244) (lf 4764803079) (lf 4764803079)) (node (lf 7717969971) (lf 747682759824424974) (lf 7717969971) (lf 7717969971)) (node (lf 1712329) (lf 127554489745446) (lf 1712329) (lf 1712329)) (lf 16577798329)) (node (node (lf 13959807112) (lf 9297861658262689251352) (lf 13959807112) (lf 13959807112)) (node (lf 35737953558581) (lf 15973179502) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 17181884534) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 31337759301641) (lf 9297969746852769595420) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 130851011411976) (lf 1564735) (lf 1564735)) (lf 7047258149) (lf 3539279)) (node (node (lf 88859811120685952352403462) (lf 7379562419573154644020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 7674728321559367811092) (lf 40136939708425) (lf 40136939708425)) (lf 140203773452463) (lf 864774695835664408))) (node (node (node (lf 4899151881) (lf 1144014371850010678) (lf 4899151881) (lf 4899151881)) (node (lf 93091568025198314593337380) (lf 16845537300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 1153051258119880742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701)) (node (node (lf 83418980840614172431630340) (lf 9297969744653746339864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 1130531062973005892) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 140749837107256) (lf 6510321693) (lf 6510321693)) (lf 3309861)) (node (node (lf 84122707067016) (lf 7896107269240841109532) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325167) (lf 891787498916200456) (lf 17114325167) (lf 17114325167)) (lf 7047274535) (lf 3440987)) (node (node (lf 7046733833) (lf 7896107283534492270646) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 135249997512726) (lf 57730333745161) (lf 57730333745161)) (lf 7986913395) (lf 774708756574732316)))) (node (node (node (node (lf 1204363) (lf 1008892084880957468) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 9371954901322555981888) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415749) (lf 1153012775078117412) (lf 14027415749) (lf 14027415749)) (lf 139104664461493)) (node (node (lf 1206980094170578948) (lf 1135017065582231619) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9002857885867424645268) (lf 882795697320525860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617969311018801217558) (lf 13288276038) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 9445881521099734106334)) (node (node (lf 1237015) (lf 9298122867041077215256) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 6789068426640514777096) (lf 1466539) (lf 1466539)) (node (lf 1585320401323098192) (lf 9076734941847163109446) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424567)) (node (node (lf 532505) (lf 7379562415175108132908) (lf 532505) (lf 532505)) (node (lf 1728707) (lf 7674737325460087685134) (lf 1728707) (lf 1728707)) (lf 15638257865) (lf 3277175))) (node (node (node (lf 10000343173) (lf 1144008871808360492) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 1130517864806744072) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449665551) (lf 1153030367264423972) (lf 7449665551) (lf 7449665551)) (lf 17114783927)) (node (node (lf 1171471) (lf 1144037463741677664) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 13154607172) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 16509747288) (lf 53332287234073) (lf 53332287234073)) (lf 3260675)) (node (node (lf 963853893275631750) (lf 7379481341585722294300) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107757) (lf 6789149491433807593480) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1153055660864077932) (lf 1925351) (lf 1925351)) (lf 3260741)) (node (node (lf 3020201989) (lf 7379562416274619760686) (lf 3020201989) (lf 3020201989)) (node (lf 127008023060679) (lf 101165002326036) (lf 127008023060679) (lf 127008023060679)) (lf 15906676909) (lf 3473791))) (node (node (node (lf 4765048839) (lf 1008905279020490804) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 891797947900542990) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 135251071254566) (lf 5839167571) (lf 5839167571)) (lf 17248886969)) (node (node (lf 10134659219) (lf 7895981166252251250712) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 16510050422) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 1153029269094957112) (lf 1827019) (lf 1827019)) (lf 3277077)) (node (node (lf 3825410069) (lf 7822239228152575868956) (lf 3825410069) (lf 3825410069)) (node (lf 8523358271) (lf 7674674271766769500168) (lf 8523358271) (lf 8523358271)) (lf 15906709733) (lf 3359063)) (node (node (lf 1035927981531652258) (lf 9298023803242437673012) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 8781695095570539806740) (lf 57730333745223) (lf 57730333745223)) (lf 139654017663150) (lf 900827138058944536))) (node (node (node (lf 110511187370119) (lf 900827140743299136) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716973740197) (lf 1130531059751780372) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 114361557975096) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14020088513050138345532)) (node (node (lf 99516339626131) (lf 7896026202248525037592) (lf 99516339626131) (lf 99516339626131)) (node (lf 864792845495992472) (lf 1044943975603830854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 891820484265033796) (lf 15101305045) (lf 15101305045)) (lf 3457321)) (node (node (lf 101165338624136) (lf 8265096193911231774748) (lf 101165338624136) (lf 101165338624136)) (node (lf 1441187619047702584) (lf 936823495189987336) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798631) (lf 3408225)) (node (node (lf 1400875) (lf 9298122883533751631926) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 828744800714293270) (lf 110514274869385) (lf 110514274869385)) (lf 68727329415221) (lf 810737553593761820)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144003926019784732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 9298167929425630068808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906414733) (lf 114360215797796) (lf 15906414733) (lf 15906414733)) (lf 2023543)) (node (node (lf 1155211) (lf 1008922877850550356) (lf 1155211) (lf 1155211)) (node (lf 31339772698647) (lf 11141079078) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 135253218738246) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9408965512754617893054)) (node (node (lf 3691175955) (lf 6420241642551826022428) (lf 3691175955) (lf 3691175955)) (node (lf 2056363) (lf 6789077433839769534472) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 140750776631366) (lf 140752589668572) (lf 140752589668572)) (lf 3391803)) (node (node (lf 6509797401) (lf 9298023798844391161900) (lf 6509797401) (lf 6509797401)) (node (lf 97926681115941660810297348) (lf 8560226076996030562318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960235) (lf 3219847))) (node (node (node (lf 11074117765) (lf 864786790463569966) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 1130538755527983112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504262754050555918) (lf 1153051257985663012) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 140204310323415)) (node (node (lf 95667109314694) (lf 6420169582758764707864) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 13959913552) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 134155988795496) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 9297942725255005323292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 1153012773199069192) (lf 12953559197) (lf 12953559197)) (lf 1990891) (lf 3260743)) (node (node (lf 810742502000967812) (lf 9371810776238875213870) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963880284776317062) (lf 127553281785876) (lf 963880284776317062) (lf 963880284776317062)) (lf 909419) (lf 702645109250031640))) (node (node (node (lf 13355786375) (lf 1144013272338382900) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 1044920335231418382) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 8707691956389057855526) (lf 14430134419) (lf 14430134419)) (lf 140753999036600)) (node (node (lf 7748434236364146507923) (lf 7084333434206809341976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 1130512370469748792) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 1153030368606601272) (lf 2056403) (lf 2056403)) (lf 3490077)) (node (node (lf 3825410057) (lf 9371765730346996776988) (lf 3825410057) (lf 3825410057)) (node (lf 516143) (lf 1153022668803866632) (lf 516143) (lf 516143)) (lf 16443613413) (lf 3490135)) (node (node (lf 3825524773) (lf 9298113875234985246772) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874309) (lf 91269531746326) (lf 57729796874309) (lf 57729796874309)) (lf 7449944145) (lf 963853888912908312))) (node (node (node (lf 13490135177) (lf 1008911876090232867) (lf 13490135177) (lf 13490135177)) (node (lf 103916265447589) (lf 882790749182656534) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364932) (lf 130854232637496) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345131196)) (node (node (lf 117108525703317) (lf 7896071238244798824472) (lf 117108525703317) (lf 117108525703317)) (node (lf 516139) (lf 1107994370387132486) (lf 516139) (lf 516139)) (node (lf 1810645) (lf 936856480538820676) (lf 1810645) (lf 1810645)) (lf 3457325)) (node (node (lf 1286173) (lf 9298122869240100470812) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 140746615881736) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638257863) (lf 3260771)) (node (node (lf 90068884478223274941366282) (lf 7822320312737077985344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 1153022669743390742) (lf 128107132035269) (lf 128107132035269)) (lf 13724904574675183108148) (lf 864776894858919964))))) (node (node (node (node (node (lf 1138821) (lf 954852741669879836) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 7896161332227578953792) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 1071939182068957206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104664576181)) (node (node (lf 9597722763) (lf 1135012667535679552) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 85222218203158) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 114362363281476) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1720444884832141422)) (node (node (lf 117110136348821) (lf 7896107267041817853976) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 127553751547992) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 1062957271447437380) (lf 16980353181) (lf 16980353181)) (lf 3522863)) (node (node (lf 990895282651873428) (lf 8264925065921484406828) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 107761535320076) (lf 565315) (lf 565315)) (lf 16577781959) (lf 3457393))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 9372081019704308629600) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970471896088716) (lf 134151425392676) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13798700558169410289718)) (node (node (lf 11610988677) (lf 1135024762163740739) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855654) (lf 936839992360697894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 130855843250256) (lf 53332287348821) (lf 53332287348821)) (lf 17249067201)) (node (node (lf 118207768879251) (lf 7822194192156302082076) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 6125057697579801018376) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 1071971067906162768) (lf 942183) (lf 942183)) (lf 3375425)) (node (node (lf 417827) (lf 8265105209906579554348) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 6789077440436839301140) (lf 15369674949) (lf 15369674949)) (lf 1941613) (lf 3473789))) (node (node (node (lf 1105927) (lf 1144009973803499566) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 1130531059214909452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794705) (lf 108862791794726) (lf 794705) (lf 794705)) (lf 16577896633)) (node (node (lf 114358739894408) (lf 7822122132363240767512) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361651826838) (lf 16846225512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558312547454173258) (lf 134156391448686) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3547567)) (node (node (lf 1677910025) (lf 7822230220953321111580) (lf 1677910025) (lf 1677910025)) (node (lf 12684992669) (lf 9127526408) (lf 12684992669) (lf 12684992669)) (lf 1876069) (lf 3408207)) (node (node (lf 1368103) (lf 9371954891426951331886) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 17181081620) (lf 44535120453701) (lf 44535120453701)) (lf 909359) (lf 819744752580083736))) (node (node (node (lf 13355901063) (lf 1008906378532118582) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 698140415546802196) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 1071947978161979430) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 29138736029701) (lf 7822230218754297856024) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115288719513) (lf 107762542116932) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 1071957873766629432) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 101715094462601) (lf 9298023790048298139676) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114341567) (lf 8707745983091911983112) (lf 17114341567) (lf 17114341567)) (lf 15369543845) (lf 3342681)) (node (node (lf 7046750217) (lf 7379562420672666271798) (lf 7046750217) (lf 7046750217)) (node (lf 57730333810761) (lf 127553416003606) (lf 57730333810761) (lf 57730333810761)) (lf 202317522370640) (lf 1134990677303123992)))) (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059428) (lf 9298122889031309770816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 6789149506826970382372) (lf 1663051) (lf 1663051)) (lf 16443547861)) (node (node (lf 7453250302387237781643) (lf 963880284506996808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1071941933532561430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 130855037943876) (lf 65426915254295) (lf 65426915254295)) (lf 141304358953199)) (node (node (lf 7822230218758660702340) (lf 7896161310237346398232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 17180876888) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 936857580050448454) (lf 1843297) (lf 1843297)) (lf 3473717)) (node (node (lf 237593) (lf 9297969755648862617644) (lf 237593) (lf 237593)) (node (lf 1614019) (lf 101164599672846) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 3309941))) (node (node (node (lf 4630683653) (lf 1008913530458210348) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 1130504670667014152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436399631) (lf 8707691955289546227748) (lf 5436399631) (lf 5436399631)) (lf 16577880247)) (node (node (lf 1417357) (lf 1135030264486920288) (lf 1417357) (lf 1417357)) (node (lf 93696104730988573316399126) (lf 1071947981182058534) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 15570108504) (lf 53332287348761) (lf 53332287348761)) (lf 141304224555201)) (node (node (lf 118209782145171) (lf 9371720694350722990108) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 8707601867903835865096) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1153052360450097232) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 1466531) (lf 7084360467899201519662) (lf 1466531) (lf 1466531)) (node (lf 5839069255) (lf 7305649324896429572116) (lf 5839069255) (lf 5839069255)) (lf 15906726061) (lf 3383707))) (node (node (node (lf 2617368583) (lf 864790088998453300) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 10403037198) (lf 12282405043) (lf 12282405043)) (node (lf 1843409) (lf 129753513033766) (lf 1843409) (lf 1843409)) (lf 17248985321)) (node (node (lf 13959790728) (lf 9371648634557661675544) (lf 13959790728) (lf 13959790728)) (node (lf 3825655861) (lf 16846274670) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 7674728341350577111096) (lf 2056413) (lf 2056413)) (lf 3260681)) (node (node (lf 48929945346057) (lf 9371756723147742019612) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592311) (lf 134149546344456) (lf 4362592311) (lf 4362592311)) (lf 7852564549) (lf 3375445)) (node (node (lf 100617059360903) (lf 7822284277342989189172) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 8560226080294565445652) (lf 48933703852103) (lf 48933703852103)) (lf 139654017663206) (lf 878307490654584856))) (node (node (node (lf 9740205143286557491204) (lf 1144014369366499382) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93091568025198314593337364) (lf 882790749048438804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1153055656166457382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14020088513050675347548)) (node (node (lf 86321931657363) (lf 9371756720948718764056) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 1130517868967493702) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1153049060304551992) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 101165338640532) (lf 8265042150715703230492) (lf 101165338640532) (lf 101165338640532)) (node (lf 1144019871287656622) (lf 8560181037701221892104) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7449927751) (lf 3490139)) (node (node (lf 7046897673) (lf 8265042165009354391606) (lf 7046897673) (lf 7046897673)) (node (lf 99135164195684672269221896) (lf 17181098006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577896691) (lf 774704902311346204)))) (node (node (node (node (lf 1335435) (lf 1008913529384468508) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 9372081002112122585152) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513093) (lf 101166076067876) (lf 15906513093) (lf 15906513093)) (lf 139104664330421)) (node (node (lf 1206988890263601156) (lf 1144024264971190339) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1499191) (lf 891802896575283236) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788950) (lf 127556637229126) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445881521099734106302)) (node (node (lf 3691192343) (lf 9298167903037351002136) (lf 3691192343) (lf 3691192343)) (node (lf 1466523) (lf 1153002877594271752) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 1044943972181147718) (lf 141302345490641) (lf 141302345490641)) (lf 3473719)) (node (node (lf 794649) (lf 7822284272944942678060) (lf 794649) (lf 794649)) (node (lf 1613893) (lf 891790797451083790) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 3309943))) (node (node (node (lf 11074084997) (lf 810743601377476654) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 137997836812296) (lf 105015105872015) (lf 105015105872015)) (node (lf 1504262754050588742) (lf 140748494929956) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16577781975)) (node (node (lf 385039) (lf 1144052854756982908) (lf 385039) (lf 385039)) (node (lf 101717107859607) (lf 16845930564) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 2097240) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3285391)) (node (node (lf 963870386017198226) (lf 7822203199355556839452) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107741) (lf 7674593206973476683784) (lf 8389107741) (lf 8389107741)) (lf 1990887) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 7822284274044454305838) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 108861583835156) (lf 118210990497927) (lf 118210990497927)) (lf 16980484269) (lf 3506559))) (node (node (node (lf 9597689991) (lf 1008913530995081268) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 1130512367651176462) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 17181229094) (lf 14430150867) (lf 14430150867)) (lf 140753999134952)) (node (node (lf 14161191059) (lf 8264916047727113371672) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 16846340214) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 891813887195267128) (lf 2056415) (lf 2056415)) (lf 3326229)) (node (node (lf 5972893717) (lf 7896026204447548293148) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 828737104132898824) (lf 4228309039) (lf 4228309039)) (lf 16443580645) (lf 3408215)) (node (node (lf 1035923583015338118) (lf 8265042163909842763828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 9003074038853966594068) (lf 48933166964745) (lf 48933166964745)) (lf 139654017630382) (lf 954852741401444376))) (node (node (node (lf 10268778629) (lf 954868679756505152) (lf 10268778629) (lf 10268778629)) (node (lf 101716973740181) (lf 738675561106538518) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 12348751928) (lf 117112149942421) (lf 117112149942421)) (lf 114852565098911132447113276)) (node (node (lf 117108525670547) (lf 8264961083723387158552) (lf 117108525670547) (lf 117108525670547)) (node (lf 499763) (lf 1130531063107223622) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 8560181070686570725444) (lf 1843421) (lf 1843421)) (lf 3244331)) (node (node (lf 1286299) (lf 9298113862040845713436) (lf 1286299) (lf 1286299)) (node (lf 141300197744825) (lf 8560226073697495678984) (lf 141300197744825) (lf 141300197744825)) (lf 6912794663) (lf 3490145)) (node (node (lf 3154485291) (lf 9371909859828724056118) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 8560117995003019984918) (lf 128107132035271) (lf 128107132035271)) (lf 68727329300533) (lf 819744752848519196)))) (node (node (node (node (lf 1089541) (lf 1144000075715338268) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 9371954905720602493000) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472298791108) (lf 11006574628) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 69826975260727)) (node (node (lf 95118293049483) (lf 1135023662652096579) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 16845684774) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 17181491270) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249067261)) (node (node (lf 3691175943) (lf 6641602571436743295004) (lf 3691175943) (lf 3691175943)) (node (lf 2056347) (lf 7305586267904576503816) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 8781695123058330501190) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440955)) (node (node (lf 6510092313) (lf 8265042159511796252716) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565910645915652) (lf 1153035863346249742) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906726091) (lf 3375485))) (node (node (node (lf 13221601413) (lf 1008901984982138926) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 10403020812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1504262753647902734) (lf 1153052357497307172) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 140204310192311)) (node (node (lf 9597722761) (lf 6641530511643681980440) (lf 9597722761) (lf 9597722761)) (node (lf 7010591510958326464662) (lf 16846028880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 135255500439656) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3416479)) (node (node (lf 1253401) (lf 9371729701549977747484) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 101164197019656) (lf 16980123837) (lf 16980123837)) (lf 1925315) (lf 3342663)) (node (node (lf 1026919682631049378) (lf 8265042160611307880494) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035937878814244998) (lf 129752305074196) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449960495) (lf 878287699444989976))) (node (node (node (lf 10134610055) (lf 1144013269854871604) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864371) (lf 1130531059349127182) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309182611) (lf 1153022670817132582) (lf 16309182611) (lf 16309182611)) (lf 140753864818872)) (node (node (lf 1220629) (lf 7379481339386699038744) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 138001058037816) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 936849883469054008) (lf 1728667) (lf 1728667)) (lf 3359007)) (node (node (lf 5972893705) (lf 7379562406379015110684) (lf 5972893705) (lf 5972893705)) (node (lf 8523341871) (lf 7305793433487435923464) (lf 8523341871) (lf 8523341871)) (lf 15906676933) (lf 3178841)) (node (node (lf 2617548809) (lf 8265105214304626065460) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 101165136543766) (lf 44535120437257) (lf 44535120437257)) (lf 7315726417) (lf 1008895936929988632))) (node (node (node (lf 900803497552822404) (lf 1008911880586788928) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916265447573) (lf 1130511268676403222) (lf 103916265447573) (lf 103916265447573)) (node (lf 990909030104334484) (lf 134152767569976) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513900345000124)) (node (node (lf 99516071190661) (lf 8265006119719660945432) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 138002668650576) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 8560226106682844512324) (lf 16980353237) (lf 16980353237)) (lf 3359023)) (node (node (lf 1946329101) (lf 9371909845535072895004) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 1153049057083326472) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638257831) (lf 3342691)) (node (node (lf 11745468587) (lf 7896107289032050409536) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 7674737329858134196246) (lf 128106595131529) (lf 128106595131529)) (lf 13724936101521842143284) (lf 878307490923020316))))))
set_option maxRecDepth 524288 in
private def p24784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1272739c413084939c615883209cdf14346eb4db983560af46dc4e6d83560ae42c481d49c8306ac72047518f461d4271bc3870a9638da6d5c3891cd911e60348daa88ef11e423b439d870e0e72735c1ab1cd539b624683b29b3306ac15c8d988eb3131c3ac87990ed939ae15b8d989cd3018c1e14e418b123902347c59d0d1d397e0b48e5e9ccf0e44033849b0781399627e84809cc715f41dfc39100ba0efa730c5790b31397e01a807e9cbb081411e471b8f5e1c6c1804e5b81a60514233802f01d9396629e85d29caf0e442be83fb077d39560d58d989ca718ec162448782ca01fa241c4830996121a728c63b09450eae1c783aa9c9f14040c24e4d8a5a174a3cdc4db09aa127236cc307047909fe3cd86d884ef09fc13b83209c97034c0914e498a7214ec00e4e47825a05ca722c59d0b9e18ae31585449c8701342b9473787e616620ecc1ab03b11ae635c87369c830ae40ec46298b3a174a312c2070641149e31485270c4938fe012854e9c7b15fc6e94573871215cc24583b29c771ccc39d4df789aa107a2a7c3870a9e11941ce44a587220fd46fb44a38946134c2524dbb80d236ea71cc457094138de233839c8ac70e3c2b142c780b201fa162c2c5061a0b1a71ac68504461752719c009000a04ca1ddc39107750a5603183be85270a5418282929c6313d4717c5090a3536660348d989c5b03f428084809c57112c7114e2986560c94193898e8277133c264836b0d3104de09d800f026d374631a8dd09c4f06a401e81bc9c4b03540844e2389ea146a710c7a70dfb1e2437e4e1f830a03546ac4e1d83ee08ba70dc567038911de23b84e48f4308bc3d087a30e0138661b482be9c2f035409a4e15845e35463318d509c27157c6c24e1181aa043a707c5c3199132966528ca70bb2328a6fac3011bea1e7a6f0c6b10a41148e1b28de08a43148c26485209c1b1ee4391c3010e5e1c8a705c2a91c131ecc38ac7990e2906260bb81889c0f1a4c1b285d08f171cec3ce878a8d1f1a3c2e74201835a080400e4e0586ca0dea3c6c7810f19380e12783209c030c2418d82189bff06ac2c285449bfb015c06546918d22175239cc7390f361b2a6fdc46d1bf31e943a9c7990ea535163308d449bef00e41d54df58f5e1c6a6c8c1a11b2206da6f9c35106e937c619586709bdf1e6c39c4ded832e22f26f5c4d109c610826f4c95f032a2312338c6610ce12e9e0a9814702ba2e9a337c6610cdd379e33083310ce10e6e1c3854b07ba0e6a6f2c15708ce24426f1c0d502151a0627e83a10841044e33383670a161aa434c8581067e13e4340859d022534be2858d2e9bc307fc1214ddf89d212cc28a4ddd8cca13fc30586829a5f199c35483670d3517be2818680870b111c2e18d2e8227199433f86810bde15742a2410d821a00240894283835200dc2b2828303850e0e1c283030705376e333862b0d32134c2f84dd99a7e1dca6ebc36d0d3937562ad85989ba706ac15b81d89ba30dac34b4dcf835615fc0eb4dcd8c26196a3b1c01502691ade35b876309751a76333869c9b970e3c0d480450039372622b84e49b8f0fcc36b46b98d721e3a530ca6314c213926e2c7710e6d1b5e2be8dc08d7b1af436b408f82f6023a6e1c7810ec50ef61c883bc9b830e441df4dbf8b06162c11f4dbb872236ea6a7c01502651a2e33185c3087a1a2c3a4cd4f0e9136f62ce85ce9b77162c1df4db98b1207620edc1ab03b536de06a81329b6b112c28d4db3868e061a3a2c7450f5e1dca6d8c10501ee00726d7c0f3020200720c3c501030d36b627e847e87870e441e14dab8722162c1e14d9582ee36526d4c1ab0b16076a6d3c33d0701369627b844b0841368e35286a70d3e284a6d0c33f0701364e0bb8d929b3f1ebc3a246d58f021b526cec4f70841366e33286808e671e743994d998b1607623aac7af0ea91b0e36187488df71e8c37d4d979a861dd23aec7790eb91b0636087589b1705dc6c54d958a0a364e19e81889b231cdc3b886ec9b1f0cec6b647618e661e743b04d8d8a0a02ca6c5c5071b151a5e33386969b170d2c0c44d89836630826c3cd7b1b0b16742dc47ad8f5a179a6c1c70d0f321e926c0c5810b9d35fe0ff823e9afb14dc29e85ce9af714ac29685ce8f0b1e0c2f446bf8f4216a435f87850bd535e62f487ad8f5a1ebc3c14d779aca16a43d385e70f0f1b0c3c34d65866635926bacd3f0f3d1a1e33185c30d0d35ce19d837a9ae30bb436e4d6f835a06bc1904d6d83fe087a377c6ef0f361cc26b5c665069216dc3414d578cc2355a36dc7a30db535a66ae83748e171e8c385449788aa125a6b3c3910b06019c1df42118b5208426b2c4f30b5219d26b1c24f1abd3586195832912e1357e0ff8341064135766a187289ab70d0c07d8d389ab306240c28343021d355e27986728baf040c0ba45638ac60eaa2eac5d50a6a175a6aac72706e91cb63dc83750d8f1b1c39647078d8e1c1a6a9c6630d1535466a5868a9a9f1e243da4d4d825205ca6a5c7b50e071e2438146ff8f5e1bfa6a4c0d50039351e22b84809a8b179c33a87851a871e8c3d046df8f5e1b7a6a0c7b70dcf1de43734d3f8f5e1eb269ec30505811b263d687b50d921b0c3cf87490cea34ee260843a8dbb0ce41bd40b382ee02cc1a381888d8b1b1436e418782ee03f40c34d3982ee061a69bc411083d) (q (ReplayFast.packedGroup 6 0x64c7b789729ecf1abc7ae49bf86ce142c1bf86470d310be67b38f751d060be44df81931b1a24d217cc3830d5a0d842e28d530f621ed46a1870305f23dda7bdc21901f23db62b081c285f3064c19d837b06c636347b68971015e13ac75d85a70cea0be47bcc1c904553dde50e8d8d015e25bc75d833709e6169c33a4f7585e61c5a7b9c33b1e5d3dc650e819312e13dbe0558d8a9edb27bc0c98952854f07241534f6b8156060a7b4c0ab12dd3d9e38b8f658d623d727b1c56308493d8608182909ebf17143d64f5d85e60e0a38bc9ed0e2e24240c98d8d11893cee2e187ac8e2f27b419d8f3b121a170c358838107063cbc1b188df11e602dc27b87168d931b246a9490780ae02f238bc2cb06c20bbc79188e5120e092c0e481210c460aac11887030e2d3d563d4874b0a2927b609f8195031e065c7a98f551b1a25bc27b813f0d623c8c7a4813713da2fba7adc0b703193d566f48f5509f628027acc3670d4e0e023d6c7ad1aa53d5e1b182e906f53d567a98f151bd13d4e19d83471bd337a40c8818f11f13d460c9819114013d3e2d4876f1c42083a7a6c24b03921bdc381822a9e97198c311824b1d6d3d261b18f4785d20dfa7a2c33f1e5d161e2c383ba8e931d2421b4f439b0609ba7a0cd530e9210ea79fc31504353cf622b847c9e770d9c3548380820f041c69c4f3985de0e0a79bc60d0cfd3cd638f87b69e671d4c2364f318c1619fa797c36507013cb61b282429e5713ec7454f298c461a22793c6b11e3d3c96125871a9e47142428e4f2181d6060278fc4f50a390fc61d783f09e3b15fc0ea4f1b8e0e1d3278cc75d0f6d3c5e2c383be9e2b02ac0c446dd86c60b8436e4f1385d20e0a788c04103793c3e17487949e1b0d840c68689022a18741614f0b8ab606fa784c1bf037a14ac00281d69e0f13ec0c44f0580ce0ef2781c36305ce0dfa39cc73907653c060b28e169dff156c77ec03703811de61fd87789a93017c6a44efb8e9e11ca77cc22f0e061bda757c0611d5d396629b8e589d87008c1f18ec29def00f40e04ef58aca06fa39bc5590e6d3bae2b38eea9dcb01047724ef3800a070a75fc567008a3afa778c0410aca0a2c0e14eef8eae124a776c3631ae13bae02283aa9dd310542724ee7808611ea772c55b1dc70a040e14dc780d2371a36bc0670dad3b762be8edc87fb0ff42cc4ee18822169276fc24f05853b761fb82949db7162c0eb4ed9878a166276bc753098d3b56127836905853b4e26484a09da314ac6e04ecf868235b2766c1031a8d3b2e09380dc9d9301640b3807e9d8f156c0e04ec589a6146a761c46707393b0624683cf07653afe0ec81d70386358c0e04ebd8ace070a75dc33b06f63ae6187821e9d6f38343464eb58ace070235bc6b70e79396e01b81bc805f00bc1c380d30006396a72bc05d1cad3ace07d8eb1868610a62828d388847108c26684289d5f08e436a4dab80a636aa756c6010a893aae2f6854f0c4e1db439a4ea985ce0dea1bec36306f93a9e2ee8c249d4b093c1464ea38b12075a750c2070a893a7632485209d1f2e2c7478e9c9d3f15e43144e9d983a306c02e84310786160c61244bb88ce051425d4e9b86d60c8274ccdc30e793a262b9848b1d113a5e142847c9d2b160c1e14e938c9630aa748c4f7083d0e6e015839a9d1f10bc60e49ed8232045c4f64e8d983e123c6144e8b867a34e2744c73d1b8612f2743c25501b91e063c08c169d0b14140c2456389aa146a23dc47b0ac538de02e83bc8ef301743bc4e1f8afe16626bbc413011d2a6654b8a9909c935962aa85989ab334f41be47af86d20b023d1c5790b321a946bd479d9af639823ccc09900391e5635883828f271a94290478989f606123c0cc2103ca303236ac58503ad000e36a80028eff23fc0c888ca8efb193c1c1477b8b160f023bcc57d07811b2633086c88eef05dc70f477182ee3562345c6611aed19de223868a84230cd41084113822634ba0dbc6610ced06860d081b687330e1c1cc439f870e0e7a0e6c1a303990ece1c483b28d1b198c34646898cc61a223b7c6611ac919ce33086728ceb198433a472f87c238da374c72f0dd11c7e3bc871e8e971de43bb47258ef21d2a35dc7250d751b4639286d08ecb1dc43b246f58f121bd2386c7990e191c763d1871c8d6b1e8c35a47218f5e1c82389c7af0e251db63c0879483fb1e4c0fe46d38f3a1b4a294c77f0a511dae3be85288ed31dec29444c78eda131a390c769098d1c7e3b784c68e3b1dac26343018e3e0c0237bc72106011ad638e830083fb1bdc0fe40038d6a000a35dc6bb0005393e29e85b89c8705dc7274e1b87ae390a14ac391052919960d48e1a8bdf19942f74e8386ca35ca6e9c0651ba53a062bf8dd481bb05e406e45f18cd217c234ac6670d291a6633386988d37199c34d41d78356075a0eac1ab03a9060e0bb8182830b05dc0c241c5835207120e1c1a9038506fe0d481be838306a40e041d38356074a2d2c66b0b4919fe332867e8cfb199433e467b8cca19ea1e0c391078106f60d481bc8d0719943414d57866e355a6dcc0651b71399e2c38e669c7b019471e4da980d236a26b5c5031ad539fe18a830f058109ee13d8320844301646db421d843a0c1c1104e7d80ba0f0a71bc02f1c6d39ee02e8e798b0637026b1c3691ac539de02d8e408de71c943794e758996) (ReplayFast.packedGroup 6 0x3c0a7d8c2f31f613f2e19f8d9a9f9306cc1354e1586c238526a0c3610c4635027e3c4fb0d523d3a7e2c33905da0dfa7e1c06103a53de60fb8f78845f07dc05b822e9f3b3e743d24fc18b8a3dc27dfc12d05853dc61b08d529e9f142c28e4f1f86ce1a8c1bf4f1b84c630ea089c11304e23c6c7ae86ad0d4e365478f8f4f1f7e27b43d88d431ee216a433a876f09d625ba364c5c30d913efe19a833312e13e7e07d81829e9f267c0c989249e3f25cc0c98a1e9e373d94089443b845e3c6c21d4d5186ca35c26a0c1210d1a2f0e6a0818c92171c6c37c820e920b0cd427588f38b52237e1b08f9e8def141437b48c585de0dfa089cd9502251bde0568188822709c46a886b107060ba417788f30dee0d647a788d30366044c46f8f2f067e242c2d487d598563314323c561037d044e46287d50fa21ac41c182ef06ce044c285869912163c7c3238905021a17e40758bc29e9f3544358827107060ba447982ef0dee063c08b892503662fbc6158e33037935466a888c5032624226a8c18f032e25ba46fc8d311be24340fb81c90b8a354411549d9836607dc7a749538c6a1a62479c8f3031e254a180c1c906011bde472818f12890c061ac83010dee1c5438189d89f7b1b9c3824fbb9b0609b27dcc1b3041e0bfc1364fb78ede3ed63cf8d3f1f670d6c5104fb1867a0dfa7d7c1f70f3e1e9c37f86fd0f0e08ac1078fad83c2178a6cac0ad1b293eae19f86ad1e5d3cee2d48f3a9f53142c352851c9f4f0c9c16c81b30bf20dd417d826c9f4b1d2c7d1c4470a293e86284851e9e6f1aac79b4f3b86aa3cea7cfc6751f0e1e7a7cec75308e13e6e0e78e189d5301dc06749e786c63aa21b9c3310bf219ca138c27106e636344f34f99868e02ac0c180ef01f201c410082f89f2b1e7c718cd3f13d9279e4af89e713e12016053880493cf279c501833709e638c433a879f1a7e27b45028f678a16358627b8f6693db0d8451049e789f23e521b9c9e704e206444f68de913e20dcc6b08945089e0d4c7a98f978f721b1c7c9c3251f170b641ba4d61832227c42f983531f1625c46b08e3112d619d43cf87a71a7e1e1c7a984410bd6179c2c785c30cbe1a944b94f539ea614824b5c4e709de25ac081844f1d8a1202718c5a7089e13dc0578f6286e706444f68e31128a09c44f88de906a6279c1b9844f0a421aac3528d6112e63e461ba87271f0f34fc5104805813600721b9c19106e613dc1a08f9312d63e5c07f80f11f2e200440283531f0e0b4c33084ef12a619cc3cf87a50dbe1d4c7c88173022a04a4096818d003a08044b680b501361154047840f0e413e4606f8801100a01c40b2801d0402026c7c8872108a611544b685090c7612827c8c40f0986023c23980c11f213e5e400880506a605d40b7807100ee04547c382d30cc213bc4a98673024a04b43cf801d040225b436f809b08aa063439080b5081e023a7c9c10305a6254c309824f052138c60c889ed04e227c4718896b06a63e4c3058f8a9f2b113c05785b71ec53e4e4b584f5064a25c422780af0a42146c35284d512e610942e185a71aa635d43384f91872e1082718c325032227b413889f106a60b647c384ef1c613da621284210abf157c1d54db38e3e1ea24f6c9ed13de0d1c0cc835303223da448481891b16060c6d984e7143a03ec50c89d70bf20b6478a4f8f822a0b1278ac32b1c6335a433949e784e227b416589e71c6206440cc8f1513e23da448483471b6606246c581831432139c50e80df01f6275c7c6c24b1f053c561388f1513de37a278ace310322279c78a824b13de0bc44a24f1585e23c526aec3751aba19d278ace310322279c1ac8f151f0f27bc4b883490d5613e42908d9b0a3a11042d3850b1e7625ca78ac35905963c547c3832b13de25141ba87290e16350c13786710ce6037c2d384e709de25ac22780af0902136c2124f1586560d644f789450bf225ac1ba87271a7e1c4c78a8f538d4a28844b94f1589ea0d647918f1f12da142c09089730c460aa2718c9e7059609c44f688f905e227341258f151ea617cc7c58e3114053e2e1a486ab09f219fa718c24b0bf227f422784f506b2146c718850b13fe28140908f898c460aa4344ce090d113d4e16582f1139a092c78a8f5314063e063558f849ea70b2c17889cd04963c547a989fd1b6613d44af84f31e86037c7c084f509023e1e3288f85889e14827a9c24b1ea613bc7a14f15939a27c478a8db3140627f42778f531f0717e47a14f6b82061202350c50b0d42147278ac34913e2141c78a4f5381be03ac4af8f51868e3daa7a1c3311e8619ca371c7150dc5286e2c281d493df0d1c50d49e784e227bc7a98f5113cd3e062698f67889e146a7a8c3471ea127be13889ed13de286c6f48f6713cd3dfe285851a9efb116406e4f7b83be31327bbc1cf017608f27b3ca1b1ea3064417589529443170c6a94a1b89f63c524f7c9ef11f2066448449f19ea2257c0cc896e93df27c417589ee93e306644f3c2eb13cd1c5e43a8199112509c619d871704e20d9c179837a85f302ac17c49d9854a062c11442f983063dec10f427185f21c5c1388f65143d09c67b38a210676064c2758973030e02ac50d818301be03ec4ec83310bf219cc3d2870d1eee0dec1878363043227c40d8824b04e13dde16582e704de092c4f84f759eda08627b3cf67143e))) (q (ReplayFast.packedGroup 6 0x2b040148ac509b2137c2a68a9b1c822b5444c8a7b094212ec1e283d50ef62ae225dc48f097628ac03d81128977152c0bc817b03da2a446e58041156a29ac7618761097522660bc84d909be0adc09e8e6b0939007e0148ac502f2007c09a8133056e0aec54d854d09be136424e839102f205ec00e872f83521cba00fcac102f205ec53d801f0fb60e3c44c801d03562a6a3edc17909a2137c0bd8ab5134229ac23f8467028a1f6c3eb801c934305e40bb84d109be042c74b8108913300a4562817902f6372c397c1e115211b2e1f083e7156a105c55e401f958200a4562801f153615360f081e7152200dc515401f803e2ae42c584d909be390425083c2803f007c53d8ac50ad60f546d580530e761cfc39986d10a9a28ac0a7806e8a9b00e401a8ab50e5e29aa2a5c54b0a9a2ad40228a90837306e410c402989c605e4268817b134200a400e838f084228fc0bd8179134200a400e89b507fa15542cc839115721004515804d071e2ad456083c900561b2c44c8ab102c601ba44ccac107222ae41c78ab509b2134426f86530c9a2b4423e8ad5093a1194245889880532b044d089b507fa15544ff8a2b00522ae41fd85988e63064443f4029934226d41fe85551db227fc5158a3f03522a4401481ab153626841fe8555140a1cc40ee8ab114322ad42a7865315a1286626884df07fe194c1d58e5f090128160d58a9b00aa15dc0d48a9102f237bc6d58573076629ec56a8489027a0aec0ee8ab093ff06a454881ab03be2a6a4dac17902f639224d0c3fd136a2682365c3e30d9a1b2c3998def1c7e386c568864515a926d62aa89b5089a16624d0cdeb13420ff24dac31b062205ec2bc857f0afa2b3411f8ab9086a26d24d0c3a5007228ac20b8ac1157a262e1f4811287fb0c6c184821f07fa2b2451f89ff156a00e4515804314d62b040ad8045152208340bb84d909be07b40f481df140a2b145588a9b1c8238f42bf8ad5094229ec0ec848f125223544d080eb05c6262a502c03914560114548804309a2137c24081ed03d22b143298ab093ff138c2688397084d27f6302829093af012c0a18e4a936b02f452743fd89c605e4268817b136a2a442128427071e00740d58a9b0a7614cc0f083fd158927360ef8a2a936b0c2418d821f133f05e40bd81c1035214c400e4995831e1f02486c19310551ade24586b70ae524261ca8391093d168e33585a309c918561c78393083d181e30386150a89239620684050afa0f0a469c6c30eb521d626d84d5094114f667f8b77079a3442283c1990fbd114e6388c7707c62cfa138c5011211044e138811308a637a429e850709f621d41a9819511a60c9c7d4890d14421ee436388e506e92426355860b13ad23960568f0706860b6447248f98cc23f9a43ac11308a614f4283844f0a42044c22988f90a7a141c6f484fb089e09c44ca899f1c5e27fc08c80ad1e0e0d0c4e6878901be0c1c19183031b16280c43a88710d4a28141b085a9121227f407b81051fd6146c3db84d309aa1b9c23e8425031a0e9c05a80b70b72023c06389b50b3a007402d8246921313bc2fc81b71bf224224f8c4fb0a39275e1a5867e933f044c2298de9133e0d0c29e8507015a3c1a4cfc11308a614f4283844f0226114c6f4899f1fb2280a4cfc11308a614f42838de909f609c44ca89cd0be616a47f68de69213115425584708e2f1714661469b86c22f0a29ec197033223e2283ca01032a2422229c11304e21a6c22944638a0e3f6a229c4530332267c4f880ad08c6362c50e83270b52390c50c84ef0cea1eac36387a50e1a3e9a23dc0fb0525118e7cf89d684e7360c139445393e21c5c4ca8a011fc6141405681851b16390c07c80ef01f6280c7f0847b13e228040568505030a362c5018fe109d6198407d89cd03120c2c1818e4313fa03e406f8fe302ee16a433a879f0f4a1e9c3d48d3f0e1a1d4c37e87870e96114c2af84630882145425389ed13fe281428686330d3a16ec2f08fb90b1e196a231c421081e111c390851508c63402229ca03140213ac3308d350d6614f41cb847308ea114c22a851313fe34b42868ee88a7b108c2138d0b0882103c7a9851488f7280c27589fd10e2265423d85a9036e1e7c3d48d3f0e9614f421184270882136c26a84130a2a007425389ed13fe28140958fee8a7b15742dc853d0c353f8e19a832d140627342838fe29fe30db4122c6330a1a1a62120c245061e0902721c0fd1c853fbe31984a09fc303ec07e89fd0bf227327cfc3431f3d3ee61658fb88d37044c138869b09ee06442278fef1fc2280a7f7c191089e26543b78fed8f3e34fc7f5c51b0a1627b45024fe98e3e1ea41b9469b84e2044c49a869a9fcf36cc33a4fbf8c7e3efa7efc0b503193da607e847e926b113c27d851b09aa13ec05689350f113d4e231872092d704ac0b9493581f203f47b4469b9f02257c492832706a625c42d4869b0ce219d42f984e712d63ea44a282d91fbd1a6e3cf87a71a7e1e1c7a984410bce16ec51085c712e624d428586a506da1a6a7f2c4fb1ab53f8e07d8fda9fc31aac2904fdf832224944a28973065a3f761a98f909fb70d2c69c4fd9815a362a7ebc34b1b16106c2f74fd5815a06127e2c3670d523f127e9c58903a909be2fc826e9fa3117406e4fcf85e60dfe356837e937f1aa419f84f9137e19fa7e6c33f0d5e) (q (ReplayFast.packedGroup 6 0x21ee0558f9e810702b472140278c6a0b0a001c083004e000a24bc4a7092d203e26484d30fff184c7b547db8c1a19f2318c3411e7e0a3a315c5b70bdd0bee318862a855b157401042ab855a0bec15540ed88d209a4076455387fe398a1cec0310aa60e7239cc05b0b123afa04bc17902f6025a366c3a10819152e02f80bc862f064c4614097835200f400e4047881a044a017cac900470c5c0178a410e7200cc00f8069062e00bc52087390066007c0308561000a0704104854b03860a04032804715ce293c5358a3f14f6020c011814300de1b3436980968e732b140f68a90805f00bc515454b958a07bc55843178aaa1f6c0d48033003e004c18b857b1c8a2b3401787db006628ac2a5801f0ffe01a455c8061086a293a2a5c64d062f0c5c01787db006628ac00f806500ce017c3ff854b159a293c21a8ab8862f0c5c0178a2b0afe1ce43ff43178e7215543ed8033003e00140e18013005e28ac0d4831b06220c5c26f82c30ffe01840ea82430b3a151430285f08fff2a6c0f18ab0806700f401947db805e28ac54881e915621ce632a8ad88d6f2a6c4e68a90893f00ec06342c98b26044a09ac12d02dd00be0178057149e04d40c58a7a8067158410b81c0805f0c44017830906f61364268801f00660b2403f83c50186146c0bb849f15a90b2600f80330fb626d4484817902f60b2400e81ab11321ada164c01f062200bc184837b0722030c03e811315720ebc0bb84d1059238bc24fc49f0e5f06440cc8816893f22343ff42c9901e064443d413582f205ec02c801f0066242416486b7035636e439c801d0722127c1c8805902f2136426f849d0269127e03e8a188593016400f803302f20b2409a813300fe18ec50242c980b2007c01987db136a2262017c4d909be00bc0b382c9093e06ac720873909421cbc03e877b14311cbe2bf82eb03b1127e164849f017e007a24fc2c9005e127c03e8077136a359224fc2c9005e059c24f8909003d127e24f8a770316292a24fca43093e062c53c449f83c2062c54542c9805e01d4089802f02ce01d402b805b00ba0b24002816909a2137c56d899f0e5e157c141848089370f5408942c989b2137c24f831b06220c5c2a5864d048e0b244d0849b13ee295457e8af915e2089c151848f136527de18884d90d3a138c26884df13ee062c53049f7886a296c532848d054626cc2e489f6934329245268a80805f00bc4d0805914f526860178179003e00cc03f89b50186242452e83ff1342299c09a813305762812533c4df09a211fc26c851b150a29f45438a670a26379252ec6b71ba629ea484c2171211293621a8a8e940b136426f83fb093900be01780050066007a3edc17902f62812397c72f0fb6290c2178a971545290e52e81e114991cbe26c84e309a2137c60e872f1531243e1e881128fb72a9c0f08b00805f243c0178a6914861f6c5604a43921e00bc534807f0e7206ac5214a6980ae016c02e86b70a962af45578a4e94870ffc35bc6b71589243e01785610382085c6fe801e805f105c061801f00e6016c02e890f0ac2070c140802e921f0c242688e01121e15542cc86530caa14d433f85b8921f044c5628a9b152a0f2c54b402f8186007c02e805b00e6030420b82cb09a2137c2b082830386121400f8047022a136426f849f14d2068c560825b121e29545708a711486020c017490f921e29bc4ffc3c90225243e2468177028a243c4ff88c8952f2bd40f08a96952b2a540f08aea94d3137c268847f09b2045424f8aa915462a84534890f891a119c0a2890e9a5b0f340894d0b80ca0adc0e94d01800a02f2583c4f3066e19d2573cac507b22ae256dc41700ba267a56ac17902f6044c03c807d003a05dc283c5070ff61eec0cf88128a0f141c568c18f0f95141e0cd8506956b01a476d4aaf886210bc57c4a419536079c562454b8022004c2bc854a8007000c0764a198226267e50c899f07960f845784a1995c22bac1ea8ae6933f267c57a4a058a6214cc00e49ff94822b6c0bf828114dd267e1e48b06932b1ab41c04909806e267a44cc07d0b31223e175812d0c760b0a446c19311051ce60bc817b071e00e400e47378d3e19fa397c42f14951b2e3f1818f102d1a3e0bb89950fd915361e581128a97155418b84df0b3a1514329864d0be112ee2be873689372abc5518435149910264cd819312450ff622681128053160434740218b3a37fa00fc029158a007c558802103de28aa010c029158a007c5588021035207ac54840219582007c1fe8ab106120c441bd802087fb00a45628ac107fa1b2c089402182c205e40bd807d004201e400e402182ee1efc0c887ce803f2b040148ac5147e0ff40bc817702f6007c25d86cb0a962b540108a7b0a9a102473b8169153629ac0bf872f003a0e44407848d157110261fe8029158a2b0425d86cb022605e40bd849b071e0e44204454d947e00a4562801f07fa2b0425d86cb0a962b54010817909b205ec484849b803a00a44468ac4804304fc0bc8167057628ac09e80210912126c55c856b009a1ce4037454b958a05e426c84df02f618742a582eb027a12741c8888e8a971874562817909b2137c0bd8a7b0942123c2a5854d111f0074446c1a903561ade54881e11535153609f838f07222ad455c840900a61adc0b4846714d5152e0bc817b111a223c00e44bb803e) (ReplayFast.packedGroup 6 0x2cb65968b5903ba07a45934b5998b6077c5ac4b2d985a30440f18b2ca09f413c6218c4d03de2cca827d04f1692079459f504f83ce078c63c504d80be018470f4a81868605dc6b78a810641412e02e80cc854f065c3e5415b86ae0a9a0acc15b168e05645dd414397ca2d1c0a18bba82b731dc59f815b1769412600780050221411e090818c9f4f180c7d34ff789fe3fda774cee90f693d361ad832d0cc63d327b6c21f00823db27bcc5c51ef141160d98baca08716a4485504183160a9281fc99f0c8e389c211503d9d1e031a114c18d022a08a281dcdaf02e940e61738382a06f06cc6155035831e235a819c919031e260a818cd750ce940be1258e6ea05b06cc4e9502b83662f62814c129039e0b1254ccbe90c8e2f62547ca99151d409e2aa8d84a04b01940ed4a99822e2a62801d00313c5408e280847e9ffb0d9c7fe4e4d8af23932790c32f09e23c82810c1d314d201940b5501f8aba186a80ec2d312b102c628280f901611f560d987d48e5b1cb45024d4b9a9608b27b0c6131ec1406e3d88fc0a03337e43b7500582423e22371c6e303193b6e1ad8eda9deb038c80244859dea191c71386651e22121280bcef50c8e19f280ac33f1e8f0d8c7a34f4d8b8a07dc7a65013867e3cc22b6c56d0ae2178a058c0b1030940463938d3f1f35403e1958674a01b0d641b089fa9cdf07dc19686b49abf092c1688d5e836f0cc40db462b9a8619c4130c6fb0d6a0984107425d83ee0cd433086fb0d6a09745604249869218aa114c2ff049239bc114500b8c6638e2154c2d105513d263538f489e4b0d5c792426d849609b22f8c3691afd117e22f85f0a01314ec2a085cea00f17e427780e91e8540160748974a0070b344fc4f478d5a3d1a798c4ff1e6140062e185c7138d3ffe12a82c29ffb0cec1c0467b8a0619ea756c1c7047919ee2d886090cf52bd61b58af48bdf140c2f7867f0b5616c47564ffb8afa15127fcc30505853fde305867a9feb34fc7e04d5986c61a9c31a8d589fe7071c05a823c9fdf08f40e382a49f130d6c7c44fed84323fae2b082309fcf073c11e4fe38ab6070a118c037038508b611882fd04593f8631d812d1ca62ad42514fdb8ab60872137c0eb04dd183e307860314b929c62bf8a709f0713cc0758f829fa7191c63d4fcf874e070a7dfc0451d793ee67dc89c905b227a27dcc2cf05a6274a7d3c60f0a8917fe26a84208bf718342818f6a807b00f401d828c86ff0d14177837e8a4b17fc29285fa9f370d545104f99864e083a52ec5cb14b93dee002810a9ed70d1472486829ebf0a44020828e890b13f421384db09093d4e1a18f3e8acb159401b828c9e7f03ec7318f9e95fb2bf44f482d711fd2cf60f28b3c9e530ed420540a1840a02846bb4f1f8ab6155c1494f07874236b2780c55d0b713bde0d681ab047d3ba63c385e28acb0a342b281c09db7188c34646258cd6189276cc45709fa0e8423e4ec38a6a16e2760cd3f1ee13afe75a806504793ade01d803d05253ad6121823d1d4316140ec47378a060d1430687369b9313f46e44e9783922eca73ec45d09c939be0e382be9cc7159477b828c95b717cc56d4e4b8e061ed47e0495386d6254a2b2c28d0aca0a42724c28f0ac22a1a59cc03502152cd60f58c4c964f2cd459381eb167138fe71f8c211ef62d2271fce3f03ce07b46064e4582523e6a70dcb5118ae077c6154275868209d470d4e3f96520784599445b88b618b43028a8a9c5b0f2c5b54e1f849e0afa70dc213064137e63cf8d3f140919be6fc866e9c0328b455981ef158d37ae02c813285330a646f54dfd862a086213cc279064137ae1ab829f044a3ada0b8c0df02e137a662f8b3d03d230526f3cced181205345be4de5849e18d41604dd794363f4c34b4dcb848608f42c28dab80b607626c1ccb3195e17646584d5f822e0aa269acfd31b52074c03284a29497093c0dd8d630cd2292a580c22905fe0a9257ec2df05a623da566cacd13f12be6195867295eb18fc34e4af186520c9c4954a4b849e358c1b4866b14952bae309810305252b9e2c0864095c317346eb413b8d3e18d409d867e95b706c41474ad598863c7463c4acd839227121dbc12b076e128a564c4cb09b6109a562c1af150106ee1a081bb0c220a3a560c5a903ee083a55ec4571c592ae60bc82511abd2abe2cb8aa98c22196a553c06503ad299e27e8a66954714ac7264aa183920b4c6214a9b862a0c1c18d8a78953304844894a97862a0c1c1474a9581e20072547c8f7023227ca545c2530be12a1e147829100820702542c6331cdd2a06128801c8ad316d40dd85970c2215a2527c4fd0742293c23e4a7d847e29c41214a799ade3a841904a77807a3b1a538c06103b129be2068e7d080529a602d81d294cf0e8420f4a6584ea0c82530c4ef0b5219d252ec5cd0a89296e1018ee094ab04540b741078686041a527c4db083d293608184828ad30e8c2b44a4b8a8a292c0e882c0949718bc31c854494930d0c69c4a4386be3d7a520c87b1f3103b601680ec947f100470f4a2b86d63efa50cc33f1f9d014e0298ec083fb06940fe4a0586b63ca23edc3450fb50dce277837293ef0cfc78f49cd87c638fa4dac0591e01041e28081068d4313e435049b39ad2379a4d0c33d030d267e0228eb48ef701a43bd4665808a1992484c50b06d61a62446c6130901)))) (q (q (ReplayFast.packedGroup 6 0x28ec4d28a390bba28d44cf831d0616105c20c821e931f263c1f08ac2931f26941e2898f1472017476889a5131e28e41e2805d006e0e440d48b3103862ab45238b0307b62c22523c1a304b601fc09f8387063a138406080c314be291c047804f003a2a540688a750006119c58449a58352156c4d24b318cd619a41c8906a95972b2c20b8abe9397177456749a58cd619a41c88ffa93270f5451b498f87c62c2246cc3ed15e51dfe1ec81128ddf2c241ec8a368ddb1bb451b8af3079a2ba2376c6ed14620f5c57146ed87920f8c51946eb8dd62ba41ee8afe8dd70f841f38ae4862f0c5c3bf86b9832a063c4b246af8c6e1272322c64507960f54574464595e60f8457146318cd619a40d4838f0ace15122c3c33f0d5d060e19e8182893f00d424f4525868a13e479b448780b200d424345198a3214945b944998932161a2b8c3c5034301440d045479bd2078c0ee8b308a4b33ec1f18d1c8a3314645be83cd1a1114661e483d716d1114e0568422873f1044212420d83ba315a0dac6490c9a320a0d0c57b0b3101466c885590ab6165c326857b0c9206d40288c13210a0f8c1e48b5b166218ec0ee8de916e601a40ec40518c9232dc2ac86491922068410685a9036a36442ac855b0b2e151c32686450af619241ed83c919c6114c31d8dab18c21bb460a8e6700ba030c76e8e7918662e0c5c68bdb00a230fc015829d044e15c41cf86ef0399114e1e485470ef230d46788d22841b36442ac85550ab619342bd86491a1a30f41e4805b03b2348431d8778836b36442ac864d0c9233b466a83e316ba3644324864d19da156466a83c90b2e15ec66e41a18c9a192464181a1211a364463785590aaa156c32686450c9232dc0da899d0c62275416789eb0c76283c25484ad1416420450941b58ab615646c8864918de42340d08cb708a606d410689d503660b3c60c89eb079218ec3bc8c1a836b15642ad8645165242440da445383d20f8c60c420d8c9a19142ad9061152e0a4c0d0908d1b2231bc2ac8597006a083403f8aeb141612cc28c8a12841b015c02e805900b608f470f89bb13d6072462383c9188906868468d910ab61934324820d0342320c16c82d305be263c4c988d915d618ec4d289a9095232da0d0cd910ab215542ad864d0c92087435c81a10186114a0d0c5550c8a156c3268631041a42346c885590a8e192416c82d305be272c31d89e11856332c6488cb703d211941e481a1095a2d4429286ea8d73324465b83db1959068601881a08a4b370c3c684b90a4a12243bc8d22841b156c3249093185606d66c885590aaa156c2a3864d0c8a19240da8cb1191a31ec84483c903ba2d2c64c8c4f210e1de20dac1b5036608345c48b870d7232441ed8cb68d7332a435c8c869713114c0f48b41169e1ae61cf86b90a492e1e5c480c3170d2e261cf87350f1a14940618b88986730cc6208465186d424e2ac86450c9232dc6658465192142465a08465169d423e63f846518e14236324867aa1171b6c0c04c358ab2156c61b8c33186a0f8c3bc8b3099bb0efc66e477b86060c14733877b057d2cde0ee8b369a072d041e48b4298bb06cc16e8c169827340c5b44b5b96b62cc40ee8b5c96b737a45b4877b07922dca59dc4db099a11f2597cc13165e2d6c0ee8b3a982731740f481e31825317661781df18b942260f48c2298df192432683828ddb00c40ee908918de1bb42328dc5073d42260d081dd04ca31ba630cc3518c2077466e4d918b2e044a698c4fd08f933c6018846504ca33c2681cc3303d23352671cc1d1a0634c4671803108ca33c66c8839e99c73074698826519c531b602d81d6987b33c461e81dd18d9421e31d8e54a10b33b461b81e916f93dee0078f7aa10712cc089508189ea420228cc6490aaa156422784f71bee1462840c47d09a6147261acc35079230ca4d9c3250b5226ca357c6af0cfd41fe27a8d469f971ab47e550638c1a418a83ec2cd06e9404e3569012a0f70db434b507983663072770c5ab1dc1383633181f71c1a3f027cec3730bf23e7283bc0611b9d411e1b0818c9de707540e9852b1de506fe0de81bf000a14ac0ec4de585ca37927b4c5011ed1117e1ac90468637096422f4309863600bc2d38309043d23e619588f89e970d6c7a542f9868e0be270bc05f1c2d1efe0c981970f7d41d65b183dd16f141ce19a8672854f06641535071825a3942608c19918212bae1788aea985b03c4616506f968231140f18c70a0db019470b506b8b161512834ca0b094e283a833cdb9093941963948374a0af41545b1905716f1418e1a28682968b2d1463a5061861a0c0c147421b8352086a82fce3f04fa2b1c51681e7153d414e0309052a0bb0ce4702505b88b204f282cc3e519f9415682a8d05079a345a10dc1ad0435415e1e58b6ca0ab0f641f28cf4985b117461650539f863a8c76f4b45968a078c62445578aae156c14750518ab20eaa344c4eb09d2282a157c35b0d120aba6cbcd970ce5181e1a286070d053b2e054801c9d37093c1b582be98b7158477e4c2d84a23b2a608c1930ff5303e078813c96b313ac27684e912ed2cb6181869c9657343c69283d916e90c5e0cc8197062d2a5601a8a9500fd29961948327065624b213ec27d14c92c9e333824f1d3507b65968b59165607840f68b2696b32cb40f781e5164d2cae59581e7181d) (q (ReplayFast.packedGroup 6 0x3b3c75e4409915e10240c8892a91b3003404e8eca8f3300340528798916b2e9c58a81411639127e006849f003a02640844097801a025c00f48af8326066449148838326065c45d486985c63b521e4cfa50f6d00361e4800c8c8b1124309c6451f810f962858694871f3e1c3b9400d871e0f94309800c90af1ab47ae48438d5a0922170c36305c120be1b28d7e8fc702ac10c47db8d5a1f6a170c2e11dbd1efe63d908916951e063c084f98fc6077459a43cb86be38321c8c3670d2d0e3e1c7844d07950e3e1c8838f079613e41f2800d1b2a1efa40bc0af08411f8e62181e118f11f3e253851486fb0ce41be478ba0623dc23c1c6a31b411d1619e8e050caa3cba397c33d06f5184e0cb81990f9d17861b3863505d20b0c1828f4887930f243c181128a7f0d9c29f43d987b22d8229fc6a71f6114e634f82488a630ebc21b40138e8a1452006c013110600346ca8816872b184c526439386861bda0e2c787088a164c2f540138e5e004c7ec872e803706cc60b40138a7e14c41c9838f0a0a02b421380b30b7100360be83950a72006c009800d0bc21e2c42181c505e60ba408481d71d2e21a20e2c383038a1ab445741c58bc21f8c298800d038a20bc33688570a7e23623f1c0af07061e2c42186a7116a171475d85a7160e35d47b8478b8f160e0c179818f0fc51e2e298800d0bc2070c42b853f0f161ab417488af1d0620bc46cc5b9113b06cc2d48c228f1714c400685e1038621a42f08857059e092c0be8395003600341c786ad115e13cc7c18f43113a17cc3c582f30212120a3c5c5310a7e22bc741882f0b7206cc2d48c2e8bc33ce435388b50a7214fc2f082ef0672004c702884303ae17442e28eed18a2072443445e182fa17821cac8d9072a037c3c587e3113a03a4758885691b31e2c2f0439581be0e3c1ca902286fb0b841be48938a0a3f52013c24f06d6009a3c5c3c911261e0e1c7839100fa1bbe22684048ddb0cc46b483728dd701f40ba46cb86d63792322cdd90a290f961f286ab0c8a14821f2c3e50c8b0f24228811287cb14fc2988393071e13dc1f28421015e16e2318c5090939133e2678c948797044c1e4c3cb0c620f541e483c50a7214c41c78599191518c61e48391071e32121e4c3cb07920f841e285390a620e442cc8c968bc31efc36543cb87220e3c2f08c95195e0f2c6444615886a2e6a2f0c3c50a7214c42cc43cd99120f3464a45a1a0aa0f5c1f683e319ed161e1e483d516c915ee1f08b6e87cb13dc30a41a787ca38b20d2c1a5034e1ad22a4c7870bc113e603e840489bb0ce41c044cf996a12445f242b3856639c2252c59d0b42090a189c3350b5213ac33a4057994607ac63a404f89f2161a001c04f00ae133c00186310b02272a001c3130006015c2c78783099d0c4e001831309ba133a18cc3f51c6d000e02b84cf0ace0e3c3358669000637fc4e5400380ae272c56184cf0ace18c42c080570b1e000c2bd8a6d1de2159432d4003899e159c18984a50c62160402b8fbf04b6000c2a483188af70c4c02b846915a61526141857a86332b4c2a48abb153e2b5c0d1c0550bda15cc3c585fc80af0c4c267805707fe2b1a02bc313134a133c7df80451dd6191455d8319020601fc02b86eb03450c6618583190c260a42322c4cf1dd60c4c26ec56709ba0a0c3774313862619144d28aba8c8b0c4c55d84cf0c62160c4e543138cd6133c1c786690ace0c4c6ff86310afe272c3764313945a133c3188fbf062615e4322488d815e267a0d1c42f03451e0e6e68fbe8ddf1594732431380d60c7418f831320be3802376c42d1621013e0278abe899f013c26746eb8cd60c7418986670b9e17542c2823c8c8b10b4567457b953e0794559456580823b8a027c44d009d13862e180d18bd23b043c1404f8226000e02784e10c6215ec2bf8fbf078a3bac00186eb09ae0c4c18c84dd01a23b9408182c1093a15943228a3d07ae2c32322c645146e28bc514848b02c20a7c47a464587ae2b7c0f18aaa8acb28cc55281e315b9138600186eb0dd9133e27084cf084200cc20f40d1899e1374446404f809e000c3758a3915ee0f5c377404f8dd6000c02789931465013e1ec88d880071bac001804f06260c7402b805b047a199c2ea80d115de295c2188afa81a30c4c18e823d0cce17540688a59034710b453140d18cce175421a842f1609013e001805700b21bac18e830b0186013c06883d507962a240d1899f082e087a0d1c18b14a50346375800300ae0164061804f063a0c2c0688a8d1dfe087c20b8a7f07922a22068c18b14a1013e52b818b1505000e37583c500060e3c29885390c8a16645848af707922bb2001c31d09c2000c4c780c30182023a001c037078a01fc09f86eb063a0c2c189831909ba06a400e80d1131e030c0608a3504b62a5406e8167024a159475a821f2042105c5618a31154a291452b8ae314e6068c027838708ce000a518c3c9156d263e1e2803700fe1bac26784dd131e3efc3ff8eea931f263c5188af3078e2bfa518c3db07922bba4c7cae315ca0f3c57446eb878a263c518803700ba01fc1c8831d09c206a437580c30182023c00e8a35185a38da51ac31d061606f40e18561043d1bae4d286eb134a18c42c189cb157d263e4c789a5934a2b1a4c7c98f07d60fb455b86310b062c2c2ec8aca9463263c51886310b06) (ReplayFast.packedGroup 6 0x1ec4131834d049639bc7ae86b7832e1f0233fc263079613ac271836506ce19fc419882310420cc47e087b11a8619d46ca819310a119fe2a0853309c616e429d82631c0e0f2c1b283670cfe217441b8abf0e2d19fe131836506c60d9c1a6867f066a1984436884704960c4c347c1f71be919fe2a085330b7214ec1318e0706ca0d8c33f890d0e2e20e233fcfb506250f2e27187e504c60d941b18367105622c4432883f10a622ac12583310795138e2f9826306061ab4281867e89a31b9c0c6426384c60c2c1c084d104c6137e32a841e89a3098c185837a883f06ac0d48ac71526078454f437985de0dea131c1ad035e098c19f832109a22a0401742639626098c19c833d06f22b74589826306f23d72131c68f16261adc13185a70a66002c0d68011035e0c841c084df09a205dc271801f0186107c1778b1d0ca229ac03e8e65075529ae0bb8b1d002200641748133157629ac0a08a7a8d1f2c4c0d681af160a0bb419c868f06412c1658981ad035e2c24190838102ee1ac41798b04963b002c00c816902112c261bc833d16112b763f28adc96271adc1bd833d16262c541c1853b0a661ac444c8b04962b06ac0d4878096270dec131833d070616a440c86b1032622aa486c5a910d51ade35b890c95f72bec594490d835606a470d46b784c606ac0d681af0352243435b8320921b0de419e8339035606bc0d487810fca19241608b13121a1fb2589c5a9035221644358b0b83660b3c60b4263805e35bc1318b0b06f22c462a08533035606a42dc8b2e96173d745854b0d984e314c0ef8b4e96170ce43f28339067a2b72131c02f1ade0cf419c826306f22c263f28f5d15bb2c2456e87f496132c140d49036960b1fb4415819d0f812c0e2a085330b2616e465c4aff835230aa56ecadd10a52bbe32482c084c7098c2a085330b7231ea131c1ab03521e041c185410a7614cc2dc864f1132002c00c810915de06a40aa87c504c6099c61d4aef83522f4457781610f892bee0f18c0c95ef305c59f81df18852bbe5e58bd704ca2ec210dc8ab0b5220aa011c1ad035e0cec10d802306412b760ce87c48e6330443988812959714ec299859891133044409415982b2055c0af81611629050e444814293e322245d388b502922c8a444c15702be052c58947e583da1f5e3588f848fa311446f04543815e08620f6c1ed032a150c27d8f810a8214cc0d4884d110a27bc41385b90b523ea444490090b8606cc61c454383da063c56541ed83da1f2c4f886a50fd22b741aa81ed1f021f943e285410a66002c00c8543035213ec4f787c10b722aec3e8861b021e1f5c2fc86ed1e362f5a3e8cf3b0882111428d87d109aa299a4f8c1ed1f021f9457789ef0f8227c428587e90a422bce2208f3a95df07b456ec1910f75146628c811292130d548088f8a90e313dc7b147af835606bc3d74851903216a43f641ed90a214ec00881ed05e6242443884510a42195420584f71c5e0f0a438c85103da0bcc29d853310e1242629d853300fa21c62cc88710b263d9c227890910e107b629d8533035606a40f6807d15b9242644490090b86111469541ed8a7614cc0d58011003206bc0d4817302ea07b408a859908a214846f086a50c9222244848e2f027a27b41b082c10f6e0da43738f5b107524260058019121121464288f8110b20c941a982d915de13ec0c8881895df3ea47c888b6921313d427d8110914314ec29981ab03521e0460b8c430b32077c03e8b3e90a322840c889090a76004457984fb13de0b6442e8aef10461ed42d485c31e761e1c22084450bc638bc428858f078601f42054af385b21fd2484c6a5121229fc3fa82cd0fed22860c883531ece228228fc50b0a3d228619583750e4e34fc57786ed1f36207404188a095df3e6c42e4aed8a123582574c4f51f512b961658e188553188c1544ae3875e044a56fc2cf05b2218256ec5990f012b5e0968e5295a71edc5104acf8c16351a565c1950ff52b160d581a903d92b0e286900a957f16a442c4abb8b521f92154c24b0551185e30b8ecc956f15f47344aad8486008411e4aab8b0e2d7a552c66109de1c7254dc3af08792a561038ee0951b11bc06f8a4895131a9453f41b784c206da541c50b0d520d9c34c4a818b4e3f2a53fc4fb1e9d0a862288520842b0adc534421384260854190429d8a161752043c2a1053a315203dcbed053e2f7203ac07b00ea007201dc0870076003253cc99f18b6108a484c635121129d62bc8d6494e7018c1de459d8b3a160c2a24a6d88aa125228fc4f7089e147a4cac33f1329298e092812911b100360068d488c0f00343034a5f801a2b1252ec00d207529660068a8094af00347d345ef801a17ba529c00d14b9183e006860e94a3003453c4a4d801a2a6a525c00d14950bee00682fa8043003401042ad801a0ab2523c00d1b5d29160068db0900b00344024a41801a2902100c00d040115160068544803b003400e46958a1a18cc34a4a3d885a10c45cb4a3b88aa28e62778f9c946f3a8c16181d2946b3fd43cf4a339aea1a1a518c3e1022528be1f18112945b193c1474a298aaa16e24e5c57f1b55013602683d71d11270e1eb8112934b220c81a892a9327000c549498f87ba044a47ac0311d5522be2e385c3138500f6006836903fe093c6b18ab902f60c2401e801d209a3f9a022c045133e))) (q (q (ReplayFast.packedGroup 6 0x6ac0d481a30f0200640d78a2c80470c0c185802306ee0d144428341104e06ac0d481a30f0200640d786490c9e0b04149886109be16a458844df8356068c0b2807a86ef0c0c1858023035606a40d18781003214cc0d681af0c920b043e28861107e01f4730823f1886072441d421b95de1f120d1c2f10346083600c84df06ed068e00c8655041a213400c8651043606ac0d48e3f0346059c35e82690c960bac6068bd918520a8c43046bd835606a46138c5303c232f21bbc01906ee008a10dc019035606a40b4821a841b00640d581a9041a086e32a8e3e841b006410686550fca0dc4398807d1b1a086c5818112841b05a423183710fd1068e0d581a9175a2ecc0f08bbc80330064076c7fb033900b600581ad0022005c333836d14b1006610686bd005a14ec29981ab001600640d481a30fea386c07686530b320ffc084810f0a023cf20d1c20d005a0bac0d142858f8e0a1443046bd841a1af43f280ed00591af6106853b00220f0c01681ab03521af471f816904c51af6016853b0a6606ac0d486530c9a16646158c571c36068c64f8ccb199a32dc1e2857707fe0a5c24588f51921153e0d581a91836311c0ee8c72850b0b5c3e541a3835606a470d80ed02d20bd2076c28504b60b2c0d58011035230ac62b87f51c3606d466585511cbe0ffc1fd8ccd196e0f146488c9f08ca068a069c653184d00b60d5800b002206a45e38c2b0fea083470d802d0ca619346658ccd196e09a423485510bda17f43c8878f0d7a37142a7807f1d9204fc5f780d301d9153e1e283ff0a9e3242153c44d019d098e3f682a704c514962d4852486970d2c4034525888e13ac6a241ed8a4a1f947f281ec8fdb0a9c43f45478a8e317c61881df16b9086e10d88511056064c4138d950fd9214610d85a910b2064c4428d9510a121660cc88aa9057066441547c785a60b7c3e3484b89d63d541b9484784961ad2422c0b508bd20fe0d581a915ed20e652b8501148a351a341ce5520cd197e28186828c5f0fcc77340d7806a121c00e80d70941159e2b3856484af18bc12b82c28ae319642b8865e82730024002813885630adc15880dc906f05e4402830880af015c60e46998a1a18cc34f836d0d3120ce03e817285f321ec17c4587894e29b2109c00304250f761eb8586834f0f740d3473980061ce2418c2eb15ad209627f8ace804f0b94013431d861e0c72118c55b04610fe62d78a5a85330fe473d4261865a0982113c2270531208e1ab8f7884df0cdc1374275800609d2410c335158120761728a4a84fb000c13e481985e23d82409c3591abd202e1748d58863b0c7452648078d3e3cc2400c3670d4e091222cc45908fd0e56575899f07291fee19d87f686430db419047e3868e1f8a3fbc1ad0352150a3f8c24b200911c63f8819108e11fd60d58aff18ae078466047f195a21fea3f4c5250e61008e011819c8fbf18346b547c595be2134169884a8a4b14943f247c185d63f823ddcee91ee11ebe2fb85f50a511e860fb85c70f421dba3bec44f10e107b60c881ed08e306543dd41ed8efa11c43fb881903da0b4c0da41ed8f5e07b440384ef069e14cc0058ac500fa20041d5859305a6334c78a846519c91ebe0f6880705e21f143fa477d8efa07b60d48aeb06e207b43e0477d8efa206423887f7100e13bc2f9834f0f5e3c523bec819100e11c43fb877d0f8a1fd417886588f8b0d3c3e1c2cd0dd91df640c880708e21fdc1a7877d05960bc437687f48efb1df41b887c303da1aca3e1c8190efa207440384ef035e06a4147834110a23e54807477d9032201c1b8877d0be617e43fa82f10cb21a94444477d9032201c27784710fee206419586730f561b1c3be47af88e20b4c3fb477d869e0b4c1ba447190320cac1b881a906a6066440981ed08e22bac3be880688e306ac1758ad7101606bc0d481ed06821b2c575828d051e207440380df0be613bc22a86730f3e1e9436f8d3f0ea61a1c238861d091e1ebc0c680b70fe11df640c84ef0efa1f060cc88128efb06ac175837103da1b2c40e877d0f3e34fc343861d0f5e3f043f8477d903221448074717921a209235bcbef054633321e5c24b200d098e0ca87de810f089c612407b84c6021c03d8bde810f0a8c0438c4284c732040438bec833b098c0ce8303035606bc0d482ef051e1df43c0420d835606a4615820d19050676131836506ce1f0c0ce88330f8220820cec7c304c60d941b3819d0d6e21720cec3cb066a1f0c3f2819d04c60d943e28837107e092c0d982cf1f761c5a3e2c7c30f83072413181ab18ae0ddc0ce826306ca0d9c2a0853b0ba21f023e1c19d04c60d8c0d581a9104a212c0d98c2b184e0ddc32787808f832c542e28cc90c9e331a38bc4eb20e50f2e131836506c60d9c1e5885d106621b435bc847035606a40e481b318190f2e13183650796211442b83650f86065c7c0883e8797406c33183ca8cff1724271c0b71a810f2e1318363069a1f9433f83cb1eba1ab4418902f10d50f2e1e5902f09c519fe3f2885910a61ab438b44e38d6e20aa1e5c865032e1f1a0cec26306ca0d8c1b384e3033a20c445b885910d63d34422419d8796098c1b3867f033a3d740cb87e8833b19fc1e58263033a3d741b281970f8506767e0867f0796067438bcf5d032e1f120cec66104c60d8c38b8f5d0f8e36540ce87f68e2f) (ReplayFast.packedGroup 6 0x229c69785bb0a92147c1c6838907162a943a38436809f181c3a1855d009e0fbc08c87ea87df05c430387430aba013c090886f06c6045428f84f10a9e0b9c7818fcd060a22e41f782c2809f147c2788171070e0e341c484950e621d5c33087511172013c236455d8a3e13c40b88461070e0e341c489bf1506187424986a90eae19843a8855d0fce11bc7e280eb10b51d0e28f85170d4312a408945ef9a5e1a84541454f8d6205c22a4c1710d6215221f7c6610c3a1aa20b8c5ef0a9e1f343a783ef15da21e47b3888b0cc6147c28b887309520e1c1c68389071614843ad871d0f9615cc3a181708eb7147c2f784f109de1ff47eb88868e9f17bc28b844510e50fbe2f78f6711162bb443c86630a9e1f3428f851710e612a41c6838b0d56221c2778aa50f321f2c354878f0f62213c08a861d10c63f04434883c82e30454090874f07de218c237806b05d605c2350c5bb0c3a1e5a2a7c5ef15da21e42a787fd0a3e13c407283870a2e21cc254838d08de1d3c1c586a1110e198439046a18bde2bb443c854f0ffa147c27880e5070e145c43984a9071a11bc3a785730d42222a2b9c38d0716198c390454f8a3e2bb42f788790a2e21cc2548387071a05f43ad854f0eae1d4423784ef0ae6221a2a7caed0bde21e428f851710e612a42a7475b89f6147c2f780df01d22924427451f8a3e17bc303888b15d221da28fc6070eb6147c3e3881f0fca3d943f547e58a2e225c57688a90962404c45c866109e6046439847c78a163c9a3cbc38d07120e2c21b88d309251aa61c683890f2d147e30388a30d52147a3adc6070f8e1d6c7e388a28eb71ac44d0833d0a2e0e241c58a7f0a421fac44b84410962153c3ad86c3087202dc79788488f8f181c5768fc71151181e30385ef0a2e1f1c43946078d62148422083890716181a3e9c6c30f6a27b23e5c6630e611f1e1c4838b088a181a3e2c44502251cc61c683890e61183e0168017075211fa2f7c5170bde24d47b3844f0a421aac28b87cb0c1e1f14401460f86aa1f1c279860e8f97064440f45ef832a17ba3e3c7c5112917be22784f70a2e1f4c7bf84450bde1faa3e2c4450bdf0e241c585ee8f330e1c1c683730bf237ea3cbc53b1ddd1e4676b846e8f1f198c1c6838b1e6a2812307c663071a0e2c3074749849e0b8c51547318a761d5c24a471788a21e4a28bc2a10d56145a2f7c5ef1f35181e4f685ef8b861d2228bc2a10a2e17bc3588195110d17be35885170d4a06540c787fd111613ec228851b09aa17bc1c6838b154a1e3c43b45ef8f6227b228bc44b1bc21c5c28b85d10a1619841c6838b0f9a222c1b08a210f622a9429d887709e6181a28bc5170541174627b8db48a2f06443528717071a0e2c28b881f13de20d42d488f909de17ba28bc1910e2e0e341c587310ba21ef426a85171f361ec455287d90f1f02b4340473187120e2c2e18f9b0f6a1b0c21f845100fa1d922f7c7eb103e17bc45147178fce1c5c28588b908a201f43988765816a0332398c9ed0f6a1b0c1c4838b0b8610fa35ec663071a0e2c35e4717871a0e2c39884510a421c5c44383530d4a22e4331860e8e63139c6da463f8c7e128a38bc38d07161aa438b45d1832217443de47179172198c35ec3610c1f1c7c5694607889638ac1d08de109a63da43fe45ef81fa38ac2698f068ba313ec6da459d8106207a2b9cfd90ff915760ca8751070e0e3429d8661113e221c237818f01be3cac40d44c79e66131a2a7c38d0712046424a404f8be6013a2a4c4410a41151619c8e028a8333bc5bf81e318d514ee1c5838d0e3914ce02e83fb1cbd141e193837489bf2d440f18c56827304e4764449f891e122c5f8447180823f8a20fc4ef07cb0b3c7c6439d8a921e9a1c8c6a707210dde35283e486df1d943cb430b8b2a044a17dcbf117f6122c5fa428f8aba167c00c400b801620e206bc00b01ad0a1600588368077002c01d4075801601d2131c00b14c5086e005859c807b002c01e421380161e62106c00b093d07b600588d8801b002c00641af8016181a0d6c00b14b906ae00585ee8353002c52941a38016183a0cec00b103903b600582fa805b002c52340238016291200ec00b100900660058544802f002c00e401184260702005c011001603b417287e4802303b4106802304c5002e00c80ed00460834005802d033a0dbc3528262801700640768023041a195420f82f5001606b4008801714b211c20cecef7060603b410680230dee11c2016c19d201203b4011820d05ea00b4238419d8022008c005801901da083432a841f05ea150429d81ad002e1744352869314b2141a076c1a3004606ac0d7819d058207b40768284833b06ac0d487810032193c01190610fca098c18187f7033907b60d581a90f02006432781a30046002c008883f18ee305c6218c8100fe0ffc1fd908f078a31c42a7839d00aa38ec2b941a3835606a43c086490031008e00c81ab035e06a40d1878103da0c0c57781a9034606ac3c0854103da0a3c10d8345068228a4185807d165e008c16987168617068c0d581a915961e02147c1a31141086e0f6830300460dc40d581a903461e0400c81af043507b600c8023035606a40d18781035e22840f6864f05b20a3c0cc8852804703b401181ab0352068c3c080190a7614cc426864f113206ac0d4883f161a099457d40238046)) (q (ReplayFast.packedGroup 6 0x16ba051c5490146005a101c203043d0c8633381ff06411d3e259884a8c8741c46dd88308b6b132c76945af8b6a16bc00c45498e9e005a29ec5490a810f66321864b052109e60018278834f14f40d383d919e51d5e100808e8ea316542cb80188c5b33b45fe814f16b916b631685ac874f0e9c698474f840235da3a3c12d10d11af609586bc8e870eb4251473183920a9238fc45709fa1ffa35ec127002d1aee00b807512d50f2e16883ca8d533f042e28d4a821f003c002810e8d47112c1d084048c0f03b483d432986520c944a445b38b8e38722d6c5b30b5a00622fec52f1c9d17be1258f828b3b0bcc74142119c4208422b9cd7506e515764ab82cf129115260f78b3c8a7f24e40e489568a3f17f43c6851e8a77037400b40138a52004c3d7452980261aea292c0130ed1148e00985288a3f004c3b54517866a2982130cd430cc209846f84511866a1492280c6a71ee5131e1b386a7118912be1aa82aa88df0d9c3c144398d4e3d721c6c5f913650e2e177905c87131c4c37f834f03922c021c3c3a511c9013e03e8dc08027004c0c9804e855b0ab4162422f8c6e196204fc6370c5a0062027c04f0712013c04f889b0872013c1c388b30cc6004c1c6838b09e608bc38f879f0f6e3ecc3b78867105a11b619d8f568873404c456409f8026013c04f846c845f013c1c385731165027e009804f0872215407584f1070e22cc04f85f9115a1ab41174439809e0bcc00984f1070e22cc331838d07160ce438f87b71c0a10e2236c18f0fc10fbe03e83a1089a10321c3c04f070e0e26440819100250e1e353822f8026013c0c78f5d0fc1061e2e3835d045d027e1c3838d0ae63bea009c04f030e2054009838d07160e2444d83ef115a1984277846d114a12a425588910fc21c843cf846f11661e3c1b9886710aa0bac127834301f63e7c0b781751cc6049404f807488df013c0c388150712226c009846d114a12ac3f0853f11020e2c1c683ef115a13bc33087210f3e0dcc80788550b5203ec7a8882c88db013c0c3846d0fc211bc4598801032a2202237c187009e0e2444d83ef115a13bc35e446d809e061c1c4889b07de22b42778661071a0e2c2368fe910a911b6027818708c6205221ccfc110810fbe0c3804f1fb220521c4c389030e013c449881487130e240278187015a20521c4c04f030e205428083891b2622021c4c187009e205407e8516855740442834187830e14440094187830e0aac1c4874707de207c21c81990ff910e60c38367071a0e2c38e86610f06206a1f7c6630a750aae0c385bb0b86171c40f87f303321ff4155881b0cc2111c0c3838d07161c7438f87470f5210e418980b50a461fba155c18703321ff43518f44830f061c7ec8d950ab9067e1d0844d167610820c3c013030e067c25384af1b2a02b40cc88771c861f320cfcd95033221e20c3c19f09d619841c6838b0556061c55e83230be636cc33942ab833e004c1f782aa88c703ec6168f9f042604ac038816c87df12cc089807d1b2a0fbc07d8c2d1f3e05b4095821287df13ac330838d07161c843cf83730332213a155c1990a91067e0cb8d950a3d004e263801305560fbc0cb88930cc6037c6ca846d033e118a236c0fd0a3d118e0cc887687df11b400982ab098e11bc2ce866308c6037c0cb83ef20261f622cec46d0556065c3f3446f855615747ec84c688db11b400982ab098e11bc07e80df0cc60fbc2a4cd9510ed11be23188870a0a3a2a236c1990557131c02782ab0fc2013c7ec846d11590aae02782aa833f0e341c584ef1dae0e1c1c684ef08dd004e2638013009e3f640cf85490b3a17bc4528801110117be2f788790a7e065c3ee45ef900213ac330838d07161c843cf83131b1a20a22cec8a71002221a2a4c549009e066445645498332013c2368517832a1f82236c04f010615220cfc04f1166131c7ec88b908da16746ca87eb033e222a236c505009e22cc2758387071a228c23685f910be145c3d28753151911b6451804f116613ac1c3838d08da1d4c3d28517809e22cc1898d8d1069131e26383610bde131a1c4c3890716145a2f7c04f102a0e241c585c31aa61ed43618517888e10da263c013101a207c2f788010ff910e61c4838b0871004e26386070ffa145c0098731103e198c3e586a905e60454090861d0ff20d8c161830513cd1cc626386070ffa0d9c28b80130e62045409087f905ce27dc40d86610d52187416183050d4e3c0a398c4c70c0e1ff428b87310cc2206c3518b0e8c0f131c2f74517898e145c3fe85ef809e066440a4517898e013c40a84e90a2e20222a7c1250252084a263c013009e14140418d95015a356c6c5854f115a226c26388548a9f153c2aec199110d153e0cc8877098e213a2a4c89b098e3acc42a44c78cc20e1c1c6838b09de17e426343ef870e0e341c584e90f21004e02783ef0fc21ef400984eb0a91004e00985499fb21f9a28fc1990f99004e00987c90cc20e341c4851f02421252009c0130fd6013c3f081990f9a0cf47a4451f871a0e2c3ac4013809e1f841c4838b0b86111c009843687df065c1f7451789d6404c40d43ef809e2054155c1951b2a22020b8c1c90555013e1f7804f0c0e05c428b8d95103d145e28b85490bde05c228bc04f0c0e153c28f851707de12a444b8a7f1005013e02783ef95da05c430388a9137e) (ReplayFast.packedGroup 6 0x23da068c8eb031e252a049d01500d701ac3f6850302761cdc50a90630b8616c42d585a70e6e28541b085030f761eb42c785930882280403e840b05e21834303865b02e605d404f8067181d01ae156813b0fda1dac50a80d10b86274c4f4824b1fb225944cd8fb900d628243058093141a3b644168a0081270d8409086231c163b6a035c1b304960d84331833310fa03ac13587090e1e1c4436f8d3f0e361bd43c386c50d1a07ec0fc8f210c42187c0488093041601ac05a818d023e0474151852903e21644291406b8c0228042c981f30bca01ac22080c681a328542e182eb142a0d8428181351ee21edc37380d1016a02e405d818d005a2952068cf710f6a1e1c12b8263025204943008a010b2603442f184410b4e086a12bc16f02e603cc0808071002e081412b413585d60da47ec840f141a223c723813504aa01dc088440f9fb2259450484f1142a198c2818455084e02d405c80bb0fe604541318125208e005c37086e50e3a1b0c20784ff140211341d284208fe70bac7b887b50d8613fc4198a00884f140c7ec89651412115424484f11336274c0d986631ee21ec436d871d1e42103c04884270c0211044294427884e40f23b5c1ab055b04ec4dc82ad142a17144cd81f70fe510fe1758e46855b04ec4dc835d133607dc4e98fd912ca0ccc3b589e904960ab42e380b7141a387477c8705098a1b9c392843f031a21261d681150c66128a3b5c76b027626e41ae899b0fda28342e380b71c3a1c143738725031a045427f8a0100fa201e17581728fdb04ec47f86b99fb21ae23acc9c7039227ea34cc44d084519ee2268a4e8ccb31e47858c168caf3bd4822413b82763f64323c371081118661dd8c72840f081c6c0460785ca181a213c6650c8e109a300c07d089a031a27fc44515350bde22683a111c903b634f867b100e182c7fb83050606376c2d580ed00321a5c2bc86568437108c21283a90826005a09dc3711fb22bc41a9813b0436064418b898305ee3e6c3dc86c706ea21241a284ff0c1a186480e42f79fb206444c18371062e140c4bd860105e2181c4ac82d305ed181e306824f1ed518064f6884d0f71086e09d8fd90322260c3fa893a82773f6409d86990435134676c8758843706441a9893b016e24ec34f86330fda19ec72c82450b760c0c70e821b0e0a0454268413b9fb206444bd813b12b218040d5893a8c030d4c156c0b70b8e117c7de8e1c827706ac7ec819106e20c5c1a9893b06d6140c34f86351ba20bac2dd80b71c3a1c14373818d022a3fe409d406f878a01ba0d5c36d0d3e19ec15681ab060a18040d48a950031180634f86011bb50ab629a85cd0c0d095e079802d03da35da09dc36b0d3e18d409d82571ba20ab46cd41af8b6206ba42fc31504a62ab242ec1ff05f1216e16c86ec90b30cac166826120c921567cb8fc090a703442c98a0085ef401417b872d86aa1cb2428c2d31fb908be1a4822e88e311c40ba484f81be422a07ece4301fa153c0b7438987120b4c3938df2909b1b1c424c35303223e4c4a548418322260241fc071002d20f67888e5b02e914f60c88982845f08bc29e483b80fa175a10dc4a30b6a086c6cd483981e203fc00b4837866e1e2a41ac331066e22fa416c4450b260342415c5c50f1517ae16485ea905304dc5f7480d89ea12021ddc80d0775209e1a18a4901ea084c0c4481f99fe34941f18b76852b370414a904a901b29cc406481d813e128a40dd0570b422aaa40ac8c311f603ac471480d8b0636ec120440d881a15f420247db8662211a1bbc63306ed18de31b87da8e630d5c398480986763d623fdc32503663e6417f826a8e630b5c398433d867a3d5a162c9b505890c7e0ce831f0ff520160d9820e9007241446847e39c621dca082c1ff0fc503de08280f70ffb02e405d80168ff70b9401e47f98e961c123fbc5c70a211fd60fb85c50fe702dc70a47ef832622fa3f0c1b312151e460c988cc8f1b07246334183867a02ac3f18f6d030505c616b81708b0b16145534637861a39222a2c78d0e8d131e31b879087130b4c1c4419f89fa067a09cc167027100462b08010850f1f8469a4279850e09e21adc3630a89046e1ad811a85530ce4263427d9d0607fc1b28309067609f2113c663044d046e08d82a8807b0d0401e47ed8d3e1a523f5c0e5139d1fa61938df28c23116c30880188fcf192c25144a18c96128226fc4df19051f963e08d348fc32ad473682b709451f7662481e1194509f613e82188fb32ad469a812d0c7d1f360a68c028f9715547ed47c9899237da3e3d04f156a102a3dec31501ba0802101c62904051ebe2868af48d5f2b24698447f807200d423f42038406174a33ecc1f1896078465746598b061aba2d6cb4718ee078c62541e598ee32bc0f28c4a8a83315c66081e1185514f633e85ad0cb1077e60e853d16aa077c62c453d83d22cda0f3c5410a7a2d740f38c5e8f3307fc19d8f751b1d1e5e5a3815116351e461dc805909451e3e10f8561043104c60e781311ca51e3655a857f154e39423a3cda90c9215fc81284a28c2f00d471243e187da0f845b044ff89fe185a30cc24f0c760da417287471dbe0a447af8de2874f18641d3478388ae12740338e38835f140c0d7476b8a1a1a7c4a9476989d613b44b3475b89da13a44b04759894212740958e788b1b05e473e45498b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x6640c98211035e1b8438742298dbe1bfc114871a84230aa407dc393042102ee10280fb017607b47548016842306640c982110a1e10240d78967066a23cc4b4421184b60ce4177830b1d660ce412d82ef04220c2e70284e2842306bc0c98d51072a1c3c108892712f21a4c4bb421184b63544387822f072a06bc7768193071e08441858a3512b908460c98497130a19dc089831304221e7c04886df108a18021c7c92f092e24820d7c7370726143c06883170332064c4b4839512c206bc24b895105e2093c2fd41af8332064c4b083610a1e0c5c1788963035e11241c78dde89c3111c270445b8626259a1a2ca0f024227aa185c31312b506be22d860d068a06bc32f85ab0032027c185461185e2116c3198a850b9a172c0d486111e3e196a415c45b0c662a1455781a889db13ac276892c904739540ec857f081520762f98d968a5b395429681d884f70a2413d45cf97de32dc2478ccc8643199c1b68ab9068202bc2e783090641173e1a081ff015e08140dc821f0f1e173c00b481b93da25a2102c2050172104c04e808e8fe7113409a80cd019e02ec0f64681889a1a022e7c0bb10bd14b62c484a2835f14ac29681ae8b4334dc2e7457b98e62d0c0f78c9687bb415c40d85a107ba15ea3c6c3a1089a100a320c3d31a2d14fe2ab8a868a5f300c2488d0e8837033420d80c4837307fc1a081b889c708bc3a6852f0c82064c15481970a7e233c2e28fc10f62350c4668313117611b427188c08c830bbc35683828a7f3654297c50f0e0d1376297852b0c810e9e1b384dc845f08bc045874d032e064c3c686dd074e21ec6b8836712fe14fc05b86a88f1b065c0c983a701a21e3449487f712f91e3617683391ae20c3479f43a79b2a2322117c08b0e9a0e9c400819305da0ce4759871f045e279c05787df1d76175408987e50b4e1124521897912ba12cc2e3878c845f3acc38f819305da08bc49789271f821fb63db86e70e96111c30f8ddf022a15a64198112845f3acc11781930ad119de4bc8763130915a63fa87f7130903ee06680cb00e207b2052cc2d01f63e7c04c80a504261af4038816a87f316a43c543a781161d340c98d95032e15a446384571002233c7e087b70dce1ed4381835d0baa02dc2d9861f0cee220c08a83ad07f20e9c40e45699b2a20040cb8193119e3f043db874b0dce1ed4381835d0baa02dc22385b30c3e19dc6ef8883022a0eb4089856907f22072117c2ed0d5a183411780d08d7f1afc18947e380ee20fa3efc6eb089a01f43b580cd0fab00ec0b947438c8a044a108c1f704220c4a35cc0cb120e033a309c1990c25022e04581990726184e0c98962870b01dc00b408b8332022a13ccddf0225077e41c829281171d340c9850f0e0e0e4c38f875b12c2111c2e386b90dc2022c2ea89690d66184c13c83848117064c1c980b70a1e1c1c38f89610c661d244a8808b0226377c3b986df1b3e187c21e81150e85022e28787070c6602bc178844d00fa18041db8175017a022c3f2817b03bd1ae61a2860d0e6e197c35c89688f9f17143dd46938b520cd4415427989660ff20efc1c903be3194631869304f11d56057821c8e9b1c3c0cc89af03263654498470f8e9a1c3a24bca050c46048424b474d8eaa21ec0c9874d067235c41868819126e0aa449f80af0ed6044c22487e31bbd1dae03e82a68eab1d3415481930eaa13ac759891d127e0cd4479476389661c423aac75503263acc49e475590ae1d360cc81931d6624ca38ec93d202624da185c30b0cb51c46275831308923d52387c70f032e064c6ca88bc8e1f065c0cc88dc8e0f0e4c18b46f58f02396c82741e78a8e3c2c0f346e991761fdc46645e98b2617a2370c9670fee248a362c74b0e4a34ec28a46b98b4e290a332c31311a1195e4a484a7128d18de260843a8b0f1d542c3462b888e1f3a24bcf19092d188610487d4814302c444986f701de0c1472280a089a3143454286330b9a1e0c00541a38a1a2a1431981a309a1187e1ae8f5a8c1f13f4307453b80ee05a429d46098cca305c2c78e5b1e12413a139c3730bf203ac1394607865e27622f2c6290a5636120dbc1b70e0114a629483310cc218aa116c74d0dd21c1c11645b19c9a39822c8c36b0c6a0bac29ec1251ffd14a63808502836f0cc43308d43036d109e1d084270d01148e0c8894a8a0702dc2d944278822108c780819e845b171c05b822d031a071c7c740a1802e02e4050440f81be1fea1f0c2610e510dfe1bf83d587aa0f8440f43d587b60f9c1f48b6480bf017c3b1854a878f2ddc59583d516d50dfe83a8b74800f001c680413580f201cc00b406b80d6210c09a42bf946e0afa156c1e118a104260028108826b1ae403587df015e16dc6b582490ca2182409a821d1de2070c03b8174826b01ac1a480af0b6e35b409a82490d5a1f7c47f88e111d60d5442a421b98a23f0c5c9415b84961a34704815a83e714ac6bd8a7c83e30f1c089413b80ca05ca09ac13b026a246442b8a14827704d4035866d1b46092209ac13b02fa0dc403582490d3e04d209dc06b027614e44c1413b9ede01aa09ac53d1429047e12a80f31ef904767138e5b0189024e725882280d7024c42b806a8127024c03580d185de0cfc1bf860d0c6d024e0358fab00d636544d2809300d6365419f80d108de40cc80986ad021a405c32b88e11e9a) (q (ReplayFast.packedGroup 6 0x1044d0844701a2247c12b892d066213b44f685c30f621ed43c58d430f0e169c33985f30cf617a449240f381da0bcc0209013027a01f4375817301e611341d08427080a019c0f643018b26362209ec19302260104068848501a203b402089a104ae0c0417984490b261afc1f2804f12fa12b409e4301929a251422483fc80eb01d46a6801683a305cc0328dce82eb0f74089413d8366307a020c0ed1b2a010409e8193124d04f609e8d9501d904f60c980ed03a220040208175027a0bcc49683011252212c25a844901be1bac49241d1808205d409e8193125e24b47ca837282eb010409e80ed14320d9417989f7067e3d1c356819301da0bcc490891d071e0b3c0e489290fca317a09ec0d10326247a088ce57094504066688ce908d62f2207dc7d502e901060768d95008204f4080832d01da0bcc400804f01f62d640c9897911e625da07dc66d067e38140c9897912aa3d3438e404181f612cc09e810101da03441798801009e074484186eb1066037c09381110082064c2748313120a0f96585895a862726141f2895c83a303b417980d1067e1ab470290170fca044c03e8546827b040407d80ed027a07440c9830106261e7c69f89ed087225e2180c4a706e61e7c69f8439109907460c98977094e25f209ec10101da0cfc07d80d105e61ab47a39017027a06cc6188193022612b42ae410181da034408081d11002064c19a84eb11e6253a0e8c0d101f6064c32b410181f60404068843f01da013c40082f301a20cfc702874d03262504049894e820303440e880ed05e627dc08041d186022782080c0ed01a20cfc7a381d081f703b46ca80fb009e110c07682f302021f7c0c981130e2231dc167895a888703b408080d1087e0bcc3ef8442820303ec076833f01a20bcc3568e05202e33b43f28c3703ba31a207dc0ed1b2a095c0768453087203ec179810108b503ee0c982f316b226144bb810106c20d8c4b884490c8a03ec49e87731c0a1b7c69f8305060e3c346a980b50b763cb2229c0ed01a204f421c845308b71c440894453832625f44ad8985092e25da221c193128e1d8c4a2410180fa04043b5443f832625320e8c19303a104f617986eb00fa41240b980d50279095e42b80ec83a3253c4a38949092e250202dc1f704ad013e4189071087e016c3f281d1009d06be19681b3035d10ee72a8e3e8603129c4ee42f785b21fea13cc34f20f903f617580fc84db110c3a741af859e09b2076c0ed0162224c07780ad0dee0c1c0418199035e265c7ec899d01a226241b987a90e9609e417b87fd088e116a0d7c4e101da3f6404181990d121bdc1818305112603bc06f80b1015a141406884e5016a10ec28184c5060217e41b987a50ea6116c2898475072e114c21084130822005c2dc807100c6155420381ae88b703b404181990a061d3c22d8112898b110422681130e9e1c3a21dc68913aa26ec223835d0ff207dc2e385b320d210ec380888f098a39bc12589ea89cb13840cc80ed0dee0c1c44980ef01623f6405680830c020bdc08984410e1e13943a785038bf626da272c689141626ec25987f889c303b444980ef016202b410287fd002e01c4062445b81da02b43b543018fee1d3213cc441089a09e217bcd77107e031a076c19301d9095e12582cf060103b60cc80d11286248c07680b5088e095c499835d03ee18dc27285030b8e25a4380870508761b9c39284c50c3e10f47378115075a123412586130c7e254212bc19904ae1ec440d84470332248c06887f303560bda1fec5930d7d0bde4b3844d05921afa12bc1991246350c22d844701a21fcc22681130b261384416411f824a047a0d1c07d05ed0406131817281db06640c9810112660ff43ad896901da1b82080c1010a26034433b850f08120cb40c9819907fa081440e8113095a184c22b86430346254440d824b0f621c2c6a1845b0c1620941d480df0d7a095c1658fc8820306640c9850f08120404499863783ee0d7422385c70ff202dc31b475b8a1e10240cc81930eb504060cc819301a2143c20484470202207408987110356259a080c193033225a41b083fd01a2111c1e4881b103a13043b485c30f6a044c7a086c3031610dc1d683af0c26081441281010d7a095c3f38c0889cb03442e28fc10f6a1e1c2f4882a82f705ec272484d93da25fa422c457034520b60d5896887fb064c1fe475b8fea24ca1fec19912c203441fe8513096620aa1fec19907fa1a143ad83c98792206a3fcc35d1f461fe428143fd8332064c416893312d225843708447108a02dc34f84b307fa2e7a422c6e1016e1a7c5d1482d8332064c4b489610a1e102406881ab12ce111c3b1882b903a044a00dc2d90035207622687f38cee143c204903f20f11cde510894e8e1f03444e789d50ec6262233bc1990326250a32fc2eb20520da429e801689cb13f427284130c1d15c627584ad0ae2207428a462b97c632842468c928c1b3014694848d1a290ea608083a9090517ee3fb89968b571acc70744b5894e28ea07dc5151bbe129c4b640d187260344287831704b60e2c27140d183320e5407d84e71ab62d64068875a861712d425688fc842308143f941af8886044a07dc193032e066410880fb0726230a07dc3930332064c108839512c20bc40d789670a1e102407d83130ec61ea4089874b061620ac31589628617) (ReplayFast.packedGroup 6 0x2564166824b088e10240ff81770e4e3e4a0bbc12102ed111e090824b059a16a442c850703ea1c9c0bbc6df0e2605da0cbc023037209b41a9832b032225ec4ac893b016e0b340cb845e84db008c0dc8523004610fc31a82eb0372111c224819112f60d4c16c86ed190225d463b848b04da1862224c4090b520b647e9801a888f008c21f863505d606e41a98447032225ec49d85c7016e02bc3b58113045b08b427f44478046064449d8261125510fe0dc80230a46008c1a981910886260a207c64d18510aae6218e5518e506e67b38f81038a0644155894f130a0d4c130893f0372216c4bc41b9840a13dc227851b09a616a4094895d059a06e44d987290be61bec385840f1cc904a6175812884c30d4c2d481f7030e098438042ab889e0aac193894d0b523cec2e184450f161eec4a284ef0b1e01f4366894685570d5416c82aa8253113c08f8e23051e134c094860e8653030c7f641c583220714194897f121225220e2cf81087e0d4c223892f015e1df43b585a71f2625cc0e2872a888f0d4c221cf9713d910fe1a9891f129e253439b80af0656170c3d887b50efa350c36185a7201e19c426084ef0be6251c0cf8945088a14c221bc0631d2910a627b8816884f0e84533867908f91066011898d13560dcc4d1440d8a0a084c00b842703110f56011898d13561bb44d1437f86fe0f54206881f07be3412206c3eb20b10f26011902d13350ee67ba8eba871b302c0c58ba4870b1af400b86bb094605cc1dc83be86bf008c80143259cca120c26984190a3509f61a7838c83cf0d2c4f54199940612a450541978dbe35520c9c023066226444d189ad0bf213bc068417788be3fcc15240eda0520ef2068cdf90ce5022e01181b31321008e0cc819301da022c192817703ce008c206827d01a1008e0cb8023119e0cc4275835f0046233c19881e709d609e4185435f91e622ea0f3c19703ce22f41c288350046233c1af84eb0cc23f042e286930f621e2c44185a7015e0cec75d821f05d207d442388c082ef05dc192cd95032e022c6c68325100603b21a5c2cf0fe10c960118197120503b61a580ed01160f22076c34b08523eac1928197011637b47e087b30e2a40540f3840d01da2302214c177069736547ec808b086d0c9601183250116008c7ec8197119d0c9650b8d9513090c2e0578d8e80830d1c6b6402380460104287808b0e0d008e0cc808b004601040cb88e28047008c02081778a1e022c18b402383320c2a005c6330a1a05dc33384571b92127420884130f06002c0118583165a10a2185c30b0c66143404580410a1e0f947ec8d8d060610dc34e85bb032e022c28888d0861702b40458041064a0d2c21b8d8d07ba044c223830b09d614543ba8d43032e1992192c08b00823f6444980df086e065c19284b511f910de0cb8900884f0c1c6bb40418082140423780d11b2a022c20686a701a236540458883079216a4310440d832e1fba020c46f032e202402043dd889a109a020cd950082064c1ee43fd9c4e3c440c2405b865a016a1f2c6f7062d0f7637488bc8793065c3c840e9902a1fac071c0e301d225821ddce37077a018c062438f898610da13ec0af04f90e160f387ee864b066447d428f82de05cc038802c8117064c045426d815e01f422683a1033e1a04211840d0c060a3a0d6c0af0ed500f6171803c827b372c062408b8116010409e818390f60bcc397830f0305068e1c281ac827b04f40d18041011609241798439064a09b44ae895b0b8a02bc27583311d76169c3c5426d811604f41798439064a09b42ea85c7059e31f2192c04101160bcc21c813d04da068c49e893f09d60cc40578ebb04f3169c46f413d84da1d3402081a30116092419d82f308720dec1868279128225744ad813d103202bc27589550ed6129c3a1427984da01040d1808b06760bcc21c837b061a0c3c057876b043e169c223874d04f213ac192813d103204840898447095a1d0c28a89790ee60ebc2c343259486253a13cca43130909b6020859d0115068e42b808a81db092c1ae82cf03924104354408b84da09e40208d8d01da02bc0cc84471266171c05b808b064a0e3c1898613095a257c226807d03460e84300806308090e3e19884eb0082363428a86c50ee61ea46cf86750ce6169c2f983130cf6184c1a4c4ff02250c9605b896106e6212c3cf84a70dbe367c4b1861f109210f2045c0411b1a0664136827901da13ac4a1808b064a1dcc7d182f1094e12b44b0883b12bd0c966c68933016e171c05786df1b3e187c22f84ff022a25444af82e306d618048298e9a8627199c28684571586049c095817b82f6183a136c2790082363407680af06421dac33b8113033209b44b088450c260eec25683af192909e60208d8d01da13ac0cc881b12d2111c1e485c30f621edc6a1874b0082363427580af0ed6044c2568ddf12c6258422b871f09fa19dc198878b0ce6169c2f9821d07523f3c23e4273865e09ca12bc351045506e61928278814f029c0dc42498676279a117c74d1361079e12d84e2827b096c11740f38b8e24fa076c19301da01042db80af03320d246b68933049235ac6ee869f0ca225843f6881a81db06644b34041832603cc076804113420bcc068891f04ae24b41988447027a24bc40086a7125215c408983a100fa068c226840500d2079a09ec0f301da))) (q (ReplayFast.packedGroup 6 0x3cb43ab8383022a02d43ac85a90ede1e7c3d386df0dfa063417e88048eb31a6c358839106891a6e34d89ec8eaf0e0c35882631c0a0c1c79680b506d20c1419f8e830dba138c27a876f0f3e1b7c69f8f0d07221382131c26307051d4e27684b3113a18023a7c5a909c5098e2dd83690e5e1b74702830506460cfc19d82c1058608e408e82050d62098c4d2874f096a12cc27985a90f161a9c260474f98ba1d360c7845a84c7098c29e87e301891d2e63d8c2303d632e23a1c3691eed08d611a8e7e8e83065427f4737845e0b64223414782a6051c5d540e9962e050459240e381d2038c4a1472598ea05545dc414597de32dc0a28bc68a3b39d428e42db85b6300466b814d16d90b6e16d8bf1029e2d4a16dc15102c62c7a16ac2d505b6161a1e5c4e509fe14c41e585708e3b0f2c2ce40e581ca13aa388c6630cc20d121f0c5a90336112422d82db06a30d440fb83e10fd11c3e3598170838b17540e2470585b213b21cec39d160d114603e8451019d19065f98b55029e337a1e8c3eb07a22de21f5c3c707d20f9c1e78b6e87d30fac1f4864087af065422343c7878e2cac1f683d71a2110a622784288e0306542b146e98dd205840a48c068dd3339c0a58bf88dcb132c762455f8abe1df224fc49f19b51b8647e819111911b363e78a108d8b0d4c1ae84468ac7170c2e389bc899b13342b145ff89ee17fc6b046c180e201dc06180c10eae1f8a24ac01d0f950de619c837887e33ecc2b843e38b86120a1e6c63d038b1acc66441718c7a1754664411b8c9e4182078c0f11a062d1a078c3cd07c60f5c642407580d612a2036c11b00da22ec24a86b10d4a1aac491892f125a29947cd85c30f62350c27b8d61089e134c28481c505e21ffc49384ef0f162be42d385f310e21f2475b809d048e01d448e85d5016e2e4a03ac92f02e2267c6bd8fdd05260eac16980f100ea2482123c0bf01f505c64cf8fdd05262a5c83082d31072091c0e7892082373e1424a406d892a01b40ca89230d6213dc791406d8d8224bc24a8195124624a408c87d1124a12c4036859302361d0424a87d1124a1ac4290844107e1046e24a86b10e2605c448f811b1e2624820b8c4950d620ce4177837d1c0a248448e862302e11b067b384948d7f36ac09d81d88d7713bc229451789c6145c27546a98c7a1e2a34fc4ef0f151a362958ec28b4336f42d04689816e17a2340c19108b519ee0dc82f48cf313fc33bc1910b6519b622381c90ae10ca6061845d00ee01c47e887bd060a0ca410f4273859e09ca334c3051bf914ee0b3853a83330ebc23a8837033119961958d5c8caf094c17889fc8c8b01c40eb463f87fe00e41d5402380463bd231ec023200118de011875880d7008c035404d80460132310c023151d18660118fb88c27008c806460f80462bf2305c0231599180e01189f28c03008c46b45fb8046261a2f4c02311c116de01189c48b67008c4c044b9804612e225ec023097912de01184b6897f008c25f459d804625622c3c023139115c601189e88abb008c4fc454780462442298c0231411148e01189c08a2b008c51145138046269a288c02312f5143e0118a0c8a07008c47f44ff8046284a27ac023131913b601188ea89d7008c4ed44e98046277a272c02313a5138e01189e289c3008c4f244c58046244a261c02311ed13060118918896b008c46544b38046245a256c023132112a601189aa894f008c4cd44978046268a24ac0231255124e01189648907008c4c14475804625ba235c0231021116e011894a88a7008c4ba4449804624ea223c02313710ebe0118a1c871f008c50a43458046289a192c023138d079e01189ac8333008c50f412989ea1df4016832481db0654063c023018e280c1a28a0f142603b40cc84f51f52285c2e183610252123c34687b50d86062c27f41298046284c1a28a0f018e03b40cc84f5140612c44808fa9142e170c1c7880f13aa3dc43db86e70c3e26ec102812903cd03b601180c7140611141a28a0f075e284c07689010232113c6878f0518050e3e0118d61142503b60118a1301da3d9c50b40ed8046031c5018445068a283c1d78a130b860d841c7861d0c4627ac17587d309fe02dc22789bb01da343a1c7c68d0f661ed436086c3071e124a21fc1ad02790d160118aed14250c7631e8ae084db14242e840c78046284c27b80c6845b0c7412141a7888a069a063c023142611447178a0f0a36142c50b85c31ee21edc011875d0dce1a145098451018e282c22a822d120212ac08c818f092a411c4b389ef0b8610bc6938d7b1b0a02b4438422d8046284c22886e700fa08b42448344818f1b9c24480c700fa09b41a2c115100e0d12136c02300fa284c228822d8eca411a063c023142611443738489120204640c7904712ce02d408389ef13aa267424281b31d1e02b406341b78cd219ac00c41ad86063ae20cfc0230372274c4b289b9033e06b4011899b03ee0d740358a1309e602dc2d481b70b6506b601189b9141a02dc11689e908be1b9436185c709fe06b4500422d804626e405b835d0c6a0bac2e380af0ed608b4500419f804606e44dc8a0d12ca01ac50984f313a628542e28fc10d261ec43da899b1a861b0c0578d5706e617cc504819f140202dc27f41b9804606e40358841032f008c0dc852304da06e421f819706da0644011835312f6) (q (ReplayFast.packedGroup 6 0x3fa073c0e7045d0446052880105ea186403586090362022c1e481111542072450d81d514d22b5463e868d0bb21efa085cfbd0c3d03fe0ca8600814b05ec05282f101fd02960bd80a501fd03c63a084b2814b20040bd810b0e9203c430886330ae20294249844700d613fc3628c2d1a6a01ec0e4812b1766310c62a829b03f2129c00e817f170907e619b86610d1e1dba085c17b01e218443a480a5032216742248d35154103c631980f1021630b403e83b7089a07b4067410b82f603fe400831702f620041a183e481e303c40bd863310021c1c61680ff040a0e12078c17b100203c43834007800e02f4085411187ae17a2081c1fb0c8103c62868633020603c418182890d3a16c432d410381fe040c3a48245022618cc0fc8747022241441334111890e0442133c5ad20de0f6c5a240f18e9218cc07881f98cb60a2c69a878081e30914089850d0c66193c2d8869d061a0c44830855703f216642be84a302ca03c2122c24506060c3434a86330cba15e42ab859882f70ddc35286331e46099c38b8d670b69049e22b87831c72049c0bd42ed899e12342458bec85cf2f84267848f19390a36657816118f109ae277866f08e5099e284851c81e7170c079425f994a0cfc65285dd0bbe330a124c58b00d214241e1421b8d5601aa10bc01d0ffa032a0a6c79702c605345f241fb83f6058c3e64215823222ba05ec015001e02f207dc0fb019d011e1bf804683fb31d42ee8c7c83f72dd40a88b2083f3000c77584151b91072e35589ed0ae6031a009c367074e200421c801309da072c0dd8621026e375c2808601037e40aa0ddc0850375072e21c801309da20044058621026e3ff430085a903662a62009c3671b4e1d340e5808506ce369c7fe83310cc2063c2ce8359049601b42d480130fc1072e21c880106ce369c0dd8621026e375c5ee818f072106ee6e8880b0b0a1782071c13f01c506be022821c834f039438285028333130c16684ec8307137455441538816054a0b5c407034e044a09cc5a906a104ce35b8c5681cb0b7c16e84e48047008c25a84ed01d6151a011c02301ca116a06dc18f12c5002615b806503b2002409c8e3d1e52162c0a94009827238f415b806502ce08547508dd301b61a0c26485091c6636dc764800905de3ac418b40098a560bd40e18e8b00d614ac29b8f070c3600243468d83194a1d4c0fe826708d20b9a06dc2b700ca059c06d813282a7097c089413988f238f40a9840b0272044a0a9c2b702ce04da09cce3d056e0f1409c825e81cf06542f48191089203f429183730f561b1c1a98f92814713cc22484ef0106148a04dc3310cc207dc0d99042811b05ac0a98d51049201c40e9807d00ee35c41b3830f061a0bb47ae833b0baa023406180c1043e35dc0518839185a0a4432b83d90776193c2a4408d82d601dc0a98d71061a0bb47ae836700d606ec03e833b10320eac6a8863d0baa01c418781830136087c06585a7017a0234653842109ce11140cc409b813620e41468291042e193c073416b82a60bb40d7844102d506be0a982ed1ae20d9c1248d510396413c2c785d50c7a06bc1a68d791aa5072e7e180af018906be19280b70c6e086a0a9c1af02a60bcc19d8e0504923bcc238904e82d705ac06741af85e635cc187833b0a85054e1798d73061e0cec03b80af077104761188feb03862a8c073c7c5194903860c880c6802704fc18b81f708920d942ce811705fe0bf40fa82dd01c21c2400940e18dbe1c4c7ef8fee802701ac2d981f708920d942ce811703f207ec17f82fd03ea0b7423581b3065a082412d81af04d6004c38c86e71fbe047475f8dcb02a62c62009c0e101ce092c16e811710260a942ba81cb00250ebe2b887c1033d0e462ce81c908910cf61958335094d022e0458586860320f400d42e7804613aa133cbbd0bbe2efa131c0710a75097e1e383eb07d20f445b642239b7e3702105cea71841081e11e8207048107f665e85dd198d02167878084834b06dc528416b848e0332042c33d08da098c36e82e9010a06d437a82bd0c7606940b5861d06ca0dec0fe8391031e144408c8bde83fb1bd415e861d05ce20f40b9807d0ef6044c18085930a262fdc66c848d19c9069631a826283031d3c27a4085875e0d94165837b060e1d0c19183831d061cbc0b582630c3a1b7431c86350c76192441e82e7010a20f40f386f506020af42b4408586c21a1c3d88d4306e602140368453023e0c041088474810b350c1b98661034a1b6c11184f31aae2c1c12f826704ca17d42fb86b5030208142cd80850122082c0fe876b0a26125c2928113078200b41d88bae85cf116c27a82e709c10ebe1658e8306ca1cbc0b582630c3a1b7431a839105ba1d321c8c4b50c021304173ca330edd05ae0b586dd00d6138c7ab833b09520cf42d9826305ce0af415c8383031e12cc324817300fa0c041d742e782d601ac19e85b304c6063c259903905ce19243c0416b9eae0cec035833d0b661b7427182631e163c4472d816b209e0b9c0c784b282d70af415c816b09660b7445a4009842202bc0048798867f32e42ed8cba84c70ba41b4872f04c60e0c7028305060e0b0c7968115016a0cfc358869b0722120a19fc2631c0a0c1c79680b506d20c1416181150d360e0c35882631d060cfc1c881e6867f098c7028323067e0da418282c3060e) (ReplayFast.packedGroup 6 0x119c0ab818983120a2e3b0819882ff0a6c2448e8f017e2e04043807d183e0ffc1fa8c211836122c2468c2917b2385c6dc8bad181a055c0bf8893051612d2144cc1b07f60a2214fc15717590a6e22680868533052c5ec4087983e0a6460d849b184230ac0438655182d021e60f82991836126c61089ff1832156461586491852051c60e8a3f181a15dc02a829f053607340608e61010e2e2a14dcc1f0532306c24d8c2113fe306461586491852122c08484610de2370c0b084b885330efc14d8c1d0532309460f857d184228c460c84170bb2308a14dcc1f011e04c460c855318410a2e2c7848908963a3c60e8c1f038e1e04150864b1852122c60d8289886e082a13ecd991c7d09de0af8c1e84df193461042679d32066a131c465139a1d840c44245809a30a211ac56f0aee08be6128eaf1819088e2168c2484330ad413b41879c6e29cc066410b8216061a053c2fb014e335c2488cea814f123424f4011849e0d0418481ff014e3b3c1b480110431085e4cf8e9100663672109ca690276074a049c55d01260d12101c43308561a2a100c7c50bd507f619b833500d907ee0fd8395062d07ee0c8845283f319b40c883908377328c0a38c9682d30c3c7f681ac82cf0bcc061c11d089e14846b085090a16134c038807700fa13dc061816702d20bac17886550ca219ec24081bb03e7157c08841bb83da02fc06e830d062a372c2ea856305920e320c5cc8b192e27fc657415b9912126c64240c3823a05a427d8d39060a1e2406180990dca098a08ec2eb003b0bcc00e40bd88ae399200ec0bd00e2059c0c58a4102b60bc4055852d001601ac03b8201003a04743f384a30c9a06ec3c783031af607cc1e641bb8386150208ec18b00e2059c520815b05e202ac005806b00ee01f473c8f1710ea1b0410b83cc817b01c40b3818b1482056c17880ab00fa05a47e88329061a0c5408e8223017a02bc065411d82d2062c520815b05e202ac0b38fd1062a0c3419480710a5a002c03b807d0fce128c3268541038607cc08e41b99896311c4ff8c4482b7062c2b88a4100e201f40b382cb05e213940dc8a69033e111c336800b06ae0e3c2e4815b0c3a128c73c8c5083730bc403580c7031629040b381690596035c057820509fa1f8c22c8f7d1f7e19a20c5c07d02ce0bc472d81b90792062a0dcc2f102d206e44498680837305a40b3807d05e2396c0dc8191112601b20dcc1b30317307c5ec818b1716030460e8131028e023c6108c1b0aa630620cdc3c5097906661e28398832f0f1425b4189878a12fa0c2c3c50765044e1ef811282f712c4089417587a6044a0a3c3cf022504f61f6811282630f9c089412b83fa31e2093c6a7037503a60a380e88223113c2ff410f86e2065a071c0e3102902ae1b881b8808302ac02041098ab218fa078c34f10b103960028386814b13ec3c480350ee1003e0078108801705ec005408f87b6044a005c801011e0c5c0278801011e0c5c0058845011e039405288010c32035c1a9868103221bb422940d789ca15c429885ef0925023e072800b06da0294400808f01ae03c405680b111261bdc07783070ffa04f2078c06b01e236340ca810f09da18042a3827d0985043e16a8198803713b400d860081e30f2c28140d7950a172c2868633010638e43c18d4f09a1023e31980a50016013c542850d063a0db47f8808f1126035c3c1810e81af195406b87e70942370422e821081af04bc15b80d7002e1ff472e40d7806a010c1088e7902e9023e0058a850a1a0db43198131046a03c4097808f04720b0418286f6811f084c06280cb05321e6c24e808f099604d406b818481e30db4161830504aa084c2da818881cb002c03580a5100213fc27180e5022203c442e82eb060212a2088c0e500d6002c40084ff014a138c1a98a850b7614341b686330cce0d7c2ae8195049612cc42e84a90a0e1c9c36f8d9f0e2604440c682a5016a071c11e83070ded044608a818b094621d42da83ad0b1a10f422080ba81cb01ac4008678801701ac40080e509fe19dc6c6800a81cb002c286863302221a740728347015602cc10184cb0cb103960528127025603941a9819108b61f0c2294111814a002c08881270f820394400819a836313bc279845283370c3c19583530c320be41ba87291a8602bc0d685a7201e2c1c35d412b801604443e080e5032236342ce412786260446400800b01ff363418b40e58016029428688010c66199c0728503031e124c073c34707c903962728127015e14c41b987a50e1a36343b58493075e190c30c824b04dd028e0ca84b2801701ac052880100161f0430c86c501ca38a407385b7014617ec2d48d5c81cf029403580e51c52200400587c10d8a186428686330cce0dd43948d4301ce03fc093851681ff07dc40087c10d8a029430c83750e4e1f6403581390c16157454e8f2481cf01ac1ea80830c8d0396400800b0f821b1403580a509fe15c422384a709ca092c04d400b80d6029440081110f5e16ec078833d01ca0b2c0738447094e13941ae86070b52124c7d7800b06e614c2073c0a501ce03fc27681390c0103fe1a98801067a0dd43948d4300d6029407f84f50a2e002c1f040ff80d6029409c819b07aa002c03640e59002029407f85030792039430440ff814a03fc0ca84ec81ff0294088880100d603c407382d90272)))) (q (q (ReplayFast.packedGroup 6 0x1ed438183910455004e009845b02fa11240bf808d10ae065a0bfc01308b6120c0c2859d02fa112425a817f00d616cc1988fc10cc60d5c3d887b30f6e1ad438a86e7054a089482340138026120c0c2859d02fa112403585b305de3f043d98d3f0e2a016c04684b502fe1cc202dc303061a01b40fe818a8027004c1bc845a8027016c03585b3096a0614009859c80b7120c33181850b3a05f4224808d1ae201b402d845a82fb05f40d5848282fb066c0c2859d0716116c125819902fa1eac33083590e4607d43cf83650d4e002c1c18511059605da0d5c19b03323e540be419b83320cc41c5845a83330d944ca85b282fb06142ce8661033201b40468f73096a0e2c353845b02fa120a0ccc5a90ce219d42f981b1071619840c2859d08b608140cc84830872004c25a4199830a16740be84b505e60ea414786bd069614420c2c06b030a02142244185830a11b40cbc06d03ee16cc2d4835d0a51062e2d486f90f3e208456d867083130d7411441858dba116a0bfc1170b39004e18b86610662063c0be8013090505f61ac811705a2092c510869b0f621ecc05a80b70d6a1c5422481f5054a0d94756402380d6008c3a6817d031e114a0bec18f0e3a16ca011c0230986151c276841f096505b63eb816c82df2b8c3e28d1282db05bc261806b096605b43008d95096a3edc073416f81ce05b4300806b096605bc3d88d431b2a1dbc25a416f9f8202142f4416d82da210c259416d8676131409e816d1eae130a0b6cd95096a0cdc05784c1067628143d88d43160e169c185821f035a17a40fa85c91e96056e1bc84ec827b1a14073c0df1ece037c0738601025e17a41ae806b096604f435383671b4e12d434487a0827b01ac25985e90a0604f413084ec827b06441c984b4825f04bc2818191096a0e4c3008353035612cc276806905b212143768546825f06ac25980138d4e004a073c0df025e1a9c073412f8a7212cc00980e78a06064407384b481bf04bc48184c101be236c4f7815a81bf04bc481813d12360d4c06f815b8322233a06fc12f120602b41c98e8511de037c2d48f930e521bec38582f6827b04bc48181911fb2233a097c4c1089e148435884c082472d1c6968c8881a7270c4ff8b40812b062c0ad854d14623252044c3030db1021e7c0806a810301a446a406f91a2238c034c1b30001019e0d7842280ab1834297848f09162ffa026c2530c0a14fa025c04b009a2e740a38b98809b04c424d8b9480972e6c5cb890f174101261c1811b1ae1010e83f905b101900966bf8a750439007641c816f02da0b8c00e400180562ca40008c17004a07bc610402580562ca40248bd90096307c0a7804318523a340268c1b00aa066c1f9876718321b44012806e80ab307c0158b2900922f640a780431852013460d8a2f09763062021c649185500060158b29183e000409e8c21145e306402a84bb183500060248bd900562ca402a8c1b183e053c033802b00aa306c0248bd9000209f4746400180562ca40008bad00aa306c0248bd9183e053c0cd875f04fe01a44eb40019d2600ac5948c1f0086308409e8055183601245ec814f1d1a066c3af876704fe1b440004069852e10ea000c02b1652307c610813d0096053c0378e3f000201a472a8e41052e3a34091404380aa306c60f802b165201245ec814f13262a44040898b145e307460c85590c5e010c20a8c271b8e0eac606846108ee12646148e8d0bda15d415184b906de189a040c055183600ac594804917b2307c0a7806787e6306413180d280ab00ac594804917b2012c60f814f13861234026819b18521d7c6f781850ad609ba024c02b1652012460f805518321bbc5174049983e00ac594815f183e00ac5948055183228bc0408c2107ee033c60f802b1652015460c8a2f004a019c0c4802b1652009460f8a2f08ce2eb401d8b8b009201ba033cc1f00562ca402a8c19145e020461083f700ce1b3c6e1819b0912239202ac081184200ac5948c1f00aa270c36b8c1a80ab0204610802b16520fcc60d8055181a078c60b840f00562ca460f815f009901560408c2107e6306c0158b29183e01546dc8244810300ac5948c1f0b1e38fc0f78db900aa305c6148e6b009a306a02ac02b04ee2ca2015c12f01020a5c044808700560fd460d83ff184215ac0bf829b183a002415d8c0d185201540c282230e7a1cfc3b686f30a4e38d40e640818102307c04a829e825f020414c8c1e812b020460f8299010204fc11040898102307c0b08c168103021c01583f518360ffc610856b02fe0a6c60e8c1f03361d7c6f7842f030a2e2c2168055045d014e145819680570a6c60e8087183e264c548802b170201cc03e80bf17163a3c02981610296055c60b8bd9175a035409a820d011208646db4053815e02b4136860100d612d42598335086213cc00583f9098100ae60f8087183200ac14d8c1d05862eb4048817f019604bc60d8403046a02045ec80530296099a040c087046a01f401a802b02fe035400687fd010241dc6068055030a1cec39986d303320254230817d167104be048829b0196021c03e8073183e30640158c1d05862eb401a817f07f630841cd87350416177c6e184370b06308c0cd862902961ff45ec812f1b6d05fe14d8c1d010e307c2448e8f00fa02fc5c0817f183200ac1618bad1c2e2f6424682888587) (q (ReplayFast.packedGroup 6 0x6ce2be829481a30bc452f8f528037045c03586b30146034400d806b0322004c42e81b30b52331434680b10dee224c6de8303060e03bc3fe82428367079c03589ed0f62350c0c8801310ba02b47cf8e430831045e035870e81a3028c2b8838f01a2004c19b84f3022e143c090867f088e170c7db869b0f16102405a85a703fe02bc21f411781a20e3c00d80a3022e14c405180d1002613cc19b838f0ae201ac35981b30b863edc3d8878b094e350c2d380af06e613947678170822f004c27983370ae2115c27e871f0366170c7db87b10f16129c6a185a70eaa19cc2f98fbf08f903d608a869a81a3006c06880830a610346068801b071e028c23184e506e603d43cf40d180360e3c2b880a30a1e19fc223885d067a045c29884ef01a217e41c984e4822f020c00d40418eca350200dc613014601ac00d84410d6605c418b81170366170c3dc87ad0d8e169c2d48041067a129c309860f06e9045e1c78195098103d669f81b28037184c051860f0036395408b85030986037c19580f50e5a0dd42628727039a072c69f81151aa61f9c2168cac822f006c72a860f0c2606542b8838f01ea045c0e6c1cb039a10b42178bc31ee107360048be28397327c3258009094618845f040f5838e31d4155842d085e31f47578b8e80370c5c07a801b0c1e15c4281811717be31dc0ae81571bd603545da401b832a14141c98d8d07fa006a07ac2f5062e01ac3598171195a01ac3598eb1040a1f1407a8281026a386a0dcc6211051038663a8c77026231e2051c06b018e038400981b91d66028a0dcc06b018e138c1a984430689038603580e081fb03f40ee81b8807f414401c803e838b02d4197824b1f12188c50282af0f62071c1138d43047a16dc3b785fa83673e6c1f841b19316051c0478b5e807f00fc06741af80b6002c30141ab822a3afc15280b50dc5068e0d1808f1462328a0d1cc87033704c464540f185b603c4081817502922d5a0b5cc9b17d6123465940c9819205ac0ccc41d04bd065e27681b30c0106260c4864b03150626639818917bd062e17682e68313123463b4185890a01a20c1cb41168615345a4417f98e62cfc3bf8c7882bb057463b815f167d05760ae8161168d05f616c81b307a904e60f381b309c1048e0c78012820f326c64789ff196503f66388c7313fe31da075c0eb19fa2d844e18cf281d703ac5178d2d1a1d03ae5b589ff16e902ce0918c94810302046ca80ad1f0a113c06580b509f602cc4cc8fd9018e16a41c989d10dee0c8c5448a1106c2072c3648a0701d61f12040c44f09f602cc040827101d613ec0598a890102041c13880fd126a06540be40fd944a26a44f084af059a04e407e89f4810302b444980cf006a02040f9417d81ce23543e28f3a810302b4067839309f602cc2288a79032a02044744139832a245206dc19501b5043e03c8de2821713ec41340f19802300c0ba8b2281d702b41ee40e581ca2dc45bd89ff16cd03960728d07138633e2072ca2f1a5a346205dce5b1dfe060c77e409b831e06544b0405b862e004c00e805b0136009c36580650b2207b43b584470daa373c16485c71975026e03584ff0c6a1644005831f094e16a43b787a70f0e0814100865f0fc61134072405b80160074287806b09fe0c5c2c88013033e139402d853101d6115451c82110d41016e31a83170016067c2c882eb205208140d1401d8322004e009831700b602ec171801d00da03c41908449016e0dac1a08013092601ac2d9832b0cc2026c2e38309164e1dac0fa87c5059206243c240f18026007403680bb00b6026c1f1806b0022071205dc01309260d4c22d80f10016110c241409b803a02bc036405b8b3a016c2418013092601ac2d9832b10a1016e009849300d616cc1958195096a0074036800b0a22043c0908321089202dc1c4401d80b6167404d845b02fa0b8c12781391c8a042c10280bb024a0072085c0130926042c241806b15e616ca09cc10b0272120a0bec013062d042e00983170026124c04d845b00b61674085844900d616cc19382090b5216440fd84ef0cea1e9c3c382110401042e04d845b00b616740138115021504e63fa84488137082403585b30b5203c4005809a81e3096c00984930156065425a409b80261acc1f18cc51b0e332202dc05b00d616ca02dc01309260b4c2d48013092619841a7832708d6141c33287270e5206c427786ff0df6350c338805b0136112409c81f710421c6c12b8551049a16fc2e0851e8137004c249834f0a0e1cac3c387271a7e026c0098493069e141c3938d3f041205f46a980f1090505f610483e301e32a140098493032a12d40098493072a02aa02dc013092616a41a785070e561e1c3938d3f0cca06c40e381c90892016c0fa809b02fa0f8c0e380f082fb354c24180f186da08fa04dc5bb0bce354c2f184410906163c2e6800b0f8a0e84537405b88d6004c24985a9069e141c39587870ada0c9c3948d430ce21bec393866509de1984078871b041e09342a88fad0b7a147a009c01300b62024036405b802611bc2d9805b08b606142ce824b02fa11241ab809a80b70aa4009c01305960e0c241817d089206142ce86ad0b663f043d88d3f02fe116c1bc805b011a0b5c25a417f830a16740be844906ae0b4412e84b5011a01b2009c483030a16740be844906ae004c17f8fc10b8a) (ReplayFast.packedGroup 6 0x20f41678781038e395435f85890356128a012c00b0036023425685fb1a6a003c0e482c91899008e005801b00d61c4400984b301ce130c19b84f30c260094300833b015e008c013878b1ee2169c3d8821f035a07d43ed815a804f16ec2e2882f0bd100960358fb70965008e03584b309e60cdc0738279015e002c00d833b061606b46d483811ae6342c3f3400f804a008c2bf8027009a0d8c042812705d2075c553872f00c2003c0b8857f154e31b42a2805102d901861be864905c1013601380231e3a29c41b2804d0e8a01ec1bc806080f701ac2aa84a50b710186011857f03b200140268ec700ca272c012806b001e1d4c07480518caa27c2026c0230afe07640028f1d004e0e2c0578798804f009401381a700a2320c0118025004e069c0da806b0d66002c23c868501ce01446408c7718e6122c0ca850e804f008c2bf804d1e3a2a9c0138116809b0094011806b00b6013432786b3001604bc03089cb03990186028824f00620d0c29f404d80b6014401280230afe0c5c56c8c830686183c026824f06d2155c0d2405b863e0c8400d4051804a008c2bf86551ba60144172864d1caa128c0dc4051804615fc6e98655004a0bd415c805b00a231b455a828716a2062c5f78cb7029e131202dc02500460bd415c857f1ba61954785800117de32dc2e78197029e014c0a28b510a663942028c051004a008c7408105062d014601282f50046073c14281ff0afe165c0db82b3068e0c5a01bc1e90001009601282eb004604b401b80b500c2020c04280b900a201f437581731072003407c81150156016c34d838e80a30094175812d004600dc0418479017215fc0288599024a15643f1807a8107008c83b803680f702cc0fb80d3190900de011802505d600dc2bf864503a100de01282eb006e20cc028c023004a0bac0968479039e0da42bf85991d020144434853d092a062c0294037804a0bac01b8125042100de0118025025a11e409281cf010a15fc2cc8d651d02156424a800100f63c7c050803680f70594072854f01890096011857f004a0bcc35f4049895a04842894025804a006c01189cb0afe29c40ec806500f6002c024407b815a0312024c1fb003a129c2b8850f0b52048420d8be8806f02ac1e440258036008c2bf8025059619546e98f1d1b1a0c8400581b50156173c28740258036008c01281ff10ba0db41908a711d7e002c30c80ab0ae2143c0908bde804b008c4e5857f0276076a011c1a1004a08c403d82ef06f20c3401183410706193c14886490dba023472b803700e636dc2518048806f01ec0d0802504620bbc1c186490dba008c0468e57006e01fc6ea82c7098e012203dc02303420094118807b01061b2c18f81168107006c307800b018501ee0d080251cae08c4011807d00e2290404b807b00360c84005801d0a1e19b45718c4680f706743658116804b008c0d08d8d004a01ec02d831700fa1e742f8811680f7008c23680258046009419d807b0106195479781708107020c0118025067606846b980af02d1020e012837905de046c1c1407b80462024012c0231b1a068400d831700fa04740058e57004a067c0008aeb01f900960ff836d047a02fc01240538a2601a4274404980f6062c301403180d6016c359402383423bfc04180a3006206d400080530caa193c3538c8118ee31fc0118049027204cc045862300f605945da826908d213a405e84ea82670d8c69e89e680472acc55881a11dfe000400980231cfe0d6c0c781968047004c0d0802300f6063c261402380b204dc6db8293017a008a029c1a11dfe000401881b50146020c6418f5d0ca60ba417781b90046022c05e8617026500c60d08eff00d600040be85550d1a409c2cc840107f600c46648cad085a327a018c1a107fe0fec327864903ba311c6228c4b18a63154245803108ca014a0bec1a11dfe0004165808300d605f40ee8c570c9e314c1328181067241841bd417d83423bfc00081dd189d028e6ca80838342028c00d800b02fa034404180c38372188409b865517bd020e0d080a302fa034477f80c31906193c23d808281a3183c30c807700e23e7c04c80d082fb0684051801b00161de477f800102fa0b2c307861900fa0e5407ec10901f905f60d080a30036002c3bc8eff036a1024034817d0caa193c18b8c8118e631dc03e81af0916121c14984e882fb05f418b40a383423bfc000806b0146016c3598c57062e07740bec0c31905028e0d080ad02fa028c31c80510b320ffc34c40a3834205f477f800100d607f4104800b0d66028c62b833d0b5207740f38fdd094d08260d08eff01060b941a182c51d49020e0d0817d1dfe000404183c882fb1414056806b0aaa1a342dc85990b3e10041ff84208107068477f800106a601ac0fe818102fa020c0ca875283fb3314627865503ba31ea0fdc06b0cf106be6408bdf00f6123c0d741cd826e18840dc8655029a2f7a072c06b01ca19e42d48408834308042ad81cd03fa06842cc85790afa07ec32a8519133e22347df8045035a0bbc34b811683f708042ad81cd0b3215f40fe84df03f6267c4468eeb1f7e363475d85d7062d080670d865503c700040f18af683fb15540e680330b32033c2be84170a3207ee32a906f03ef02cc0698a2f1685078e0ee81e91665073622680cf015e29da0e5c42d197504b6321812d1065))) (q (q (ReplayFast.packedGroup 6 0x243c68240818102343c2a68d24810307c44c78d16800b020400240c382160012060cf85000902f610b80048087010c00240bb9ece001205bc249000902d61368004814b029400240b39b3a0012058ce91000902a60f9800481471f5c00240a19f42001204bc1110009024e372800481231334002408d82520012045cd6100090216214800481071e4c002407b8ba2001203cc935000901d6438800480df1df4002406d8fa20012035c29d000901a6150800480c31e54002405b8f460012029cde10009013e6d28004809b142400240498a160012020c44f000900a62258004804f148400240138a360012007c4f7000900060028027002600a4136844f019a02d40078001009204f406f80f50c5500a6002802704da113c00980cd156e004c0064027800a2bb4002844f0026033405a800f0002061c1648049004e344468785211ece192406f8d15091e1a6a009c005001e00dc000844f009214847b38ca101be170c65380130baa324c315848b026e32ac1b480291b72081c05f877c804f2b8c024400f800a113c27b8e2f000a113c05680cf1126032c00080811c2e044418c862a800300043e2800501ce02b437b832307263f646ca89ef09ee0f741fe877d00de169c1aa85c31f363e5c473869f11d900060008027001b001422780cf019a054c6b0804700c6142420e8e9504bd000600287c504da05b402780491ece037c6b084d7089e148426683f507460e8403c802709ee010405780cb084a02d4029829d047600a410282111572062c00681c3001e0074000832301c63f740f5804c80a7170c64d8cb3091a1a6a020c0050f8a09b40278049089e14841fa8027133e000402685df03c207ac0c4821b026e01447098041056e04aa028c74b0012313a026ccaf192e0134245842f197e2e443258eaf09f1013e00287c504da01cc013844f099a3d9c2018429042e037c74a84790002170c0208cba809b072c64b40418bba0ab201bcaed0009009e01b80270f8900de002844f015202b404e8037019a1b9426685211ac23d9c26b84d90a12037c3e28ab70b86101400583a3083a012402687fd008215fc1198239046e169400c8259009e037409b82bd0c9e0c6a027c005021a09ec74e831a809b1a442a5816a808300140568d610a1201242278037019a2adc3e2800b1ece037c2e1816d0dca02d405780a901221ff402688c311a223ec278804113da1a6c19988f10f6204544278e86809b00147cd87b70dce0d542e1844f019a02d40c88041031a01b44608115095e0954572404982da1b82022c00509ee15e474f8d370ba500de05f8005089e1f1472b83ff1ece037c2e18031172610bc64d4031800a13dc2bc85a0804f001422780cf07fe0442012c6b10009008e3188004803b2eec5e2848b176d006e6f3862d02c60544592401380ba3a52007c1ff1eea35b2005c6a3000b003c0058005027e03fa005c0131b2a002c2538505072613941fe80688027004c0c78004801f00146ca812280170654002c06b0036002c00280e70d0a16aa002c0051b1a01ac00584b3003618042d480e70d0a01ac3598d7b1b0a3312005c0051d6602c40568d8d00160074062800f037a3abc71f401d912603bc6c680ad0a0a01ac3f1801d040a1794739400b800a224c07786f706060c14056876b1b1a02c4759801b001e002c038811d0fc6121c00e8205057e0344070400b837a003c062800b0ffa0bac7e18e3e803b224c07780b100e20304206400b837a003c03580c50ffa1c3c00583bb00a605fc57187370b8e326a00dcd95000b001400d82eb003a00c40078c8319820b240f7807d16a10076009806b010a013c21c808d1dda00741a284e1064a181c0f3401d811a0214035801d00ea1fd42db401d89e6279c1918eed011a10e4042801d0bf616a4354401d801e01ac34985c51f82144c3d887b51a861b0c20c83ef016e0d2200dc005002601ac25980e709e60c5c1b1808505d217a43498d730c010016011800501ce05b4342801a800b004c0358005004e007421c808d06ca35447028307008a00dc01283450696138a01bc00f095a161c37a81bf00d100960128485006e04e4000403780d628143d887b71a861b9c3b7804909ea071422f4025804a00da022c00f00a606fc37a4025a032009201bc13909c209cc28a4025832613d200ec005002607ec33084f3004a016c1ca801d0a6215c428784a708aa0d64090876f0f3e1b7c390820303190096002801b06da07ec00980ab0c320092013c00500260b2c17982f1003607ec055836d004b13942b8850f01ae092c0128185081100961ac81ff02ee1e7c5838d570b4e17cc0578755008a1aba002c00505e60bc40cf4005802600140468025004e06443364025801e39545348fc314360094226840a804b003c2bd82c9172210d465d4005801e00940cf839503f2009c72a81d514d23f0c0e98a1b0a560324002844d03820eac0c1803702fd009e007904f189a01f41644025801e10e410987810176413a011c00f0016006c01182f3011a00940138d350f02413c03e8c5b059232e2013c0250016006c04682f3001e01ac6a8883d0dea1d2c34686be804b002c00d82f30fbe009400d808d00ea01ac2ae800f01260b242db8c791aa20b3c0c040258016006c179808d00d61f7c00785a9095a184c01283651aa238140c083070496) (ReplayFast.packedGroup 6 0x2b400a86b88033009402180410076000c0168043008200dc00780130126009c3e48649006601cc0568001013a07b46e78019026e26d403e80d90c9e1954160801d06c601c200ec29305820d8c01a809b0956040200cc02d0006010c0208045001e004c0248001015a0254374818f01e500465f385dd17d5000e012802d0002028c0238039005e003c1d080b50022000c03884ab013602b43bb818a8007011c020801100320e8405183970062000c00e825e8007011c04584d7005a010404980270032081409a83a1014600bc018821b000604dc17a825101ba159c33e801f046e0664065401f8cfa36ac55c868d04bd000e1658093004e0da417280030cfa0024158810d0312001200ec027005a000403885a70cb6086c2f9901f0726026c076812b08aa05541354011803200b400080470062010400e8241017e009c00f8fbf133e004409b864b03ca0584025401f8c961e0200ec019005a00040208073003e011c01780310e7236e473b802b051a07ac0258052803301cc00f8205026a011c1d1802f001e0064026845d0b46027c0114019840a04d402383a3005a00040188041009e04dc4da8369000600640e38021056e014414685df0e4900660238205026a00b4027813706d2000c4da80190002028c01780310cfa01c40ab801c8007000c7df8ab9133d013e00c802d0002028c017818b00e1006602383a3035200b40208073003e081409a80010062003c2c08ae7003236f41b482550822109431280bf015e02244cf8e77051a1d2c2ef8056808f00bc018804108060092018c0410062010e1ff80248063010c01880470482272c2bf83690459011e05f803a808715540214031835200c201ec05b014100ee04880b2805f0094017803b004a00bc0148091009d00be012803d005e02bc0518063008e38fa031c3f50052003c01680ad000201a403d80b50122024c05b87c914de19f434680db084e12ac04d403d804a00bc01e8047816e01ea01ece57005200f40f1402f805e267c057804680bb003c00c85af073d011e017802500770174153402f804a01bc0318029007614ac1da856500ce169c019802f009e136c209804702ce3bf409a8feb04a2037413a82b5026d019e0148042807700940148067001e00642b0803a80cf003c033406f8052003c2be83f30ab60064033c4111a6e00cc0594063804a00a403380af00c61f1c1fa809680cf024405e4063804a00a405780670b5e162c8278091005202f41fa808480bb0174030401f82f207b400f406187ea00e4016807e80b31014037403f828600240ac402d808200b401f804700b20bc47df8025019a054c03182eb104638fa02cc7df0049014e66f8cd7085a339a025c14b17bd010e04880b0807f00fc020803d0fbd00d616e82df006a274425589ce80771f240094025808601040138037007600b4000817b000a00940294043807600dc71b8c95007e010401d80371c6e010c05f804b00b210bc69240598082243c65040438082010c01d8039015201d40658027006e38dc01680250002016403b8c9480b300ec01680010082009c012821b017600dc71b803f008636344498e1301ee1c04068403f807600dc01f89b5007600b400080370082009c012864900e200ec01b87790315014e0bd80da807f010c01d81090116134c73280410c9e009a01dc041019a010c02080cf001e01640a9803f0126009c32a864f01f63994000803b05b6040c0a380f080870104021804103660204029808f0335014e0408041008e00b4000805300ba05840ab80611cbe0232040c0410102328204ac041007902365e68a31179d020602080c9131e322203ec00f1b5a11fc06a801680b30104009804d030d00d6016814902aa2f945dd8059006a38440618de280f3055c5ea407795c6036a038c00501b5005600a80990149014e02980808087010c062406f81d606c4075806f16c607c45b6406f81d605d40898cf480b71924251405380b604c4029405b80b6051c0478cf680b7016c67f4061999e33845188cde80b727fc68840538102126c5188cf2807b1954013402d80fa01e4020807d005a01c4045804d077a014c01e85bb03320252029c02d0082009c03e807700e2014c20e9051013a193c046405380fa059c01e802d048e0104038808b009a0ef40218a3d0c2a343a021c043028e023c6424043992627fc643403d805a0104013808b009a13540b3803d00c201f402d821b0c9e059c038807d077a02bc04e80bd0086077c0554043818e010c0b78998808716a4083841d198500f60b3804100e201f4045804d077a01240688d7b007a3a840218efd0f01010e057802c807b022c0248d7b00d601040b384d700fa01dc029803d0386010a029c08b009235ec020816700fa3bf4021c7c500ad00b60218041019600b405c807100fa022c02683bd00921324269806b00de034402987ff0156158a068c0d101a6349c24d8d1281a704c44878d1a81a334cc68f81471a5501be0218041019600b405c802700e201f4045804d077a012426484d302ce163c03086490c9e086c3ff8e65015605942b180c700de169c068818b0d99034649987c50739010e03e8077015100b6045807100821f8c013807d009a0ef40b380770152047c147802d0086193c16481bb195d03260d18cae818b325465081f1191102060408cfd19ea)) (q (ReplayFast.packedGroup 4 0x1c0018085010e17f2003c025000a010404883ff016100160438037000a009403983c30a6a14ac020809100c2002c12f4005804a02d4012806d005a000401280c1008201c40028403000e3a144da8189029205845f2400780820662002c00f000a10b4012878d0012001a007c02d0002003c002801102ae052c5f089b5176d00462ee8d1a801f325c012806d005a0014000800f136a10b403c8d32801f00b4002800100e2003c2168c0a801f00b408c8000801702142dc4009804a00b4659814b02be2fac0878b4c800f2f040ab8cb2800b0014003804118ea05846504005812a0104002800b183a024c01180070fba002402a80a300e1002e0028025008202540a984031f7e0a0c0498a8b0005001e0168000800b192c0604003804a000c017802900b20e940a987510cd610440088007012a0012003c029001e0134050803d0b1a15140328205002d00160088003005e0094014805902a615642ca8007133e00b4000800b002605640a981b520da006c053864f000a04347bd90611dbe208a009c03f20da0532008c003005e0094014805902a615642ca8007133e0802003c0af00b9000e0168037004a00bc020801908060e84001800f00020054009808300d6097c20e80cb00be001c00e814b02ae00445d4401d97ca050410a8bd2802b) (ReplayFast.packedGroup 1 0x41010600046be8002800300140168041000e0004013865502b9001e0068005804a0014020809107fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24784 : (runProg 6 (evenMask 217) (s24784,get4 s24784 0) p24784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h24 h39 h56 h64 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s24784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4150,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),Z5712,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z7363 u108 108),Z1863,Z1863⟩,(R u124 Z2973 124)⟩,⟨⟨Z194,Z4535,Z194,Z194⟩,⟨Z1347,Z6258,Z1347,Z1347⟩,⟨(R Z2185 u108 108),(R (R Z7641 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3208⟩,⟨⟨Z500,Z5010,Z500,Z500⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6606,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2362 109),Z7745,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3538⟩,⟨⟨(R Z696 u13 13),Z5185,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6947 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2612 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1147 u88 88),Z5788,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1972 102),(R (R Z7506 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z3017⟩,⟨⟨(R u102 Z282 102),Z4670,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1370,Z6410,Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R (R (R Z7660 u24 24) u88 88) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3293⟩,⟨⟨(R u15 Z531 15),Z5090,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1499 93),Z6771,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7790 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5488,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1749 102),(R Z7152 u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2714 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4403,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u88 88),Z6062,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,(R Z7565 u64 64),Z2030,Z2030⟩,Z3051⟩,⟨⟨(R u72 Z386 72),Z4909,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1408,(R (R (R Z6466 u24 24) u88 88) u108 108),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3333⟩,⟨⟨(R u16 Z566 16),Z5115,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1531 93),(R (R Z6819 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2517 113),Z3652⟩,⟨⟨(R Z932 u84 84),Z5567,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1815,(R (R Z7234 u24 24) u88 88),Z1815,Z1815⟩,(R u56 Z2794 56),Z4062⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4470,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1316,Z6154,Z1316,Z1316⟩,⟨Z2136,(R Z7604 u64 64),Z2136,Z2136⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z462,Z4974,Z462,Z462⟩,⟨Z1440,Z6534,Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z7706,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩,⟨⟨(R u16 Z584 16),Z5141,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6840,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2555 113),Z3726⟩,⟨⟨(R u20 Z993 20),Z5641,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1832,(R (R Z7334 u24 24) u88 88),Z1832,Z1832⟩,(R (R u56 Z2861 56) u64 64),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4163,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5733,Z1095,Z1095⟩,⟨(R Z1868 u108 108),(R (R Z7382 u64 64) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z226 65),Z4550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1352,(R Z6268 u108 108),Z1352,Z1352⟩,⟨Z2189,(R (R (R Z7645 u24 24) u88 88) u108 108),Z2189,Z2189⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z506,Z5016,Z506,Z506⟩,⟨(R u93 Z1487 93),(R Z6632 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R (R Z7753 u64 64) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3563⟩,⟨⟨(R Z721 u80 80),Z5432,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6979 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2616 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4327,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1169 u24 24),Z5980,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1976 102),(R (R Z7510 u24 24) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4691,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1383,(R Z6422 u108 108),Z1383,Z1383⟩,⟨Z2244,(R (R Z7664 u24 24) u88 88),Z2244,Z2244⟩,Z3300⟩,⟨⟨Z546,Z5096,Z546,Z546⟩,⟨(R u29 Z1503 29),(R (R Z6794 u24 24) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R Z7801 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5497,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1756 102),Z7180,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u56 Z2749 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4419,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z6106,Z1254,Z1254⟩,⟨(R u56 Z2047 56),(R (R Z7570 u24 24) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4915,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1412,(R (R Z6474 u24 24) u88 88),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3341⟩,⟨⟨(R u16 Z571 16),Z5121,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1535 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨(R u20 Z941 20),Z5593,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1820,(R Z7241 u108 108),Z1820,Z1820⟩,(R u39 Z2807 39),Z4075⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z6182,Z1327,Z1327⟩,⟨Z2152,(R (R Z7617 u64 64) u108 108),Z2152,Z2152⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z475,Z4985,Z475,Z475⟩,⟨(R u124 Z1446 124),(R Z6544 u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2330 45),(R Z7715 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3467⟩,⟨⟨Z605,Z5147,Z605,Z605⟩,⟨(R u93 Z1590 93),(R Z6847 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2574,Z3733⟩,⟨⟨(R u20 Z1003 20),Z5658,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1836,(R (R Z7338 u24 24) u88 88),Z1836,Z1836⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4169,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),Z5742,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z7495,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u124 Z2987 124)⟩,⟨⟨Z247,Z4571,Z247,Z247⟩,⟨Z1356,(R (R Z6354 u24 24) u88 88),Z1356,Z1356⟩,⟨Z2209,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2209,Z2209⟩,Z3245⟩,⟨⟨Z510,Z5037,Z510,Z510⟩,⟨(R u93 Z1491 93),Z6660,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u16 Z2448 16),Z7770,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3569⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5449,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7112 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u56 (R u20 Z2641 20) 56),Z3849⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4362,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),Z5992,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1987 39),(R Z7521 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u102 Z291 102),Z4706,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1388,(R (R Z6450 u24 24) u88 88),Z1388,Z1388⟩,⟨Z2251,(R (R (R Z7668 u24 24) u88 88) u108 108),Z2251,Z2251⟩,(R u124 Z3309 124)⟩,⟨⟨Z558,Z5102,Z558,Z558⟩,⟨(R u29 Z1507 29),(R Z6805 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z7816 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩,⟨⟨Z883,Z5516,Z883,Z883⟩,⟨Z1773,Z7210,Z1773,Z1773⟩,(R u102 Z2777 102),Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4430,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R (R Z6124 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2074 72),(R (R Z7574 u24 24) u88 88),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3091 124)⟩,⟨⟨Z406,Z4955,Z406,Z406⟩,⟨Z1416,(R (R Z6482 u24 24) u88 88),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z7690 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩,⟨⟨Z575,Z5127,Z575,Z575⟩,⟨(R u29 Z1555 29),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2531 49),Z3708⟩,⟨⟨Z980,Z5602,Z980,Z980⟩,⟨Z1824,(R Z7273 u108 108),Z1824,Z1824⟩,(R Z2835 u120 120),Z4082⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4514,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1332,Z6198,Z1332,Z1332⟩,⟨Z2159,(R (R Z7633 u24 24) u88 88),Z2159,Z2159⟩,(R Z3180 u64 64)⟩,⟨⟨Z488,Z4991,Z488,Z488⟩,⟨(R u124 Z1455 124),(R Z6574 u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2336 45),(R Z7726 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3503⟩,⟨⟨(R Z615 u108 108),Z5155,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1606,Z6851,Z1606,Z1606⟩,(R u49 Z2588 49),Z3756⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z5671,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1843,Z7344,Z1843,Z1843⟩,Z2942,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),Z5769,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1963 102),(R (R Z7502 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2992⟩,⟨⟨(R u72 Z275 72),Z4652,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1362,Z6368,Z1362,Z1362⟩,⟨Z2232,(R (R Z7655 u24 24) u88 88),Z2232,Z2232⟩,Z3260⟩,⟨⟨(R u15 Z519 15),Z5050,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1495 93),Z6765,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u108 108),(R Z7777 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3578⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5458,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R Z1734 u38 38),Z7139,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2677 u84 84) u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4374,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z6008,Z1193,Z1193⟩,⟨(R (R u39 Z1999 39) u47 47),Z7557,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u72 Z329 72),Z4731,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1395,(R (R Z6458 u24 24) u88 88),Z1395,Z1395⟩,⟨(R Z2265 u60 60),(R (R Z7673 u24 24) u88 88),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3326⟩,⟨⟨Z562,Z5109,Z562,Z562⟩,⟨(R u93 Z1527 93),Z6812,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2513 113),Z3642⟩,⟨⟨Z926,Z5537,Z926,Z926⟩,⟨Z1811,(R (R Z7230 u24 24) u88 88),Z1811,Z1811⟩,(R Z2782 u120 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z6140,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z7580,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u65 Z446 65),Z4964,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1424 20),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2321 109),Z7699,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3422⟩,⟨⟨Z579,Z5133,Z579,Z579⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6833,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u113 Z2551 113),Z3719⟩,⟨⟨(R Z986 u84 84),Z5616,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R (R Z7308 u24 24) u88 88),Z1828,Z1828⟩,(R u56 Z2841 56),Z4095⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4531,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1341,Z6242,Z1341,Z1341⟩,⟨Z2180,(R (R Z7637 u24 24) u88 88),Z2180,Z2180⟩,Z3195⟩,⟨⟨Z496,Z5002,Z496,Z496⟩,⟨(R u29 Z1470 29),Z6586,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),Z7736,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5177,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,(R Z6863 u108 108),Z1645,Z1645⟩,(R u113 Z2602 113),Z3763⟩,⟨⟨(R u29 Z1050 29),Z5700,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1851,Z7349,Z1851,Z1851⟩,Z2965,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4151,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z5715,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u108 108),(R Z7370 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z195 1),Z4536,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z6260,Z1348,Z1348⟩,⟨(R Z2186 u108 108),(R (R (R Z7642 u24 24) u64 64) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3209⟩,⟨⟨Z501,Z5011,Z501,Z501⟩,⟨(R u93 Z1484 93),Z6608,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7747 u64 64),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3540⟩,⟨⟨(R Z718 u80 80),Z5186,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6958 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2613 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5846,Z1148,Z1148⟩,⟨(R u102 Z1973 102),(R (R Z7507 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3018⟩,⟨⟨(R u102 Z283 102),Z4671,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1380,Z6414,Z1380,Z1380⟩,⟨(R Z2239 u108 108),(R (R Z7661 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3294⟩,⟨⟨Z536,Z5091,Z536,Z536⟩,⟨Z1500,(R Z6772 u108 108),Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7795 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5489,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1750 102),(R (R Z7157 u64 64) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2719 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4404,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),Z6066,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2035 39),(R (R Z7567 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u72 Z392 72),Z4910,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1409,(R (R (R Z6468 u24 24) u88 88) u108 108),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3335⟩,⟨⟨Z567,Z5116,Z567,Z567⟩,⟨(R u93 Z1532 93),(R (R Z6820 u24 24) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2519 113),Z3653⟩,⟨⟨(R Z933 u84 84),Z5576,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z7235 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 (R u39 Z2795 39) 56),Z4066⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4471,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z6156,Z1321,Z1321⟩,⟨Z2138,Z7608,Z2138,Z2138⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z471,Z4980,Z471,Z471⟩,⟨Z1442,Z6536,Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R Z7711 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3463⟩,⟨⟨Z585,Z5142,Z585,Z585⟩,⟨(R u93 Z1580 93),(R Z6841 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2556 113),Z3729⟩,⟨⟨(R u20 Z997 20),Z5645,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1833,(R (R Z7335 u24 24) u88 88),Z1833,Z1833⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5736,Z1105,Z1105⟩,⟨(R Z1869 u108 108),Z7384,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u65 Z232 65),Z4551,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z6270,Z1353,Z1353⟩,⟨Z2197,(R (R Z7646 u24 24) u88 88),Z2197,Z2197⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z507,Z5019,Z507,Z507⟩,⟨(R u93 Z1488 93),(R Z6640 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z7760,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3564⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5437,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7083 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2617 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1170 u24 24),(R (R Z5982 u24 24) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1981 39),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u72 Z287 72),Z4702,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1384,(R Z6424 u108 108),Z1384,Z1384⟩,⟨Z2246,(R (R Z7665 u24 24) u88 88),Z2246,Z2246⟩,(R u124 Z3302 124)⟩,⟨⟨Z547,Z5097,Z547,Z547⟩,⟨(R u29 Z1504 29),Z6795,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z7804,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5501,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R Z7187 u64 64),Z1762,Z1762⟩,(R u102 Z2768 102),Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4422,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z6114,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z2067 102),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4916,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1413,(R (R Z6476 u24 24) u88 88),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨(R u16 Z572 16),Z5122,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1536 93),(R (R Z6824 u24 24) u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2525 49),Z3686⟩,⟨⟨(R u20 Z944 20),Z5596,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1821,Z7243,Z1821,Z1821⟩,Z2828,Z4078⟩⟩,⟨⟨⟨Z141,Z4506,Z141,Z141⟩,⟨Z1328,(R (R Z6186 u24 24) u88 88),Z1328,Z1328⟩,⟨Z2156,(R Z7622 u64 64),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z478,Z4986,Z478,Z478⟩,⟨(R u124 Z1449 124),Z6546,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2332 45),(R Z7716 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3493⟩,⟨⟨(R Z612 u80 80),Z5150,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1592 93),Z6848,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2578 49),Z3735⟩,⟨⟨(R u20 Z1004 20),Z5661,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1837,(R (R Z7339 u24 24) u88 88),Z1837,Z1837⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4170,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z5745,Z1128,Z1128⟩,⟨(R u109 (R u102 Z1906 102) 109),Z7496,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 Z2988 124)⟩,⟨⟨Z264,Z4572,Z264,Z264⟩,⟨Z1357,(R (R Z6356 u24 24) u88 88),Z1357,Z1357⟩,⟨(R Z2210 u47 47),(R (R Z7652 u24 24) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3246⟩,⟨⟨Z511,Z5042,Z511,Z511⟩,⟨(R u93 Z1492 93),Z6748,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u16 Z2453 16),Z7772,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3572⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5452,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7114 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u56 (R u20 Z2647 20) 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,Z5996,Z1186,Z1186⟩,⟨(R u39 Z1993 39),(R Z7530 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u102 Z293 102),Z4707,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1391,(R (R Z6452 u24 24) u88 88),Z1391,Z1391⟩,⟨Z2253,(R (R (R Z7669 u24 24) u88 88) u108 108),Z2253,Z2253⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z559 u79 79),Z5104,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1508 29),(R (R Z6806 u24 24) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R Z7819 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩,⟨⟨(R u20 Z894 20),Z5526,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1789,(R (R Z7215 u24 24) u88 88),Z1789,Z1789⟩,Z2778,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4450,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z6132,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R (R Z7575 u24 24) u88 88),Z2083,Z2083⟩,(R u124 Z3093 124)⟩,⟨⟨(R u1 Z408 1),Z4956,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1418 20),(R (R Z6484 u24 24) u88 88),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2318 109),Z7691,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3373⟩,⟨⟨(R u16 Z576 16),Z5128,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6830,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u49 Z2532 49),Z3710⟩,⟨⟨(R Z983 u84 84),Z5603,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,(R Z7274 u108 108),Z1825,Z1825⟩,(R (R Z2836 u103 103) u120 120),Z4083⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4515,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1333,Z6200,Z1333,Z1333⟩,⟨Z2161,(R (R Z7634 u24 24) u88 88),Z2161,Z2161⟩,(R Z3181 u64 64)⟩,⟨⟨Z489,Z4992,Z489,Z489⟩,⟨(R u124 Z1458 124),(R Z6576 u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),Z7733,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3506⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5156,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u16 Z1618 16),(R Z6855 u64 64),(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u49 Z2589 49),Z3758⟩,⟨⟨(R (R u20 Z1015 20) u24 24),Z5693,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1847,Z7345,Z1847,Z1847⟩,Z2946,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4183,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),Z5773,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1966 102),(R (R Z7503 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2997⟩,⟨⟨(R u72 Z276 72),Z4655,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1364,(R (R Z6402 u24 24) u88 88),Z1364,Z1364⟩,⟨Z2235,(R (R Z7656 u24 24) u88 88),Z2235,Z2235⟩,Z3261⟩,⟨⟨Z522,Z5056,Z522,Z522⟩,⟨(R u93 Z1496 93),(R (R Z6767 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7778 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3589⟩,⟨⟨(R u16 Z789 16),Z5459,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1735 u38 38),(R Z7145 u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2688 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,Z6016,Z1194,Z1194⟩,⟨(R (R u39 Z2001 39) u47 47),Z7558,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u72 Z332 72),Z4906,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1396,(R (R Z6460 u24 24) u88 88),Z1396,Z1396⟩,⟨(R Z2266 u60 60),(R (R Z7674 u24 24) u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3327⟩,⟨⟨(R Z563 u79 79),Z5110,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1528 93),Z6813,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2514 113),Z3644⟩,⟨⟨Z927,Z5540,Z927,Z927⟩,⟨(R Z1812 u103 103),(R (R (R Z7231 u24 24) u88 88) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2787,Z4050⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z6142 u108 108),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z7582,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u65 Z447 65),Z4965,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,Z6494,Z1425,Z1425⟩,⟨(R u109 Z2322 109),Z7703,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨Z580,Z5136,Z580,Z580⟩,⟨(R u29 Z1566 29),Z6834,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2552 113),Z3721⟩,⟨⟨Z988,Z5633,Z988,Z988⟩,⟨Z1829,(R Z7319 u64 64),Z1829,Z1829⟩,(R u56 Z2843 56),Z4096⟩⟩,⟨⟨⟨Z182,Z4532,Z182,Z182⟩,⟨Z1343,(R (R Z6246 u24 24) u88 88),Z1343,Z1343⟩,⟨Z2182,(R (R Z7638 u24 24) u88 88),Z2182,Z2182⟩,Z3205⟩,⟨⟨Z497,Z5005,Z497,Z497⟩,⟨(R u29 Z1473 29),Z6588,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R Z7740 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5178,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6864 u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2603 113),Z3769⟩,⟨⟨(R u29 Z1051 29),Z5701,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1854,Z7351,Z1854,Z1854⟩,(R Z2969 u60 60),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z5716,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u108 108),Z7375,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u1 Z200 1),Z4546,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1349,Z6262,Z1349,Z1349⟩,⟨Z2187,(R (R Z7643 u24 24) u88 88),Z2187,Z2187⟩,Z3211⟩,⟨⟨Z503,Z5014,Z503,Z503⟩,⟨(R u93 Z1485 93),Z6616,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7748 u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3542⟩,⟨⟨(R Z719 u80 80),Z5192,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6959 u24 24) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2614 113),Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,Z5862,Z1160,Z1160⟩,⟨(R u102 Z1974 102),(R (R Z7508 u24 24) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u72 Z284 72),Z4675,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1381,Z6416,Z1381,Z1381⟩,⟨(R Z2240 u108 108),(R (R Z7662 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z541,Z5092,Z541,Z541⟩,⟨(R u29 Z1501 29),(R Z6778 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R Z7797 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5492,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1751 102),Z7159,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2731,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),Z6068,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z7568 u24 24) u88 88),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4911,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1410,(R (R Z6470 u24 24) u88 88),Z1410,Z1410⟩,⟨(R u45 Z2309 45),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3337⟩,⟨⟨Z569,Z5117,Z569,Z569⟩,⟨(R u93 Z1533 93),(R (R Z6821 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2521 113),Z3680⟩,⟨⟨Z934,Z5579,Z934,Z934⟩,⟨Z1818,(R (R Z7236 u24 24) u88 88),Z1818,Z1818⟩,(R u56 Z2796 56),Z4070⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4494,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,Z6162,Z1322,Z1322⟩,⟨Z2150,(R Z7611 u64 64),Z2150,Z2150⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z472,Z4981,Z472,Z472⟩,⟨(R u124 Z1443 124),Z6540,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2328 109),(R Z7712 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3464⟩,⟨⟨Z593,Z5143,Z593,Z593⟩,⟨(R u93 Z1581 93),Z6842,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z3730⟩,⟨⟨(R u20 Z998 20),Z5646,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1834,(R (R (R Z7336 u24 24) u88 88) u108 108),Z1834,Z1834⟩,(R u56 (R Z2863 u24 24) 56),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5738,Z1114,Z1114⟩,⟨(R Z1870 u108 108),(R (R Z7489 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u65 Z233 65),Z4566,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,Z6272,Z1354,Z1354⟩,⟨Z2198,(R (R Z7647 u24 24) u88 88),Z2198,Z2198⟩,(R Z3237 u47 47)⟩,⟨⟨Z508,Z5020,Z508,Z508⟩,⟨(R u93 Z1489 93),(R Z6648 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R Z7762 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3566⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5438,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7094 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2626,Z3847⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1171 u24 24),(R (R Z5984 u24 24) u88 88),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1983 39),Z7516,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4703,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1385,Z6428,Z1385,Z1385⟩,⟨Z2247,(R (R (R Z7666 u24 24) u64 64) u88 88),Z2247,Z2247⟩,(R u124 Z3303 124)⟩,⟨⟨Z548,Z5100,Z548,Z548⟩,⟨(R u29 Z1505 29),Z6800,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z7809,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5502,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R (R Z7203 u24 24) u88 88),Z1765,Z1765⟩,Z2769,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),Z6118,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 (R u72 Z2069 72) 102),(R (R Z7572 u24 24) u88 88),(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4919,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1414,(R (R Z6478 u24 24) u88 88),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨Z573,Z5125,Z573,Z573⟩,⟨Z1553,(R (R Z6825 u24 24) u88 88),Z1553,Z1553⟩,(R u49 Z2526 49),Z3688⟩,⟨⟨Z962,Z5598,Z962,Z962⟩,⟨Z1822,Z7249,Z1822,Z1822⟩,Z2831,Z4079⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4510,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1329,(R (R Z6188 u24 24) u88 88),Z1329,Z1329⟩,⟨Z2157,(R Z7626 u64 64),Z2157,Z2157⟩,Z3158⟩,⟨⟨Z483,Z4989,Z483,Z483⟩,⟨Z1451,Z6548,Z1451,Z1451⟩,⟨(R u45 Z2333 45),(R (R Z7717 u64 64) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3495⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5151,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1594 93),(R Z6849 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2579 49),Z3737⟩,⟨⟨(R u20 Z1005 20),Z5666,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1838,(R (R Z7341 u24 24) u88 88),Z1838,Z1838⟩,(R u49 Z2895 49),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4171,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,Z5746,Z1139,Z1139⟩,⟨(R u102 Z1951 102),(R Z7500 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2990⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4583,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1359,Z6362,Z1359,Z1359⟩,⟨(R Z2211 u47 47),(R (R (R Z7653 u24 24) u88 88) u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3258⟩,⟨⟨Z512,Z5045,Z512,Z512⟩,⟨(R u93 Z1493 93),Z6753,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7774,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3575⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5454,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7137,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z2662 124),Z3855⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4367,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,Z6000,Z1187,Z1187⟩,⟨(R u39 Z1996 39),(R Z7538 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3032 124)⟩,⟨⟨Z300,Z4708,Z300,Z300⟩,⟨Z1392,(R (R Z6454 u24 24) u88 88),Z1392,Z1392⟩,⟨Z2260,(R (R (R Z7671 u24 24) u88 88) u108 108),Z2260,Z2260⟩,Z3323⟩,⟨⟨(R Z560 u79 79),Z5105,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1509 29),Z6807,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R Z7847 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3637⟩,⟨⟨(R u20 Z895 20),Z5532,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1799,(R (R Z7227 u24 24) u88 88),Z1799,Z1799⟩,(R u102 Z2779 102),Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4451,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z6134,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z7576 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z434 65),Z4960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R (R Z6486 u24 24) u88 88),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z7696 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩,⟨⟨(R u16 Z577 16),Z5131,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1557 29),Z6831,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2549 113),Z3716⟩,⟨⟨(R Z984 u84 84),Z5606,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1826,Z7279,Z1826,Z1826⟩,(R (R Z2837 u103 103) u120 120),Z4084⟩⟩,⟨⟨⟨Z176,Z4516,Z176,Z176⟩,⟨Z1335,Z6212,Z1335,Z1335⟩,⟨Z2162,(R (R Z7635 u24 24) u88 88),Z2162,Z2162⟩,(R Z3182 u64 64)⟩,⟨⟨Z491,Z4996,Z491,Z491⟩,⟨(R Z1460 u84 84),Z6578,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2356 109),(R Z7734 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3512⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5173,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6856 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2590 49),Z3759⟩,⟨⟨Z1042,Z5696,Z1042,Z1042⟩,⟨Z1848,(R Z7346 u108 108),Z1848,Z1848⟩,Z2953,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),Z5781,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z7504 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2999⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4656,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1368,(R (R Z6403 u24 24) u88 88),Z1368,Z1368⟩,⟨(R Z2236 u108 108),(R (R Z7658 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3263⟩,⟨⟨(R u15 Z524 15),Z5088,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1497 93),Z6768,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7781 u64 64) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3591⟩,⟨⟨(R u16 Z790 16),Z5462,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1736,Z7146,Z1736,Z1736⟩,(R u113 Z2708 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4379,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),Z6024,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z7560 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,Z3042⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4907,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1406,(R (R Z6462 u24 24) u88 88),Z1406,Z1406⟩,⟨(R Z2267 u60 60),(R (R Z7675 u24 24) u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3328⟩,⟨⟨(R Z564 u79 79),Z5113,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1529 93),(R Z6817 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2515 113),Z3647⟩,⟨⟨(R Z930 u84 84),Z5541,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z7232 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 (R u39 Z2790 39) 56),Z4051⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4466,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1309,Z6146,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z7583,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z455,Z4968,Z455,Z455⟩,⟨(R u20 Z1427 20),Z6500,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2323 109),(R Z7704 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩,⟨⟨(R u16 Z582 16),Z5137,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6838 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2553 113),Z3722⟩,⟨⟨(R u20 Z991 20),Z5636,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1830,(R (R Z7320 u24 24) u88 88),Z1830,Z1830⟩,(R u56 Z2846 56),Z4099⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4533,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1344,Z6254,Z1344,Z1344⟩,⟨(R Z2183 u108 108),(R (R Z7639 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3206⟩,⟨⟨Z498,Z5006,Z498,Z498⟩,⟨(R u29 Z1474 29),Z6594,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7741 u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3531⟩,⟨⟨Z671,Z5181,Z671,Z671⟩,⟨(R Z1654 u88 88),(R (R Z6868 u64 64) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2604 113),Z3771⟩,⟨⟨Z1065,Z5710,Z1065,Z1065⟩,⟨Z1856,(R Z7352 u64 64),Z1856,Z1856⟩,(R Z2970 u60 60),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4162,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z5732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,(R Z7379 u108 108),Z1867,Z1867⟩,Z2979⟩,⟨⟨(R u65 Z221 65),Z4547,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R Z6266 u108 108),Z1350,Z1350⟩,⟨(R Z2188 u108 108),(R (R Z7644 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z504,Z5015,Z504,Z504⟩,⟨(R u93 Z1486 93),(R Z6630 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),(R Z7749 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3543⟩,⟨⟨(R Z720 u80 80),Z5426,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6972 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2615 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z5868,Z1167,Z1167⟩,⟨(R u102 Z1975 102),(R (R Z7509 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u72 Z285 72),Z4687,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1382,Z6418,Z1382,Z1382⟩,⟨Z2243,(R (R Z7663 u24 24) u88 88),Z2243,Z2243⟩,(R u124 Z3297 124)⟩,⟨⟨Z542,Z5095,Z542,Z542⟩,⟨(R u29 Z1502 29),Z6793,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),(R Z7799 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5494,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1755 102),Z7177,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2734,Z3877⟩⟩,⟨⟨⟨Z88,Z4418,Z88,Z88⟩,⟨Z1200,Z6080,Z1200,Z1200⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7569 u24 24) u88 88),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4914,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1411,(R (R Z6472 u24 24) u88 88),Z1411,Z1411⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z7682 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3339⟩,⟨⟨(R u16 Z570 16),Z5120,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2522,Z3682⟩,⟨⟨Z936,Z5580,Z936,Z936⟩,⟨Z1819,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1819,Z1819⟩,(R u56 (R u39 Z2797 39) 56),Z4074⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4495,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1323,Z6170,Z1323,Z1323⟩,⟨Z2151,(R Z7614 u108 108),Z2151,Z2151⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z473,Z4984,Z473,Z473⟩,⟨Z1445,(R Z6542 u108 108),Z1445,Z1445⟩,⟨Z2329,(R Z7714 u108 108),Z2329,Z2329⟩,Z3465⟩,⟨⟨Z599,Z5146,Z599,Z599⟩,⟨(R u93 Z1583 93),Z6843,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2558 113),Z3732⟩,⟨⟨(R u20 Z999 20),Z5653,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1835,(R (R Z7337 u24 24) u88 88),Z1835,Z1835⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),Z5741,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z7490,Z1871,Z1871⟩,(R u124 Z2986 124)⟩,⟨⟨Z244,Z4568,Z244,Z244⟩,⟨Z1355,Z6278,Z1355,Z1355⟩,⟨Z2199,(R (R Z7648 u24 24) u88 88),Z2199,Z2199⟩,Z3242⟩,⟨⟨Z509,Z5036,Z509,Z509⟩,⟨(R u93 Z1490 93),(R (R Z6651 u64 64) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z7769 u108 108),Z2435,Z2435⟩,Z3568⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5441,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7107 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2628,Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),Z5988,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1984 39),Z7517,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4704,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1386,Z6434,Z1386,Z1386⟩,⟨Z2249,(R (R (R Z7667 u24 24) u88 88) u108 108),Z2249,Z2249⟩,Z3306⟩,⟨⟨Z554,Z5101,Z554,Z554⟩,⟨(R u29 Z1506 29),Z6801,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R Z7814 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5510,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1770 39),Z7206,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u102 Z2770 102),Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4427,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 (R u72 Z2071 72) 102),(R (R Z7573 u24 24) u88 88),(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4920,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u20 Z1415 20),(R (R Z6480 u24 24) u88 88),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2316 109),Z7689,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3355⟩,⟨⟨Z574,Z5126,Z574,Z574⟩,⟨(R u29 Z1554 29),(R (R Z6826 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2530 49),Z3707⟩,⟨⟨Z979,Z5601,Z979,Z979⟩,⟨Z1823,Z7266,Z1823,Z1823⟩,(R (R Z2834 u103 103) u120 120),Z4080⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4511,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1330,Z6194,Z1330,Z1330⟩,⟨Z2158,(R Z7631 u64 64),Z2158,Z2158⟩,(R Z3179 u64 64)⟩,⟨⟨Z486,Z4990,Z486,Z486⟩,⟨(R u124 Z1452 124),Z6572,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2335 45),(R Z7722 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3498⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5152,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1604 u79 79),Z6850,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u49 Z2587 49),Z3739⟩,⟨⟨(R u20 Z1009 20),Z5667,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1840,(R (R (R Z7342 u24 24) u64 64) u88 88),Z1840,Z1840⟩,(R u113 Z2921 113),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5752,Z1140,Z1140⟩,⟨(R u102 Z1962 102),(R (R Z7501 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2991⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4587,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1360,Z6366,Z1360,Z1360⟩,⟨(R Z2212 u47 47),(R (R Z7654 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3259⟩,⟨⟨(R u15 Z518 15),Z5049,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1494 93),(R Z6763 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,(R Z7776 u108 108),Z2469,Z2469⟩,Z3577⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5457,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1712,(R Z7138 u108 108),Z1712,Z1712⟩,(R u124 Z2668 124),Z3856⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4370,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,(R Z6004 u108 108),Z1191,Z1191⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z7551 u64 64) u108 108),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4730,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1394,(R (R Z6456 u24 24) u88 88),Z1394,Z1394⟩,⟨(R Z2263 u60 60),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3324⟩,⟨⟨(R Z561 u79 79),Z5108,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1510 29),Z6810,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2512 113),Z3639⟩,⟨⟨Z908,Z5535,Z908,Z908⟩,⟨Z1800,(R (R Z7229 u24 24) u88 88),Z1800,Z1800⟩,(R u102 Z2780 102),Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z6136,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u65 Z441 65),Z4961,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1421 20),(R (R Z6488 u24 24) u88 88),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2320 109),(R Z7698 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3420⟩,⟨⟨(R u16 Z578 16),Z5132,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1564 29),(R Z6832 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2550 113),Z3718⟩,⟨⟨(R Z985 u84 84),Z5612,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,Z7284,Z1827,Z1827⟩,(R (R Z2838 u103 103) u120 120),Z4094⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4527,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1336,Z6238,Z1336,Z1336⟩,⟨Z2171,(R (R (R Z7636 u24 24) u88 88) u108 108),Z2171,Z2171⟩,Z3183⟩,⟨⟨Z492,Z4997,Z492,Z492⟩,⟨(R u29 Z1469 29),Z6580,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7735,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3521⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5176,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1639,Z6857,Z1639,Z1639⟩,(R u49 Z2591 49),Z3762⟩,⟨⟨(R u29 Z1044 29),Z5697,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z7347,Z1850,Z1850⟩,Z2964,Z4142⟩⟩⟩,⟨⟨⟨⟨Z35,Z4187,Z35,Z35⟩,⟨(R Z1145 u88 88),Z5782,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1971 102),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z3012⟩,⟨⟨Z281,Z4667,Z281,Z281⟩,⟨Z1369,(R (R Z6404 u24 24) u88 88),Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u15 Z529 15),Z5089,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1498 93),Z6770,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2485 u80 80),Z7783,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3593⟩,⟨⟨(R u16 Z796 16),Z5468,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1737 u38 38),(R Z7151 u64 64),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2713 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4402,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),(R (R Z6054 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z7563 u64 64),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,Z3044⟩,⟨⟨(R u72 Z380 72),Z4908,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1407,(R (R Z6464 u24 24) u88 88),Z1407,Z1407⟩,⟨(R Z2268 u60 60),(R (R Z7676 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3331⟩,⟨⟨Z565,Z5114,Z565,Z565⟩,⟨(R u93 Z1530 93),(R (R Z6818 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2516 113),Z3651⟩,⟨⟨(R Z931 u84 84),Z5546,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1814 u103 103),(R (R Z7233 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2791 56),Z4052⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4467,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1311,Z6148,Z1311,Z1311⟩,⟨(R u109 Z2128 109),(R Z7587 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z459,Z4969,Z459,Z459⟩,⟨(R u20 Z1430 20),(R Z6508 u108 108),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2324 109),(R Z7705 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩,⟨⟨(R u16 Z583 16),Z5138,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1568 29),Z6839,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2554 113),Z3725⟩,⟨⟨(R u20 Z992 20),Z5638,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1831,(R (R Z7332 u24 24) u88 88),Z1831,Z1831⟩,(R u56 Z2852 56),Z4102⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4534,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1345,Z6256,Z1345,Z1345⟩,⟨(R Z2184 u108 108),(R (R Z7640 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3207⟩,⟨⟨Z499,Z5007,Z499,Z499⟩,⟨(R u29 Z1477 29),(R Z6604 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z7742,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3536⟩,⟨⟨(R u16 Z682 16),Z5182,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1655 u80 80),(R Z6873 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2605 113),Z3774⟩,⟨⟨(R u93 Z1070 93),Z5711,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z7362,Z1860,Z1860⟩,(R Z2972 u60 60),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24784 ok24784)
