import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s28857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668115996718) (lf 140753461166160) (lf 57349)) (node (lf 3691421747) (lf 1008916279908171830) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 107762542051396) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 9076689878363098628116) (lf 3244301) (lf 3244301))) (node (node (lf 109960827576454) (lf 116557896925268) (lf 109960827576454) (lf 109960827576454)) (node (lf 516147) (lf 15033090126) (lf 516147) (lf 516147)) (node (lf 1876163) (lf 9002686722688942260232) (lf 1876163) (lf 1876163)) (node (lf 3440987) (lf 8781713111068560949270) (lf 3440987) (lf 3440987))) (node (node (lf 117110136283283) (lf 116558836449364) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747322053) (lf 698140415144149006) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 8781623031379431981064) (lf 62129722466349) (lf 62129722466349)) (node (lf 12886237342) (lf 972868784883105830) (lf 12886237342) (lf 12886237342))) (node (node (lf 1035927981061849222) (lf 105564793847854) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097415308) (lf 1062939682415673380) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664461493) (lf 8781397854696597929998) (lf 139104664461493) (lf 139104664461493)) (node (lf 123157516673078) (lf 140753461166128) (lf 123157516673078) (lf 123157516673078)))) (node (node (node (lf 1597587) (lf 94567664369708) (lf 1597587) (lf 1597587)) (node (lf 101716973740181) (lf 109964048384072) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 1130534361642156102) (lf 1810635) (lf 1810635)) (node (lf 3227943) (lf 9076897043945958047764) (lf 3227943) (lf 3227943))) (node (node (lf 112709673787531) (lf 1080958479173025836) (lf 112709673787531) (lf 112709673787531)) (node (lf 1400987) (lf 698139315229851656) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549)) (node (lf 3342703) (lf 1153012775078117412) (lf 3342703) (lf 3342703))) (node (node (lf 100066162565254) (lf 864790096044785708) (lf 100066162565254) (lf 100066162565254)) (node (lf 98531217821732469624815622) (lf 1130534357884059662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590573) (lf 7231862344203410636812) (lf 139104127590573) (lf 139104127590573)) (node (lf 138549405139068) (lf 1153030367398641702) (lf 138549405139068) (lf 138549405139068))) (node (node (lf 26941055082509) (lf 1008918478394589230) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884099148) (lf 1130512369261789222) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 135805928259766) (lf 1153056754067488782) (lf 135805928259766) (lf 135805928259766)) (node (lf 138551351337084) (lf 1071975470918910040) (lf 138551351337084) (lf 138551351337084)))) (node (node (node (lf 11074183301) (lf 954862086713409588) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 131954281152598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761941) (lf 1099008061853302892) (lf 761941) (lf 761941)) (node (lf 3391803) (lf 8781397859094644441110) (lf 3391803) (lf 3391803))) (node (node (lf 87420906365067) (lf 1135006072748081204) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564735) (lf 972862740790706184) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 1098953083654111240) (lf 7986798663) (lf 7986798663)) (node (lf 3473789) (lf 1071957877390688292) (lf 3473789) (lf 3473789))) (node (node (lf 172045) (lf 123158188621868) (lf 172045) (lf 172045)) (node (lf 48933166948361) (lf 1130533258775068692) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436268774) (lf 1062950676525318156) (lf 131957436268774) (lf 131957436268774)) (node (lf 1080971124496269356) (lf 107764488110128) (lf 1080971124496269356) (lf 1080971124496269356))) (node (node (lf 1062952877763674276) (lf 9298239972726016966702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632852) (lf 16845832240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711436585126035516) (lf 9076536755975767752724) (lf 1711436585126035516) (lf 1711436585126035516)) (node (lf 1135019264605519939) (lf 9076689904751377694788) (lf 1135019264605519939) (lf 1135019264605519939)))) (node (node (node (lf 13355786375) (lf 15033958544) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669463) (lf 9298239987019668127816) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034212510) (lf 7305577260705321746440) (lf 15034212510) (lf 15034212510)) (node (lf 3359055) (lf 1107986673470193686) (lf 3359055) (lf 3359055))) (node (node (lf 9731948684) (lf 918844285750181960) (lf 9731948684) (lf 9731948684)) (node (lf 140750441922744) (lf 1130494775330652172) (lf 140750441922744) (lf 140750441922744)) (node (lf 131956832239816) (lf 9002893888271801679880) (lf 131956832239816) (lf 131956832239816)) (node (lf 12886237328) (lf 1071946878650286116) (lf 12886237328) (lf 12886237328))) (node (node (lf 88255274414894044026257412) (lf 1135001672419491884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 1062934734277804054) (lf 1679437) (lf 1679437)) (node (lf 17248952559) (lf 6124994650483552600078) (lf 17248952559) (lf 17248952559)) (node (lf 1135002771931029550) (lf 1071965570347876400) (lf 1135002771931029550) (lf 1135002771931029550))) (node (node (lf 131403384971431) (lf 954862082821095476) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834291348) (lf 138005219033136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224555201) (lf 1107966880112836628) (lf 141304224555201) (lf 141304224555201)) (node (lf 1135023667417153620) (lf 1107994367903793222) (lf 1135023667417153620) (lf 1135023667417153620))))) (node (node (node (node (lf 1138821) (lf 112160790413388) (lf 9076861052532334362712) (lf 1138821)) (node (lf 12282388627) (lf 9298077847537477845046) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 1130533261996294212) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326223) (lf 1071938082557263892) (lf 3326223) (lf 3326223))) (node (node (lf 9597722763) (lf 131951059927126) (lf 9597722763) (lf 9597722763)) (node (lf 1564861) (lf 138553498501198) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 828752500516749320) (lf 1892547) (lf 1892547)) (node (lf 3162467) (lf 1153052356557783062) (lf 3162467) (lf 3162467))) (node (node (lf 116560313360530) (lf 15033679958) (lf 116560313360530) (lf 116560313360530)) (node (lf 117111478853765) (lf 85221681004558) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104396091627) (lf 9076861008551869251592) (lf 139104396091627) (lf 139104396091627)) (node (lf 112160789856323) (lf 1107976775717486630) (lf 112160789856323) (lf 112160789856323))) (node (node (lf 3288653833) (lf 1080969475363045422) (lf 3288653833) (lf 3288653833)) (node (lf 61029271347279) (lf 1130537657895387172) (lf 61029271347279) (lf 61029271347279)) (node (lf 1135041812513849524) (lf 78070694674446) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 12886237262) (lf 107764488208452) (lf 12886237262) (lf 12886237262)))) (node (node (node (lf 4630585349) (lf 810743600102408238) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447589) (lf 123158994092108) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 138003205521488) (lf 1827019) (lf 1827019)) (node (lf 3457325) (lf 738672805482364950) (lf 3457325) (lf 3457325))) (node (node (lf 112711552868493) (lf 95668115456046) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074925) (lf 747682759421771784) (lf 4094074925) (lf 4094074925)) (node (lf 1876165) (lf 8707610875103090622472) (lf 1876165) (lf 1876165)) (node (lf 3252619) (lf 90165322580004) (lf 3252619) (lf 3252619))) (node (node (lf 5972877333) (lf 8855247897879028072492) (lf 5972877333) (lf 5972877333)) (node (lf 1035937878814244998) (lf 738675560972320788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855504637150434525356) (lf 8781388846397831544844) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 810742501865848876) (lf 1098969576328790054) (lf 810742501865848876) (lf 810742501865848876))) (node (node (lf 90673421238059478307651620) (lf 123156979892270) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 1130522264866586662) (lf 5839167571) (lf 5839167571)) (node (lf 7986913369) (lf 7969669061156398088212) (lf 7986913369) (lf 7986913369)) (node (lf 109962102227016) (lf 1099008063799459948) (lf 109962102227016) (lf 109962102227016)))) (node (node (node (lf 1543577607) (lf 105565331259446) (lf 1543577607) (lf 1543577607)) (node (lf 11437512784544503578662) (lf 1135039060378615920) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 140754334613612) (lf 15101305045) (lf 15101305045)) (node (lf 3178821) (lf 82468741185558) (lf 3178821) (lf 3178821))) (node (node (lf 96217938927759) (lf 954863187164561462) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953575607) (lf 1071941932593037320) (lf 12953575607) (lf 12953575607)) (node (lf 1892551) (lf 891813890416492552) (lf 1892551) (lf 1892551)) (node (lf 3383707) (lf 882795692287361060) (lf 3383707) (lf 3383707))) (node (node (lf 999886538786652302) (lf 900814488709169196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14564270279) (lf 1130537656821645332) (lf 14564270279) (lf 14564270279)) (node (lf 131957436235950) (lf 1153029266142167052) (lf 131957436235950) (lf 131957436235950)) (node (lf 819750800632234030) (lf 129754720993328) (lf 819750800632234030) (lf 819750800632234030))) (node (node (lf 1062952877763625100) (lf 954868686199095348) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 138001997414448) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304224653501) (lf 7231871355800711905300) (lf 141304224653501) (lf 141304224653501)) (node (lf 5772001347) (lf 1071964470836330564) (lf 5772001347) (lf 5772001347)))) (node (node (node (lf 11208417415) (lf 109960827093064) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 1080976068271784012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095064) (lf 8781316786604770230280) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244369) (lf 1153029266813255702) (lf 3244369) (lf 3244369))) (node (node (lf 10134659219) (lf 123158725378120) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 882790748511567884) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 7969885227341442498568) (lf 7449976939) (lf 7449976939)) (node (lf 116557896908867) (lf 8707836070477622345764) (lf 116557896908867) (lf 116557896908867))) (node (node (lf 1026919682631049378) (lf 1080987067414872108) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928551661581) (lf 140754333909014) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691)) (node (lf 954862087988478004) (lf 129749620490288) (lf 954862087988478004) (lf 954862087988478004))) (node (node (lf 131403384938639) (lf 1080962874132316212) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834326425623) (lf 108864000450630) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304157438144) (lf 972878684514615316) (lf 141304157438144) (lf 141304157438144)) (node (lf 138546787303491) (lf 1153051260267364422) (lf 138546787303491) (lf 138546787303491))))) (node (node (node (node (lf 1138823) (lf 15033680016) (lf 9076870070726705397868) (lf 1138823)) (node (lf 1482805) (lf 8855392018564662329398) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 1130538759554515012) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 9002983966861419020308) (lf 3473693) (lf 3473693))) (node (node (lf 13624270987) (lf 1135039057157390448) (lf 13624270987) (lf 13624270987)) (node (lf 2056381) (lf 1135030265627770964) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 7969732104954111623176) (lf 1925283) (lf 1925283)) (node (lf 3178861) (lf 7231871364596804927524) (lf 3178861) (lf 3178861))) (node (node (lf 1237015) (lf 138553498779772) (lf 1237015) (lf 1237015)) (node (lf 7822338331541218279556) (lf 882790748645785614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307900154029) (lf 1153056753664835592) (lf 130307900154029) (lf 130307900154029)) (node (lf 116558836432963) (lf 1062950678270148646) (lf 116558836432963) (lf 116558836432963))) (node (node (lf 11745468587) (lf 7822320302841473335342) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 140754334023716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974963) (lf 7969885230639977381902) (lf 974963) (lf 974963)) (node (lf 116561118134339) (lf 108863999836230) (lf 116561118134339) (lf 116561118134339)))) (node (node (node (lf 4630814725) (lf 95667175997486) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025317) (lf 15033958478) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 138004682096720) (lf 2056403) (lf 2056403)) (node (lf 3375413) (lf 7969732112650693017622) (lf 3375413) (lf 3375413))) (node (node (lf 7527046280383705464964) (lf 1080959578684653614) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8389107757) (lf 101165472743432) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 1153012773199069192) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 1098968476816900132) (lf 3449251) (lf 3449251))) (node (node (lf 172041) (lf 819749695416352812) (lf 172041) (lf 172041)) (node (lf 44535120453701) (lf 137998641790996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 76971183046668) (lf 1957999) (lf 1957999)) (node (lf 918841537910636588) (lf 9076770953051996094502) (lf 918841537910636588) (lf 918841537910636588))) (node (node (lf 90673421238059478307602444) (lf 1008922876441165870) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1089987672217763986) (lf 1130534359494672422) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 25233899608) (lf 9076473705580984451092) (lf 25233899608) (lf 25233899608)) (node (lf 954875276826345539) (lf 1108016362565845102) (lf 954875276826345539) (lf 954875276826345539)))) (node (node (node (lf 2617368583) (lf 100065222508598) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730988573316399126) (lf 123158724722760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353237) (lf 140754334695542) (lf 16980353237) (lf 16980353237)) (node (lf 3162439) (lf 140747555078166) (lf 3162439) (lf 3162439))) (node (node (lf 783705509597364358) (lf 109964048973896) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819292319) (lf 140754333794312) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 1071957875511640072) (lf 16040911015) (lf 16040911015)) (node (lf 3506559) (lf 891802891542118436) (lf 3506559) (lf 3506559))) (node (node (lf 303139) (lf 918828887755554860) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 747682760361295894) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946225) (lf 8707836057283482812428) (lf 62129856946225) (lf 62129856946225)) (node (lf 918829992434565166) (lf 891820483057057840) (lf 918829992434565166) (lf 918829992434565166))) (node (node (lf 61026184060943) (lf 7822320306140008218676) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307415701) (lf 138003205521456) (lf 119311307415701) (lf 119311307415701)) (node (lf 9335178535360133824700) (lf 9002758786880050085908) (lf 9335178535360133824700) (lf 9335178535360133824700)) (node (lf 138546787237955) (lf 9076770969544670511172) (lf 138546787237955) (lf 138546787237955)))) (node (node (node (lf 1122313) (lf 954875280852942924) (lf 1122313) (lf 1122313)) (node (lf 106115288719541) (lf 1080976068271849548) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589652184) (lf 675614714117668872) (lf 140752589652184) (lf 140752589652184)) (node (lf 3424597) (lf 9076689879462610255894) (lf 3424597) (lf 3424597))) (node (node (lf 14161207443) (lf 123158993813580) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 137998105182220) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1153030365385375752) (lf 16040943819) (lf 16040943819)) (node (lf 138549405024380) (lf 8781713118765142343716) (lf 138549405024380) (lf 138549405024380))) (node (node (lf 1368103) (lf 810743596210094126) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 137999715532836) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 7305649321597894688782) (lf 2007157) (lf 2007157)) (node (lf 123157382455348) (lf 1062968266563715120) (lf 123157382455348) (lf 123157382455348))) (node (node (lf 1071961176664260750) (lf 9298239976024551850036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 129754721378412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 1107986673335975956) (lf 3187075) (lf 3187075)) (node (lf 131956429316208) (lf 1062968266563715152) (lf 131956429316208) (lf 131956429316208))))) (node (node (node (node (lf 1204363) (lf 819749699845537836) (lf 1153055660998295662) (lf 1204363)) (node (lf 11363716799950764785700) (lf 1135030263614505014) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 680011) (lf 1130522267014070342) (lf 680011) (lf 680011)) (node (lf 3195173) (lf 9076861015148939018260) (lf 3195173) (lf 3195173))) (node (node (lf 3020005387) (lf 918828892587393068) (lf 3020005387) (lf 3020005387)) (node (lf 2056383) (lf 1135039062526099568) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 9076536749378697986056) (lf 1876069) (lf 1876069)) (node (lf 3162479) (lf 8707610890496253411364) (lf 3162479) (lf 3162479))) (node (node (lf 819742003734659206) (lf 783720898397323308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 47834058006599) (lf 85221681266702) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091597) (lf 675616915288408076) (lf 139104396091597) (lf 139104396091597)) (node (lf 15033720990) (lf 882796791798988838) (lf 15033720990) (lf 15033720990))) (node (node (lf 15772016811) (lf 9298059828740921819182) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434569) (lf 138001058676774) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798679) (lf 8781623034677966864398) (lf 7986798679) (lf 7986798679)) (node (lf 13087801430) (lf 118759604551760) (lf 13087801430) (lf 13087801430)))) (node (node (node (lf 13221568645) (lf 105565197041716) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 123159530963028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 1062968269717995608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359031) (lf 1153011674626949142) (lf 3359031) (lf 3359031))) (node (node (lf 1171471) (lf 954862087652933684) (lf 1171471) (lf 1171471)) (node (lf 16980123837) (lf 891797947497889800) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 74772159791112) (lf 1892455) (lf 1892455)) (node (lf 3375485) (lf 891813892295540772) (lf 3375485) (lf 3375485))) (node (node (lf 1261056275651919880) (lf 918839888643194924) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 44535120453641) (lf 891797948303196180) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449731119) (lf 1107962482066325516) (lf 7449731119) (lf 7449731119)) (node (lf 94568939438124) (lf 9076870032243798425638) (lf 94568939438124) (lf 94568939438124))) (node (node (lf 130304812884133) (lf 1080959575597432878) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610133) (lf 1130538757541249062) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056427) (lf 7305649324896429572116) (lf 2056427) (lf 2056427)) (node (lf 1080976068271767587) (lf 891820483728162884) (lf 1080976068271767587) (lf 1080976068271767587)))) (node (node (node (lf 4765048839) (lf 112163072114764) (lf 4765048839) (lf 4765048839)) (node (lf 105015777091751) (lf 8855392028460266979400) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054863) (lf 5534689829625983565832) (lf 6376054863) (lf 6376054863)) (node (lf 3342663) (lf 972878684648833046) (lf 3342663) (lf 3342663))) (node (node (lf 79724190736521) (lf 12886196310) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115624304824) (lf 698140415009931276) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175128777) (lf 7305793433487435923464) (lf 16175128777) (lf 16175128777)) (node (lf 94568939913260) (lf 9076689887159191650340) (lf 94568939913260) (lf 94568939913260))) (node (node (lf 1400995) (lf 954857684640317484) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 882790749182656534) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792662171696) (lf 1153052355886694412) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 954858784151855150) (lf 140750642249776) (lf 954858784151855150) (lf 954858784151855150))) (node (node (lf 91277957880799342247591950) (lf 8855355988668131672116) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8117540287063797563540) (lf 138004682096688) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 210014103650366) (lf 81369229557780) (lf 210014103650366) (lf 210014103650366)) (node (lf 123159530987604) (lf 972886377069412422) (lf 123159530987604) (lf 123159530987604)))) (node (node (node (lf 110510650499205) (lf 9664381006) (lf 110510650499205) (lf 110510650499205)) (node (lf 12886417588) (lf 9298239989218691383372) (lf 12886417588) (lf 12886417588)) (node (lf 106994141370981130044981282) (lf 675614716265152520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424599) (lf 1107967979624726550) (lf 3424599) (lf 3424599))) (node (node (lf 434197) (lf 10603905102) (lf 434197) (lf 434197)) (node (lf 97926090784102505085681668) (lf 1071941932861472780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 1098953083654373384) (lf 1941613) (lf 1941613)) (node (lf 95668451655726) (lf 101166210220070) (lf 95668451655726) (lf 95668451655726))) (node (node (lf 127005875364007) (lf 7822239238048180518958) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 1130511269615927332) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852433461) (lf 8781388847497343172622) (lf 7852433461) (lf 7852433461)) (node (lf 1135014320561684532) (lf 1071986461069115440) (lf 1135014320561684532) (lf 1135014320561684532))) (node (node (lf 7583703087) (lf 1080969475899916342) (lf 7583703087) (lf 7583703087)) (node (lf 1777753) (lf 138005085356148) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 9076680871163843870740) (lf 3547567) (lf 3547567)) (node (lf 1135039058432458864) (lf 1108015258624950352) (lf 1135039058432458864) (lf 1135039058432458864)))))) (node (node (node (node (node (lf 90117) (lf 98966650880052) (lf 140753863868496) (lf 90117)) (node (lf 12282405043) (lf 8855337975369133785142) (lf 12282405043) (lf 12282405043)) (node (lf 729175) (lf 138001863278660) (lf 729175) (lf 729175)) (node (lf 3162383) (lf 1153030366190682132) (lf 3162383) (lf 3162383))) (node (node (lf 109960827576452) (lf 123159530569812) (lf 109960827576452) (lf 109960827576452)) (node (lf 516139) (lf 131948912230478) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 9076473698983914684424) (lf 1876131) (lf 1876131)) (node (lf 3490139) (lf 9076861016248450646038) (lf 3490139) (lf 3490139))) (node (node (lf 117110136283269) (lf 123159530684500) (lf 117110136283269) (lf 117110136283269)) (node (lf 125907840344261) (lf 738675560569667598) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792429613) (lf 9076770936559321677832) (lf 68726792429613) (lf 68726792429613)) (node (lf 12886196291) (lf 1062940778772693030) (lf 12886196291) (lf 12886196291))) (node (node (lf 8486322024707295297670) (lf 954868685796442158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 1130533259848810532) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664330421) (lf 1153012773601722382) (lf 139104664330421) (lf 139104664330421)) (node (lf 123158390030390) (lf 140753863868464) (lf 123158390030390) (lf 123158390030390)))) (node (node (node (lf 7158066364012550996100) (lf 123156846215212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025331) (lf 123158725656648) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056413) (lf 1130537660177088582) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 1153055654958497812) (lf 3309863) (lf 3309863))) (node (node (lf 112711552835723) (lf 1135001674701570092) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056363) (lf 698140414741495816) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 7305658325498614562824) (lf 6778560549) (lf 6778560549)) (node (lf 3375473) (lf 101166076002340) (lf 3375473) (lf 3375473))) (node (node (lf 819742003734659206) (lf 7527082324569524437036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 98531217821735768159698950) (lf 1098963530759962638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127393965) (lf 7305649320498383061004) (lf 139104127393965) (lf 139104127393965)) (node (lf 138549069316163) (lf 972868784883367974) (lf 138549069316163) (lf 138549069316163))) (node (node (lf 59926672416805) (lf 9298077843139431333934) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271052884099144) (lf 91269867634726) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16577872054) (lf 675621311187435540) (lf 16577872054) (lf 16577872054)) (node (lf 138551351017539) (lf 1098997068683182168) (lf 138551351017539) (lf 138551351017539)))) (node (node (node (lf 13221666949) (lf 98965710880820) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 138551351017558) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 1130537662727225452) (lf 8389369933) (lf 8389369933)) (node (lf 3522875) (lf 9076545764274534137878) (lf 3522875) (lf 3522875))) (node (node (lf 96216999387275) (lf 105565331374134) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228309039) (lf 1130522262853320712) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 1107960283043069960) (lf 6912794663) (lf 6912794663)) (node (lf 3506557) (lf 1098979475154960420) (lf 3506557) (lf 3506557))) (node (node (lf 1279072875734794252) (lf 1080969475228827692) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 48933703852041) (lf 1071941933398343700) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913796782) (lf 7969876222341210996748) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1135001675037114412) (lf 108863999754288) (lf 1135001675037114412) (lf 1135001675037114412))) (node (node (lf 1062944631225090188) (lf 7822239241346715402292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400518164) (lf 107762541953072) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088509751603462204) (lf 1153011674492731412) (lf 14020088509751603462204) (lf 14020088509751603462204)) (node (lf 1135019269370642508) (lf 1153030369411907652) (lf 1135019269370642508) (lf 1135019269370642508)))) (node (node (node (lf 10134610055) (lf 131954281414768) (lf 10134610055) (lf 10134610055)) (node (lf 135801968320663) (lf 954875276826361932) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490649) (lf 666607517010395144) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457359) (lf 7305793441184017317910) (lf 3457359) (lf 3457359))) (node (node (lf 9731948680) (lf 109961766617160) (lf 9731948680) (lf 9731948680)) (node (lf 140750441906360) (lf 85221546786828) (lf 140750441906360) (lf 140750441906360)) (node (lf 15436906696) (lf 9076680864566774104072) (lf 15436906696) (lf 15436906696)) (node (lf 12886081603) (lf 1098968476817162276) (lf 12886081603) (lf 12886081603))) (node (node (lf 99517413499013) (lf 8855392013067104190508) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 1071941933532561430) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248952557) (lf 675618012652552206) (lf 17248952557) (lf 17248952557)) (node (lf 1135014320159031342) (lf 1107994367903711280) (lf 1135014320159031342) (lf 1135014320159031342))) (node (node (lf 131403384971407) (lf 1008922876843819060) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 17181138992) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419248833) (lf 140747420860436) (lf 141303419248833) (lf 141303419248833)) (node (lf 15033720918) (lf 8707836089169320017990) (lf 15033720918) (lf 15033720918))))) (node (node (node (node (lf 1204357) (lf 10604380238) (lf 9076870059731589120088) (lf 1204357)) (node (lf 16308953267) (lf 100061330128950) (lf 16308953267) (lf 16308953267)) (node (lf 15034163412) (lf 1071964473856475204) (lf 15034163412) (lf 15034163412)) (node (lf 3424537) (lf 1098959680724140052) (lf 3424537) (lf 3424537))) (node (node (lf 11476770955) (lf 138548129792086) (lf 11476770955) (lf 11476770955)) (node (lf 1548467) (lf 1135039055815114830) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 7231862342004387381256) (lf 1892515) (lf 1892515)) (node (lf 3195235) (lf 1153056754604359702) (lf 3195235) (lf 3195235))) (node (node (lf 954862087049461892) (lf 131951999451222) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377247941) (lf 137998239137806) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057873101) (lf 1153051256106614792) (lf 132507057873101) (lf 132507057873101)) (node (lf 112163273556044) (lf 140748628820006) (lf 112163273556044) (lf 112163273556044))) (node (node (lf 3288637449) (lf 1135012670891589678) (lf 3288637449) (lf 3288637449)) (node (lf 61028331806735) (lf 1107975678689460260) (lf 61028331806735) (lf 61028331806735)) (node (lf 1103514964915290292) (lf 972855590743572494) (lf 1103514964915290292) (lf 1103514964915290292)) (node (lf 12885540931) (lf 972885284000301124) (lf 12885540931) (lf 12885540931)))) (node (node (node (lf 2483134469) (lf 105564794388526) (lf 2483134469) (lf 2483134469)) (node (lf 103916265447573) (lf 1080976073640771660) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 129752774836304) (lf 2056415) (lf 2056415)) (node (lf 3359023) (lf 7231862349700968775702) (lf 3359023) (lf 3359023))) (node (node (lf 112711552835717) (lf 954858789118050350) (lf 112711552835717) (lf 112711552835717)) (node (lf 499765) (lf 1130494775062216712) (lf 499765) (lf 499765)) (node (lf 1876133) (lf 8781397851398063046664) (lf 1876133) (lf 1876133)) (node (lf 3375481) (lf 972867685371478052) (lf 3375481) (lf 3375481))) (node (node (lf 188425) (lf 9297969755648862617644) (lf 188425) (lf 188425)) (node (lf 1035937878814244998) (lf 747682760227078164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298240007368015970476) (lf 101164465389580) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 819749701120606252) (lf 1107976775717748774) (lf 819749701120606252) (lf 819749701120606252))) (node (node (lf 90673421184014633310388236) (lf 1080959575597367342) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16309199059) (lf 1062940781927301158) (lf 16309199059) (lf 16309199059)) (node (lf 206716105818200) (lf 8707538824106122330132) (lf 206716105818200) (lf 206716105818200)) (node (lf 109964249710664) (lf 1108015263054217324) (lf 109964249710664) (lf 109964249710664)))) (node (node (node (lf 2617319431) (lf 900819990696493110) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544503578646) (lf 918844280381472840) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 1130538762373087342) (lf 15101305037) (lf 15101305037)) (node (lf 3195205) (lf 972859988790083606) (lf 3195205) (lf 3195205))) (node (node (lf 96217938911371) (lf 100066162032694) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953575599) (lf 1130534357481406472) (lf 12953575599) (lf 12953575599)) (node (lf 1892519) (lf 101164197216264) (lf 1892519) (lf 1892519)) (node (lf 3408255) (lf 7969876235535350530084) (lf 3408255) (lf 3408255))) (node (node (lf 999903581552459926) (lf 1008916279237083180) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512009) (lf 140754333892628) (lf 13490512009) (lf 13490512009)) (node (lf 131407344877742) (lf 8707754992490189996044) (lf 131407344877742) (lf 131407344877742)) (node (lf 105564794544174) (lf 130854232637488) (lf 105564794544174) (lf 105564794544174))) (node (node (lf 1433647) (lf 123158188687412) (lf 1433647) (lf 1433647)) (node (lf 134705007239381) (lf 10402529328) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445872513900345131196) (lf 747678907372978196) (lf 9445872513900345131196) (lf 9445872513900345131196)) (node (lf 15033024579) (lf 1098986069003206724) (lf 15033024579) (lf 15033024579)))) (node (node (node (lf 13355901063) (lf 123158725263432) (lf 13355901063) (lf 13355901063)) (node (lf 9076626847213796245654) (lf 1135019264605536332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564942040) (lf 9002677715489687502856) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342673) (lf 891795194960723990) (lf 3342673) (lf 3342673))) (node (node (lf 12013707411) (lf 1080973872335814728) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 1130511268005314572) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235)) (node (lf 9664380995) (lf 8781623046772594769956) (lf 9664380995) (lf 9664380995))) (node (node (lf 1026915284114751620) (lf 1135030262943416364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 747687708499165220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662547) (lf 738668407435853838) (lf 16443662547) (lf 16443662547)) (node (lf 954870335466537012) (lf 130849266335792) (lf 954870335466537012) (lf 954870335466537012))) (node (node (lf 855780147877691534) (lf 1135006070466068532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 138001998348358) (lf 65426780905495) (lf 65426780905495)) (node (lf 1157563658807279808) (lf 1062950677062189076) (lf 1157563658807279808) (lf 1157563658807279808)) (node (lf 138551552344150) (lf 1153052359779008582) (lf 138551552344150) (lf 138551552344150))))) (node (node (node (node (lf 1204359) (lf 131951999713392) (lf 1153052362329145452) (lf 1204359)) (node (lf 29140480991253) (lf 123157516828726) (lf 29140480991253) (lf 29140480991253)) (node (lf 761939) (lf 140754334285892) (lf 761939) (lf 761939)) (node (lf 3490077) (lf 1153040261795479572) (lf 3490077) (lf 3490077))) (node (node (lf 13624500363) (lf 810742501530304556) (lf 13624500363) (lf 13624500363)) (node (lf 1564851) (lf 9298239993616737894484) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 8707601867903835865096) (lf 1990851) (lf 1990851)) (node (lf 3195245) (lf 7305658340891777351716) (lf 3195245) (lf 3195245))) (node (node (lf 5838921751) (lf 1135039058096914544) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 1130511268139532302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 828743704692031500) (lf 139104396091621) (lf 139104396091621)) (node (lf 116561320067156) (lf 1071957877524906022) (lf 116561320067156) (lf 116561320067156))) (node (node (lf 11611234443) (lf 900815588757667886) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 91269867372582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896983) (lf 972855590743834638) (lf 7986896983) (lf 7986896983)) (node (lf 116561320345684) (lf 972886383511928902) (lf 116561320345684) (lf 116561320345684)))) (node (node (node (lf 9463472261) (lf 123156980432942) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025301) (lf 131954281152590) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 138005084799056) (lf 1728667) (lf 1728667)) (node (lf 3391797) (lf 8707601875600417259542) (lf 3391797) (lf 3391797))) (node (node (lf 918828891648401546) (lf 105565197156404) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1024061) (lf 138001058430984) (lf 1024061) (lf 1024061)) (node (lf 16443547845) (lf 101164196954120) (lf 16443547845) (lf 16443547845)) (node (lf 3539321) (lf 1107975676205858852) (lf 3539321) (lf 3539321))) (node (node (lf 729109) (lf 819749695953223724) (lf 729109) (lf 729109)) (node (lf 48933166964805) (lf 101165472841748) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211023) (lf 972854491231944716) (lf 7584211023) (lf 7584211023)) (node (lf 94568939372588) (lf 8781713119864653971494) (lf 94568939372588) (lf 94568939372588))) (node (node (lf 95119232770189) (lf 8855392014166615818286) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1098969578946330662) (lf 1744981) (lf 1744981)) (node (lf 25233883224) (lf 1153003977911222292) (lf 25233883224) (lf 25233883224)) (node (lf 954875284275494988) (lf 140753461772398) (lf 954875284275494988) (lf 954875284275494988)))) (node (node (node (lf 4764852231) (lf 123157517303862) (lf 4764852231) (lf 4764852231)) (node (lf 101717107957927) (lf 1080973869248528456) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353229) (lf 8707493781512778776584) (lf 16980353229) (lf 16980353229)) (node (lf 3211591) (lf 882806692101259286) (lf 3211591) (lf 3211591))) (node (node (lf 783713206245908618) (lf 112163072229452) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819226783) (lf 698136016963354636) (lf 12819226783) (lf 12819226783)) (node (lf 16577781959) (lf 1098979473275912200) (lf 16577781959) (lf 16577781959)) (node (lf 3539327) (lf 7969885242734605287460) (lf 3539327) (lf 3539327))) (node (node (lf 319523) (lf 1008918478260371500) (lf 319523) (lf 319523)) (node (lf 14564270217) (lf 85222217875478) (lf 14564270217) (lf 14564270217)) (node (lf 62129856716849) (lf 8781713105571002810380) (lf 62129856716849) (lf 62129856716849)) (node (lf 918841538044854318) (lf 107757508788272) (lf 918841538044854318) (lf 918841538044854318))) (node (node (lf 61026049810471) (lf 1008916279773954100) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771093) (lf 129752774836272) (lf 134704738771093) (lf 134704738771093)) (node (lf 210014640652382) (lf 101165002260500) (lf 210014640652382) (lf 210014640652382)) (node (lf 138551552344142) (lf 8781713136357328388164) (lf 138551552344142) (lf 138551552344142)))) (node (node (node (lf 73735) (lf 123158993698892) (lf 73735) (lf 73735)) (node (lf 105565532897460) (lf 1135019264605601868) (lf 105565532897460) (lf 105565532897460)) (node (lf 843877) (lf 828744803935240200) (lf 843877) (lf 843877)) (node (lf 3539285) (lf 1153030366324899862) (lf 3539285) (lf 3539285))) (node (node (lf 7748434236364146507923) (lf 1080976071359070284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 972862741059141644) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 972852292208951304) (lf 16040943787) (lf 16040943787)) (node (lf 138548129792067) (lf 9076861023945032040484) (lf 138548129792067) (lf 138548129792067))) (node (node (lf 3691372583) (lf 1008905284254859310) (lf 3691372583) (lf 3691372583)) (node (lf 121509793800333) (lf 101166076878884) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566579) (lf 738668409583337486) (lf 8389566579) (lf 8389566579)) (node (lf 123158390014004) (lf 1071975465952673840) (lf 123158390014004) (lf 123158390014004))) (node (node (lf 1071961176664227982) (lf 900825490804768822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511405016791359471638) (lf 130854233006190) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251)) (node (lf 138553498820732) (lf 1071975465952673872) (lf 138553498820732) (lf 138553498820732))))) (node (node (node (node (lf 1335435) (lf 105564660170796) (lf 1153056760509939822) (lf 1335435)) (node (lf 11363716799950764785684) (lf 918844288031883336) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1558297154291384394) (lf 1062958374113345606) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3309861) (lf 1153051256911921172) (lf 3309861) (lf 3309861))) (node (node (lf 5167751181) (lf 94568603828268) (lf 5167751181) (lf 5167751181)) (node (lf 1466539) (lf 698134917183275016) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 1153011673687425032) (lf 7852630117) (lf 7852630117)) (node (lf 3211631) (lf 8781397866791225835556) (lf 3211631) (lf 3211631))) (node (node (lf 86871553228934) (lf 7822203208151649861676) (lf 86871553228934) (lf 86871553228934)) (node (lf 98531217821735768226848834) (lf 137998239399950) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091565) (lf 9076473701182937939980) (lf 139104396091565) (lf 139104396091565)) (node (lf 15033983134) (lf 891803991053746214) (lf 15033983134) (lf 15033983134))) (node (node (lf 8633859947400709554314) (lf 918829986730311726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 882796796832153638) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 9076861011850404134926) (lf 7986667575) (lf 7986667575)) (node (lf 15033958467) (lf 129754720993360) (lf 15033958467) (lf 15033958467)))) (node (node (node (lf 10000375941) (lf 900818891184865332) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 1080980471687282772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 140754334449752) (lf 1810525) (lf 1810525)) (node (lf 3408183) (lf 747680004737122326) (lf 3408183) (lf 3408183))) (node (node (lf 1215997189164187654) (lf 98966650404916) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12685058221) (lf 1130512367248523272) (lf 12685058221) (lf 12685058221)) (node (lf 7986864231) (lf 972852292208689160) (lf 7986864231) (lf 7986864231)) (node (lf 3391869) (lf 101166076264484) (lf 3391869) (lf 3391869))) (node (node (lf 1302683) (lf 105564659630124) (lf 1302683) (lf 1302683)) (node (lf 48933166964745) (lf 85222083919892) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 882806691430170636) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 107213927137324) (lf 1153052357631524902) (lf 107213927137324) (lf 107213927137324))) (node (node (lf 130303739076749) (lf 1135002771931185198) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 140748629696550) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 738671708118220820) (lf 2072701) (lf 2072701)) (node (lf 1080976071694614604) (lf 7969885260326791331908) (lf 1080976071694614604) (lf 1080976071694614604)))) (node (node (node (lf 9597689991) (lf 12886081614) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091735) (lf 123158724788296) (lf 105015777091735) (lf 105015777091735)) (node (lf 778327) (lf 666607514862911496) (lf 778327) (lf 778327)) (node (lf 3391821) (lf 1062950677196406806) (lf 3391821) (lf 3391821))) (node (node (lf 79724123619464) (lf 15033958558) (lf 79724123619464) (lf 79724123619464)) (node (lf 1153027620231151800) (lf 738675560435449868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175112393) (lf 882780299124572168) (lf 16175112393) (lf 16175112393)) (node (lf 95668451541038) (lf 1153030367264423972) (lf 95668451541038) (lf 95668451541038))) (node (node (lf 1466531) (lf 94563771990060) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 891797948437413910) (lf 15772262603) (lf 15772262603)) (node (lf 1657386792661942320) (lf 1153056753933271052) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 95663283527726) (lf 108857020432432) (lf 95663283527726) (lf 95663283527726))) (node (node (lf 91277957943850287122169870) (lf 9298077846437966217268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406036) (lf 134150821412912) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720439936224313406) (lf 1062930883168043028) (lf 1720439936224313406) (lf 1720439936224313406)) (node (lf 1080980466318344259) (lf 1062958370958999622) (lf 1080980466318344259) (lf 1080980466318344259)))) (node (node (node (lf 79174032212100) (lf 15033565262) (lf 79174032212100) (lf 79174032212100)) (node (lf 516157) (lf 116554004594766) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 7969669054559328321544) (lf 1892581) (lf 1892581)) (node (lf 3490135) (lf 140747555340310) (lf 3490135) (lf 3490135))) (node (node (lf 696341) (lf 15033679950) (lf 696341) (lf 696341)) (node (lf 97926681079912863791333380) (lf 1098963530625744908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 1107960283043332104) (lf 68726792478797) (lf 68726792478797)) (node (lf 98966986539060) (lf 882796790993518630) (lf 98966986539060) (lf 98966986539060))) (node (node (lf 819750800901554310) (lf 819750795464851502) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062962225558880396) (lf 891802896575283236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329169461) (lf 9076536752677232869390) (lf 68727329169461) (lf 68727329169461)) (node (lf 100066497577014) (lf 1108015258624950320) (lf 100066497577014) (lf 100066497577014))) (node (node (lf 7583703085) (lf 1135012671428460598) (lf 7583703085) (lf 7583703085)) (node (lf 48934106603593) (lf 17181925560) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 1153029266679037972) (lf 3383707) (lf 3383707)) (node (lf 1135039055815114819) (lf 140753326932048) (lf 1135039055815114819) (lf 1135039055815114819)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100066162507830) (lf 140753998102608) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 9298059833138968330294) (lf 12148170899) (lf 12148170899)) (node (lf 729173) (lf 1130522266879852612) (lf 729173) (lf 729173)) (node (lf 3211535) (lf 972858889278717972) (lf 3211535) (lf 3211535))) (node (node (lf 1138699) (lf 1135023663994601556) (lf 1138699) (lf 1138699)) (node (lf 417835) (lf 138546787303502) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 1153003977105915912) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1153051257046138902) (lf 3318163) (lf 3318163))) (node (node (lf 98966046916740) (lf 1080980469405581396) (lf 98966046916740) (lf 98966046916740)) (node (lf 112713432342661) (lf 747682759824424974) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792233005) (lf 8781713103371979554824) (lf 68726792233005) (lf 68726792233005)) (node (lf 13087801502) (lf 1071947978161651750) (lf 13087801502) (lf 13087801502))) (node (node (lf 3288653861) (lf 105564793913390) (lf 3288653861) (lf 3288653861)) (node (lf 61028331806791) (lf 1071946881670430756) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135041812513980628) (lf 101164599607310) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 109964048269379) (lf 140753998102576) (lf 109964048269379) (lf 109964048269379)))) (node (node (node (lf 1089541) (lf 1080958478233501740) (lf 1089541) (lf 1089541)) (node (lf 134702322573477) (lf 1080973874617516104) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 1130538759688732742) (lf 1810587) (lf 1810587)) (node (lf 3326247) (lf 1153056754470141972) (lf 3326247) (lf 3326247))) (node (node (lf 95117487743109) (lf 105564794503214) (lf 95117487743109) (lf 95117487743109)) (node (lf 9224227824150015983770) (lf 738675560167014408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1941733) (lf 747672310303211528) (lf 1941733) (lf 1941733)) (node (lf 3457393) (lf 882795691481890852) (lf 3457393) (lf 3457393))) (node (node (lf 188437) (lf 7822230229749414133804) (lf 188437) (lf 188437)) (node (lf 126457260597442) (lf 140754333843470) (lf 126457260597442) (lf 126457260597442)) (node (lf 9298240007368016167116) (lf 738667310071709708) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 783720904101576748) (lf 1062940778772955174) (lf 783720904101576748) (lf 783720904101576748))) (node (node (lf 59926672416781) (lf 954858784151945262) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271052884082760) (lf 137999850012710) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 135805928259766) (lf 828744804740546580) (lf 135805928259766) (lf 135805928259766)) (node (lf 138551552901244) (lf 1108004267937939544) (lf 138551552901244) (lf 138551552901244)))) (node (node (node (lf 13221798021) (lf 123157383086132) (lf 13221798021) (lf 13221798021)) (node (lf 65424633258023) (lf 131956429291632) (lf 65424633258023) (lf 65424633258023)) (node (lf 761933) (lf 1108015261108060268) (lf 761933) (lf 761933)) (node (lf 3350935) (lf 101165136478230) (lf 3350935) (lf 3350935))) (node (node (lf 87420906365063) (lf 900819991636017206) (lf 87420906365063) (lf 87420906365063)) (node (lf 516151) (lf 1062934733338279944) (lf 516151) (lf 516151)) (node (lf 1958119) (lf 140746615554056) (lf 1958119) (lf 1958119)) (node (lf 3539325) (lf 1107986674409717796) (lf 3539325) (lf 3539325))) (node (node (lf 105014031999119) (lf 1135012670757371948) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512069) (lf 1130534358286712852) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317913796782) (lf 8707745985290935238668) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1135014320024813612) (lf 12348686384) (lf 1135014320024813612) (lf 1135014320024813612))) (node (node (lf 1062952877763674252) (lf 1008906384169156660) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530437) (lf 138001863180336) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304224719085) (lf 747678905225494548) (lf 141304224719085) (lf 141304224719085)) (node (lf 116553870327875) (lf 972885277557784644) (lf 116553870327875) (lf 116553870327875)))) (node (node (node (lf 11208351879) (lf 138551351181436) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 112155958034508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345474265) (lf 7969660047360073564168) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178833) (lf 7969876227838769135638) (lf 3178833) (lf 3178833))) (node (node (lf 9731932296) (lf 954873082769211464) (lf 9731932296) (lf 9731932296)) (node (lf 565315) (lf 137998104920076) (lf 565315) (lf 565315)) (node (lf 16108011720) (lf 1153029265873731592) (lf 16108011720) (lf 16108011720)) (node (lf 13087801488) (lf 1107975676206120996) (lf 13087801488) (lf 13087801488))) (node (node (lf 125906229502117) (lf 123156845740076) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 1130534358420930582) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663541484) (lf 8707538820807587446798) (lf 140753663541484) (lf 140753663541484)) (node (lf 105565197197364) (lf 140750776483888) (lf 105565197197364) (lf 105565197197364))) (node (node (lf 105015105872015) (lf 8855392017465150701620) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 17181925424) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304157569248) (lf 882806691967041556) (lf 141304157569248) (lf 141304157569248)) (node (lf 15033090115) (lf 8781623065464292442182) (lf 15033090115) (lf 15033090115))))) (node (node (node (node (lf 1335429) (lf 116558836924500) (lf 1153052360986968152) (lf 1335429)) (node (lf 16308920467) (lf 123157516763190) (lf 16308920467) (lf 16308920467)) (node (lf 14564360392) (lf 1130534361507938372) (lf 14564360392) (lf 14564360392)) (node (lf 3375389) (lf 1107966880113098772) (lf 3375389) (lf 3375389))) (node (node (lf 13624254603) (lf 131956428898416) (lf 13624254603) (lf 13624254603)) (node (lf 1548459) (lf 123159530094676) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891)) (node (lf 3309923) (lf 747687701318516772) (lf 3309923) (lf 3309923))) (node (node (lf 954862087049461892) (lf 138549069316182) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 101165472792590) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507057873069) (lf 9076870015751124008968) (lf 132507057873069) (lf 132507057873069)) (node (lf 10603839555) (lf 891813892429758502) (lf 10603839555) (lf 10603839555))) (node (node (lf 1400875) (lf 7527172397661583638574) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1130538757407031332) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041811574325428) (lf 140747018207246) (lf 1135041811574325428) (lf 1135041811574325428)) (node (lf 13087801422) (lf 1062957276547874884) (lf 13087801422) (lf 13087801422)))) (node (node (node (lf 4630618117) (lf 95667175931950) (lf 4630618117) (lf 4630618117)) (node (lf 134702859493557) (lf 116561118134350) (lf 134702859493557) (lf 134702859493557)) (node (lf 1826971) (lf 138004547862608) (lf 1826971) (lf 1826971)) (node (lf 3457327) (lf 7305649325995941199894) (lf 3457327) (lf 3457327))) (node (node (lf 774698310208405636) (lf 95668115521582) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8389107765) (lf 85221278351368) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 9002758780282980319240) (lf 16443613413) (lf 16443613413)) (node (lf 3408249) (lf 1062939679261065252) (lf 3408249) (lf 3408249))) (node (node (lf 729111) (lf 7379517379178834346028) (lf 729111) (lf 729111)) (node (lf 126457193447558) (lf 1130494775867523092) (lf 126457193447558) (lf 126457193447558)) (node (lf 9298226494919463764140) (lf 882782497342357516) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 105564660326444) (lf 140748629082150) (lf 105564660326444) (lf 105564660326444))) (node (node (lf 90673421238059478307651596) (lf 1135002771931119662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 1130533259983028262) (lf 14295916691) (lf 14295916691)) (node (lf 25233899636) (lf 8781325800401094754324) (lf 25233899636) (lf 25233899636)) (node (lf 112161125417036) (lf 140753327554668) (lf 112161125417036) (lf 112161125417036)))) (node (node (node (lf 4764803079) (lf 918834389206007862) (lf 4764803079) (lf 4764803079)) (node (lf 11437512780695877238806) (lf 7822338331533634011208) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980386013) (lf 140754334629998) (lf 16980386013) (lf 16980386013)) (node (lf 3227973) (lf 1071939182068629526) (lf 3227973) (lf 3227973))) (node (node (lf 96217938911367) (lf 123157517418550) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953575583) (lf 1107970729612066824) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 972878683709308936) (lf 16577847527) (lf 16577847527)) (node (lf 3441023) (lf 8707745998485074772004) (lf 3441023) (lf 3441023))) (node (node (lf 999903581552459918) (lf 918828887218683948) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14564270277) (lf 738675561106538518) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 972854491232206860) (lf 1974385) (lf 1974385)) (node (lf 105564793757742) (lf 135252279214128) (lf 105564793757742) (lf 105564793757742))) (node (node (lf 26941189316623) (lf 1080969475765698612) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 16844980272) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445872513900345000124) (lf 7969741118750436147220) (lf 9445872513900345000124) (lf 9445872513900345000124)) (node (lf 15033983054) (lf 1107993268392165444) (lf 15033983054) (lf 15033983054)))) (node (node (node (lf 13356032135) (lf 1135017066924834888) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 8855392030659290234956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668572) (lf 9076464691784659927048) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375445) (lf 8707754997987748134934) (lf 3375445) (lf 3375445))) (node (node (lf 14161191059) (lf 1135017067864358984) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 891797947766325260) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 9002902895471056437256) (lf 15906726091) (lf 15906726091)) (node (lf 13087408214) (lf 9002983975657512042532) (lf 13087408214) (lf 13087408214))) (node (node (lf 1026919682161262724) (lf 7379508373079091216430) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939107644646129676) (lf 1130494776941264932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662515) (lf 828752500919402510) (lf 16443662515) (lf 16443662515)) (node (lf 98966985949236) (lf 135247849717808) (lf 98966985949236) (lf 98966985949236))) (node (node (lf 1071961176664260774) (lf 1080987067951743028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151174) (lf 12349300816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303352131776) (lf 1071957876316946452) (lf 141303352131776) (lf 141303352131776)) (node (lf 131956429054064) (lf 1153055658313941062) (lf 131956429054064) (lf 131956429054064))))) (node (node (node (node (lf 1335431) (lf 138549069480060) (lf 9076897092324469669996) (lf 1335431)) (node (lf 64324987297813) (lf 1080963973643943990) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 108862053679174) (lf 761931) (lf 761931)) (node (lf 3522845) (lf 8781713109969049321492) (lf 3522845) (lf 3522845))) (node (node (lf 7453250302387237781643) (lf 105564660285484) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 131956428636246) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 8781388844198808289288) (lf 1990819) (lf 1990819)) (node (lf 3244397) (lf 747687703466000420) (lf 3244397) (lf 3244397))) (node (node (lf 100615985488019) (lf 7379481350381815316524) (lf 100615985488019) (lf 100615985488019)) (node (lf 8412670170696942895236) (lf 891797947900542990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823949) (lf 666609716033650700) (lf 132507057823949) (lf 132507057823949)) (node (lf 10603905091) (lf 1107986674543935526) (lf 10603905091) (lf 10603905091))) (node (node (lf 15772000427) (lf 1008916279371300910) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 137999849750566) (lf 44535523156041) (lf 44535523156041)) (node (lf 974935) (lf 1071934784022380558) (lf 974935) (lf 974935)) (node (lf 12886237270) (lf 1107994372333289542) (lf 12886237270) (lf 12886237270)))) (node (node (node (lf 10000343173) (lf 1080959577745129518) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 138551351017550) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 138005219033168) (lf 2056395) (lf 2056395)) (node (lf 3424565) (lf 8781388851895389683734) (lf 3424565) (lf 3424565))) (node (node (lf 918828891447050372) (lf 900818892124389428) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953559221) (lf 882790748243132424) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 882780298319101960) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 140748494602276) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 1008906383632285740) (lf 5972860937) (lf 5972860937)) (node (lf 40136939708425) (lf 138001058529300) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 1071933684510490636) (lf 7584210991) (lf 7584210991)) (node (lf 954857689941966892) (lf 9076861025044543668262) (lf 954857689941966892) (lf 954857689941966892))) (node (node (lf 130303739125925) (lf 9298113871936450363438) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610181) (lf 1130537658029604902) (lf 64327403610181) (lf 64327403610181)) (node (lf 2072827) (lf 738671705970737172) (lf 2072827) (lf 2072827)) (node (lf 123158993141827) (lf 140753864425588) (lf 123158993141827) (lf 123158993141827)))) (node (node (node (lf 2617434119) (lf 1080963975791640630) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957911) (lf 954873077937373256) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232471756) (lf 828740405888663560) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227975) (lf 891813891356016662) (lf 3227975) (lf 3227975))) (node (node (lf 783713206245908614) (lf 12886196302) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 141300197744825) (lf 698139315498287116) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 1107986672530669576) (lf 16577781927) (lf 16577781927)) (node (lf 116561319460899) (lf 8707755005684329529380) (lf 116561319460899) (lf 116561319460899))) (node (node (lf 1351843) (lf 8855355984270085161004) (lf 1351843) (lf 1351843)) (node (lf 972888033719779464) (lf 137998776008726) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722499121) (lf 9076861010750892507148) (lf 62129722499121) (lf 62129722499121)) (node (lf 95668451000366) (lf 1062957271447273520) (lf 95668451000366) (lf 95668451000366))) (node (node (lf 61026049777679) (lf 8855337974269622157364) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 138004547862576) (lf 134704470204565) (lf 134704470204565)) (node (lf 210014640652350) (lf 882786895388868628) (lf 210014640652350) (lf 210014640652350)) (node (lf 116554004594755) (lf 9076861041537218084932) (lf 116554004594755) (lf 116554004594755)))) (node (node (node (lf 598025) (lf 1080976070419546188) (lf 598025) (lf 598025)) (node (lf 12416630964) (lf 1080987069562355788) (lf 12416630964) (lf 12416630964)) (node (lf 876645) (lf 7231799291609604079624) (lf 876645) (lf 876645)) (node (lf 3359063) (lf 972859988790345750) (lf 3359063) (lf 3359063))) (node (node (lf 1220629) (lf 1135019266887614540) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1062934733606715404) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 1062924286098538504) (lf 15772246187) (lf 15772246187)) (node (lf 138551552508028) (lf 9076870031144286797860) (lf 138551552508028) (lf 138551552508028))) (node (node (lf 88859811120685952352403462) (lf 864791195690647598) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 138001058660388) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566549) (lf 7969732108252646506510) (lf 8389566549) (lf 8389566549)) (node (lf 1080962877555081268) (lf 1108004263508508720) (lf 1080962877555081268) (lf 1080962877555081268))) (node (node (lf 3288719405) (lf 105565330784310) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215052822) (lf 138004682702958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 882786896194338836) (lf 3482023) (lf 3482023)) (node (lf 138553498501187) (lf 1098997064119550032) (lf 138553498501187) (lf 138553498501187))))) (node (node (node (node (lf 1597579) (lf 918828891647868972) (lf 1597579) (lf 1597579)) (node (lf 11363716799950764670996) (lf 109964048318536) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827037) (lf 1130533262130511942) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 9076870022348193775636) (lf 3162407) (lf 3162407))) (node (node (lf 9887797121270128132100) (lf 954857689606422572) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466523) (lf 698136016694919176) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 747672308155727880) (lf 7315693637) (lf 7315693637)) (node (lf 3244399) (lf 9002758795676143108132) (lf 3244399) (lf 3244399))) (node (node (lf 100066162565266) (lf 783720898934194220) (lf 100066162565266) (lf 100066162565266)) (node (lf 98530627489893313900199942) (lf 1062934733740933134) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057627309) (lf 738667307924226060) (lf 132507057627309) (lf 132507057627309)) (node (lf 131951999451203) (lf 7969885243834116915238) (lf 131951999451203) (lf 131951999451203))) (node (node (lf 1417261) (lf 7822338317239982850094) (lf 1417261) (lf 1417261)) (node (lf 1513254010252525640) (lf 1130511269750145062) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7986667575) (lf 9076870019049658892302) (lf 7986667575) (lf 7986667575)) (node (lf 15033983168) (lf 17181376592) (lf 15033983168) (lf 15033983168)))) (node (node (node (lf 11074117765) (lf 918833289694380084) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 1135023667215827028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (node (lf 3424567) (lf 747680006884605974) (lf 3424567) (lf 3424567))) (node (node (lf 9961593105863866925062) (lf 123157383200820) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16980091061) (lf 85221278613512) (lf 16980091061) (lf 16980091061)) (node (lf 7449927751) (lf 1062924286098276360) (lf 7449927751) (lf 7449927751)) (node (lf 3416479) (lf 972878685588357156) (lf 3416479) (lf 3416479))) (node (node (lf 1269907) (lf 954868685662224428) (lf 1269907) (lf 1269907)) (node (lf 48933703852101) (lf 137998642053140) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090799) (lf 101164465651724) (lf 132507192090799) (lf 132507192090799)) (node (lf 123156846370860) (lf 1153055656166457382) (lf 123156846370860) (lf 123156846370860))) (node (node (lf 130304812884109) (lf 1080987067549089838) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400632900) (lf 140754334040102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711436585663037500) (lf 8707601874500905631764) (lf 1711436585663037500) (lf 1711436585663037500)) (node (lf 1080976073842098252) (lf 8707755023276515573828) (lf 1080976073842098252) (lf 1080976073842098252)))) (node (node (node (lf 10134560903) (lf 116561118625876) (lf 10134560903) (lf 10134560903)) (node (lf 101717107859607) (lf 1080973869248593992) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 828743704423596040) (lf 778319) (lf 778319)) (node (lf 3457357) (lf 1071957876451164182) (lf 3457357) (lf 3457357))) (node (node (lf 79724123619464) (lf 131954281529456) (lf 79724123619464) (lf 79724123619464)) (node (lf 1153027620231151800) (lf 1130493675819008012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131956832239816) (lf 7969876220142187741192) (lf 131956832239816) (lf 131956832239816)) (node (lf 98966986424372) (lf 972867685371740196) (lf 98966986424372) (lf 98966986424372))) (node (node (lf 1351717) (lf 123156845674540) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 1130512368188047382) (lf 13758980235) (lf 13758980235)) (node (lf 16175194349) (lf 6051198666989325418510) (lf 16175194349) (lf 16175194349)) (node (lf 123156980588590) (lf 972886377069330480) (lf 123156980588590) (lf 123156980588590))) (node (node (lf 91277957943850287122137102) (lf 123157382545460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9002984002601856041108) (lf 138005084799024) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224686305) (lf 1071938082557001748) (lf 141304224686305) (lf 141304224686305)) (node (lf 1135023665269669972) (lf 1071965570347958342) (lf 1135023665269669972) (lf 1135023665269669972)))) (node (node (node (lf 900799099506311300) (lf 131951059927118) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 499763) (lf 1080980466318344270) (lf 499763) (lf 499763)) (node (lf 1925349) (lf 8707538817509052563464) (lf 1925349) (lf 1925349)) (node (lf 3359067) (lf 8781623039076013375510) (lf 3359067) (lf 3359067))) (node (node (lf 5704687637) (lf 131951999451214) (lf 5704687637) (lf 5704687637)) (node (lf 97926681115941660810297348) (lf 140754333827084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 140746615816200) (lf 68727060930637) (lf 68727060930637)) (node (lf 98966650249268) (lf 891803990382477350) (lf 98966650249268) (lf 98966650249268))) (node (node (lf 1035927981531652258) (lf 1008906383766503470) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062970472097464460) (lf 1130512369127571492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664576181) (lf 747675608838094862) (lf 139104664576181) (lf 139104664576181)) (node (lf 107214598225974) (lf 1099009158747635760) (lf 107214598225974) (lf 107214598225974))) (node (node (lf 1369155862660497452) (lf 7527172402059630149686) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5973401685) (lf 891820488761327684) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 891794095449096212) (lf 3178765) (lf 3178765)) (node (lf 1135039060579942512) (lf 1099009158747635792) (lf 1135039060579942512) (lf 1135039060579942512)))))) (node (node (node (node (node (lf 1106053) (lf 12886196368) (lf 8781713147352444665944) (lf 1106053)) (node (lf 16308936883) (lf 1008918478931460150) (lf 16308936883) (lf 16308936883)) (node (lf 729161) (lf 1062957274601717828) (lf 729161) (lf 729161)) (node (lf 3244303) (lf 1062930883168305172) (lf 3244303) (lf 3244303))) (node (node (lf 1006739467) (lf 15033565270) (lf 1006739467) (lf 1006739467)) (node (lf 1414164371881738282) (lf 131956428636238) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1990887) (lf 738665108900970504) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 9076870023447705403414) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 1135023664934125652) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377215173) (lf 1130494775464869902) (lf 125908377215173) (lf 125908377215173)) (node (lf 110016382146554406048989228) (lf 9003074032256896827400) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 109961766568003) (lf 1098969576328527910) (lf 109961766568003) (lf 109961766568003))) (node (node (lf 2617548809) (lf 123158188638254) (lf 2617548809) (lf 2617548809)) (node (lf 44535523106831) (lf 1130534359360454692) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135041812513980596) (lf 891790796242944014) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 109964250579016) (lf 891820490707484740) (lf 109964250579016) (lf 109964250579016)))) (node (node (node (lf 872488965) (lf 1135001673762045996) (lf 872488965) (lf 872488965)) (node (lf 134702322573461) (lf 1135017070146060360) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827027) (lf 140754334302278) (lf 1827027) (lf 1827027)) (node (lf 3391789) (lf 6125057705276382412822) (lf 3391789) (lf 3391789))) (node (node (lf 112709673787525) (lf 900815593589506094) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548349) (lf 1130493675550572552) (lf 1548349) (lf 1548349)) (node (lf 2007269) (lf 7969741112153366380552) (lf 2007269) (lf 2007269)) (node (lf 3482023) (lf 891802890870849572) (lf 3482023) (lf 3482023))) (node (node (lf 1543675913) (lf 1008905284120641580) (lf 1543675913) (lf 1543675913)) (node (lf 109964519030918) (lf 698140415546802196) (lf 109964519030918) (lf 109964519030918)) (node (lf 9298240007368016167084) (lf 7969732107153134878732) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 878297596391964716) (lf 1071947978161913894) (lf 878297596391964716) (lf 878297596391964716))) (node (node (lf 59926403915789) (lf 95663283617838) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 972868789379727398) (lf 1728595) (lf 1728595)) (node (lf 16577773750) (lf 675621313334919188) (lf 16577773750) (lf 16577773750)) (node (lf 918844288233209928) (lf 140751985377368) (lf 918844288233209928) (lf 918844288233209928)))) (node (node (node (lf 1105927) (lf 1135006071808557108) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 138553499058300) (lf 65424633159703) (lf 65424633159703)) (node (lf 1024093) (lf 1130538762238869612) (lf 1024093) (lf 1024093)) (node (lf 3547567) (lf 891795194289455126) (lf 3547567) (lf 3547567))) (node (node (lf 96216999387271) (lf 100066161967158) (lf 96216999387271) (lf 96216999387271)) (node (lf 516143) (lf 1130533257969762312) (lf 516143) (lf 516143)) (node (lf 2023655) (lf 882806691161735176) (lf 2023655) (lf 2023655)) (node (lf 3359103) (lf 7305793448880598712356) (lf 3359103) (lf 3359103))) (node (node (lf 855771350710796430) (lf 7527172396562072010796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 110514274869385) (lf 1098963531162615828) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957436268718) (lf 9076680866765797359628) (lf 131957436268718) (lf 131957436268718)) (node (lf 810743601377476654) (lf 118759604551728) (lf 810743601377476654) (lf 810743601377476654))) (node (node (lf 8707709974640019669132) (lf 900825490670551092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771155) (lf 108862053597232) (lf 134704738771155) (lf 134704738771155)) (node (lf 141304224653533) (lf 828753600833699860) (lf 141304224653533) (lf 141304224653533)) (node (lf 116561319460942) (lf 1062957271447371844) (lf 116561319460942) (lf 116561319460942)))) (node (node (node (lf 13355835527) (lf 918844284810657864) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 123158993158220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942040) (lf 8707529810309797806088) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211601) (lf 9076680872263355498518) (lf 3211601) (lf 3211601))) (node (node (lf 1543675923) (lf 109961766682696) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 101165472776204) (lf 581699) (lf 581699)) (node (lf 16107995336) (lf 891787498379329544) (lf 16107995336) (lf 16107995336)) (node (lf 112163273441356) (lf 140748494864420) (lf 112163273441356) (lf 112163273441356))) (node (node (lf 810742502000967812) (lf 1135001672419557420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162573) (lf 1098963531296833558) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 8781325797102559870990) (lf 7986913395) (lf 7986913395)) (node (lf 98966985883700) (lf 118753162035248) (lf 98966985883700) (lf 98966985883700))) (node (node (lf 131404458746023) (lf 123157382610996) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254295) (lf 107764488822852) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304157569216) (lf 101165002522644) (lf 141304157569216) (lf 141304157569216)) (node (lf 15033983062) (lf 9076861042636729712710) (lf 15033983062) (lf 15033983062))))) (node (node (node (node (lf 1597573) (lf 10604380246) (lf 1153056759033544792) (lf 1597573)) (node (lf 8929043885775664726162) (lf 1135007169977630774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034163400) (lf 1107993270875504708) (lf 15034163400) (lf 15034163400)) (node (lf 3391773) (lf 140747421122580) (lf 3391773) (lf 3391773))) (node (node (lf 11476787339) (lf 138553498665084) (lf 11476787339) (lf 11476787339)) (node (lf 1548443) (lf 1135023662652112980) (lf 1548443) (lf 1548443)) (node (lf 1925315) (lf 738665111048454152) (lf 1925315) (lf 1925315)) (node (lf 3342691) (lf 828753601907441700) (lf 3342691) (lf 3342691))) (node (node (lf 116560313360516) (lf 131956429013104) (lf 116560313360516) (lf 116560313360516)) (node (lf 8412670172896167502018) (lf 138001058480142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127639725) (lf 1153052355618258952) (lf 139104127639725) (lf 139104127639725)) (node (lf 13087522894) (lf 101166210482214) (lf 13087522894) (lf 13087522894))) (node (node (lf 3154485291) (lf 900815588220796974) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 140748495478820) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 140749837549582) (lf 2023543) (lf 2023543)) (node (lf 116561118781524) (lf 140750643200068) (lf 116561118781524) (lf 116561118781524)))) (node (node (node (lf 4630683653) (lf 954858788178526254) (lf 4630683653) (lf 4630683653)) (node (lf 101716973625493) (lf 12885606478) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 130852286480464) (lf 1728715) (lf 1728715)) (node (lf 3178801) (lf 738672807629848598) (lf 3178801) (lf 3178801))) (node (node (lf 918813498284261508) (lf 123156980547630) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 499757) (lf 137997836484616) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 9076545756577952743432) (lf 15906676933) (lf 15906676933)) (node (lf 3424633) (lf 1071946878650023972) (lf 3424633) (lf 3424633))) (node (node (lf 5972877321) (lf 7527091331768779194412) (lf 5972877321) (lf 5972877321)) (node (lf 1646665) (lf 85222083657748) (lf 1646665) (lf 1646665)) (node (lf 9298240007367613317292) (lf 891789696731316236) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 918828892922937388) (lf 8781623047872106397734) (lf 918828892922937388) (lf 918828892922937388))) (node (node (lf 90673421238057828838834188) (lf 954858784286212142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 1071947981182058534) (lf 16309182611) (lf 16309182611)) (node (lf 206716105818200) (lf 9002686729286012026900) (lf 206716105818200) (lf 206716105818200)) (node (lf 112163272900684) (lf 1099009163311087726) (lf 112163272900684) (lf 112163272900684)))) (node (node (node (lf 1543626759) (lf 100065222443062) (lf 1543626759) (lf 1543626759)) (node (lf 11437512784544503480342) (lf 109956934778952) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832804045) (lf 140754334679156) (lf 14832804045) (lf 14832804045)) (node (lf 3293509) (lf 1107967979624464406) (lf 3293509) (lf 3293509))) (node (node (lf 711647915559436422) (lf 1135007172259708982) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819292335) (lf 140747891343368) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 1062950676256882696) (lf 16040911047) (lf 16040911047)) (node (lf 3473791) (lf 9076680879959936892964) (lf 3473791) (lf 3473791))) (node (node (lf 8191210140077751713934) (lf 7822338316140471222316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119310502109321) (lf 1130493676490096662) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946257) (lf 1062926485121794060) (lf 62129856946257) (lf 62129856946257)) (node (lf 900815593925050414) (lf 17181376560) (lf 900815593925050414) (lf 900815593925050414))) (node (node (lf 61026184060967) (lf 1135012671294242868) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771141) (lf 118757658394672) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872513899808129212) (lf 8781397857995132813332) (lf 9445872513899808129212) (lf 9445872513899808129212)) (node (lf 131954482479182) (lf 8707836088069808390212) (lf 131954482479182) (lf 131954482479182)))) (node (node (node (lf 7305658333200028598407) (lf 112159850348620) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 123158993223756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668568) (lf 1153002877594271752) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391829) (lf 8781541974282720559126) (lf 3391829) (lf 3391829))) (node (node (lf 12013723795) (lf 112160789872716) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 85221547048972) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 9076689871766028861448) (lf 15906726059) (lf 15906726059)) (node (lf 15033983120) (lf 9076770951952484466724) (lf 15033983120) (lf 15033983120))) (node (node (lf 8412526040113556504708) (lf 810743595673223214) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 90170355744804) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 7231862345302922264590) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 123157383241780) (lf 17180524592) (lf 123157383241780) (lf 123157383241780))) (node (node (lf 1071952929991475342) (lf 1135030263480287284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103366625961301253300994070) (lf 16845832272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3162371) (lf 1098979474081218580) (lf 3162371) (lf 3162371)) (node (lf 131956428636227) (lf 1153056757825585222) (lf 131956428636227) (lf 131956428636227))))) (node (node (node (node (lf 1597575) (lf 810742500590780460) (lf 1153055660864077932) (lf 1597575)) (node (lf 11363464594523139899412) (lf 1080987068085960758) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778323) (lf 138001997496390) (lf 778323) (lf 778323)) (node (lf 3178789) (lf 9003074038853966594068) (lf 3178789) (lf 3178789))) (node (node (lf 1155085) (lf 900814494077878316) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 138553498501206) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 9002749773083725561864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309933) (lf 7969741127546529169444) (lf 3309933) (lf 3309933))) (node (node (lf 100615985488007) (lf 7527055302971760164908) (lf 100615985488007) (lf 100615985488007)) (node (lf 8412670172895966150788) (lf 1130512367651176462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057823917) (lf 1153002877862707212) (lf 132507057823917) (lf 132507057823917)) (node (lf 13087522902) (lf 140749837746214) (lf 13087522902) (lf 13087522902))) (node (node (lf 11745452171) (lf 8855337970971087274030) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 101166211096614) (lf 62127843434573) (lf 62127843434573)) (node (lf 974903) (lf 8707836058382994440206) (lf 974903) (lf 974903)) (node (lf 12885606467) (lf 140750777417798) (lf 12885606467) (lf 12885606467)))) (node (node (node (lf 11074084997) (lf 1135002773273673774) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 116561118150740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 17181925456) (lf 1663131) (lf 1663131)) (node (lf 3522869) (lf 9076536757075279380502) (lf 3522869) (lf 3522869))) (node (node (lf 918828891648401540) (lf 98966650339380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953559213) (lf 1130511267736879112) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 891787497708060680) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 882806693040783396) (lf 3219847) (lf 3219847))) (node (node (lf 729097) (lf 900825490133680172) (lf 729097) (lf 729097)) (node (lf 48933703852103) (lf 882790749048438804) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856700463) (lf 1098955282677366796) (lf 62129856700463) (lf 62129856700463)) (node (lf 954870334929666092) (lf 9003083055948826001446) (lf 954870334929666092) (lf 954870334929666092))) (node (node (lf 130303739125901) (lf 123156979957806) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1107976778201088038) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056435) (lf 828752501322055700) (lf 2056435) (lf 2056435)) (node (lf 123158994116684) (lf 140753998643318) (lf 123158994116684) (lf 123158994116684)))) (node (node (node (lf 4764917767) (lf 109964048859208) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669491) (lf 1008922878185996360) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 639585919246123016) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 101165136740374) (lf 3293511) (lf 3293511))) (node (node (lf 783713206178758790) (lf 116561118740564) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 141300197728441) (lf 1130484879725854732) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 140749837500424) (lf 15503777959) (lf 15503777959)) (node (lf 13087522960) (lf 8781541981979301953572) (lf 13087522960) (lf 13087522960))) (node (node (lf 1368227) (lf 9298077842039919706156) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 101165472858134) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 1153051256375050252) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 107214061289518) (lf 1071964470836232240) (lf 107214061289518) (lf 107214061289518))) (node (node (lf 91277957943850287122169894) (lf 7822338320538517733428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834406084) (lf 130852286480432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014640521278) (lf 891794094777827348) (lf 210014640521278) (lf 210014640521278)) (node (lf 116561319477332) (lf 1153051260133146692) (lf 116561319477332) (lf 116561319477332)))) (node (node (node (lf 110510650499207) (lf 1135019265948090444) (lf 110510650499207) (lf 110510650499207)) (node (lf 12886417590) (lf 1135030265090900044) (lf 12886417590) (lf 12886417590)) (node (lf 876647) (lf 7305586267904576503816) (lf 876647) (lf 876647)) (node (lf 3408215) (lf 1071939182068891670) (lf 3408215) (lf 3408215))) (node (node (lf 172051) (lf 116558836432974) (lf 172051) (lf 172051)) (node (lf 97926681115943860034904130) (lf 1130533258238197772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224444023324234301610) (lf 1071931485487497224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 94568940027948) (lf 1153055656032239652) (lf 94568940027948) (lf 94568940027948))) (node (node (lf 100617059360903) (lf 819750794927980590) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097464516) (lf 882795697320525860) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389566517) (lf 8707601871202370748430) (lf 8389566517) (lf 8389566517)) (node (lf 1135006073083625524) (lf 140751984590896) (lf 1135006073083625524) (lf 1135006073083625524))) (node (node (lf 62125695688749) (lf 123158188703798) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 134152767889524) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 9002893894868871446548) (lf 3514795) (lf 3514795)) (node (lf 138553499082876) (lf 1108004263508508752) (lf 138553499082876) (lf 138553499082876))))) (node (node (node (node (lf 1335443) (lf 94567664304172) (lf 1335443) (lf 1335443)) (node (lf 101716973740197) (lf 954873085050912840) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 1071965573368102982) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 1153052356423565332) (lf 3211559) (lf 3211559))) (node (node (lf 95117487743115) (lf 123156846329900) (lf 95117487743115) (lf 95117487743115)) (node (lf 2056371) (lf 1130481580922486792) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 828753600028393480) (lf 7315693605) (lf 7315693605)) (node (lf 3309935) (lf 9076545771971115532324) (lf 3309935) (lf 3309935))) (node (node (lf 100065692762246) (lf 1008901985585709100) (lf 100065692762246) (lf 100065692762246)) (node (lf 98531217785703672605851654) (lf 1071941932995690510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590605) (lf 828752500785184780) (lf 139104127590605) (lf 139104127590605)) (node (lf 131954482856048) (lf 9076689888258703278118) (lf 131954482856048) (lf 131954482856048))) (node (node (lf 26941055131685) (lf 918829987267182638) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220488) (lf 891803996086911014) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577872102) (lf 1153052356020912142) (lf 16577872102) (lf 16577872102)) (node (lf 131954281152579) (lf 1062968271664152664) (lf 131954281152579) (lf 131954281152579)))) (node (node (node (lf 13221601413) (lf 98965710815284) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 15033958486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 1130534364192292972) (lf 8389369941) (lf 8389369941)) (node (lf 3359035) (lf 7969741119849947774998) (lf 3359035) (lf 3359035))) (node (node (lf 1216014783430647814) (lf 1080962877219536948) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16980091053) (lf 137997836746760) (lf 16980091053) (lf 16980091053)) (node (lf 7449927719) (lf 1071931485487235080) (lf 7449927719) (lf 7449927719)) (node (lf 3441021) (lf 1062950678135930916) (lf 3441021) (lf 3441021))) (node (node (lf 1269899) (lf 105564659695660) (lf 1269899) (lf 1269899)) (node (lf 44535120437257) (lf 1062934734143586324) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 972878683977744396) (lf 132507192058031) (lf 132507192058031)) (node (lf 123158389948460) (lf 1153056755678101542) (lf 123158389948460) (lf 123158389948460))) (node (node (lf 846771849111306380) (lf 1135030263077634094) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 12349300784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1711436585662906428) (lf 9002749779680795328532) (lf 1711436585662906428) (lf 1711436585662906428)) (node (lf 1135019267223158860) (lf 9002902928456405270596) (lf 1135019267223158860) (lf 1135019267223158860)))) (node (node (node (lf 11208302727) (lf 12886081622) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 1135030264822464584) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321375) (lf 7231790284410349322248) (lf 15101321375) (lf 15101321375)) (node (lf 3490125) (lf 1098979474215436310) (lf 3490125) (lf 3490125))) (node (node (lf 79724123619464) (lf 138551351296124) (lf 79724123619464) (lf 79724123619464)) (node (lf 140750441922748) (lf 747682759690207244) (lf 140750441922748) (lf 140750441922748)) (node (lf 16108011748) (lf 8707745983091911983112) (lf 16108011748) (lf 16108011748)) (node (lf 107214464483380) (lf 1062939679261327396) (lf 107214464483380) (lf 107214464483380))) (node (node (lf 3557138469) (lf 1080958476085739564) (lf 3557138469) (lf 3557138469)) (node (lf 1053954476615417994) (lf 972862741730230294) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 141303419363565) (lf 6051207674188580175886) (lf 141303419363565) (lf 141303419363565)) (node (lf 123158389964846) (lf 1062958370958917680) (lf 123158389964846) (lf 123158389964846))) (node (node (lf 96218744414351) (lf 1080962874132250676) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 135250333057072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224686273) (lf 1098959680723877908) (lf 141304224686273) (lf 141304224686273)) (node (lf 1135023662652096579) (lf 1098987168514834502) (lf 1135023662652096579) (lf 1135023662652096579)))) (node (node (node (lf 109960357789828) (lf 138548129792078) (lf 109960357789828) (lf 109960357789828)) (node (lf 499755) (lf 1135023662652096590) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 8781325793804024987656) (lf 1990885) (lf 1990885)) (node (lf 3391835) (lf 9076770944255903072278) (lf 3391835) (lf 3391835))) (node (node (lf 5704687637) (lf 138549069316174) (lf 5704687637) (lf 5704687637)) (node (lf 97926681115943859833552900) (lf 698139315632504846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930605) (lf 8707836055084459556872) (lf 68727060930605) (lf 68727060930605)) (node (lf 100066161877046) (lf 91264834207782) (lf 100066161877046) (lf 100066161877046))) (node (node (lf 1035923583015338118) (lf 900825490267897902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 1130522264732368932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706483601589) (lf 7969741115451901263886) (lf 134706483601589) (lf 134706483601589)) (node (lf 123157517459510) (lf 1108016358136594480) (lf 123157517459510) (lf 123157517459510))) (node (node (lf 1466419) (lf 900819986267308086) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 1130512371275055172) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 8707754996888236507156) (lf 3195149) (lf 3195149)) (node (lf 94568604368940) (lf 1108016358136594512) (lf 94568604368940) (lf 94568604368940)))))))
set_option maxRecDepth 524288 in
private def p28857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46568ca8353232f04b476e519580fe00d40928dbaa2430f8c890811ea30f129c2b090b68cb3130c0a9824304c205d477286250cb244a28b2d18700fe00d48b28dba862b0bb418a5193863e464605e91130ca9463e253918d898e137a8c5c29b03d5462626f8497033214f40f85187806601fa8c2c3532307138c23f859ea303132c8bfc35122b945f6130811ea2df0bb401f916ea2d70f441e9916b1d9145ee11983d30b1545e61198278844308ac11082a4a2ef13a4283517589520d528b9c4890916008a8b8c2550549188e3118656a2df0dd4189437386e60dbc21c516d87763b8a773cee71dbd45ae2508ee2a2d3013489451678ada0a928b2c1411a49458e2659158a2c3055c0c0515f89920d148aec4a909c5456e32b853b0d0a1a7a8a9cebb22a6456674a915783123aa28aac08b0045454e26590a322a304ac717514f803202d28a6c1cf0a75452e12f8180a2930b9401482fca28f15742628544a28b15748435143812e0392897c2ed225d45062ae8544a23b44742924ee78ac63b9a89fc199054944f6264832ca27713241778349065144e62b4859ea25f010c89751378a9a137a89ac4cb214544ce1d983d105fa3b22898c2630b4544be1a68314a25b3b842b08ee6a25700ec05b512985ce13041f18320a24f41bc32946598c8a1962311c6850c4544962148376a24712342a5512184c23b9288fc527223b12342c2511b85ca12841da82fc8b931724152511980da40b285cc4b3079e42e288bc4c107d60c82195c05d00fd09b6030832a84d709ac149826c816300cc06c80b0a22b129c27151138d52181a888c0070235443e177832484830d4c040423d80ce0ca2090c241051608f208ec12100260472886c155007a059a885c0e9020916362248589881211a2297c58d08fe1622295c52f08fa14aa884c44d0bba11b2883c6c10c531a9c31451058aee15e451e510389d6150a880c089015943fe22685e6a1fb03a408d50fb88f611f42a150f9895e0dd429750f78266379a87ac4af20bd02c604480b08b4f16d42f445a38b46121c2d3503b827640ec21c50f3859641fa369c295038111c6176844908960c5a237c471083a11ba321c6d3050e191c32150f1849643be366863d8d6218f2876c45f08d143ae04480aea1d304fc05743ab875615ba873c089019d43961108104a1c705640c98022a1c313142a050df85960b6286ec015092d436e261831ea1b313442a2431f85ce0c7a86bc2e700b20c8286ac2030549434e0ab84d1092d434607883b0a19f0d4426e50cd81c20202865c4d100be05fa864c07f0102016c0704885839a20b2423c885108e15d442048858aee15e444250c78ca21992363c6c70d9219b2862c19103d5430e1c38868a18303fc2ba8b48a17f0adc84850bd877a42ee35f86718d6219c285cc2ed069e00e418a50b7898a137a85ac1510c360582357c6bf0b5e17ce2f986ae85f70b9417d431b85ce0c6a328c6b50ca142ce212843706f142c6098812b1b4942be0f58544a15b42b45518125154142b6098812b164d15ae2db856b087142ae2c185cc816f03a408340b38166002405b50a9889e0c041bc45cf8b2a174a171c2b10a0a17020a5c13b0295043e22985ce82130424005810e85c3055401b84b5046205b2041c2e305120b82040c083000e0202853c06b20f5182e358860a861f12a418750a589561382851c15704ba0602850c4cb0301427e25384dea13b082c152509b889e0df284cc20304cd425e00c811aa12b03a408f509385da05540228022a12306440df46998d6a1a6258fcb21163e10e2847c4b7008a0c4a846c6850c9d186635b8618a11703ac1524095827e0252193c2ef064d42261778328a107133c26b81eca05b0bbc8414663a05a198a843c4eb0a81421633086b8a107135c194418382ae060a840c48d0b0d41fe0c881f0a0fb113c1ec507b89a60cb6177832ca0f30bbc26b832ca0ef1934300c6a90c0141d615c82de8cc31b2433046958d521a5231bc44b06f117e62fc8636a0e7113415e90718b6a173a837c6b70c9519d636486748beb17d433146278d7a189a836c6750d921ae233dc6870cf541ae2f986788c37193c342861aa0d3114c1bf5067856e4112832c13b027e033a831c2c712fd41862bb82ad0b7d417e2758526a0bb18d435886bea0b706440f644e7894e161c24384dc89cb139423d84e6a0b3121c2468540a0af11ec23e8540a04f117481350558bee1b0a829c5332096156c36386c90d45414626284e48d4b17d43525033855e40ca827d0230d71413636586bb2079412e22e85330ba5412615b82d8a07b0aac81e504782b2056c152504583220712821c35d087141062da82bf0a46174281fc063019d17ee2fd8639049540f622385770b7d183e35e860ea07703c40a546338d7a18ca81cc2f105e610e281bc3fd07520f0281ac21f0c3940ce22384ff0b8140c6101861d83220aec1524549888e16fa2a3c6b50c3903562a384850a91034e069801101a940be29a85970ba91a26299845d0b2e174a2f8c5f10d1211e2816c6a70d9d40ae2ec902983b61b3c316c6a70c59409e29985d88c571b24315502581d2008a0a6c13b02991aee35e86baa0471b2436344158d8e1b3c2fd85f50d72198c2e084150721408615a82d88c270aec0e045f78bee184a80fc35b06ed407627b82a10871) (ReplayFast.packedGroup 6 0x389e02f90cd00fd19ae144826e8c130204136866b22ca02ec207916d0c120cc41c38e2701c2468476b8e90a343020407080bb0662130c02980bb070e3b5c75281cd0c4302fc88986550c420c8c08981749daf13948bf81e7098a15942f188d49c6f00e4715c4a90625389e029838709ca15347158e27007212a48bf84c306261a1c26283611c6e38d41d081d50cca151c32881750b3a0c8a304c66b22ca09b405d8e2d1d263a9c0e686091a4b3b5c8558eda8c13013c272854d017618240928db91a4a3b1c1b18ed50ac63b6a8b5c5550c111a9e214846c8cd702ec353866b1aea09b419b8d708d4f1a9c01c8eeb80be01fa343c4c709c519ae05d916504da0204353803909520c4c1b0916b234203840f391af066e3a5c77486870cd63baa8d7c04f01763a4c76a81cd0aaa182476b866b898a138a304c0bf0742182433551ad825a3b4a8d5c2cd028d454e1c38e2722a645428d4c3eb1ddd469e71883e31c6d46961688146a347131c8c151a19d560cdc753519f898e44e2715ce2d066238aa8cec44f07b2466e2178378a333112c1bc9197885211a28cac3e507ce3b628b7c6690c991a9e13686a6a2db117c0a44ed787160e1c76b516b9c620cdc716516996f62df421c51658656433601990cca2c70d9417d515985f611cc18f51579ae20cc46b7515389ca195434bc54d0d2d445e35090daa1cb407427250ab8ac21392770d0591dc140762f180829d2b1b2c35d90328d9303a487e811f0d7b0b4435bc45f02991ad626290868d630e1c1c28d788d5313440bf46a78d4e3b4c1988eca8d4f0cf419b8ec68d43195434bc66907451a3e81c8e948d1b016c844468780a21a82342c5b920391a0e2a886968d030b9c88b465f81d64392323c5b52155173e22d85ce82c305440b042f785ca0bda17cc2e505f10bfe17282fe82eb054c0ba432185ce0c8218ec2e706390c8e17383228c2b191c30a46418d0e1902322c6870cbd182632286088caf1a1432b465d8d4e197231ac6b10c6917be35e85ee850f1af4143465b8d7a196a33ec6c90cf918e636486388cd31aa433445ff8d6e17fa002c6b5000911e634784788cff1a3423c441b8d02106a33ec67d08351906341841a8bdf19fc20d42878c820a1a002c5ef0009447e2e284ad223d45462618059070e0c7a76ec0531db9452e19d9168847b0bbc11e43ab8b6e0eaa868c2f321a1436e02c90da821f16d4087513b85964122187c2ed061d429626590a481e704f4079456f8b6e15ba0cdc159033505fe0ab817e82fb055c0be435f85e20d7a0b7c15502dd05b60aa816c82d305540b4416b82aa05aa0bdc15702f50c461768310862f0bb418b44f78b7213da2e6c5b50b99172e2da85ca841f056c10743b185e60ec20b3c15502cd052609d8148829f04ec0a741478276051a2e8c5b50ba11526159854886270bb4189513580d244d2847c2ed211d41062299040a25f014c02c8d68a25b0a6c14a8266a243008c244817e839311d429d41c383860a340e450cb868e42220dec1bd054940c626790889dcf13ac29241e7895e45ba0f0c2cf2061060602f8157219613440f081e703013b9602f868a8c4b1914312418183023b8e12982a49dc313342cf4edf80720d3c1954ed1823e00640684ec9a22602fa754c15704be13540be468b82ae1a2a337c6bd0cdd35ce1738d729d2b15ac86884389c5f01b483c42fd85ca0bf26ddc2bd054935ce1f283209a4b0f442064679883619e43588680991f019c196469b84c2168a345c4d52295188e26a859e8c3f01ac89d43c9879210e2192c4790d361adc345426d89920bbc13640bb8176187c26482ef065e0c9230fc61f008e3b441738d25191e017402f805b1c5e3a546b98153098636ec26284c71dc23b940ea838d07d6091c3114dbb9d52349464780bb1da20cbc27184a51dbe139430f805b1ae6017c74a8047225a1a860e684c3071a36ec35086450c1202fa6ddc38d09d2154429d4d25a2c6448476846938d6e1a4a311c1750c460c8a30fc61f1da11a7601c807e8c071ad4301464f8d521a7230fc2e701760cbc754912f09ca446c03f854d1b7600e40198ec91a4a193c25c84cb098a131c74a8ee11dca054c0e780590b2e05d430f86b70d263b9c34bc1a5093a0da48bb464f81760cbc272854d09c612642528edf034a0da4771864f0d0a1a5c28384e9225944be7548c8f225e132c0c48e94a25f323c890c0bb065e0cd48ae8ec8a23700d403f463f895218fa771c4a91d921264890802f05fd196601180c121f9192e19784e28c7f0f4489746078d9218fc14340bb8cb202ec0308c8f00da456205dc6591da2446c02f8e9500b601747178047232e3aa46b98e2f039a130c0a98353024a36ec05d81750486091c77284c709c611fc2d040bb85ce187c31086b70d52192c30380bb00063b8c206511ba2361962899c2bb047d446e88d8e9522ae323a890c4a9094e45b4764511b991e01a48a850a1894a13ac2ae85289dc745ac8994edd897a0e3418f4659a2a6323c32c832985de13241a5832887c3055c85043dd87ba107c1f04ebb856e06fa32cced122a6323c75d91951c5e44d474a916506a60d4476e8ec90cb201ec01a81331b751966261805905ce01e40998dbb01d2448419086530d6e192c32c8d25005a446c77182332215196602c80d91d5235cc0e68659023d)) (q (ReplayFast.packedGroup 6 0x455e2568587091a14928aac2c904e240828a8c5051aad453e2558168a22f257c04d8a68a22701ac19351038956432601b816aa04b018c8124dbb8b1616141018dbaa14700ec05a503180ce40c283bc4ab09bd3b5e1dd8ed68d5301943545015a24e436a777c4b71ddd3b160208ec4821b453c08650118ada083a804c4ab216d3fe603490a29fcf004c0824fd5808212d411a816c9f5719dc1f64311807e0c427bdc4b7008a0c5a79ac4f303353bce246847d0b153bbe02283149dbb00241af4ec7808a38b2762c4ab1d2308bc0b64e8389460bea719c4a322c538661ad84f69b37080c1344d55899208f2684c4a901cf0d34271405189920d1488a404f81ce013c6848f7b0312062c79a8fab1de644d402080511d051b26264834909c5188626584e28bfb096c13b44d789ae05fa073c04f1a12039c779818b1ef5039e0278d091f56039c79a81891ef5039e0278d09095644d40b68e83045e01460938e18809f1b241a9804f00663dec03f832b008e018402f805b1d063f9c79a8d9b1ff2130c0e683870c41013e7fc86c9009e00e41a790c8809f3dec6aa8e331d063f54172802d06ca3a447628d9b010e013c073806100be3f9c79a8331070e0142073ce331d0635547bd911b00fe386401b80e71de605440d080050bfa0272762ce331d06016c88d81251c313a461a986c89c671b241a98d5500ba446c719441b8ce2106a6dcc4b502d9311e15d90448d930ca43644c4581520dea364cfe720123b1c6dc8ef3006e12ac0b686c9188a366c06c8fab1aaa36e47628ef2988b3fe46228c471b723bcc76e8f3509563a447f38f7b070e445c2a6855309c213148084edd806e017c7164ecb895605aa748ce911ff13b161178e329d233f9c36480771b723bcc01b8c47188a38b42558f3502da3eac1a88fd50d920cbc6dc8ef320120b8411790151c3212840178ebd0c9219448a88d9b01b23b126dcce911b713b2621384689d233a447bd46c98d9236e2763c3371ff13b160a08d549d7b0edc17e46c99ef63a4477980370d913a460c28f35226a3eaa71ac037038538ce0a08e189c5b132c255916102fe05b40f0816a9b733a0c09690089aeb12dc0b64d73856e0b646b6c2950389357e25b816a8d93017403d4381806e059a194c06106510dee1bd84210701196607486588d5307a435443cda34e0f948d443c9879a0f22191c0571ae502fe05f86c91abe0c8c0968d7486470d4c19146c9817e1b2489a8d6c9af306dc2778d7085b70b2416d4d77805a0d944ffc39f0cce1994837865122b11f8e0298edd03a24642350c4d502fd16660cc8496817f1b2405f8ee50fc6014c05d838706460cbc1a991350d42195418f831d0b32469c1f28eee8d43017c265817f03963b2234bc3eb11f102fe05d87e30d92017c191832f06a6132c1a8817f03961a8489880bf228a014c1c38ea31d6e3afc1b1916a817f072c05d8ebd070e02fc6bb84a50caa1a5c26f46a186460cbc3f1835306a202ec02983870d4245146bc8ecb1dde3aac77484c106c615544ff831e9af345147628ea31d6e3afc89483630aaa459432a46a186461f8c1a980bb00a60e1c75e832f1d8a3a8c76091290aa61a8205fc3871aee19548898669017e0e8c71a854f1c6535de0298edd063a0f9471a43d587aa0c5a6b5c4850a491f8e19187e31ad535c6045819a8fc71b243f18eb9226a455a6b7d1951c5902fe02780be9ad70d2c1a98ed28fc71b2402f90788d931b2419187e306a635d26b4c2cd05bd1f8e05d8323065e1b246b48d6b069635c43f184c3225e445c35883511ade45146bb8363093a0e94333866520de194417b83fd06411f8e2aa85531aee45146bc46c98d92014c05d838706460cbc3f18e8d06a60d4474b8e911b720e8c333866520de194418f8edd063a11cc74d83fd228a0bdc1b18e989b7302ec2aa85531d32451474d47e381761b24029838706460cbc8a8865522260d443f191510caa19a488983871d4a46941d183630a9a3ab402980bf0396075475784c522051f8e0e680be8c0b1274043802d034a027483b82fa80a307340288087005a0d9405e86050c0617fc332809d03f60e7a364c3230d920d2c74946c986460d4c1a58ed322ae0c8c1a9834b1d723a9c0e68ed306a2017420181331b7200d476386c921fa03a43f187e7136e0b4c8aa81eaa35f415c85b5145898a4512763c0bb1d8e348c1b290fd0d92425412d8261029a3b6420e842906f2165453751ad876600bc17e51a5a1b6431c1ce51a1894a137a8c1c3e510f1459633483a4a2af0fe48d68e2ca2a712bc18b50cd80ba43f212ac255023d40b611983d69c4f0b2c16e4d7b899e0cb26aec44907b1349622583768647389c19149ffa18e0e7a304c10101e50c8e1919165017609b43048d7113fe1ac46b484c31abe015405d8d250642049409686551aba35d4334863f1ade13942a6855d074a0d8c6bb4d25898a0fac8c18d7a93ff18241368d711ad20c8c86d86550cd2349405d460993fe02ec8b2832322a602ec1c386089daf128417e4d2589ca15341d149ff817609b4692826d22ca0c8c3048e2c8d3b239c08988c48c13293c08989ff234a238a191c0bb0c120c8c6b4805f205a1a748ab4323a2ca18246af80bb00aa09b46b89157098612a471b83610d0e13948bf8d7b0a9a13141f586b10646431c1d046098c12) (ReplayFast.packedGroup 6 0x49a448b8adb030a49aa48bc425086e495c01c837f051e0a840e2926924da495401c8917129a2dda48bc039030a245c1b49266a4db2e140c2926ca4d3495c020926915f249be0a08b42a4db49945d75269884a10dc09f813d21260dfc92b8037051e0a840e2926915360624935d26515bd49a60d29269129b0da448bc9170a722532934cab50312499e5cd9265899605fa890c15722414956932925515e949960d081a51701498e93181d1039a2eba931c437085a10942198b05039e2c7a930c13f0276035a92bc28f0542071421b842524ae2f4c571926106fa2dbc0d3872f06ce2f2a930c28f0542071409e813f24c149660c280baa4af496414782a1038a04f409f9257034606949308adaa4af496414782a1038a10dc212925706fe496c397526182d6055424080228e5f04f409f872f0e62008a92dd25b06ce0d8c574525b95de0da46005257851e0a840e29257027a04fc849925b24bf0d4492ed25d030a062c554525d96d60624552525b827e04f41768023090610dc212925ca4b30a3c15081c524ae04f409f8bab24b2008c0aa925aa4bb0df41895259851e0a840e292571756496492dc18517014966240816aa4af10dc09e8425027e055c01182ed09020dfc92b8af524b205ac5c0525985da301c0d0873106ca30aa92bc425086e0bb41bf9257084a10dc176837f03461cc492c8ae906c62bba92cc2ed24b1495e24082ed24ae0694398925986d20d9c600525782d62b6a393c13d027e1c9c3928022a4ab068c56d42458bb609140eb464788a20af43235253846205a2928c53f211114562858515092d493e25784ad07ad493617682f106ed144e2898509092d492e2be8581092d4926243847b0b1544f689e835483630b4408b8146835706c413f81aa8b8710fc2bd85c3217640da82ec4ed06bd07ce82e821c83df07cc14a81eea48f0ea433e512da25a07b291ec595247d48d633b86bb23a5238622688e0a46714e481485daa3cb14c40b882cb03d93aa626a817c9d2b0ae483848ed8572178416f48eb80ca05ea0d6c1f7031e140404d81ac91d348f435f48e78552057c10e48e5888e13fc91985c091c3178483848d188861702321c5970402190c2eb48c582ee09d20cfc19f042d22d62bb88a78b2a1abe3578548912f16bc8e585d68427084c0a145f991ca23ac46885f9203a23a234ed24720aa050a2fcc69d112e238447688d10bf223141388e95116a18d42bb86bf0a9117e646888e511d6239c34e889711c223b415885970bf222d415a88a70bc623a2453d1c3114e05cc0fa8ea88bf303e42bb82010bf13a5615882711d2a22d407c85770439239634e889711c223b415888d109fe23948f188b504e223142cb91e50be616c4473c40311cd479636686bf236e10442e051e389fe0ac42bb85bd0d7e1b0431a862903f6057c0d4828504313a56138815f1169239647088ed0d3a225c46888e505b20b2c16488c51d2a165c8f148e591a22384476869d112e0ac415a88b520661ae481181fb02be23948f251e3914e478c29a85d4a4671b04352855891cb0a0c91a48e18d3a225c15788d111c2178447448e382d212d425885d091c3238446882b9021e146427248e191c2239436588e911a2178415c9233118a0b142cb82df0596229c2ea853911c52396472844d11d1239634e889711a223a430782b90bc2026c222814301f203ec45a864711c9491e28284430b854916811902685c7110c1715243850a067c10c52418502086a1b5c35906d548fe1d483fd07e11ace29885d88bf3086c2d785f90d6548f633883c0a477145c91cc50d092d483622d920ca46f12b42925235a04e238a34ec69d11d148ce16482de8d3b139446882b70bc6480c16f846f114e478c16483f9118a165c0b992330d3a093a919c63924631aac2d84ea99f0a3aa4785522f8cf60fc2916c5970b5d1b1e1d483fd0b2a0f0436385d6a4230afc908522b889611a2913c0a5244d48a629a85d8a44f027c01152258152148c8fe522388520df2910c5f90ce5487e21f85af232216fa90ed0ef0bad486e05480e4a43305c41245209855a4822908c44d24210e4635c8661072116b62cb85d7239616b28a1d1430285485e1d680f2a42b05dc06381eaa42719cc2fc821ca42317748f8520f8bba11ba906c5950bad482e0df84b102d9482610d8635240f1afc2df52058566111c27c85c0a4070adc8e1520182e609228ffc359072147f68cb837ca3f7110c27e91f9856617028fbc065004547d62ba857713a147ce02d80d6a3e3146c83851ef8b2e46dc2ba8405239947b607080e5037e45ae02d916aa3d714748f4c0a90389479e21f9060a3cb13fc8199107035147162ce82012389478e16388a6a3c30ae48e151b185a646c28efc5390bb147762ec86630721476e11f91d985360702369c6d305b1475e04b8142a3ab10fc2ba85bea3a715d42a451d185ea03d41ec51cf8cf6176a8e6c5af239717cc36646458c8a1b428e4c3a90bb6471e32086d0a38b190c2ed51c385960b7a8e0c2cb03e10f1e1e38438a37f0c641fa51bd8b3a175a8ddc5970226092a8dcc45d236f0b142cb85d6a36b109c1eb51b3855210f404d80ff028546c606486b6a353112423551a7819207c28cac4cb02f946462f986bea2d700dc03f467b8cf61b428b2c6bf0be616ca8b1c35f08714566360865d06d5))) (q (q (ReplayFast.packedGroup 6 0x126002802b00920142025c6a917350126013804b0091180659b812716b1012e762804d027e04f484981890c0244d4345804b16b21a046074601827a04ec595812702362d42025c04d094a132c89a804b070a434c2ae926d0131012e89b89fe8093013409f813d2126009c5f38189172e0124333804b0c9a180404e8b0d0d522fcc239c553070a0e7a025c13f027a424c5f3813b05f20ecc5978b330236049c5ab4049a0de17fc17d809d08e62c3418f86a9070a2fca002caa1000a01340258049173e2d6c89a8be8800b00ac0d08aa1031200145cf8b7b01ef2fa489a8ec516b6049c59c4005805607ec0d08051027a04fc17380f7073e1994328831f097a00148499145170903de173802b03f606240d0813d027e0e141c3800521262dac5c2894d03d22c0a002c02b034206740288437084a0de48508c0b000a02665c28bf31d8a2d0a002c027024e04f409d809901f603dc17c8649000a1ee42ae811b16c52a8683c8aa0a4e32b0426f526f837e14aa560c563159d2a869378aa9157a2a6c02884a5005610dc150813d052e1094219813f24ba2ac48498ec50d920de455a8aa107b22b041b283b7228a07b456481cf133949be02884a5005610dc09e8425086604fc0c4925d15be2e8c5cb90931d8a1b241bc8b9b07b22cac5d38365076e0394438526d824e2d8a92dcba317362dac1b281a1128d46260f69260a2e7009c0148ae8a1a7132c26f50c3851e0a5c16c5081a102149a832c18b16e540b607290648fc7021c1c687e29c67014c8c94b2f827a0104083486789d6434a3d3c3f90e1604a4597470b827a10942198107205a0412325c25f0b4113860b181be82470d94385402b95c6014421b813d084a04fc433802b00460bb41778bc3178e2f2c1bc836506621e9c0918bcf06a60394373412385da2f0c24784a5084a10cc1fc8be30ac614942e28bdb07ae0ed43d9402b80562f3c14782a102aa06fc248815700a212945718437052e10945e5812317860de41b285290aba2f5c0f687510a721eb2091c63f0c9500ae4338d7700a212948618aad00562f1c1a584e0805700ac19b8bca8057430c5568ae302aa2dbc0158867024619248b98bc31c662f2a8b9cd7722fd048e0ab8b9300b2130c09e813b0ca20c8c8948b5317be048c1308bbea18705545b78157030e2e4a6bbc13d027e45ca57dc1d51725219e0288867094a24968c484de90cf219c4928afb0992495c5e383552185219e4928aad15f62f0c571805105420a5c5e590b306ca0cfc4338349178e01346bb84c50996495c5eb8b9303da2c241c281d5133535de2528d77228a2f5a6bbc385226e35da433c925155a2bec5e1805117960cfc57183652166129443380df09c6495e1508297027e04ec26284cb03da035a92ac4850a5924964928ae2a4a7014425284e295f7014425280450072010c5b78aad15f62cba861cbcb155a0ce458480df2185494609e813b0235138627091898ac62f8a57dc187177e2e4c89a84cb16a6039c0948bce80a3495c0288afb1786011401c8b6f155a46240c38b9309520d34310518980722ab40218b2f026a2f3a57dc05115c62f4c92b8afb034e2dbc020864a965312d49294afb884a10dc17a837f00a22b8c5e9828f054207141b49270924b00d4325c141165d014692b805115ea192c3428ac4922f0d9440e4685806a050459f464b80a20a3c15081c524ae0034007818b170212ac21b82a1052e06245d58bf1099605fc342849709ee1aa48c4460583162b1204ec0870139014614782a1038a495c0288605122e069421b8425124a0df455e83670c952bce1988ab8924b245c01c8035124a25560a08b36924b109421b803906fe00d401b81a506d205045948b3b0aaa255440e8079128e06141988b2b16721344928817e922f10dc2128a9b007200dc01a837f24aa131448b925b124a0d4c88a492595aa2ba4212843315e60f641db894e922f2b5456d8ae9051e109414e843315f608fc1ef89248c0b1814028926b098a495c006800f051e0a840e282970312062c56f8adb24de05fc2558916a4d704fc09d80d703d2062456f464b81ca2072302c18b0c0a01c492e81a524ae0a3c15081c5086e04f42128433027e424c02084ab06fe192c92983df03122e6c5958bb306d20eec4a7464b83122e5a302c051098a069492b800d001e0a3c15081c5052e1aa40bf864b0956181448bc48d2311192e3548071051e0a840e28437084a0df406f80bb06ce2072302c6a9098a003c09e813f212612ac8698685161a2f9c1b4864b0c091a1614e84330d1649b2028d257001a003c14782a1038a10dc2168297084a10cc342891703da01440c5926b24df0a742198adb15ce12ac265868b24dd49ae212843724ae0a8414b891703da01440c5926b06fe0a3c0e2925b034a49c609d8898a4df125c936d2530add49ae022804324d22ca2028c2a1052e245c0f68425085a10dc219868524ae0034007828f038a0a74935926d153606949378ab1099612a489a868b092e2a8c566856f00a22ae455e83eb070a256a937d26d1536069414782a1038a10dc212813b06fe2ad41b48898a4db0a3c15081c524ae10dc212813b007200dc1bf925524b62262492c3bb042a2492935caf9159200d49375269827a04ec0938b73169a097408c526780862ca248bc91724d22536932925c922f) (ReplayFast.packedGroup 6 0xf409e815500460bbc60d813b0d5230f41c2870e80a3025c0e38b1d0d1601444aa8ac48d172eac032800480a3071c58e809700a1071e48b8ac5038e0e2c1c38c3d18360be62678061069642220e3c917158a10dc212809706fa0a8414782f900c2017460d8b610d0a301c399868b038e423c1a7918318711cce03b8e368d0b0d94198886f00ee292a17cc917158a10dc212809706fa04f409f82f9180e0d943d6868485f3025c150813d051e04fc17c90930f5a071c04d87328d0b1ebc3428022922f02e421b8425012e0df4150828f00e2257c00281c501be01b448b8c1a953701a412e817a92bf2eac4aac18917a525366bb9088928f04ec46a4917870e1a2a028c05b00a1207e00380d68fc745bc17d474f80ca035a2e1c5c30aba1d3a3dcc44723f11d565f1818917751d465eb8189175d1d3e1508297000a01940f6805b02761cee07280d28e5f1804392c38b070e307a358c13d027e04ec2fc8079004604ec38044d780da135a345c81f013621ba300c437085a10942198b19163e0e1458a45c3800a170c02f80df0bff04ec40345c38542157414b81f10bfe048c06f85c316122f2c5eb8b930716075441645c38312498c5828baf0b862e8a2ffc0e1085a17fc212846910c117fe0708240824700140038aad02462a74032828f054218040e285fe8c0300140918a9d00ce019403184a515522ab41508297228a2b240f681cf0c02131c938460195462aa455c8297053a2b3413783eb048e25ea2ffcecb24b9170e1c5882c824700142e18ab9155a01b455481cd052e02e415081eb0245170e05c813b157a037c1c3880a824702e409d80db1001021e24084830045009e1d980fb165e2cea002c051228a0a8414b8027099600140bf81f100a2055c09e813f0276033c04380790046048c0e4c13b0e09048e252828f052e0b7c07bc56309bd021e01384cb24a500ae07e85c2804f0724150802b00a20a5c0f5802724c6012e2759146804f00ac0438297054207ac013828f009606fc00280f709161c940d0809b16f61d4486590b281ef00ac013804b000a0be4091832f086e10b42128433064e03da17cc13d027e0bb401c8022824700ac04382a1004e0a3c02581bf000a10dc216842508660de4091834b01ef03dc5cf4123886e10b42128433064e496c07bc18522d1021e02581230055009e025802b02460a5c15081c903d610dc07b828f009606fc01380050056014421285ff0c020de417c83650d16021c0d0894700f2245a043cb6b225e2c0c2618387010e07348c9468b827a04fc011872f0d161eb2300c297054207ac2ff813d027e00e46bb8023092218042a592628d1706841c38b028c03497c3a745ff827a04fc19882f9007235dc01184912282498c392875503421ac217ccb7716222e6c0d08387039a24620e4c1c900a20a3c150804b037e001425292572142157486790b283930a8414b918882472b7c0c28ada81ef03dc14782a1009606fc0288437084a0bb41bc829724c242840f640f7851e0a8402581bf00a210dc21282ed06f2009c015829703d603dc09190a124c5048e3a9875706ca0e1c58840f795be2b4c04cc387039a1d5a025c027027e04f48498437084a0de40aa8005006e008c02580510276026457483310bf20d4c2168425027611a438d4099827e04f40aa80370046424c2588099006e2f9c0b6822f12a902761a984e2813304ec091404b85de04ec576812317f9009e5d18aef0056061405d8bed1d8a009a024c13b0ded009e0a08b3a800b00ac1508297027e04ec5508005182a009c617804903da2e8c06b81cf01be2c641c6882c8093132c01382a1052e05fc81681f0804f45140284005813200140158aa100a2027402580f706ca2bb4013804881ef2ff41c2838718162c44275855d098a15140f481891735012e0028099013a00ac1b08aa100a210dc150813d051e10b42128433027e424c0df90a100960e1407b404980922bb204ec099013a00ac0c4818b15be2b6c5738ec5226a2b540938ad8813b0264002802b06ca02740c4818b17362ddc5f38ec5226a180204ec099005600141b08aa100a20a8409e828f027e424c0df90a1013a445c2a980f783162e1204ec13f027a424c21b842d084a10cc0258563027e04f48498339013a06845c7409d885a10944a4834d08ce257204cc00506c200ac5508051054204f4147813f15362ae41b28ab5212606fc55290a103422b242a983851582257a002c05100562a8409e813f000a2a6c04c8aa521262ad48a28ab9066200b409f813b1592154c1c284bd0fc611cc54e86670cca035c83786990396072417d40998056001454d8aa115720144150828f02ba06840df925d156244d43458aa3159a0fac8a2895b070a2b22002c02b154210dc09e842d084a10cc09f800506720cfc5fe90930097062c8b440058056014455084a5027a04fc0028aed009a06240c58adf15b6424c869917315d215342ae89ff00930e1457c4027870e49ac56940058056062c002802b154210dc150813d051e10b42128433027e009c0df916924ba41940ab91350d162d345c583eb0e762544934802324ce42ca013c02b1542009c0c480f7173d009e09f813d21260014013802b0092194c32a906f0bfe19a404e8189073a0e1402582f9076603ec59780988097302c0258b108133026459586a915fd)) (q (ReplayFast.packedGroup 6 0x113c5744b3b86020dea59cc4eb03812cde14d828d05421662597c29b051a08e2065c0cb00452cae0a5903b023d2c9e103856e8fe308e411d804102d51fb63f687f1092d2c7e27f8952963b08140114acf889e0c0456783d6963341542e04b158ae208fa588c1ed160a07c2586c35b06ba066a073c425086e039c1be4599a08e16641524b09807a3b2a582c06522c12c0e10382a496030a948238195092d2b7e15d8ade82cb05940e14aff8296053403180d095f700fc18b4af98032047a57ac05f02f52bbe0c882bb00d640d40df4aed850a075a574c30106ed2b9e047819a95c7058c0e14adf83822b6e10f82a495b308bc0e14ad5832a3862569c2d105492b3e217837691a313f44684acd8322184a564c2bb02ca2b160c881c08a7b14f429f84968b5b0b142d64ac18552490a55cc44d24492ac616392288133013404c402b855a00aa556c02f1d790956077825492ab0b144aa4aa980623a0a552c02f1dad2a8e255816c8d03015c3404aa1859a1ada1eac38d0aa212f40e884e90a75089e11383d4808712cc0214a9d808a357a470c2b911c1257e1a88e3692ab116c8de494d852a0a240e049478bbe41d2492c45f0bc611b248bc14d0bf122160f681f1011247da127c51d0389093612782810499043601d810c87ab03ac808404380860f52437c03109460bf23d6c05d21291e9e203840314b501be09e813f00dd1d56256911c8ea3018c06b46c980b61b2239dc0a90a491c9628e80ae8b870e3460a4347802e437214ec07101c905f60be8335067e30520becbfd06723002091c563223d01be0aa803d004501b60dd80b480d70144013d14500d62fcc01387a70e66048c0358005053a01b45f48065161a0e343d38733000a009c091806b053a019406f834680d701ac25287a70e660014003816d231a170c13885a280d701bc01387a70e66048c002806900d6018c8a287510e4a05f45e38189173d1c965848189160905f60028063052e01a415081eb071a05f49318afa82fb036c416406f8f4e1ccc002802705420a5c09d817d0992132c262806f03da1cea14ecb9703122efa0bec7a70e6600140038ecb094a05b400b802702460a5c14e87ad04d205f426f85630ea905f6150829700ca1c940be47ad82aa129414e8433046215bc91c84de8e6700f439947a7804e1ac426587a701ee2b3a3d3c0270d621e9c2658b8f01ef129407b47a7899612940c589248d6349745c98b6f030e2ab2030c03b01b9009e14b86b100b60a8402f81eb00c2009c14782d9128e2fb4025872e8e6712c40dd816a8d630a5c013828f05b20014019807f00f60cbc358470b8b3e09a2358c1c90d611b2606c80048d0b0754302c38d1151009e1508297084a10cc013868500b6017c030805d03d62d445a98b0116b606140e68b4d228a440c76282e116c618145938b6707be0e345ac868b87762692342c027027a04ec002803300fe0d441a9870b02362d7c0998b26868f04ec4054027804e001c0198004810f04f409f8086804f009c088828f052e0a74345873300b6017c2528685068e0d4c34384e504de158c16f8276868f1c2c1a38185017d1a168a284a500c2017c02d813f0d0a1b2434384c700ee137c874851d01591cce345802700fe01ec00280d90e660d4c3858347017e06143d38bce8e6735dc150829702fe1c968a281f08d17009c345835100fd1a2e25782a1052e016c02f806103d60d448a28687017e1b240c2926317462c145cf8bb70e4a1a2a364c297054207ac5e58b09178e2e4c5eb8bdf0e4a0754345c3eb134d009e258816d02d6009c302c3511c6e147427240278376001402d8061052e0a8402f81eb045e0b84212843307be1a148a2860524c601dc417882d0e5e009a342c437084a0de4002805b00c22f2c5848ae317862f1c1c386848c0b0a8414791ed01010d1e5d38129165501460288c2a838f0a84147813f015e02cc01e81c081330cd418f40518d16181409d805106a217e2028c1c7163a014460d83870d16181404c8b81051e0a7409d8337187242e431f8c41047e2cfc10a88b680a318140288af5007e1a2c1a3806112991a2e0e3809900a22bd4150828f0382038c073460581322e040288af5086e10941bb8bd30c0a0906150828f027e00cc0e080b4838f2f4c04c8b8100a22bd4150828f0382039c06c860481cf10dc212813f016602b401f83768133014457a8437027a109409f803d01ce2eac0e3909306ee43a45e9809901b21b2204cc05115ea04fc01e813d038e2f4c0aa802305de306c0738bab05420a5c58e81eb0131071e0e38b610e662f4a0e3c2411836071c0738bab05420a5c08887ad163a0e1c5e981eb0d1622123d6cbd300b62b14073818917551cce0738bab00ba1b260c48ac48d170a8414b80b9070e073403781eb00ee263a120c061158a039c4af41c7838e2b1419c8343183630e425586c8838f071c197805115ea00f40308c1b06620cdc6038c391d9638dc0548240838f014457a803d02aa04f409f909300460bbc60383311835039e0288af5007a071c032805f00da01a458e8c1b070e12ac0b684cb0d162fc42558b61183610942198ec50462039c59f8c4107b630e41f283b914f51a2e0288af5086e00f4212837701c643a20e3c1c7027e04f40aa805115ea00f401182ef0276306c58e83870e1d071e0288af5027e) (ReplayFast.packedGroup 6 0x117c166814aa16b128c85a51dd8462477286bc4c321ad4b5e66692d5825a31ca969c03102c14b4636586bb0f714a0e94189eca59f333c75f81871e214b3684682fea16b42d417f52cb80be05fa8c4c01323114b2605481c2a58f17842e650f1840243c2087c2b90bbe043a94dc4c9221d23a68f3857b11d14a660329264a38b16541fa4b63858e2d8a2b7c4a721a50836106856ea1970a8403584f9051e0712442d0cb11091b1e22d86c69e030b148e24643858a190a4ffc33113fd196603186589d2f0c241d580229923324474b4d8ba58e02d26bfcf011afe36640e78d8a9e034a6c94c8f00a58f006408352c58022001c05a52c39972061c77f52c182e63c2295fc3d118554af62598316895f0dd425752bb857a174295cc293051208e295bc0ed020d4ad60c2818b19494abe0aa92ae96a70aec0e08b530389182614d820316210eae1d68608840f081c1d552b3831602ea569c13b15a54ac628d9168a55f05640e0529da53a3da26a7c1a30342353a956c4a7095608e290ec4a906290946162921d04a14aae7bd8238844b0aec11252a985662d5a953c2bd2496174274bceab1e02061c65d4c919d2e329c0c28c909d2f062c0c48e968aff08bc2bf52a5814e008a2bfd08f0afd18261028608a4ab11ec92a457f84620f7a1d5c57f07550f2e081807a878f0f2c1e34b0185762c028edc0b501c92bee15d91da895f12bc57d52a385260a2411f4adb840a08fa114c22915b54a862598584a53f0a6c146823ea53b34c41b48f52963b411c58e82a4a52b4a54415529b83a20734797529983aa3dca94bc48708f6161276bc8a503ea2252699cd33034e3aaa59fced7167d2be60088af8a52b07d440d5293892612042c541d783ea075a1f8c3f120c1075e0c781d6a523057c0fd8db4a51f07e40fd891e91cb14d415788e4a3db15dc8f65281854a094c0f550e9a1d2233293cd28124f227ba940c57725014806258816e819f002400380cea1df00dc03d5093858a167484990ef24012bb60b98aed24014a3681185cea517100c5c292898b2a472e8e585b0a50f2f0c81950538b2a414a942c2c521254a0e0af8968a50315d44f1527f83aa3c2a891c44320c144762439122963f2c7c53b896b0a022a6258fd11d09fa2c7a88ed11d12d149f615f82a4a4f712c429252798af22a422b6c56d0b0d49de167905a8adf0ebc2b7527585a6122c2488541219549ce24584910a8149c600c800b015d49b622d845d150149ae2f29202a127116c84941d38402074a5cdcb9b137a49a629989a8973714d45cd50f1822643c2933c2cd24c70adc16f41d38b2e074a930c4f90ab1497e01e80ac843b15c410e525d81fe15e410d525b8992125a2b4c5692492168292bc2cd128d494e01d910a9e6b078c79a5245851a0b62878c2c50b3a43c44aa5081895a4202921c4b103b948e610482a4a467064482292298382489601e8aa283bb00dc0b641d983ba0a0c0ec5223a07a413c906521f894e137c2438586a41312ac0e14b0589962c128fcc47b0b0d083e077820e9aeb01146ba51f7894e161a8f6c4472411477e0e281c123bb00f46dc51bd803600340574bdf8b2e2f7a8c9c2cb128d462600381068fe30af43f885d0a30707c40f6806521cd45ce2d18fb6a2d30af42c184510ba1451e2cb905286ff113c1bf842f07bd450601c837aa27f0cbc5544a57880e101452b5137894e1614897c48709bd447e15a90dea23b141453a43f188260fc288bc4ab094e0482883c05f07c1440654e837aa1d3044c48450dd860241f2867c06903dd432e0ac815703d934ae7a48ea3034e34aa859c2371dae05aa850d107035d424e2ce85daa11316e489f5079894a137c83ac4850a4d419608b811500454156817806903d52c0e2db8b02a06b00ec01e8120a05f07c40f584d122c13cd60478f34951b101454645738ae617c2816c47d0b0940a622d90218b3a25541ff83a9022648ba808c6b923a93b5e11b84b504752b4e1018ad28fe308e425887f09d7b11749194e83961a0a9271bc4530a3217425f4c5df17d1074e16190230c72074c3034e19807e44026afc535058e40a455843c388820f0a620c363155130f6163853503b50f0e07d8405078530e6166814c9857113c1bb4c1f859a408260dc45d23b9303e02d805f03d5089614d82250381302e2da82bb15be070421282310ba1301e161902e9803331478581871d692f3e15d821f179d2ff607d903697e70c5c7bd803f037d2fc6244848f0a812fa616682dc8b030aec2c085210b952f9e2ce811319052f8e2998a3097bf16545094bd7858a49125e9cde3024e39425e7c1b505491c9639281be978f052c031814c97871ae48118954977700cc03d411980ba04625dbc29b037d2ebe26385a097570ec421c4ba7858e48325d1c4c70b4a2e7e23f84de973714e45434b9780ba047a5c9c63d04992e3e0f881eb09a22e2e02f9160970b116c5584b8185a61872564c51715912dee089859d04992dde10280e9046d2dbe2cb893483a7074c2ea4b6b8a3a070a087c519021d2d9e28e81c096c711748ef4b6182b62c725afc41d24452d6e2dc8195054901f602d807c83a70a140e9824896b304f4102861c819703340654b578aea101490f46118c5218425a9c16321d52d460a6808915fd2d361348b4380d205fa22ac45508712cfe2c2823a95d3)))) (q (q (q (ReplayFast.packedGroup 6 0x307424e836305f6193434a80bd033a0f5461084fb0a9a42da1eac54f22ed02f60008bff000611dc60e8363068e00a42bf849d05f6192425582e50b7216dc0aa914f1d96003c24b80bd184608c45f5434780061814000857f0b720a8c2db829102aa12ac92d8bff1576440c1ea8477183a07141b184fb18422c4c327834689f716e42db84c5092e1ef42b08c2688ef000492d86050796158c61343d58002496c5e480030c0a15342aa83cb18390d1e1c58b16817b12e426284c7099630846128ba109d2159c0a985f08007000492d8c168003000430284ab168212ac00083d50c0a15fc2dc82a30b6e0a64211843102aa30b40018c31097a13a405e8497098e132c61a8ba5068e2bc45e681ed039e062455f8bef0c9e0b847628b1b18662cf41ef838d0d150d1e0a9849d05ce2d7432486510be2164c86b40bd801e3b2c0008c2d000630c427484bd07aa1274173857f05460a4421185b5086207145f78ec523ba2cf41ef8c3307762a943f086d50ae5000e00080030ac230da001c5b921c100061ea86050afe16e42db8155068e12ac2628497001e3b2c0018541001e0a8c148854d0ac2071405e836317ca000459286a9153e188c56840bd8ac23122001c5b90b6a15742924001893a014c1c3839f13fe199c33280030d2641bc3288603000202f423b81f50a0d0d1e1a384fb0cae30fc2b18c4c8caf0d1c32b8acb17b206245fa8bb11d8a44d45a2812716c9195e1ea836309f213ec1a386050a9a15fc2dc82a30b6e0a440aa84ab22062c4c1c38b21038a193e01b862381b243aa27dc34707aa18142dc85b702aa0f2c61f836309562f642aa87bd092e131c625859514e10d1e1ea8605068d11d606c8bba879716e42da927a868f0e1425e857f0b720a8c2db829902aa12ac32b8497068e1ebc1b183650f9e153427d875702fe072c0f883cb06361654311804e87970d8c007816d0afe16dc2da86530caa41bc327853b08ea0f2c6218fd50b0a46b456b43cb86c60d9457b85b50fa615fc552857515ae45243e38ac701b20f2a3abcbd505460a645d681ed039e1d5a3e7c5b90b6a149434fc7cf0aa62f5232bc4ab070a16e42da84cb0cae149453482a3053207b434f4a6986c6153c534469f975a2f542a981cf1355195e26584ab0afe16e415185b7053205542a684d916260d8c1b284fb175a2f540f681cf131d13ee3998afc87ab18142dc85b509560f5460485250ac6304a1eacc030b720f542a6854f21c230321eacc0316a630341c28b53181a12f41ea84ab180618142bf85b90b6e055458984fb06ce1a7c5758657063e011c0268ab701b243ba5a9c3d509f212ac2dc82a30b6e0a440aa84c5092e003c0b581c5095605542db85b9098a125c007816d02d61aa45ce860505462f140c48ab701b22d4a27dc4ab0c0a15fc2dc85b702aa2c4c5e284fb097213142658c0d173a13a48a644fb8b7216dc2da8497068e1f4c3e784fb1826158460684bd0a76072c0e7926517392c4e5348a4b0f5e136424b43d5980615fc5898387180a19541ea8bc4980b014c2db831f097213042cf8c1087ab16e432783d5181a13142a0856118252d062dc85b5168214925aec02d25d12d062b18c3695fb158c57e441b8752106c81b4ad786c60d945a0873315ad2d461f18bb88c9716dc26a864a9617010474845738ae6192254fcbbd03122f92529c5390a6a294a2bfc32f0afe2a7c8478b0b161f2c3c19c833518052c3e55f8331156d2c2e2bf832f153e423c92d8b0795764bb45ff4a9f8afe496c19782a3052210ac14c8605153a126c26584c509ca093c8f581ed16a2034c54f8b0b17412a7e151829903da2c3c55f8acb155e2aac54f81cf160d2c3e19c8ba503122f32585cabb03122f22302c43508460de43998376849f10d4211824f153a0de2127c2a30522093a2bfc0371546301402d925b00ba017c00b832f0b720a8c2db8299053e05540f5857f182e2c5c5d08b5d179207342558687092e09bc61284c5048e4b84610457f980a4bcc92d8b0b0c4a017402f805b002e0cbc2dc85b7084610c40aa91030956125c302840d0afe0a6415181eb0856053c2628b0ea5e70cbc0404b0b980a496c1978a9d211e18140404b07870e20b2302c2990546016c02f81eb00ba0a448f580d50c0a305c58b8ba1179230841c58553039a26aa302c42b05320a8c0f580d5029e18145858b950d0a2f62302c0d50c0a2e945838bb1070e154c0e889aa8c0b10ac06a8299029e181458d8b210aa6073c1c289aa8c0b03540e6860518620e1c4544605839a181260cc2990856053c587cb0f17321a145fa4c05806e0cbc03f46258c4a301460c83311851301619e8333182d18965ff8c03066e301223cc1530ace091c23c862502e9496e0aa84ab24b54bc688c826e8c4716dc31144d38b6e134c2cf52ef8b2a3142976c33f182d496e2dc85b705de496a975c533132d4ba61b482fa92f716544bd52e798260cd4568477d8b2a1df2972c291053216d416c85e6975f16dc5d752e387a61612970c38b12ed169e23485a6896f11ec2cf449b8b7216dc0aa82ed096e125a17bc49b076a0d8c17b52df86c612743f1c7e307494b1e15c92c69a4f068c6934875a5be22442828874a5bf140427f887680030cc41b1849d063e000417d519b889e466c1ef4061806a018296ec51d0ac94b6e0a585f8a5b3) (ReplayFast.packedGroup 6 0x4140b787130dde1dcc2d284890902005c007816d02fe1c5c39f8ddf1ba206146df473f8902124c2c3858b0e3711442ef851b1d2905be38986ef02dd1c5e17682f30ae215dc2bc87f70ed61f620b7c481001e05bc39f875f0ee61694010815f03ea04146da454389261204244848f0fda1c4c3af86ef0a8607e429a85a50042003c0828ddc8e271c4c37787730b4a1c5c3fb8577207a1afc31a920311ce1cfa38bd1e10e27120400786ef02da1dcc15585a50e261fdc2238577207a1afc36186350bee239c0a1873f012e42fa389c4810912177c26f46ef8f561f642d284890042005c00786ef020e101438982710f06458438b875f02e6102c6e647178042005c165871b0192047c0a34713856a169424480170e261e0c8b08dc702e6437c3af47138b4a2ccc1768de5166a0ad4240800f0926080c16487171b762cfc11b90b3036606d43898d131bd60da43db47ab8dde1eac24484810f8e1fdc3d984de8f8f1c6c15a82cd05b209c43c187cd0566111c2d291b90d96183c8a147ab802e003c3d5807e8f67177c32347ab86a645543d5871b056a0bb417982cd0296107416c83d704660f623d5c021172d16962448021002e124c07c87730f3a16943f391550b3e047c09281410b2a346a2d2c6ef0b4a036407c87730042005c3ce9155023e46ac38d47a598ee31d41988c788b4b1e9409884890042005c24987e70f3a45543c1811f0b4a2f9a16dc27105b51e9607c87728f270ad438b476b88a20f7a39bceb11d3a062464b471385e20bb429180a920d11b9e2ba876a8217042c38986e68e2f080c138823a8e271124228844f0846109417883c9091e1204007801d0f6e1c4c0a08793016a14b46ab87f70a0a1cfa389c7930f491b9e085848905de008400b800f0926041c3898e030e6e1e4c22586e7023636cc2cf8e2507d61c5a373ce0f0dce1e4c1778e03091e122493391b10f1a0e142a58e1e8dcf0bb46fd800f003a02bc68b83650dcd1e4e38d92670f391cde3898021001e041c39b87930f4a114c2ba87f68f4b1cfc007801d0f6e02d404d8d168f270bb46fd848f090211342258e0f0a5a386c1b185750f851cde1768dfb091e12043ec844d0896383c29687b306c6386a389c48f0902003c00e871302821e4c1dd87370fb21134225852d0fc21ecc05a91508f27050400782ed003a352405a844b0f491c4e07d879324ce1c4a3d2c0fb0fb1042e0859039027611b438d476b8aee1daa3ccc5950fd5042e08583b30042003c1768c130776041c5a5410b8f320004148829f0042003c3d2810b0ed6041c11f47a585da304c0008b9109420bbc6138291053e1224010801709260bcc1ef87a504721eac19780bd0b3e192462886510d022da408f825d06a62ef40c38ad08f57122424987c70b3e4bbc3d547c785de309c1768017001e01fc97347a58042003c082410b80022e44010800f042208540858b4a8f330bb460982f307ae30ec1da87d90e831f1c224874108de17742f187a50f261e643e7c59525511f1e3a0846f0bc643b438246d5889a16d417882f30da91ef63de838d070a35f23decf27070e36023a0c4810912137a36ac13b0da91cc639887bd0a0a1d02398c4fd09fe1cc22d3c5a71eb91ebe2da85e68ef33d7c75381a71a5d1b4e15b86d28eaf0b2c86246d588be10e234ac1a11aa11a4e01890b48d171f842bc87788ccf0b4c0a6465788964932327c595009d19368118b628ab707e42ad462388ca118c81c4605856a0b7a301c5750f65093e1c2824e85ff0eec17f45a79eea0fac725457f9a9a02ec0d08f668ae70964771450789d613bc0f844fb88f61214294449b80be446a23bd15511b511ce84780a915390f2e2248468873f020c16c82b90bc9093e1989015188102f601882fc800711349634001817a000c6148001093635d45f78231186616a42638c34817b000424d84cb0002126c54e857f05460a442158299098a0d340f6908f09ca093c8f580bc868f2f245f083e317a1000e001800106a200048478003153a0a8c148808123d61392001c003068e496c000849b099615ca1a3c00324b62aea001c0010936132c000849b073e000c5578553098a2b2a001c39f068e154c00184fa868f0e7c2a683470002126c2bf8bd507960d845ca84c517b20e148d2439f8002126c2bf847708e62e542628bd9070a2f0486d8ec50caa2cc43348135073e2f441b0850688e715fc000849b08ee13140268001093612e42bf818917620e1418f8b990caa3b143348b2d08e604d41b08ba90a0f0d34847447785460a645578aab098a07b45658385039e263c26c89aa868f000454e84f905460a440e28347093612e42bf842b0532496c26284cb08ee07b42d383510a0e257a2d3cabb155e2b2c55584e9070a073c8ad90da8b2710ac21185a6868f13e41a3925b00022a741518291038a126c2bf84c50996136484780a910d213ec1c28573979206245d04507815202f605180bc868f0d1c000849b24b611dc26284c7099613ec283818917a22f245f0838507c62a0a283cba117520e145a88a8289f72f640c48bb088ef15542a784c517b10d1e000834d068d0f562f1840e868f000421a84f9211e2a74211837d014602a424d857f0006132c151842b053207b405ecaff0bf1000e00084c50935000692d834700022ffc01480030c0a15fc0aa84ab08ee)) (q (ReplayFast.packedGroup 6 0x7b417385b516e22e1c05d8b6d17062e3425e838502a6073c2748919135a14ec2c8850306491c3e00086e70e0a2db40c48aa68e0b06140c58aaa8dcf00045ca8b71030e2aba240c00109022e1a1a3c17d0dbe0d1c36246e58dca14e429989b88dcb269c29a8a828dab294c975898e868f00041518291053213942b0856303da07041a386d5174a2ea45dc8bb1066e0e141f18a4e868f2f441a38bcd17b20cdc1c28a4e8dab1b54000818503ea2dfc05d8b8d07c60cdc4c946d5800206145bf8b87171a0f8c0e7891c8d8b2e840008b7d030a2f221dccbc506622f320bec00117220ee461386c516961b5460984a30dca30ec1998aad0c9219440be8bbd00b244a436f8c5082fb2fec1dc8c270dca30ec3628b4b00022e4436a8c1309460ccc55686490ca21b9c56883b70862108c1ec91351dca2da40be8a548dcf00045c8818722962ef43258c508dcb1b5436280011722108c2188be5030a2ef4265911507be103236ac00117221b5468484cb0dc91b5600783b9184e12a43438c510d8a2d2c0008b910b7216dc61d83e30daa1ea424b84cb177a061c5688039065604a45b446d598760ee4613800117221b54372cbbd030a2f9236fc5b70dbd0ee63628b4b09a631440008b9105220a64211829f0862132488a8c4f047e08541dc8c1307be0eec2d48c3b0c3e165c97889c28773003c5a580011722313c10a829f052208fc2dc85b7084610c42548d09092e30ec1ed83b90ed11b7e263859e8daf00042db82910b6a0a7c25387c723ed1b5600781570b7216dc1998c13099612a424b46c597ca00045c8818b030a2b4424d8bbc8d3b0acc04d869c8357057c0d54657801e02849524623a16231740928c728927003c258886680df003c037800485df002c88842ed85da0bbc6a683631a850bbe1b383691f890bb67f88d5106ca3f3a00bc575087e1b1a007c00f002e1b920e4c0c905a641fa0bec3eb18a105be16991a6801f05bc007874103920bbc3d582ed02fa188a177c0170f0d0bb617782ed0fed07263a0800f002e1c1422f846d02171124206400f801e05bc1a98740801f05bc00b800f0daa1c12007c00f0e82005c0858704803b108c215846c801f1d0400b800f003a072431182910bce158c07280210cae02d20e4c017039112065ec818b1595042e36f801709020bbc249840908be1b542c2878d021640647f6838520051a7e15981428d1709c484c46859b1a49fc7c046038596416a2e1c5330b9d123e166839e89133afc667818b1e910bce2ca900a802f005c0b742f1834e06847b442dd83be15ca0c1c00116fe2de41da8b8882db000405d81a31799005e36f848f09020bbc3a081830bc617842328463002e149c32b873100a240e460e8c3f185a0e1434f4017802e0adc36f87410306118c23285e3091200740b684f900d640e414c92e50dae4b6457f8ff920b505b63ec8657038e008481c4017856e1d040c1846308ca17842f1848f09021f6405485250042188c09d8297002e0b62010c2a30f05005e0c182d50bc6120436f801721a6416a00bc7410306005c00e846305aa178c2f0848f090211943ec80a90a4a0adc2448021001e124c2cf811b0e3e0b743be8271224205b48ec826e85bb1224249859f002e007436f80d7091e1204292804f0ea61c3c2e18537189640e20c1c18324ce1a120c1c183089a112424084930b0a1b7c177844b091e003c176801d0a5a02d42b287310e8a3fa46ab90131fae405c1c283650c061f4a0c1c2dd0efa0bc436a84890926167c8f0818285bb1d0417880030572122416482dd04e24a4c204911485e31fac49287410e5e1b7c3f589250e820fe424784890902008400b800f05e2124c176801d01ae480c8e185650a5a0a9c15a84f906f2041417985870b3e025c3eb86e70882050c30a86c50f321a2c71047998f721e623ebc2b50e820fe407d86e78fc21f5c37388a68e5f1b5c00b800f01c618061a9807e8b871b7c177872f0c02170c617417d85de0bb40be8abd15e62ad23fbcb0f160d1fae3f5848f0902003c00e846d08be1fdc2928685016a1cc46ab81411c351a1624484930b3e0adc90182df05921a123fbc48f09020bc4176865706f2149c05486d68fdb02a41bc47eb8e8212242408021001e041c20484dc8d0b1df40c1c0170912060c00e80d70dbe0bbc80d8fef1b421a1479f47e781764ad496147b7a09e0b8a37ac43f075203f447446ed85a2052a36fc16f0dbe2fc42ae865685e71204249858705e51b7e3db8bf102de1f9c2f1874107f2123c2448481001e00742a591c324060ad405a86df013a039236fc6ed0dea22d436f47b797e205bc3f385e3091e122415c87b68fcf1b94382816f091e12248d8854a8fb3005c002903905220a8c00081be8f9b3a3c75181891911060615b81808f8f4b8c11b47c3856a35a216dc2b505b51ede8e1854a8f57005c007807e8ccf0324333479d851a09740f5468b8dce1a2a3a2c48f0902149c2258ffb0e631cc43fe87450a021f0a3bec5970ef91e0e00081c083031d5c0c0913a8ec70004151829103811d4e3a984fd0ec51dce18c838e8ed73bdc7c181851e790bce17682f3089e0f7a3afc261010505be0b7879c8e7f0e5c1ac91588e2f11042bc90368e2704141ef46ef857e146c2e545a5857e47c22a1cad91ae50dae1cb836a82df150c3778021001e) (ReplayFast.packedGroup 6 0x3400d84e30de2039405a86dd0db31b643bb46dd801a007c227830106ee10bc38946d98aee1da2015c06b208e1b6401582d70922120c0ab815507724b3a296c7370fb23c1c0c38cc080571b7415a8483092a161c041848b02ae00340aa801b09c611bc204852d00561cdc378881d23b500ae385815f0e8600ac39a452d856a14b239ec0c903d51b7624a8483056a161c39e82b50e8d14b629686dc8e8f055c0aa876f0fba057c39b46d980d6411c15a848b0906003400f849502aa1fdc16b86d90b0e138c1a9846f020a14b439e87dd01f2057c6df46fb81f24a42296c2b505ae124424584830df61dbc8d887450ece1d1c2a5852d0a72404a40ec7dd0e8a15dc39046d98db21b74241849502aa161c0af86f11ded1ff675f8f49034235023fbc0830922120c0ab815507723afc78881851e911fce3e68cb3030e3be23f5c00d002a006c05680048fc305640ad82b7255e009c15247758eea15dc3fc47dd8ede15dc3f946f18de215dc36e47d98316061465647d78fae04cc09b8c5c8faf33340988de88fa71f4c3eb812b026236a23ebc7d318ca049463d47d3826604dc0968c588f8f04ac72c4725856e00340ac815500361c9495747af889647f23d4c59d0f511eae3d587af1bfa0cfc6f947af866a0ce46fa47ab98c2317c1988c62879b0f346b78ed28e531ca42bb87428eef1ddc2bc87dc8ed315d43b447a98402092a3ccc39723fd1e362648c8e8f0f165c42947839f3e16a47d4477d90ea207441284fd104d18960f8862503d5008600082a3004206fc2af864a8edb004400380ae8ea70b34476474588be1bda3a0c2d30d6d1b1e16980c9028d174e2bc86c687070e0c1c285ef0d96174a39cd2d90e0a2a82249c19109251cc60c8907f092707ac8228493037d1cbe22f86b7001e052a38fc2bd0b9906e60da81b905491c2e39c815f0ed91c16044803b001d02f625183b701791bde225846c896700fc25783170966174236fc4ed0daf02341af400f801e4092362c00f1d2d1a460078b008d1b003c9534683801e2d8233fc00f1639196600790648197003c0654599801e1662326c00f166d192e00788848c4b003c4334593801e48ea29ec00f0a79144e00785128a2b003c28a4591801e492a281c00f244d134e0078658892f003c8714479801e125a011c00f004510c6242835e864b0c946cc83871fc90c961c2838b1b2109a621f88e8848f0e1c71942398d4209a40bd417d8c9a1ae20a9c15302fa248c27e892882fb141427f89d882a7276c495850113e1015602a815317822acc000818b16e9054e02a817d00020a4414c829f05b2054c11c86d70b25054e0be805508620a6414882d900020a8c12387af0ac60704195803302a62482123c29902fa015414882d9048e00e48c087af0ac20ca4151829903da01fc362805b1831091e0be829900aa0a4416c87af04da0c9426384cb048d0c960be805505320a4416c87af04da16dc14f870b175e2e2c123c2a30ac2158c0008291038215343628325048e093a218c5b70b6a08448fb8431006a3f9c88d843180022dd45fc821516690f5625283b882a700040a98b7115ca069c5ea424f849e2f221dcc5630a4d0d1e37c81f50ded05b60b68c2c830740c407141538002054c1dc8b8282a7068c0d08af68163000415184350522108c2da837924dd0156007817d000216e415185b7052210ac14c805502ae132c89a864b092e139407b9115093212a42b081c102a6060c96d8065084610d41bb83d51806302421880b1068e0d9c5754431961e44645ff43d5801e108c21a83770b6e16e40ab84970932192c1ea8c2d186630d42b38c31000202ec0a882e509d212ec2f886910d062bc40c580b1157d0f56198833f07aa2b1c3468c1c87ab01941b1834722322aea1a3c001084610c488d80b107be0d1c0d183b9834a2b721a3c001053e0a4411f85b5129e255c8608922830700045e68b7117b22f545e28bdd17c2054401884e906c60b9425d85670cfe423462082ff067e2cc424d8aae82a7003c0be8055099603dc2728423086a16dc2dc8157092e12a41bb85612232054c5e68bd917920ee45ea8bc5070a0d8c5254153801e0154265817d09ca0a8c2b0829903e2499402f911900020a4407b81c10b6e16e40ab84970952054c07183d52529054e14c842b0c4a245a02ac17d0b720a8c14c834700aa13248188561215d01562648435084610c402a915f01ee44541eb837702a62f445e68bd5178a2f741b1833d076a29320a9d15f04da0a8c14c81ed0a0612040a9818318520cfc561418386820cf455f41538e0a10c421183d700022db40c181cf13210156269861f09920004151829122be03dc88a84e3038212640a98247170e2db45c18b8d169e2de45c481cf097e13a402a82e508f1091e211843506ee0a7c14c826f030a2e945dc8bad173a068c1b18597125d054e211843506ee0a7c14c826f000216d45ca8bcd17aa2dc45ec8be1178a2d545ee8153097e13a41b1803105ca091c2b38a090cfe15d49664503973a062455b434782fa000415182910dbe1b141a384e50a9a15842b181c10e1e0c942c88503049f2e545e68bd517b2093c5e2459180020a4414c829f0c7e42e476f823f04de09d2281c299053e06145d28bb917622eb41c281a312920cc42cb8b9d12623b7c137432580020a8c14881c10532))) (q (q (ReplayFast.packedGroup 6 0xa2c10481c1208a00f4011441385d20bac2f744118826104437cc59507d91bc622685d085e3353c17846e180b20ccc894912710dd1b6622f86c588f2052a346c18903163a7a342c6c70da919663bf832a8caf0f9c1f18e548b2702a45af4591819207ba29ece551cc20f8c72c451581f203ec4e844ad895a13b403d400d801a1cc2289c00d0ef5140e006870489a700343974495801a1ce2248c00d0cad003e006800e891700343624483801a1a3223cc00d0cb1032e00680ca864700342c94159801a14f20abc00d0a2505560068514817b00342c840af801a140a04ec00d09a501ee006847880470034011402b837205aa010d1670b99006e0228788801b00343fb8794801b0034245802b056e1b62006c735001a1c8401586e10e5a006c0fa86f880370034390802b00363d3c7bb8279080a191c3c7401b8036122c241809c8037055c0aa8c0102ae006c0c2801f831632c200dc15702aa1bc200ac1891935003600f802b056e4abc0ce815902ae003400a81550036300403d849101b200842ae8684803f007c00d81f5015d007e00f848b0906055c24a81551e9e09e41198c010e86167c2718f8506a616a47bb401f9bc6055c0aa8c011e9e3c2c75a848b0906005400f84e322fe0cbc1a9834b1eb23ddc7b280bd00b2130c3248651064644a4728917d1f092076163902a8f2b1efc3ca47f9879210323fbc6e1058e1be23f5c45f221105660ac81551d7600aa3f0c18f18791f7621a837c88cf112420484668fb30b4c3b447cd88a617423dfc595241a100c8e547bb82c61a0a340c36506622aa489386808adb00f48754223844615b2036c03d00d91d562e287548a53123429447a1846609d23c4c2311b711dfe0058007023d1dee09e850321951dde6ba837a8e630b3c0c881eb02ee16d415f87310a0604f491c4731857e16d416781912196427439842f185e234c23bac45b238906e600081b88d3b111434e471781fe1c5a3b7c13b17010bfe01782fe85ef0cf417b476b80023b1a3b3c0011c591d9615b8e268d170b24345475d89464b4a2c4c2950b111b7e1b886de83bb12ac0ee45118a222b523a5c00117051d265e38b2a8e570b3c940472985862bb2393c1f711c91c9622d8f008c130a4c304470180022f3a326c2c71d7908a600082288b130a8c326416d8592251a082c2bf0a4647a200dc76700361c8439a401b820a1d9c2c4801b056e02be3a5870102da1b8200dd2af0a3a05640aa81bf001a006c05780210df31d243a54021801a007c37c91c30596008439346f98eba1be436dc5e324cd162608287670b12124439487250db51ca6394874a8b13055c0ac8289056e16243a54729a4ea1c02390c2bf0e5105f60548b6a820b1d9c39a81050e420afc15d87650f421e240be903c8e430414957872909f21e843dc86b920461caa082c2b7255e1cd42b1815502b20adc95781bf0e6a146c28e91bd09f2499c16f872125a20b240828ba70ef504160ab815502e63a842ae818b020a03646584105820a367c0e68f3a8ed316d493e472582ae180c39292728ecf00ac39644918922120c0ac8155037e1cec957474982da1c0239bc7cd030a062c64f472b96c61e22394c51b255d1c9e16587e08e3316546ad4713857a2b4a385c2cf04dd1b9e07f85d28dbb35640a08e1e8db303dc9574589a4e607b2298c45f0295109622590ec87730f2c22491b486ef100c2cd85ae868f07540e88efe82db055c0ac82d30e7900ae24a802b0592122c2d0816d05960b341a3859702ae3c240b986f882db00ac164816d0e55086e2ae8eae82db0b2424a848b0b420b2c3a481f502da3e142ca877a82db0b24245848309be178c3bf415b8c0e18c407c821a820b14c434281d1039e360a024c3c506e500ae0158049020a056c0b6424f830a2eb20b6c483092a16d42c381550ede1f740af8b8882b700ac14882df020a01242418495005616d42c38435084612442f180550a4e093c389815b0ff20ddc0b683010aaa1b645ee424f890612542da85870856108c62185890db1056e24184950b6a161c0aa84ff0eea2e240d18bdc820b05540248483092a00ac2da85870e522e245ee8157030a2ed2024c02b05220b64138802b092a122c2d0848309be055c0aa8049020a2ef40c28b90820b16d4248848302ae05640aa8561077207b40828b8716da2e340e785970e9104160ab818517722eb42cb81a30e550126245848309c6137c2da849102ae05545b886e717ca45fc1a585610772093a015c15902b600ac15c82a500d613e4470813b0e3100ae24184950dba1c2c024802b056a0b5c2c381050916120c21284e306a611bc3b7815502be36fc0998eec884b041436c848b0906138c8bf835307b900ae36e802b02b2056c15284f9086e00540028425001a006c05a8377091645fa024c15902b61c9c15a804905491c9e38586dd0906055c0068159002a12540ad8737054a00143f5858701b207ac393872917b62ecc0e68b228e8f34dc0a08dde820b003400f81048e87055c0aa876a8e6f0b5c2418157092a05542c387290ed51c2e16c82b5092a47dc39a901d0e161dba39ac48b0906137a389c7130ff214043df47138a0a13fc3dd470b801a007c08287dd01f237ba378cc9b03123a8236ec02b02b2056c36e82a502aa055c35846dd856a13e424a91f702aa055c296848b0906) (ReplayFast.packedGroup 6 0x43ac41d7858605cc0eb486780ea321a42fc5e524cd21462ef82b90dde146c0e291dd0381210e0c980d68fc30a544a34517a2aa25ba0b2c51702c90d1e3f083471b12073c6be483190620d7a420c4fd0a02228a418c4f5054920b629988a88fc33dac79381cd1b2900ae258802a8f5307dc3f0473185921cc236cc2d10db11bd61ff86f489430b143d4447580b611d217fc4a105fd1f5689d81910596432c15b87d4870711741c148258ec62b7a3d4c1130f51208615f851b0ba1203e05280e48ff7064c0ca835e8fef026c40d47f581f627223f7c0af01c11fa646890850f311f9643e853510591f7e29a8a3282ef06440bb41c780d6071c86544138826152a2e3cf4f1e2e062466b4413832a2ce2105c2c90be105de0bb820b00de0a92129d0f30eae094c209456d83220adc2b6450f8b8e143c8b14413859606443b484130a7e1792209c2cb03220adc84482a50a82157c3b141c789f2071a105c20b02f2104a3edc1770ead1f662bc89068fab08a40df47d1894a48223e5c41d22491f2614d80f3092d1f161aa84a9216d1f0613a82d88f6b00e401a83d88adb419c2b681c08f6348a40e247a383220adc90590668f3f11ec6b5479b827a422a093ce0519e6049c73a4797838a12c40df448388a6120a3cac1910fb11e4e07d80f910811e461aa84a9062d1e3e6658f0f03123d123c5c1c50386010424b44f189e21e16048835e8f0344144e7857513911dee101826e878315d41e0472d85a61cb23b8c5210b151db610487688e53165c394476186461d8a00fc01f1d411d6e2cb8c070d9a1b3c31e862d0e5114a623f85288eb315cc2f8815903d91c2e0bc870a8e9b0c0420483548e731484287807a8e47165c4fa471d8b2e285238acb930d990f760c882b720ce06fc2588b0b1aea0f72388c76d21cd1c368ab91de8e130c141bd47078b2e24ca382c59712f51c0e27e84ff12a117c62db909c85cb0b942f846ff8b2e282a37ec2cb056e06448b8913a8df303e407d89e08de71aec90246eb8f1e16fa368c597119519f6202857522ca474a33cc8eb02f601a48d540ad815a217a320c2d10db2022435b40ad910e02b43a9880e815b222c3208821015a210c07c903d0aee1afc31a88e6815b208440782cd110e117c5e392d9056a455416f88510efe2be484a85e3015a22242d181fb0b2e37840a08d388c83221c40782cd0e862224320884301f240f48f686b90502408c81388788c83221c40782cd056e117c5e392d905b209543a188890566455442885a30b2e2d5c44086410ede163402a464190a220c40bd81f92581104e191870485d303e447342e788962492172c2e50f360b943f282e505ce1ed422284030df10b9e17287cb05ce1f9417487f5021e1fbc2ca840320961be433d841085d3111c17486b905ca104c81e877088270b948aa86410f010ba617282e90fc90fee1df814c87ef02e41c943ef87ce3f021e1c18f10390efe06280c1004506c606281b0877b16542d742eb82e60932172c67907ee0b9417586d108b61104174866d07860fec1f78413077e0ef4088859d01ea03fc2b892d90dfe1e4c37e43c38cf20fdc1e1870725b204441ff83ee8cf31e5c1fb844101f60b941e1878507f60bac1df866d05d30bac174845b0cf9104e17582e708250fde1e182eb05ce1b4422d859507ee1e1439c8401088e0fb43d1906b0d9a1c0c3f5879f20961e2a1fbc3f70dd61c241e186d107ee1bcc33c87228de7111c388467987ee1b4408784030b2a116c17582e707da41ac366871d20961c321fbc6d108b64b64088867907ee111c83586cd0ea61bcc8d88ba70ec11b463cb87150ea61fa422386d08dd711143a68715088a1ce43a687d508921bac876474d8e720f0c37c86790802044496c87068e730f0c3c2879708021be233cc2eb05d2116c33c83f68e231be420085f88df30bac17382e908b61be2375c3f9088a4b6408883ef0da31b4437543ef88b60fba368d1b10eb61b443e446e986b601ea1f7c2eb05ce0fba371c58320811b4617582e90e2111ae22685dd08d5104e2098faa8cef0e5c1c7464185d60ba422d91c712a90f0e37183c30ea61904379845f0b1a1ba436883fd0dd51906320845d08b61f22320c6e307861d4c55080b908be199c33b83f9245611bc2f187390566190239cc2e90e7119de1e1845f0dc6163433392d902221d4c33b47398ec21f443e087fb0a720b1c39ac397183519062c6864105d60ba433e87390d721cd233bc64105d60ba433b86d10eb21f14388cb6308ba471a33bc2eb05ce0ba43bd4641888e11043ef43ef882619dc1f743c387861c8c22386410dc50f0e37182e505d60b9c22685e1000611b423785710e2a115c2ca83f908120fb438886770cde0f0a371c6e30e06117c2c6879123621d3417582e908821e543d187eb0f3e1e5c22d91c717091e56381845f0b1a1e4422082e505d615d48e986bf0ce20ef41fe87968f1f15c42e084f9159d1dee3f4845b0cf21dd2368c44705ca0bac8e985752179190617582e90c821c448e986b90cfa1174386464185d60ba4204858d08de115c38a85e30e1a19042ca871d0da2412a3a1c5e324c50fde17582e70b2a0fda39ac73511a21f6a39cc7b105661cd617582e9087e19f480846f98bde19dc37c4731856a4352397c1b304511cb6065814e8e432f4c66247058322)) (q (ReplayFast.packedGroup 6 0x185428d8987139628a451882ab01f21114163845d0a72067c0a18097038628fc0ae859513a2176c51c86cb08a218cc10e8820833f14e422e82c70c1a408c0cf85da8c2b17b452289870a6a035413c8fb28b5b148c05481c3208235cc17080e48a7f11ec82b8b108a3f301c0fc89d686af11444c742af83f214fa122c5df0106056e3f08850821f147c122810f1282147c0ad82bd048a38dc2b8851922d2114c0878a39147e0abc07d844108b640dc20d867306ae18548eb837c8823029c07242458a3e09142089257113d142622d8932848b147c0ad841124ae1ecc48182af0a3e104492b815b0bbe0b6c22080fb119a23c48f082c5013622bc0a181f5031e183412288fa882310444fb82c509431efc51f441191b6056c2da82bd15a628a451f8a310822261c06489308823116c0ad851f03960b1c4e88a3922d214246bc8ae701c10a1e87485a317be39820cfc595147d05b67858ea91f09056e28f819f24ae227c0b6851f033e0ae42ef9257050e11442e68571117a0aa410082c5238622bc0c7815a850f0ae42ef9257117a0b141548201238622bc0c786070c622924481416d8a3e067c92b816d1199067e4a089cb01f205b413989f70b2e0b1410085a3147e3d34250863b055218cc0cf828682db147c0b684111282272c0af88db01f20324363875b070228a44f082791b6e494c68f44118a3e236c0d882d124da25044e58987146228fc15482c701f214e42ca84030bb61b2c366860f0cde41ac38b8a3908a216b451485190f9a04540a5842916be2ba404b8a2302860c6420847cd89222a0a3adc2d10362248c0a345ad93c211140a1451f8a3e16b450b82c50d471efc54a45ad8a3e29148aa851f148a0ae435190df0b5a243a351c51f250625a44de81f5031e2a1c06a845d0a72207475780b907011a2e8788a948c4f131c07b4381a21a0e0406d451f955e0ae4444851f21be16b636391af226a164228fcaaf0c4e222416682b901aa17ec345875b08a60b7c94785ad0a3e1f348c78bdf1efd147e27c851f0ab2165c52986a28b5b26a44be845d0d1216b436785710d4a498495d475b8d1617ec06a928f15663de455a8501123e1d6c49a4ab593421d6c5034ab389f64682554c397228d22263138aaf05722aa48f09155113e22240fd88cd0b2e147c3e69187231e013c7b6854f1efd147e272832f06c2147c8a280f7231a434c2648f6d1efe3c247b185332349222644f88f1119a14042cb88891746013a554c68b113e07ec525c8cd149622ba471ccd102563972345caaf22aa189a330c27104064ab426f90d3098e1a2a313c62711c6227a313caaf0cc20ae486f82750cc21b1c06486270362248e08a849101c1238e5578627117a114c15c88e3235e2ad452646618cc22aa2321c18f0c851986557862708a60ae447180d50cc225cc94589e68cc317ec52646278c4e25944ae8645880616548e5904a8c4f189c32280c90d8e198457c886e8cc3189c32280c902762abc15c85b51245191633088f10a0223ec4668689088a026c3224661955e189c15c85b503f623c42808ab30172198455ac53311f519862ac88fb0d4611743304ab380d6248e49889228c4f189c554c91f058e2aa2313c627135226844db839703f6414a313d26d058e2ac43658627035a29be3df8a6e8c8b19141b54aaf97c628fc4a0859503f617b47c08ee11f092ab620091be955703fc2bc92130e2d06b615781ac949b07ec5264aa98f7e2592553c1731351190e22e8642954b100c5344a8da29e3a8a2fdc53524d109f613e85fa8c57100c546424588ba14e4811862b048a181a54fc71724422922541c37b06fa0c341ae80228907147c2414711a31609ba331c6630e2129a62ca91cd174d295606480e294a7408c527cb63141929360af8eae949714d43ad4a498556497250ad249213d282633a923093eb07fc58a49e181362502379c6f30d95276e22d8595247e41b48ea49d186b214e44e84799a096198c3cc49d988b6165491a923e93af14d429f49d1887a16548e449cf889a178423649178112035a1e0c3a907811dd63db920c87ef0c6429c877507da044420c83f722d91dce0578e3501c91cd61ac85330e69156e35283970ab51d8622c92468adb064415b813b04a6082c2b6855f122e0c8a394c0f523ad1c4622c8359072a1dca29fc6cf0c5a1b3431e8728838f071c0c882cb056e1e5c105871123061cac29f8760939311241ed41578afa055a267c4cf221d270e2ca845b174e19ec91f46438556190a4d5c5e123c126462ac83670ab5263e15f85d122d2477a112c22523bd148615f8521094e1742442c279110a09da267cd55099d1db60c882cf0ed9133e267911903dd06060c090f292f703e407d89d68fe311442c187f0923b2554089891c929300ec6c549338226167491f4931832e21ba497c2bb15a524ae08988049253052c168884892470b24395839e923b1674917491782f2180a475c2cd032223a606490550d8d239603b80de91972c0c0ac48b58d8e199c21580c905a604ec3ab907f0dfa01a429f91608353057c0d4488b8a022922444c4fb01ed221e45085051225221616790d4910305e413a487d81361ffa43cc0c3018e008a0bbc00102ed1986330879890eb2d6460584f90a4201ac5778b03015e031c312486f81c2038c01980b48f2f064484890cb0f2e) (ReplayFast.packedGroup 6 0x164e2c986f6911302bc072487588be0f2a428c30115d217141eb47d98fb222e42ba88c08fb315dc3ec48359282057c4e5482d87fa42ec1e04821978616fa294c5290761207e27f84fd127109a61d483fd04d120761fe83c08fb7057c49a47778a6a14e454545f1831e193223bc5390eed0c8e23b881c819749042eb40ab8d8e199c215813b0dfa23aa051c13b059e064415b9067054a02ac051820901961f6c011417783220b3c2f8815903220b3c2f8905b02f205dc19181c0903b262429989808feb09d404147e582aa0df23f0c05d02351f7e0af87fe8f9b492488a47c983ea05cc74647b781f21fd220cc1891d25051e193911300ce051a1c7c419071d1ece2918c448f5b03243ad4795885624c43954783818a46ac384c05d01c5156e2ad870911611dde10090928cd71674335444f889e2a0a3b6c44f0f9903fe15580fe8eb30aac55541f3856207ca39cc45915591cb6167912c8cc30ad433043c1887e0f02394c45b12391c8e2208bfc8e3b116c91e44e1814a138238dc13d0ed9143e2da850e8e2f0b3c3ac40218b6e0082178c2f101751c563c1804e8e13156c41646958d2a34cc0d28d268d2b3ba434a8f7087773e2c7d183bb1bd105b62cb817303ea05b2377c50511151ba60af88c08c23026c40c41ada36618440d645019cf23fdc1f28fe08427063c109436b8a020daa362c59520351a8e3f285390a6620d2350cbd70d711a2e2999033251a1ae206ec0a700f2037233aca25143a1a244f946738b1213da22ac35f08a919ae38a89548c63025431846458f6e46da132c43704c918ee03190ce812b065c061835d01420252318c0690bb3038c07280c70921172e607807e8b5f2e3c071448388f611f42414541a03e15022d6c47522811696169813b03222b2415d88cb0391160673a83eb1fb115ee207919c8ad33f441f58e6489c3064415d84e08ab714e429a88fc8a370224011450981ca038402d807e89af13142a544d581c247cc072449391ba07dc44a448f890e47e223bc5390fbd114e2ca872288a3124407243f1889e2ba41808b3b085e1ca41ef4265886a3a0a122c5950e39089606283bf09221c220bec0a90a3a1ddc0be406180c2442a109c4470552026c0f982e30d721b0c30385f70425083e2bb85af0d561ab433a86bb07e107ce282809b21420b8a07fd1e70af603fc0f941b785a21b120c9c37b21360c2c3744163851619aa0a7cccf026237aa087c063212e1d42081c89f02be22f205ec009103d01a603c807700450036087800d0b5a0034229810f2082148c05488db020a070c14d8295032601a48b48287046208d45af837d085e053c23c816280d3043c00680a90a46070c6ba8c44801b043c15f85b5001a083c09d80bd032205bc06482d30f2a2c0c24981eb16b2029405784d100d21ce43968225083a4aea05ec20f0276003408782bf017a0b3492b82d901aa45541228b9b020619e40db858322d21c0411f829b040a06fc05283bf0b46165c3188f7f1e7207346ce41b78cf22e6c06a84511b9e04cc2058f2e8207043c15f80bd041e0b3416c800d22aa495c09d85b5044208bc13291690202040c0db83bf01b61eb48d54265973603548c4817b04ca114474d818b195613941a9862b1e5d11465cd8245154e0b1422e85d90d9a17cc0b989b10b2e10142d84265973603547828245154e05cc4d08aa9137909164be8a07142e293c50685350ab61b3a11cc509033f19ec94240bd821e083c00682bf0b6a02f432382450a361bbc2d2819f0471058e2d1840b0c56058c50985951f49053e07983bf029d067e1438ad30326067c1324287814a2b8a132c19305a2107420f84790f9203140a7419f85a23f540e180a508f2067a122c00d017a191c11c800d017a191c122840b0c5628e47d380fb0466384a122c20f017a043c0068581040604ec15f82d116b616d4569819302b6172c0da8f4f047e091412e825f09ae43647288f851eca3e042fd83eb152909161688c01231a00d414340bd821e00342f692b1017a08e613b89f702c7168c2cb840b0c563e9205ec20f0276003408782bf0b6a080c1688ad316b6064c11c80bd048a058c3c484791b3613541324245801a083c168810f02760afc1018b5b047202f42da8ad30326146c0e180a508f2132c8cf877a833f080c11981071b36067c13242398b6a0afc569819305a2080c958851b1042107c20e824502c611e40a780c50f9208bc11c8264848b070c57d80a504890a1e23c877a848b02dc0a5420f801a043c15f85b511b6083c0c8911f059621d2107c20f11b6043c122890f115e07e4525420f88ee00320cfc0130d41056e4c381f914890036087819f02b6464c1438191027605bc06487950d8e4164006820e850f22f4143819f02b6043c8c988cd11e2080416285970d1623ec81387350d9a02e431e92190ead0a1e087815b032200340638513057e1db405781bf208a490c072415b833e11441439257117a177c08786ef0e3615a4084810f24ae03e4466859702b637c2143c451033e09d4247811d050d1146087819f059211442ef926288a318c416384510f7e279a318c9b7137a19144d44451858e1a8c1638a6f24da2ac415586cb0c1e03e4222814324da2ac436786a50a6a07e44c8419f833e272c228861593ee43c451f4451821e003406488da843b1fec21c419f821e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29421c7c6a120650d3e0068a5f0a9a288c5288b630d961aec819885f129509960fb893684ab3dfc2aa8ffe816302c40d6c54d09c9054e2ca86fe81fb18143fa40b192ea2a8406080b90ea64b640a391b108be153406a80b104ca045436c806909a614ac1c7834f0a6a0b1c07e846d05b6343c809843b035a04c42e9815281fb051c3a980b10a9a4b6413281151542030436c84d3017225d48d880d500d20e3c1a78535018a0b3409d84e7033603948aa849501fa0b5c12a8481054903f6295814f02a603f46f644e78a9a11f424284de89a72a84062875308961d141128491060a0de420ac35b07a90e3e163873516c61b2c36786bb0c5a1ea44a791d312ad099605891b10a9a03544ba8aa101724b640888753028e09943a2838f0b4614dc362841484cb02c44ba8aa125b204443a9814704ca0e3c94580b9082b0b1c39a8a730e4e25421c7c34f13860e3a132caa101820b3496c877f09a6031408f91b10a9a03540a3845f089614d407785a3059a105427382650e922f6462581f70e0d139e15a82d70df237b220ac5a3059a105481d826505ae16547d844158b46165462543f7a27a0e4601f80e4871f2a14393895a869f25643938a7e816315344ba8aa10182031405c92d902221d4c166814708be04ec15b82d9072211a412a83f907ee02a407280b100d201e41a78435022a03a41bd82a504ea00ac0c6929f0ae20e3c5348a8514f609f450543f782760b3415b92d91542031416c825516b6117c234926712ea03041af80b1015e125408a903b04ea00043b18755047d02c60728069069e40ec058876287230b3415b92672362153406a89751542030405c875325b2051c09d8423089611941c8847500d203bc08a82a50b46063420a83f70f3e03da1fbc1c31ef60fda20ac53505e629941c7c45d071d0fde17684050806237c53d4391a4ce11942258423059a0adc16c89751542031496c91b10276039405780a5092a03bc08a82a5227a09d46bc81b3257a2bea1c7c1f91abd06b62a6852b01aa1b941c78a8f14e6259c0d689ea871f1c0c8094147828e0fdc4ba91b10a9a03543a992d9071e10941fc8391082a26ec4c986e50e0a0e648aa897109ce15dc7fe44158b2a262c82589990d961aec819903d122a10544b64391935a269c1c89033207a24644b784158152455432c80e48723165420a438f828e0fdc4ba8753154202e496c91b1071e0e4432e89a70b2a47ec20184158d721afc81185f312aa16ac4bb85770a2d0e462a68415133e1b948fd839706b211741c844158a9a11644c5898d0daa13f41cb82b3082a173a1c7c9ad133226ec2ca838f13450fde33191b107ee26ba331c67d028e1d4c8d889bb07ef0fdc0a3875325b204448d8888707ee051c38e92d887ef051c3a9845b154202e496c91b1134a26d4159853307ee0b144bc81150cc61fa44ce4663a3621d4c4da8aa1084a103411286f30b9d0fde8d881470ea626d44d28aa10172409c39a86cb133a1aec21290330f72103448d84f901520dec1a780e4828f46c444c814713050e3e29986632095051e8d8897512fe26142a680d5064626041fb838f0582051a4c5c54d0a66035488983f692eb117c2c648999132117c168814b236226144c0871d822219ee2ca871d0cf6412a44cd1b112ea10144c283a90e511c162d189930e0a0e647ff488793b226b2420c96b001a208a107c45b0b2a100c107427d8b2e0b142ba922d16ae09f4355438f8b2a0e3a3becae9085216321dec40307791ac623d90748a83421c2a040e79082226427f88f480cb221c4794005827a04ec0328879018e1b24002803b023642b2032c28f05960b6403584f905420a3c07390cb038211d4037806300ca1ac411790ac81cf01ac27c828f131623844c7806b09f2039c3be498b82762042358c6b11316001c037498f8bc6470a4c5caa30d610a7e14f8001046d25a66ed8131197924ce2d18cd4924733dc0958e7685e7100c179491d954e283247ec2b716cd239e2bb88e68f770e1c1ce466d85760a9433f87bb014a19b23b0d29722291c8e4c3817313ed19b61458bb6862b0d4401c831489eb0cfc96f417f8b6a0af456982d108be04ec226848d090a13bc27a859f257645a421c868f07621dec009817e887b0af42e6857111fa28cc51d8a2b148210f41ac87610cda1c8a47ec753123a23f43a9844101f6242c479845906b2106a48ec753120922fe4f688bf123a27c43a989cc923b0acc4f488bf13da273496c81110e72276c4f2473993d2165445f873913d216542018a088e7327b44f4845f25b2163408889df0e72275246fc2c70e690e3e299831908020e641c748cb91aa234c1cb88dc90eb10247bd43ed87da290a004c009000e138406b43f786320e647ee43ed948e237c8d8898b10ea0fe44658a2708b616545d386cd0d9e28d483585f507ed0e3e22c85db0d9a1b3c83585f5071e0fb2477d00d1dc2403a43ac8df146a290c4778875148d232e51a8a4711be117c2c68a3d1196290a0f8c58903e123be4658a3c91d7282491f48cb88b6291c46f845f2362262c1638539047227ec168814b022216548e7923e8b6f16dc2dc807a916307e4431488b851235b23fec7fd0346069468f40ff820603fa32ec99b236223ba1b6c44701360b8c28283590d821b0c32e85f706da47440a147ed80ce35ea37bc44b0fd9) (ReplayFast.packedGroup 6 0x199c36e82d7059e06640c887970abe0a9410480ae8dbb2d24230c0f91179115609f800510dd06668aa82a70d4216ec2f292790a921afc2f982d70d4e066426d87168333455415386a102ce199c2dd852f24f2152435f85f30d4e0b3c14d8197033221bc0ef826f08c2115407880690a59199e16b813b0192199c0d882530f291b160cb872a8d4f295c2d946a18bc646c4350867d12091a868d8867d22aa16ec29781090d421afc2f988b90fb203e48f185b316922d1c44e812d0dfa36ba350d03d1171059e0b3910d006e03922a5c2ef00fd094e28982528a2f0a9c8aa88c5018e145a153c54b21be0a340b782b901061a9c15389110bc6244a153c6a70d42152c86f828d02de020c89d82a70bc615dc81e86bf0c6a0ba445042a78a96437c146816f0d420a9c89d9155020715dc81e86bf0c6a040c10c828124462422353c6a10a96437c146816f057244ec8aa86a70d8a1b568f1889a8d8b14cc2a68577243e3eba353c6a70a66228c0fd8f4a8d4f25840af81fb15191a862a590df051a05bc15c91551182455404186a10bc622fc2a590df051a05bc89d872d02f2224c45b81fb0a6613fc8d08f788d43152c86f828d02de455445e454b8a96020a345c7fd1a5517ae106811a8a970b3c8aa90df05160adc13381e90a9617ac1c0875b0d13038c08180be8a97152c2f5c5e3235d152e8aa82cf21be0a2c13381e9056e0e0415c8561163e152c244918709ca0d4c38a455f859e48522a5c55f0a55145e167871089d7037448844d1813621ca016c02d06ca0cfc3f143c389d649542a54265826204ac6d9425198de049464241db81f222fa0e4c8471c4506a67c98e55025e3322010c5cd20e200843b84193858e261a0b8c9d30aee297a0a4c08b0045051e07d89e2803f007c78540dd815600342a680dd173603540a440dd81ba02ac16980c9035225040c8817113ee051c51886890d961aec8fd8a29015223948174171815603744a08a3f03920b4c0c8873d09a206a4223800d0a9a17ac09d8a3120ae416484385b703c2272c37a80f9147205c451484fd0a2e3eb470d80971616070a0b8c0a90325037605580c903521b1c0a38a3103b627dc0b88a29012a037423c41db871e06a6055800d148d02ae00680ab0a9a0b340ed89ef0d4e25ac544845d0a6606a44df80c90d8e0e0403086fa835307ec2a681cb0786035405c8381149902ae2a681a901aa2e6c055800d0bca07ec7c041a983520b34006854d03b106a6350854d04ca02ac0ce868b206606a435c8bd7138906a627f82b120661ae436090230c52409c14181a882e3111c04d851681570b34006854d0d8a076c36a86a10156199c363893512ba25944938457022214cc5b7820105661c94128818d02e21cf236ac54d001a0b34353891f03b303240ec86c68d8b00342a681cb0d421a9c4b282c70bca0b6c91189268d4f003442f468b8d162572350c54d0b761794933854d01aa2e6c350895d123e2d8c36586bb0f7240042aa8f808d431a2c81986b920462d8c344897c835307ec0d4468b8d421a2c50646a1a50e2a02345d0330d8617dc22382b30d1626a48aa86c713ba051c08a80f90c62050c04d8a668d172a0481986b920462e12342ce57199604bc7cc453791f622bc29b890e8ceb0ce43dd44e789ce0e6a331c55b0cc631fc0968d008cc704ac09b8e31030e38fc25490d28cbb156c075cfa1025a3972021c04301d60eac955465987b6454c378441f883e3b2232bc23f040609da319c6571f2918961a684e48bf742e482045d39f1a3e6c1b28d408b9f21d4847423784ee08da2d5c7b500fd145e27e873f23f5139e29a85331335134e1df916c843b0a8410e442188421a9a240c421232d09f6202827c873723cc5388a2b14ea4b643a9811114f20acc4ed8a6d12ea13921a7c00d15310a164468813050a22443a98862850b218c14288bf0aee02b4157c403114d0a168aa8855015a09fe16287be82b7113438f4147828e15340ad86c704fe1dfc1958a5502b509fe36380c9059a00340ecc5e5073e1e7416f415b8a9a00342f2854d01aa17ec0a381d924ce3e048a781f902b5051e00681050a9a17ac0a385fb01aa28c41cc9000828f1534006810505a6032413f905720b20a140c881eb0c4a0abc2a685eb148e051c7fd84fd14510abe2a690a525910a160ec827f001a291c2a6905720be03242f586c700c2250427f8e1b01f2272a13fc1050b2244642a6800d0bd62f8c7f58a31063228fa0ecc54d03b217ec5f1826585a600340ed41d9801a15340ec8217859a076e2f2860483b307642a680d5001a05220ecc54d001a17ac0ec80c90d8e18ec071807f223600cc36e41d98a9a41420a4c5eb0291056e48f8a4d12e505260ad8f80828f0e641cd8a66820b0414088834f0162051c163814905a21adc50e80b909020d3c16886b7017202c450e81470a6a0b1c21283f900aa409c36586cd0d9e18cc305862d0f5224dc0fc81d903b6063413f8285125e271c07c8217030e04e20a4c34f016227cc0a385350a9a0abc33a410584ca0d3c22f81490172052c16082950a9a1a140588147143a117439a83c31436041449b4265869e117c0a480b902960b0414a80b1028e15341328a1d0e6a286c082c745020a179a240c735143510ee23790ff08d10d3e1a789950876252c0558a228877003452f8a5b0d16)) (q (ReplayFast.packedGroup 6 0x25414682d9032e178c08e827507560b5a04ac095059646c4055811d04c60eac153426383fe178c13180e501c2030c16bc06909c9098e05591b1023a098c16581ff0bc60254962902f01b216cc3e94263815607fc2d180950bc60b2c47691b105ae081c08e83ab04c6029c2488879181e038a131c6310892039460782630eda0de48cd86b109590b5e04a81ff0bc60b2c47682d70c621764607826309221db4840919a85af02ac8d8811d012a0b2c153d21705161f0204ac44903fe178c16588ed01560a9c04a82d7006a303c011813d020203b41ee9081096e0f5c231840900aa10541e444b78d6243d458843dd8596303c01a877d00fd0b5e15380e503fe0f74071840900aa031c24882cb0f360b5c872448f8b2a1b42230c04f04ab09542a8854f1ed90f7615380e3018e039424880ed02020b2c22481ff0bc623b41ee90f921020f5a1eec77d09c90a9e16582a707ba031c60780da87bb0a9c16588ed03fe178c22480e101ca00d443c807f020203b4204895f243e0f5a156c5950e0d0a9e16580ab00764b1405a80c3205d098e01c85ca84af044c46341ff859602ac07e41999b5e04ac63541038256319a07fc109079246a2065c47f096d02ae16580cb0332407489d810301fe23b48d880ab22aa059c12b81ff0aee244a12bc48f227107fe3538ec283bf15dc2bc8a928333032c05582cb04be06643a181de8333032c08180ff059623b48d880ab0b1e066445185770d5e0fe423785e31141066606580ff0156163c0cc857703fe032c08191b122aa1a220ffc5e308de0fe4357419981fe4554065810302ce02ac13082cb11da46c40af89130bc6066471c8109024a370a0efcee120b5040e05584c70a9a2e7c2cf40ffa2aa032c8d88103059623b446082b30156163c5ab88b904ae097c0cc88bf03be0b5c07f889320b61d5c82b9059099a00142db859883bf0b2c16f828d235e07b20ccc0ab04be032c8aa82cb0e86178c230801f08de13348c24103a2aa032c80e88bf059644ec47691b10156163c460889301ff40cc35c9023209622da065c1d922aa22f40ec819901fe455415680cb02fa040a065c1d911e203fc89180ff055a0764055858f0d721afc811863511f615dc07c845d019507660cc80ab0596199c92281ad8d8e44c439e419983321a8407f419981fe003405591550bca066404182610d8d03fe00680ab035a098c07f41ad835a0a3400682cb0e7a24420d6c00d01560b2c16c826101ff1b1c48840ab81fe00340ec81ad153202ac48841ad81fe0a9c00681d90cce244207fc1ad01fe0b2c47691b122aa230448980f90e86178c0b388a308de1ba405d890d0b2a1d646e0890707a2102476784cf0bf20cc476c41ada3620b2c47680ff22aa06b40b3890d1182228c2ca815f03f63aca0d6c2a723620b2c47680ff035a15348aa82b70322077c38688c111ea243407c82ab088a100c2ca87bf0b620a043568a9f0c1e241c0a18409012e0f720efc6310152002c3d140ffa2aa03fc8d881df03fe145c07080e30d1200cc2f1807f081211ba0ffc1df01fe112416588ed054e153428b80e101c600cc03f858d081215cc213842b085a141c92781810a4d077e8aa82cb11da46c406381df03d21b142a685ab20b2415c2c381ff1176170c201928883ff111c15980f90aee41848f686c303fe17dc137814321fa025c70587470aaa385a362c1df03d2455407f80c723620b2c3448743131e178c0b3816308de0bbc204807f0029077e8aa82a701fe46c423081df0d1322fc48585c18aee0aba0efc0ff0892455415380c708c216ac8d885b308d210ac23782d70186001422382b3059623b4272877d0ae60394833806901ce08242e082a50d72077c811826f0b8603a407c86d50a6638522d9c40909c916ae1599155088e13e42e086b9204646c42d585c3117d16ae159844709f2170436185f70d7e17cc8aa80ff01f215dc0a180970d1216ac1fc85b28b8722ec2e188b68d4f22fc0af88a088c30b2c23045ab8892145c20f85ab01c91a26204846f0bc61634214842708920b2c47680e521521ed43d1852a8ae7102423782d70b1a10b421584270efa11248aa8573227a038c6ba803f01122b1405a45738f6a03640c086c50169145e06387090a2d11864c785e30aca0a3423784a503da102444084e284a7113400641d98ae6094c90182a703b2199c8aa84608ae70a9c0ec866722aa0644230c461207a22f2129c2a705ae094c00282cf03b21a240f681790ae6015426d85b68d1315840ec4253854e076416786a70a2e1a2412992628d13455415381d90cce1a22230c2b3088e1b0c2fb84610d7e18d445e889f0282239a230c46102851a9e333915504ba1d5c344c3810d11199e0648667116a1d6c49841d98b760b3c0ec91550d42066200fd14f002b007c60081850029066645e8199121d1a862dd926a8333478c44f40ff8b764554084852f01fe066493c86a70d42278a353d1550b7649e4297810901f6388a333c2cf019246ac12e873c833303fc8aa85bb0a5e04248d881990cce1a8607c8e228ccf16ec2978e2301f622e20ccd1b122aa16ec3ec40ff854e1a848aa85bb24f2152435f85f305ae14bc08482cf0d4e066431887ad027a082436e82a5117a064407f89028333066409e82a1000a11542af87ee83330a9c2dd86a10bca4554084852f24f2) (ReplayFast.packedGroup 6 0xf6605283d887030e0407243d9a12202f21c0c2530702410415f84b3014a0f5c006800301c6107c32c83d910f21c6c080827287b3038c1c082bf07ae41040528253001a107c32c85030ba206ec876800d2422035433143d784a60afc2e884f900d61734820800d08c6039404f84b3078a143a1c0c253057e0e041e7921b096603921c0c253057e039405484b30b0609e41bfc00d0bc211ba097ce051b4e04bc63143799c9639d42a98e7c86330c6400a4377997e061c78243198f12171a183c35309c90b5e67b81311c110ac64b482830a9e32e40988dd8850732fc0988ddc84930eb41ef4247820a0c9c3d541f3801a028a0f5c253089a028a0ecce2f191e07aa0d6c3190209063612489be82df37bc0988cd2822f045c193415d8bc607fa08bc4d9065903263bc80c91a46068c6a540c98342069476a40858b76098a03ac075020901868d880dd042e0b4c363806103b2021489a80fd0ac21642042d1b100c2076416982d9051a0c1a030c0c90d8e01843bf808480c346c406e821700c2169400680c905a6053422b875b022e05741f68a2912820b8c0f986b9031a0a0c81186b302dd045e8d880dd042e03243ad80610b4a06b400683ed147e28a44a08117236200341f680dd042e03243ad8a2900c216944a085050562111c16b80f51632050a08bc1210ae21a7409988a680c306b436391b10192091c08b811500c2272c07c87ef070220d46db4247a36218544e54085810a038a0d6c27701921b1c8d880dd042e0b4c3ad825d04f21cf42d28930810b1b1c02e91b101ba085c006807f065e17a426c832d010a11e413b8bdf22e5021636380c905a6072c0428af9032e07ac0d6825d1f3a3edc6c78f970982091a1b4c5d31a760d8c69e42a587ea105c1f94171a1460f7a085c407020b041442b85f9020a288408582a5144646c44bf811302e619aa085c5f9020a288c22f91b106d20b440d8814d0296418c8848a210182044408a86d9020a289c90689d924461b2c50f89c70d761ee427c82870eda24dc3ba8a1a820b0414435800d14be296c3d3810b02e2229a085c10514b6455413f82a4820b17e496c875302220ddc08291b10216178c1bc8a61132e27642ca820f174e296439c86cd0c7a0bac1bf410b8bf2117c236810b08dd0dfe8aa82a486ef17e43a9886d25b20444056837707ae0a142ca837f0d56408c825886887af0ad4166845f178e2a8496c85e3131e0b6c768437f815a16541eb4379815a041452e4377841e20ea1b4ca25020a215a174c87d1011051e07c814685730da41b38df4854b27cc50082a5140a1d4c2fc42a58bf2280415c85e3054a27f4166892524ce1814224892d23ea145434e42b99096280c08285f8854b17e44258a0101620b9c501428190c2037446d42498aee40f435f85f3077a26da10cc8fb16c622ba0e9c0e501c6027c3a7415f8b2e0b1410090230c72074c30385d5049222bc0c691e48147204443082cd0146057c824882282bf0ddc42282ab054a111c83085770d7e18d40af82190502488c05642a581460f6444782b917d1028e1bb884507b20b344a3888f088e41842bb86b90d7e408c31a82e910460adc93182a506f246dc419885303221e5c2b688fd037600040514377a2aa115415a90df07b2153413182a510a646dc36586bb0d9a17cc31e82c508aa105415a837f06ee02b21bfc7b909f20acc22385bf0ae2474c4418415059a04ec000822907ba065c4118a9d05c621cc92f837e88ab20cc1bc86cd0c7a307c138885302e62dec0564415983e0a9407a83d90a9a09c4117823310a61e1c13182c50bae111c15991ef0d96220c30786bb02861ee404b84f90a86208c26881a7034a0fc4435808110cd0f763b7821f223d0dde1bb89f523750f6610b839f10f6412c36685f3015a0f5e20185b0873f1654056437996c621ea1a7c9dd02be25720efc1df117d0c26289866c860f0b2c47442d793c228a2158c2b112810a2e3ed89c484c7098c145800d10c10a9622e887a8127024c152428b948e098e10b82630bbe286416287bf152d098e131891114321f0c4f782cd24ce223c4b58d6915120a3432188e9137d098e15c800d1ad2204210bc28504c6285c10b8201069e03e48f64217948a22fc142800d042e243a131c263148a0b241cf4263948a09c445f828501560d3c4de8577154a2a52113c263012a0b2c11380e5236202ac03c80e104ea042443c82d905160d4c20f811d01e5089e0728095044e0ab61a9840c844f0ad488f8223059623b40ff85e30a56039404a91b10156038422a841f0186031c272806900f20814156842b044d0ab6102841f0a5611a421182278cfe078c194811d01e608bc156895f044d0ab62d18461055a1a5409680e70da20f8c736422787360bb448283ff1215088e89d819103fe178c16588ed015614fc13a82230faa16e439d876284470b2c055819103fe178c29f913b012a23b413a8b5909c21f5408388790152192c5c790551dce42b4412409581560b2c04a81912276088c197805504ea2d6427088790b5d088e04a913b03220adc16588ed236202ac2fc84490812163420f842b085a0a9411183d9044e0ee2111c3070612197c11183da854f0c0437b4095812a1024131c1ff0bc6139204ac095032e07fc2f1826301c6039406384e5227a0c2418080b484c702ac8d881ff0596))) (q (q (ReplayFast.packedGroup 6 0x19a41a044ad89663a9c19b84ad081204ac0988e29225636d2256c071095a028a10dc4b31d4e0cdc1a68ea50a9a00a425a8ead097a086a25ac54d066e00a4756855d1d5e0e141a090c7013112ce1a48329190e02ec19f915f1d49088612d8220895b321c07180e5026204ac6da85031c5107561368d5501c5074607d83fc839b075425681d1039a3902256cd61039e359a0eace3b1c9a07546b144978a7a125c7c983eb1f49125e1f286328057080c15d90cb0322138462382cf005606fa249c4931cfe04ac6814493826e04b4641441b88b2106a1becb0d1ae20df222aca9d1a4a1ccc31b42a981f620720e9c80d02db05b448281d311720aa444e845523c6241a22ac16d120a0aa444e88d7082a22ac0fb80d50ab6240c2f08f808553240c004816d11ae088c455890503f214d40e987d90a5e03547be41d382da241448188d70552241c20a85e111560b6c0e942a991ae0aa444e816d120a1c9c45580ab11920e3c47b42a992060aa4455822311ad0aa646b816d120a45540e9c51f119105b6481816d113a235c11185e30e8622ac16488c902e6165c0e985a31e7d074e57a81d282db0aa422a88d703fe0b6c455816d1191115622a89028553240c15484558bc6235a154c8d7120607fc455818f08de0fe445c82a908aa241c4a388f70592240429c8725119111562bb8a69120111367ed83311f8d100600684eb04c50ff641691d487e73de40d38d34874b15a47dd439d916220aa197c32f07390e8e19783a486830cbc1d142fd865e0bf217dc32f05f50c861978320863f0cbc18f431b865e0c6a18ec32f063904161a0810487330e640824395872a041219fc33f02090d0e1a181048677100408243398676041219bc33902090cd619b810486670cd4082433186660412151c3310209099616383f2802f0ff400b41d9a1060762128c26504a10876151821c82ff05fc0f94029805213d221fc4cb20ed10f6884800c882f483c006429f87da2192148c291053d0c562548314816302c406e415b82b607ca20ac9ab0019101e3f5800c87eb07ac95d41c78156071a1f9c45913a10f762db86908573381c15c8d1487b3102420f90dc867b0cf408243d7817a0e0408343c189262292042c5ed0bd21534042415f8566111c46688bd20c2057c35c43578b4e0f941f18e4e8633391c2d383e71ec5039e4188438802f005c1e08575087e09ec338920680cb039c03242bf8a061f5a129c0bb1996062c7a2405d80ba152a11dc05d172e1af408d41e590f207ba09ac063092d04be06a832308a6402a06dc6df06be024406d40ed84ca343a010c021026e04b463f40219cfa04ac680400981da0034004812f004206441ab81e50b8a04d44af83b883cb04bc00692110b6611ba010c00d242204bc2d9800d242203540f280ed0042094c876823a855b02bc1df80e083cb003409785e107ba23b43238236825f002400682bf025e1d4c2f08003139e0f74476846f05c2109c1498295059210340df811d00ee02bc3d080f2825f03b4004800d2422094c15f85b5025e43b4234842d03ca064444288cb1f3243dc09690cd1cad07960f2800d025e094c87680ed0042484411dc8cb0ab63dac0fc88a483cb003490891ae825f0ab400441278016004c03f402181da049c1fc80210ae204bc006921104a6079446e85e107ba23b421e8237859209d20f2c00d00c21d4c5208a69131100860068253026a43b40018020826b00340049211060d04be00692110b66049e006921104a643b423785e111b903b6004800d157217ec3d940c381220382021c35109c9008690888dc801f049c0978129026a31e2004c2530a42003490880090992137a004c04300120034908835509c90026071880f001203b406380c3001a088c03080230e36003c139811d0c45003e07680c70186008c38d8009001a0afc11180610d06047413b823707e608ea004c02107ae03b406385130186064403080430f66003412982bf0b6a042400486830046003c95b843906be13b437883d9038100861eb80ed018e144c00682bf0322094c23185cd01ca029405780210ed2079418c4021857e0a4c102802087af003490885b281db010c3d9800d2422094c2da80ed0812355429084dd090a0f5c031810f08be03040a280e506be40ec05743d7801a03b4204810500860f5c00183d30f56049409887a487af094c0218521001a03b4204921109ba12143d985b507ea144c1eb845f0182052c072835f052602bc1e4921687eb010c00692110f6603141eb40ed81da027c07240ed81da02f400687510e9e0fd420385e10631101e006921100861ecc1ebc0d507ad0fd612980430f66003490882bf0006174402583d79196156c49143818032004c06b40ed80861ecc0068253057e16d409d875308be030406280e508da02bc05286d907020f5c149814507ea17440dd850f01da08fc139862287eb094c15f85b50b8a070425a83d9087215ac076858b07e708c431143d9885e0d7c07982351de50f5e09d800d0ed203bc2984381852a1fec81d404380860f5c1e783d880870e041ee804301c50f7600685e10105010e02183d981ca094c15f80a90965010e006825321da0f6400483d9001a0e04371825321da484415f80e50fae140c021887901aa19721ecc00d0702094c8769211057e35d41ec80e501521f5c04e88cb0d09) (ReplayFast.packedGroup 6 0x64c0808e0c83270d8c1b38d46828f028c0308193028e2682228c0a3010a307c1668061027608a458480e101ca2b9c23e90c887270e4c13643e99df6061c65a43df92ba14145334393810a0b34051860501ba085c006814300c2168c5ef8f091eda061c66183290ac23d8c7bf83851239021600680a300c21c8c13b9195010a3c5a1c8d21d067b00e41c842e9801a0b3413a9048855f044c467801711910aae20180ac826f04dc3e34281896e0c7a109c091011218da07cc0f90bad071e0eb81fb050906be34a82ed127106ae1a18335067a336204dc09b041e0a1405185e304fa0e7c2d181ab100a1b6c05986111ab506ae056845b0b460e7c05185e30c8a044c0eb8e8b0db6047204dc20f050a06ac051820f050a178c13e86db0402075c059809b0e3202b20d5c0a30bc60b6c13e8803207a1afc36086350c5206bc0d58800835f028c2f182db10060b2416382130e86075a0d5c0a30bc609f40d58505038e075a0d5c0a30bc60b6c401857705920acc3a181d705d21f7c0d58ac1035d083e13e827f0566234435c90231016028c96c8111015a25544279155041e20fa13fc2b311a21b0435284fd072e14cc2ab427d901202b413e883d0146216496c81110ea6083c43b427d90b2028c8aa884d056a1d4c43b844705662a8496c8063022209f443880ad0892208408f8571075a040456d83db0b9e0f7a100c75f25b1075e056881b03ae205c8aa827f1031075e05181d7104e1d4c3ff41d7855e028c2b885770006209a0e3c1c70ec906de4be820112e5064e478800d140d05f64d4806111f5051e5b186cf0c5a14e40eb89528287018433c4139919a23ec8dc859701f31b342f98280801b028c030800d03261282006c061001a45540c6814701f204e44f382c70f7d04e6826840a81f3003454b8a8913de29dc936840b0a72100c15580f9088a0d6436586cd0d9e17bc307860b0bea050c04b80e101ca02e4038839307d204e20a3c00d01ba085c8aa8061031a06c40a3817d0eb602e40608451077e06dc23c82090852485c07a851901ca025c26e800d152e2104544859503ea17c226ec4470d3e13743064519a23603648544451801612442288069061a00d42bd44dda046102e163926d16c6175c2ca8a80828f051c10b80dd0145051e26e840b0b76051a26ec40b22aa0acc26e440b8146101c0308a91137e0b1c220840b22aa2a5c37389ee8817101c52343578bba105c28c8421069a34920a3d279081618ac0a342fb8aea074a073c3a322de0bea049c09301cd0c661ab83188b1f2a6c376817a8ae7053c66785030256396a2b4c5690ae5163666381311bc9162e65981311ba511362c5844d067a0cd47de458b9fe23f3c1518fe28b07365c0968d648af339b40968fe2834f069c49c453f8a7e33da2a8c58319490cce2bc8f5286633e247c883331995073e2a884e9039e12fc29d4105820a3f1466d83391f710416198810506663f62198cce7066233ca2b9c5731f8d160e78c83331e3514fe29f8fc88b0331c40928c5a8af332e41998f5a85af0b5c2a882b08ae73f6c1998cf48adb3d5c1518f608ad7076c0ef8e168ad315a4151833719bd15a67de833f19d51576202816c8a97195c13c45438a86335c7ce833722be3e5a2a1ccd71f1e0cfc7ce453f86660cfc7ee45218a4233fa29ece6f1cfa0f8c7434527a14e38bc1334521866e3f8a28fc3251fe5147628e82a3066e339228eccf1067e3f0a197c32f1fbe33e41998fca8127024c21c449f893e128c7e3432f865e3efc19b8ce0865f0cfc19745178f6e04243c08dee88370d6422280fb0aea1a7420d893e847327e41918a3b0472290228acaf90efe02d21feca6514c60ff4535422588be0b4435b814b022a0892287cd0d025604c47438e1d23124252283c93d03a224fa280c0e9047513d61f6881f09ea250a081c1030262049463e4103820636aa27ac4ff0dde0e6a275c39511a90afe06c82be89c304cc0928e5889bb28fc0e88a38854b06b419d82a48503042c2d8415f82be1004408415f8b7623342a6828102be179415a91c30a3e22ba0a3c52f028e042470844d18a3a178c2c944cf821e038a266c5550051086e25e83850aa6086a260c48d1ae22c0a25ac33b035a33a21f3c5010b020f9c1f18e6a8967012490e44ada4c60adc14a87b086cb338c1518cee86833f347f0833319f50cbe67682a319f1055e0ab815a831b06344b942f785ee0d0c19c8f5a85ef32dc19a8cb884db09b4643807d026e3aaa136c26d06a209b41a58ea506ca02ec136807d1d563a9c25984ad1d5e0e1418d865320de0cbc75885a905ee3acc75a86271d590cbe753826d09660d9405d84ad1d5e0e1418d86550cd2129c1a0854d0a9e427c75a8ead090a17142928361065d0d0605d834104d912b6753807d04da12cc752836501763aac8a28ead095a3ac42d482f71d463acc3248ee50ca23a3402c8320896713042618eb31d1a3b9475144ada30e3ad2136c07d1d5609b4753833501750d9603e84031d55086e18f84b50ca9034606980d100c64b6203ec4b31d4e00b4643835301760a8c752863f007236d405f807d01b2050468e402d817612b468e84b31d4e0cdc1a68ea506ca086c01690b709be3abc25c8385013212de863832e805b12cc7538337095a34741a68ea504361264252802d1d5a153c82b8eae896b)) (q (ReplayFast.packedGroup 6 0x68c6508363127105ce0b9818b030a32a226ec287027e410a26bc27d050a0e5c42d44d380120af48594213934e26ec13f899e801b084c006420184020032112c22500191346839800c86af0d5c006445588aa003225fcd5d00190346068800c896f134400643d987b200320aec15d001908ee11d800c89433494006449793920032111c223001903fe07f800c844f089c0064095812a003224ac75300190a9e153800c8903134c0064479a3320032210c4210019107e20f800c88ef1204006447192ea003221dc43b001911be298800c884b1094006446d8dee0032235c9cf001911a636d800c85cf0b9c00644678e860032232c6410019118e235800c88bf1b64006445da4560032228c467001911363d7800c87730ee4006444b892a0032224c745001910763a0800c803b007400643cb87960032207d2d90019000e001800c881723b4006440995420032200c8e100190fc68b6800c87bf407400643dd88e200321c9d0ed00190e3e884800c869f18dc006432788c60032191c40900190bee224800c85d7177400642e988be0032171c5e300190b0e2f0800c856b11bc00642ad88da0032152c46900190a2e232800c850f112c006428189f600243cf40db89da036a138c7ed01c508f62649119047a07ba132c385097a0a02131c1ad11a909366c48f5b071a42ac7b5424b80c2151211fccb7193a01642618174847332ac0c28c948097003422584c50096407c2a24221801a112c262854084330034072835306a246620cfc00d043225d4520859508b601844c482c714660c8c0cf85db13f21b34168906b0a620444152412f8b4604ba10cca41001a28cc030832301aa28ec4c483ff047206c416885310d6e045406083bf043206b4193840d1fc90866519806901ca029c132839a833f16740898a330646067c152414981d2088401d8148842f09c43c941f7801a140c28041f3826604c467f41939b7a062c6334165908e3ed20afc0ad023a168c24b41478c360bf209cc03109460bf2051c74d0019021609b92d6801b021400680a3027207cc935400d82ca057c00681471179057e0428139042e00348aa815e8147064c05180850156003444f8139042e00340f98911119a0e3c47d4193832600344574193801a07cc4888139042e064c0fb800d09fe40cc36086a50a6e1562106c2b5047d06de25f838500b20a020c9c00d113d063e39b87f2831b1e7c8d0418181ca02a458441739926062474c413982e604e42a68263088e0acc00688cd11e2165c0c685490f7215c417d84f903021b2c30783f10b46242419d800d21d204742078e7e830300340c0418d801a05cc0c6413982e6003409c818d8d72408c0c088cc827305cc2a68263001a0b8c09c889e830346e447d4139814600342a6817304c640f445e818d013e152417d87b909f20a1c3b1818f01c600344668597010a028c47d8139237201a4366813d075618f40c0811105d622ba0c7c0a3012e00340b988cd0b2e15341318447010a23ec8dc86cb0d9a183c31e869f024a0bac45782cb16b221e20c6c00d0a9a05cc13180a3010a1ee427c82b701c2039462381c500b6210a0bec4d70ac905ce042915502e600340f98085014602ac4888147828e40f20b9c00d117905960f9800d1221051e827821882873dbc662833725363d9206ec385070e3d2c3548d84810b236c006c00d17be02140b9814701ba028c03081f305860632042c085022246ac05c80a301ba05f40b3800d028605cc0b2818f124e257423b8964831f07d43e4818f0c9a0d3a0b9c0a301ba05f40b3800d00c205ca0a3c0a301ba05f40b3800d00c2051c0b9c28b12fa09b40fa8934828f05cc0a3417d81ba0ba4042417382ca18f4366840a82cb0374051806103e606320a3c0dd001a028c030824d049605cc0db40dd8146021460f80dd042e00340a182cd0f0604ec0a3817d0536064c14382ad0b462f7c0b2872f07261a34106824f99320614657420d8276051c0518085183e0b3406e82170f0605f414d8193050e0ab400685a302ca1cbc1c98bdf028601fc1a980d909b6136405f83dd030a081c3158f3082cb0a1c0728165038601fc11884d9041a0f720c9c085059a028c30280dd0ac6085a0bec147010a0b340518605183e037410b813b0ac620920a3c085059a028c30280dd042e158c051819301c60304228800d010a050c3f3870f01ca0e4c15a82cd0f0604ec0be867f067a029c0a385a317be013c346836319c505f60068085056a028c03082cd0276037410b819301ca13040718ae7090a168479a845102861f9c1c9817d0f062f7c08b868d1a1a0e146774193810a0b3405182b5001a1e0c030813b0326036401991ab187201fc57c8515083a10ac33f819b1af20d4480f419381460214166860501ba085c2b1819282fb028c0be81f512b9064e0c980a301c203042288393010a0b3415a800d02861e0c09d840107be093c33f833d00f20c9c207844c849f093c3a54147828e299a1efc45d07bd10062d6867f08461f721efc0a3001a10040a383de88bb064c05180e1018202e404282cd056a00340a187830802018409d83610a0a0f7c49a891f06b2165c161845d02e614e460d80f906ce01e4570867e8327028c07080c1001a10040308ae7091a11f424284ef22fe138c2d0837b06a601a45ef804f07be051c17681330c56) (ReplayFast.packedGroup 6 0xf441e283cf06460154284847306e602a4090806b16662efc5fb8b73042a068c49041f3861a0cec1e283232186025402a837309ba1354072878300fd059e646818519450436014810d02ce14720c1c18305460cfc6644183998e0cdc7c34167821a00a427281830ac9043601480e31aaa00a41c884e50f9a0bac1718781065d039e07382a3067e32da073ccb5066e3d42028cf5f05463d52014c35306460424086802900a20c8c16b81db03e6076c0c580e70802002413c81671b6d039e29783e303be35d407342d7821a038c072805105ae113413c84ac85af043407280e30112014405882d70aaa0a8408e80ab0ea10b5e0148051235e0b5a086c02900a20c8c1d6810d01c60394259849d05ad12ce2aa91af056104360ed810d0a5e077c63544ad8aaa162a1f1c1db0a5e0f8c0ef84cd1bed0a8609581311b45043620082a081f304c46eb4029869a00a2073c1311b7d00a607180e501f2039c2a68051064612b4014810d02561634729803b0139043607180e504f209d417182c90aca108423386a90942043409881891b9112b607180e5089a0b8c2b2849d8d5248943f3444d84f20e8401d809d0256395a1d0c1311bcd03e607280e301f205741719225253200520b7c36309f503e6191810904f20394028832301f200fc0538ccb18ba16341b1897a81f309e4311827901ca038c044832300c6008c07c852f0f0205ba07cc35701f1039e19181090a9a01440738c5b03e73764014834d1ba9039e2a68051069a04c4073419384f23d12073ccb9196a0d8c24e802f01cd01461a98051075a25a2028c3ad06a6039402881f303260e841a985e70673342c0988e1a83e7064c1a981f283270d4c25982e30842038c1a684ad0112128405a405186a600f419c805104f2053a028c2e30aca038c3f6805103250ce61a9832309660ce422644b386460e8429787b70f02385a226c2ef02050eb61918108874310041a98279068703942b980e283e70c8c08481f3029d0ce6200852f089602c42b541f3864607cc07180e5244a09d4055929902e63c0c125c18704d907ce200852f1a0e077c65e8cf50aa646bc682405182620ce41a181f301ea342c19a8323197a33d45638051064e0a2c0718103029e018c89a8ca900b2086c68284c50ac213c434d84390d1e4344246824b0bd50d0e09881f306c2324c65e8cf5066a0d3466f84fb0a9a154c682804b01c607a40b943419612440219cc13119d50cd61a08335066e0ce47f8929b0ad218fc0988e0686830cd494d85691fb60d0c290863f026237fa064c1c30192075a19ad29b0ad201446758ac719ea0cd42908341074201741c843a1864e0e44072833d078a0dcc7154341a53615a46758cf5066a148431f8ac700a20e846858327068200fc25943a1a53615a46758cf5066a148431f8e2b015a040c0a7877f04c2193a1b2c09b10290d06629814118cd0cee193805c85ef0d040e7c365067e0cdc7e041af996e33ac0d18c8c835709e43bd8276807300e417b90508073073c0d780391dd6257c27283a103de109419483ad067606ac6bf88a8875b073c0d7895f09ca0c4421288d88743036415a856308990c4617182b485ef158415a41cf839e038a0f3c13d075a0dca0e7c1af056a0cf4072808903ce0c441c981d5095238ac1b084e50a9a158417b81cf074212f43108f1c897b06247ae43a1835e12a419b8f670c42062479141cf99e632ec67f8d0119d213a425e83850742199434c81cf0a76329c0e5874e85ef0ad427282e301ca06bc19e81d51c5602a40f382f70a32150405d85450672140467a45459fb614060d185008a8306bc23980e48a6f098c6734519835e03940ea82f7056a1394171833d1c5602a40f38343066a33ac28081a308e63232280c33b127d0c4617d8287062106be0d784e489370a1c83e87b501d2008a0d7c2b50ac6042c0d781d50a0106be23b84a1056a0b8c2b08329093606bc8b580e0893700cc06c81270656120446a81ab11b10f4e1f6857502d90a860cf88dc81f3002c00c80090169021e14782a1010e0704962405d87a6126c15a83230a8203e420582c90b461464368805c87a7126c15a83230a8203e420582c90b46000c1e783d30a32075436881251c1a38041518df881f30ad4191851905f60ab422b8541093607fc48688f9115a111c1638b630d961aec83088bb05b61b4407c449b8a820ad40ff82fb055a115c1918519093622a4163859501f1017615a83230a32150402e81d51ce20ad419185190a82017473c833705460ad419185190a8201740ff8e67190614dc183449b856a0c8c0d685190a82017404181d51eca39cc095812519e2380c24d8f211d8a061476d45418a8a0ad419185190a8223522a2c2b50646146446c4541835a07542ca91a31fdd14de19e807f22fe004424284d503ce05f2298ce69054639ea131c26311b101760ff810f00ba038a28cc2e9056a0ab417d840c89d7002c3b943fb84760efc3f0411585a204541fd43ef89d6234a1f2c131024a3202061c6df018641721f1c1df03b6382a1d2c3a507de0f8c1f28e6687df0fbc73143258ac613920d5c33b064a0cec0d68fd8820b04140d58501820a140466e82a319d1141672183e51e3d14060828337067e3eea27fc07b02b219ca0d7c1c3035d13f67818187197913ee1d184efa2de44fa276c18b030a)))) (q (q (q (ReplayFast.packedGroup 6 0x88c07180e10066027c021800109561ccc91281b3010e0ad41a9830709c612140be4087a2aa0b8c8d784e509be0d4c03b8d770cfe047416a865c8087001407180e10152257c04f80330446002415b8043011a024417184e5010e0c1c03b80690382499414d80cf01ea07dc069921f07720422069c0e3065245541d58ba30ab6034c09081cd042626e2090c12d0a3e23e2069c2af0a79033e183841f12be12fc06791370419033e183895f083e12fc90f80bf0fb2156c79b81851ef9024615a805d05be0d4c03f876123120b249518274810f12941718086811b0adc1ef82d9129a1294043401198fe04c46d640058022022400280d301b21d440468091019e4682073c12518d10246046800501a60044044875101b2035c03380a907021d8c04880cf86220b8c01283d704a102468d784e509be039c23f847d09520d7c0768354811b00140698011017a02243a8874f01b2035c033808d01520e042438485098a0d7c0488763019e039c076855b004103b60128327051646248568baa81cf033c02e91890ab603b2067c2e30ac902460548009056e06ec140831105c60b7c26c802505261d848c4820c811b02a415b8aa3011a02443d8828107be0b8c11b82de81230234263847b090e0adc021800905360a546bc826f08ce161c27280290122033c07386e5079a0c6464881850a09039e77a8f7f030a3ce2067c2450fce153c2aa8cbf014f092c7824091809e023e64885a90a590236054808d052a35e423384e509be00a48ba408d811a002415b87b109f21294035852500f60f7c1058274811b0adc0ca87b10a1a4682021c4c50825001600882b704460b2c00281912306010c8a2923280870644165911f228a2092008c2b70022088c0c880cf037e1f545514011856e034c05e84d50fa203940088091011e071402180870c020c42043c28109bd010e25b804308d9015608e892b073e1a8c7434051a27e186c3ae4037881a00960128037100e01540288323004a020427291a305c6344201bc32300ea009402a83230102016c19191a3004a00dc19180810c3e0bda02dc2e9081e052c168827712650156012839e806f0c8c0128081078a00dc193805500b60b8c043830d09ba01d4403845f04ee0e7c4994087806e016c17180250bfe0f1417d8323006e015419384390646457471584851db9016e19184e480a30c8c03a4037804a0f3c01b800305f60ab417483650646009427280810616138c26284cb25ba2a7400a4037804a0f441e78323010212a42718687099600dc8478e2b0a860bec13b854b02c60bbc024c2e9055900de19180250102150c19184a909c6131427292dd153a00941e784cb07a2020413c92a3253e07b494a8142806b039c1994025867600941918055006e03840288049015200d402d80e101c600cc093823b090201fc02f805d215607bc13188d51dae361c7ad838b0ad9016e0d3805c80a300dc0708323004a02a402e828f086e01ac22a84f918564afc1e78121034e152a01bc025006e04f421b806b0d9213e495f876d00c642b201bc32300ba069c19184e500a20094191833b07f210f401b80d900b61424227911b067a13e48cd857107da0acc8b285bc806f0c8c02a80250676039402480350646009407280a7006d014601a805d06460154012833b0016049c28481e709ca0b8c01bd1a305ee06bc229403586460752012c32303aa0c8c272808700a20c8c02e832505c6009407280e10a1200dc02d84eb006a02ec1788939253a0ae40a08125127e22541b48d190b2a0614030827704c22a6c7954025811a0174171808700a20c8c1928055067642ac8d18171042205d40038025006600ec01e8335066614fc17b80bb034612ec2748151093e058430b82e50ace0cbc1e39251215905d6191805d00a2021c17181710676023485582fb234615341fc818309562c24271819d0972132c0c9812701b201fc19581e5068e011c24081cf02ea093446a417580aa05d41d38439052e06ac5f641cf84c63c6a0bac1750c5e07f20bac54702ea1ca44c2419386760c8c02a82fb01c60ccc2a88189157a14dc1e383c904920efa0c1c32300ba0144192818301c6022405a8acd25321f9a0c1c32300ba0c9402a833b00fe090496283c70ff22bea046c05d05c6021c0288323011a05c60f9922504f2064c0198eeb01760614787408d86460bec02e808d085e021c192833b0306001c2758171086244520c1c05d011a10bc19282fb016a060c10e861283070234255843109c5021e191805d064a0cf4284908f00aa0bec19d83c5010d0146191805d064a015419d82fb00a2060c1e2908f067a021e189847d010e1b5c21c4183864601740c181a785c613920c1c323034e060c195812709020fba0c1c32303aa0c8c0d380512346073c0c18277035f11942ca88d8834f0144191805d064a0ecc00384eb006600ec01e8247066a07540738131024a060c13c8211034e31d4645913509d9069e19a82a306c606bc3498c8c80a30c8c02e832501ca038402d850909d60cf401b84e503aa0b8c028807d034e0b5c69082a31a450b5e1b381a51271069e76682a31da9014619e80e500ba0c94070805b09d601440d381a105ad069e02881a703460b5e49c83951275069e6a282a31a95014616b805106ce069a16bcd2d054634ba0f9c2790661048619d81f3061a) (ReplayFast.packedGroup 6 0xd2016cc9d00b20d84272802d197e099465c407f8a9a041401684e500fa04341f4913f0c92194427e91a1097201fc65b81b7193901fe0c38efd03ce0262016d145216e32f478184ab030e00b2028c1bf017e0704082854f0aaa02fc8d7810c809702fc013800d000e09dc025839d044a31141a087e700a62372025c287203e0dec0df80bf004e003402581050e1e001c13c821104ee0d8403f807d07d201440ce837d002a179c1fa8483057a45ec1588ad311b9029e150858080ff47742558b091616410439785e70083096c3904027886e009c250400d800e09dc05f81bf04f20d84006837b00820184167870f0406187458487e70396041407180c70e1e090c46e805300fa0fa489f86490a8e08fc0c3812b026238ec0a48dc480a715540b94041817e001c13c8277059e1c3c101861d037e00341bd8b090fce072c082824306c2071c03e83e9227e19242a3823f050a061c781854f04423c12006c00704f209dc16780bf0e1e080c30e84a5228a01fc8c6800d04de18ec02980e5038e216c0bc8cbf0506010405341798a660a12086c37700f9014e05f81bf01460414003827704f2080c16784a5231a09bc868870f0c3a0a1c58483710872004e1938014800f014c0ea80bf037e0d84003810d002605e4869843f23420c0c244818300e607c2086c0bf037e0d840fb86a90f8a451421f834d091204340c1c18b0176133475b410d84da36147a28f431e8213bc33a4013859e063c39681ed0956131c2c44007817e001c06a8053037e0d840094047830601340f840138f1e060c026826503f607c2003c0d5017e06fc051836121a610fc25292650026001c02381fd03e212a4129839d021a04120f8cf4303e23d120fec107222d014e05f81bf06c2332c664805319a20e1465985531465014e6648ccb0f8a32cc0fb86a918aa0e1c0299145069a10fc6678cc71912155401889fe83ef40240c741d5817e06fc0fb820103fa3d2c6598f4303aa3d120fec1fd1992060c0c5843f1d71080605f81bf01461f148a290b70052129c25590fb2572445c597818f231207a481741fd83f607f43c7821b00e6016464f41fd887e0f841298047043507ee668818b03123b0421f8f1283ef212442d80bf037e028c42e80ad08b240820f8c2651e950756026836104c906ee1a98036832b0fec24040bf850e02fc1c9803702b30a1c1a983928247074c01281d4817f02fc0ac805f038102fe272805f06a611e40dd83530066017c0258287054a107c15a842b085a1f2c8c68d7903e201dc05480a10922499405f811d219a126c077812303e6099c0ca82c911b107ce07b825b0b921ac20cac16d07fe0eea05fc03300be012c1a9865d037e00cc02f804b06a611d415a8287054a06ec8c681f101521f2c39980bf06c203dc35882c304f2084446c83a507ce0c640ca84fa83e302b435182f283770d4c02f81ba8383136426d81c080ff01fc0f741e79dfa0e1478241e583a607561f6816d03a223620e9c2b307d906560fd805082b306cc04040338066017e1a883150102009401c40338066056402f81ef220e01fe26582cf03e1017e143847506f60d3c2148195064a0ab2019c287094a1f2c1bd84750066017c0f7807f21560ab203fc4db044100ce019819500fd05660ac8220839f1a8c1cf8f7e839b07bc16781ed0536065c81f870a838b0a1c03d835b0fc9070614381c0837f4a6c1a284c9050e06fc0e0c07b203e142c26f41bf86920d140ddc4a50f961172043c25b010e09da0dcc07b0a2205aa0d9c03700710666001852d0332077a021c0432342486c35841998fb202c442341638fb20f940cc416182c605820d3c0b303fe4992082c3550209054e19e83be824311fc8974115822a14cc29c89b313b2270208ac115110e269208ac7770a6a045207fc5950dc9007612b88f8802f007400b80ff05ce048207fc01710b500764058017834e06e400e844902a623e40e980fb002e23fa00ec1530372069c00e8a2d14fe298c0ff89a5058e29ec3ba895924ce074a00ec0fb02a606e400e82b30aea005c1fe88f9145e1a74234895a803b069c51a8a850b2a40a4210801d11fe283c09d82e904020b6c07f8e2482a707ac0d382ad08ae06cc1fc81bb128e000c16082c90ae2054c44b41bb880e23520dcc1a700b906ce15a81a7834e06cc3e782e3145a0b8c46a82e9004a0f2a0d9c2e3145d069e17582e3146903ae20180eb0217101451b840f120103ae15582fb0726042c0968e57034e232c04a80d501d606be20186e4834f0f7c20188d88217042c15a813725aa117421481a7050e109c4288ae9249e0aac8548ae906020d8415380d90e6602fc0968e571c8a394c27d854d0aa6417c72e41a788ba0ba4270812d1b4a100c46c810922aa168c7308e5908061b420cac35308b9064e206803883073c347a18189199105d6200909f07ea09e20b8c561235d058e095812518d9058664181311b61055e05a92c5212d054601482ef037248020a3cfa3025a397a0a1c52f0a2d05060aa84fe824f128c0a3875c8243202c42d84950135034e0ab84d08137026c43f40cf819e202c069849509ad033e067827c81a709f4067828501a6135a08ac9d914f9034e107887e819f0e5c142404181d20104011409185a204540a5408d8a6239ca043c2cd0239010e8d0879f2492000a002c005056e)) (q (ReplayFast.packedGroup 6 0xad4665856119ee0e3462b831104ee017455f80530036003c117822b006a1f9a037c05100d606cc0288079062209dc001801280d706cc03c8f9921ee03ac02fc0e907f5017613c8cca80a301140258cfd005e011402e804b18f2017c66581b306460c9c072812518c600ec0488109024a318c8aa822f11b20fac0288cfa80bf332c63c80e3024a318c13a822f160a1f9a02ec05d008a06cc1a98cca80bb06cc022805306a644d404387e701ca0156035922480a706cc09f813d00d22af2022c05300aa011403880e300c6039489a805d007a3b2c912806f0e5e0b542fe405d80e21f9a022c053025639240988da71d8a4aca00dc26104b644d425487e71aea0114762801b153a017421980f100d608a409a80de80bb125c5938001062d0156029812b00be017403880e501c601540a28073000600f43f3407381fa09da02fc05302560a7402e805f00aa09dc13c807104b63cb43f38189179601ae3978b0880bf01c402a80e303fe043a02ec12b00a644d401640559c92062471e40538256395c03880e301ca140c1d0405184be1f9a01ac2dd253100be0178ce701c6039409581311cd6140c6fe402f83660d4c7ec801d1f22014c6fe802f00a202ec25581dd04623f7c0948e6b0b523f848c6826105c609da017cfd903660d447dc80531bfa0edc0178f9100f201dc00e8f5b182a499488384cb0ece02ac07b80bb1fb6068c01a405383663e447ec80771d8a02ec0288ee524ca441c7f080ab22f216a47ef40519eb6061478d404d81c6012e1a981b2808f087c11780f280870b8c02e403984f209d416482df08160adc2954035824e084413c401d856a0d4c00e402d9cf600b47348035007239cc19b805f190900e694d8035805a39a41a682b4805b0ad401682f506a60ca4046402d990a0cfc72884cd1d0a0ad41a48e7300e6086c8a28e88805714cc405401d80ba064a009c4170622236418883ed0056234c2218039003a0b1446182c7114a09ec0e888d7005a22cc01a88950576136c009403585f6107c1b68016805b15dc8309191077900ae1888039003a0b1c452827b07da23640e888d70b820f6431881011165007618888d900720c4490686cb0d7619bc30783ed083e111c91182a9056615243dc88b311ae15c427c82fb07b61bac07a810111a61a7c3ba8097112a039415d80770f15004e0158191013e157c2898176801b094c0068eb91992062c7a1400d831e03741c28ec103163342003c1210003001c05f8181000e004c05f8001037e003408284a9003a434c26f84b90f8a0d843f38c91008200d40168052806b100c1d186650ca20c8401a807300b232aa020c1670316106201ac3850635004e0098001003a109446e80bf0002003400e81bf0f8a041425490d324362a7413683770fce153c27e802d86ea0392003c00d017e00040df8105060a12a400e8013050a00b429987c521a6001c13b80351e0a32fc7c081870bce09b454e8789208100d61ce9277038d00b6009885a803b000414382a50002004c00e8039004f0ba4403401d817e00040df84d9020a12a40e2836f028201ec0aa83050146004c15a859f0ac20bac27b81b925420a6c14a828d003a152c01380b70355009e8c49264803b063c5a691948027000414383930622003405f8001037e041418280a3056a041416187c52542004c08284a909be1214869918d0fa6124c00e8ec5011d00762498021058609ac0d48685026e091407f854f070a180c00e83d518f9004e08284a921a604743308aa3033100360008039017e06fc03a84e5002e12d4056400385d20242000c04d0002009405f862509ca000c003827904ee009c01680350e1e003402584a5231a01043bd82d100260a1c07280e3055a02841b880d7070203b2020d0d100820ba42674041850e10e436f80e4806b1394001800704f200b413b90d3226a0964241846f024500b627286250006009c003827700020e7c8d78285005a097c26591a108c100b605f81bf06c21f9c006802d073a13e403f402d80a601f427e854f0219000e00080bf000619842d191af005a00d426591a1073e11841424035873e00d2016c4e5000619842d18625000202fc90d80e3160a00d4122802d20f20b0c00a4035806a1a34127403580fa3c240c38cc2805b02fc3f3805100a613f4756400389ca009405f8a15000600b40218028805b00b40128a150006000405f8109033244d42078162805b000405f818f0996468436980bf004a04240e3858a800300d402084ab009a137c26384e5216e10fc3128035017e1ccc02381b50a4603941a7835d00d600040168055001a0e7202ac0ad004a180c068840900aa0a1439881f90f2620a441b8269105d011e399804d087e00d402381c70059011e05f80e4806b13e4255804d0c4a137c85b804706f6131c5848255006a0dea026c037069a0702023c62506f62c240548284808312ac05f8335069a07041bd918d1612013c01ac0a9073d00b6142802d00d602fc0df83610a9a010401a8f5f066a013425590b71ed209947bc4041817e06fc1b081f7008e139201ac733096202fc3878b0b006a05a454e8b29043e13948d0834f0d62000c0ad800d04ee2c340f982a0806b12c405f8523228a463401a921b0c06073a01ac4b1161609dc13c85e700821c02016c025005a0d34777402d837e02fc65b802d0382) (ReplayFast.packedGroup 6 0xc400182c305ce103c37281110229000e005801b0006168c03084530072038c062817b04ee3d3466a81891e2900e60ac81b28063002c00d80030b4600c422982771f6100c600584250366006c00185a308e20b9c058824506a6143a00dc1b300f2104200ccddd02663dca005c01903d6018400d82cd001603540d9831105c6498c1e186050051002e00d8783003206cc026805101ca012c225805500160294018828b008a020c0d3802900721f9c00b8047070a0102018c05101ca0154052801b009602c4204801903d601840d9847100620c4494c8c9107361f9c2028a7d14222a4c4b183890c89015600d80510096039420480c1059a00640308003016a19e407e8467051606bc648405180361024058801903d601840d9801d01b20a2c171839b0dca100c0c6835105d9013600d80b1081e00640d98471009a007403c828b05c6000c05b82450b463874099900a809b1e0c03080e508960a0c025926500a5012e072840901821e0c16681b308e204ec01e8f7b0e6602d489e80290e5e412200dc01903d6018400d828b003a038c072804b0a060134001803d014a01442959255002e011c1e1800f168601041c2828300a708e40c4818b1d35010602080f9196d014600c801b05160074072804d000600f402581b30052014481a825d0029014600d81b30052013400c8423027611c403081eb0516007407280e30182012c0a28503000600f4052805115a608b40a791170b0a12340be84f480a30a340cd929f098240b2026c01900360a2c00e80e301ca012c2818145018a03040d9842300c204ec28a811f01de0134014830900a203542d1833908a609540cf40518aca13cc0be404d9af206f2025c46f05a209dc00c801b0516007423782d1009301242d1845302563982024c45300b5011e1a481b2803700c400d804704ee0212023c2e9003610ec1f8846f00620ad406c827701d601ac2b18d3f1e8e222c16b8f9e8037006c018c1b30362000c03c83f6805f038c15f80e4803706cc238877f016e09dc22985a3003604cc7d2401b8b4600c200cc39303660064014802f0366006423880490016000c00d82e305d609cc0a1401b872606cc0058003003200a42d18471021201243aa801b058609cc3db803188a637c200dc5a3036611c408485e70162076c0ef82451c41006602482e90276006c00c800b040a012c07280b500120aec02380310bce0b3460f844b20762d6c3979133246e1d8a018c0470036002c00c804b01ca02d415d800300920b8c026806d04ee2ddc018404d85d204ec3b1843901e200c2023c01b0016006402580e5016a0aec00480e3040a01240d9847105d204ec217843501b60d7c27887fb0126184c23e848517e60b340a28047191e179c471800f0686005c1c28cc91e8613347c3404b80960e4a018c00b000608140d9847105d204ec237840f05120a6413b8439256e0ebc2698b3e803706cc00d80790329006e024803105d6005c0d9854d008a00bc030847101c603940628153077e02bc4a4803d022e05c402683ed03a6006c33e81f51305013600781b312d20a0c136816f070a3d42018c0450092179c0d98045005e00c41c9806108e2002402680c1077e1e14034848502fe0394647877f1292003c08180a70aaa067a018c1b3008a012423882e90276179c2da83f5087215f41d8402f806200ba022c40f22aa1e0c08f4031872606cc02680c1018a01a4444402f818601240d9847105d204ec2b1852b0b6a14a421c400f80a2014c088802f00ae003c02281b300aa33cc7b38351024a3f147cc8e051d8a02ec01883e71dca06147914031817600c425181b3063a194c8378619227e0bf41b083b3021208443ae819d129215fa02ac12d00a7014402281b300e2014c63c8e7500de04cc6d383511d8a02ec02e8e3d1dca15bc1f383b90215014e02f805103660114679807907f603a4702800f005e44d4791805909860c7c329906f1ece014c1a8808700aa036492c8fc505c200d40ee87011fea0bb417f40559ece038402a925880bf04cc022805f01c603942818c6280bf06cc03c805f00de44d46ec8dcb030a02ec25582e1231a382c2d48e0c80e3014415a80451cae332c7cc806f21ee06cc03c807108e202da038c0e9036601e408c910b016e455410185e700121fc2007c00f00a201140384035a20600d2038c06b199500d654e81048037141c4a2400f801e0144017801b00e200d40d9835106fe46bc7f9838d1b26036410c818d044e0bb42734035803601440388f67006a007400785e70012440c92c40718366006c00e8079001e01c405d84ab154605ac8c690b70012179c007822322aa0014058824508061b947ff4071801e006c01a805d805e06cc1a8805d080a1b840c28f5280bb100c017840500b206cc26183210ca641bc1a8805d02723f3202ec0590366130c190865320de0d448c68499030a3d4c01882fc806b00d400d80511e4601cc038805d017501c6762807080e704b471e405d80a23c8c007802f03660d4478c807900ba13143de809d00e304cc6e5405d80623bfc0d9909f23423ca479283b50346049c10882152216372a01ac00f0366006c00e8077220e132c93291a1015605d42f3401b80a20114679801b025a31e200dc051020a12a400d811d0efe0f741c9401b80a2006c082400f80a20114017806f020a))) (q (q (ReplayFast.packedGroup 6 0x36006800905c60b2c07e4011801a464c004400f80120b8c01282b48017000c013400980121e34006841d0015002600188070022136c26c85b7002e003409d8019002615842b1800904ee09e40f0800f006a005400181d701920bc41c2801b003a354c0d18d28803b06940d08ef080370fcc1364015800611d470c8104801f003c009400980260024007c1bb001d002600180130ac6003400c80cd084a002400d90ef0029006e00c800d019a1094004801b0026158c09d81050ed600560e180148013000c23a92710012041200dc0130ac2003416982e920b600d422e80158006158c059868b03ad004e00680130032078c0f482d30276006c13c8229056a06ec00a401b801a006400981e9056a06ec2e34013800600441748451001a0b4c09d84db09b216dc00b838f055a0a1c13e80130c12187414f841b10b9006620e800c802709e429780128023000c01b82b5010200342b0823d020a457426384cb00220ba41e5845d061d0046001800d039a000c008401380060592008c27702bd003600682e9002211a41718083059a2f1c2c782b50c0a00dc1a9801e8023000c0068013002202b4088811300060ba44944013800600341748463053e0acc009885d03a202b2009c2e90795004600180ad004a000c41589c310b9003e00180ad004a0bac0078111053e276442e400f85d2052c168827700910036001800f00160b8c0068025015a004416d811d005a0494157401180160b8c0068083004a042413a87d90a5e000c1718083042e388a007c00b05c6020c0068947059200dc13a84d901a5003615a82e30017000c4034009807e146a002c3590ced000e005800303660034008800902ba0b8c188911d003a00e4002834d03824b12004c003002605b446c83a9001601140078011001a005c0d9859503ca03ec220800905d60d5c1c189491c05004e00181b300260032008c1b3001a000c009800d01ca00741718050801b002c00680e50022035482c8033044d0036006801180164164000800b0006232c022800e801b002c06a9059059602ac111800d01b22e3c0cb803310dd0036005905701aa1054111905f0156416404a8003023a0004018400b8032038c001800b017a03940448751070206cc006802100220c8c083400d801a000c005855a801b00640728003001a00145848043002e038c044800b01ae019c00780bd0ea21d3c1c081070036029a008c0110256039a00dc041070a014a006c01901c6039404480030016035c03381b3001a006c96280a30079006e0d9800900960c8c023400d8032038c07280890006002c06b8067001e003405488ca801b006407180e50112000c00580d700ce003c465801901c6039404480030016035c03380bd0ea20e040d980a3020e0f04053400b80460b3c005801b0032038c06380030236082429380e50a0600ec006829111aa2d6402a400d80460b3c00d81b3005e006407180c70006046c09e820902a200a40058349094a063c006801721a5006e00580230076006407180c70036238c007804d002e0e1472a812b19910156584800c809b000c02b402f80160064017400b807609e402a800b0076006407180c701ca02240d98059067a0d14245804d0f21016600c80e3018e015489e81b280ab002c011803b0032038c06381b30646006c007805504f2000c02b81b309b2158c069804a80ab006407180c70046002c00d800f0076000c02a8057800e232a02ac1b306461594028c2eb0095013601e800680370b3c196907b03b20a6c385400b80060064072802304ba00ec0d9800b11aa2364191816d0036044401e867b11b900f60d983570095002e01d801901ca038c281802304ba002c23b800304c249dc0d9803d09b2136c27f82791612081c2ae8c90807b00ec001801901c6237446c878d0562100c00785530aaa401a011c03b0006230c0018023007623540d988d908b2100c08e88dd0226166c1bc832311d605b2017c02f0109008e01d801901c6031c58282770366136c072818f007a05ac551800900460c8c025402381c60394044803d0046000c3eb802f046a04041e981468077006400180950156088c08e85a300a200ec0b0911f021100ee00c80e5000604742d1805102c20424119803b256e01344a440518006123a026cb27000100c60328949020500660d9835106a611dc0188003000a013400e82c320f2128403c8ecb0696003c0328019098e013c02880e1044e043c2ad85791aa63bc47e986811d0101460d9803100060014026801d058641e41a8835308ee12840328019098e013c1a584cb001e01e406c815703de15e42c1855b070e1a5c740401983660d4c1a8804d0062427c1dc8003000a11dc00e82c320f2128403280791d960144070822725320f5c2ad801880a306cc1a98351009a00c484f83b90006001423b801d058641e4250806500f23b2c06c80b51292022c8e0855b2596006600c8f33030a3bc2018c04d006201340d9834b001e0d4c23b835100061284465404d83660d4c02340138646004a025c00303c9011e0018012806300c48d0404585f209c201cc00301c6245c0724031890e0004140401b8006047416782ef20b6055a005c41f056a038c072808900061d440318503036644f408e84af0156125c2e285630bcd000e0058061000644740004003801611240d9806108e2) (ReplayFast.packedGroup 3 0x1e62008c0090006001c13e80110509002e0048003000e09f422282851036002c1b5401184fe216a007c0031029001e0048006801b16d4389400b80061fdc13e40018006003c0068009050a000400582e9101600ac00882db002640041cc83230f26042470f401180060ba400482850056003c000832705e6032c00182e9001e0024142802b0002463417940018006003c82c8ee10b2a100c0088001019d004e2ca840311dd0036174800c80233fdc1939004801b165400680031256003e00180ac801b168c08e8e4f1cf2002400182850aa6155474386b5009d0026001800905c6003c00682db02121e4c008852f0391)) (q (ReplayFast.packedGroup 2 0x102405c80130135001600180ad0002000c004800704fa0a1422d85950806004414f81eb088a005442d83590a66412c00986cb0d9e02e432d85ef0bea002c1d383a9000a087442e81ad100e0034191841d025d005600180010b2a116c41c90f11092201c168814d0172216c009c0090006001c13e82850a66) (ReplayFast.packedGroup 1 0x200142358003015a00240018007000a0a1410780030b2a116c0028007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28857 : (runProg 6 (evenMask 217) (s28857,get4 s28857 0) p28857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h107 h116 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u8 := (R u16 (R u14 (R u12 Z788 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4770 u8 8) u15 15),(R (R Z7814 u64 64) u104 104),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),(R Z5667 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2250 60),(R Z6538 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3375,Z7263,Z3375,Z3375⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4883 u8 8) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u29 Z1473 29),(R (R (R Z5823 u48 48) u103 103) u107 107),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2509 113),Z6776,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3737,Z7388,Z3737,Z3737⟩⟩,⟨⟨Z495,(R (R Z5292 u15 15) u107 107),Z495,Z495⟩,⟨Z1749,Z6106,Z1749,Z1749⟩,⟨Z2750,Z6865,Z2750,Z2750⟩,⟨(R (R Z4210 u15 15) u32 32),(R Z7571 u88 88),(R (R Z4210 u15 15) u32 32),(R (R Z4210 u15 15) u32 32)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5534 u32 32) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1976 u104 104),Z6382,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2990,Z7103,Z2990,Z2990⟩,⟨(R Z4495 u48 48),(R (R Z7684 u64 64) u88 88),(R Z4495 u48 48),(R Z4495 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4807 u8 8) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1336,(R (R Z5711 u32 32) u107 107),Z1336,Z1336⟩,⟨(R u109 Z2315 109),Z6588,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3501,Z7290,Z3501,Z3501⟩⟩,⟨⟨Z277,(R Z5218 u15 15),Z277,Z277⟩,⟨(R u93 Z1496 93),Z5962,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),Z6808,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3825,(R Z7500 u64 64),Z3825,Z3825⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z5432 u32 32),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨Z1789,Z6156,Z1789,Z1789⟩,⟨Z2778,Z6949,Z2778,Z2778⟩,⟨(R Z4246 u15 15),(R Z7604 u64 64),(R Z4246 u15 15),(R Z4246 u15 15)⟩⟩,⟨⟨Z1107,(R Z5554 u48 48),Z1107,Z1107⟩,⟨(R (R Z2054 u8 8) u48 48),Z6416,(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7172 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,⟨(R Z4546 u32 32),(R Z7714 u28 28),(R Z4546 u32 32),(R Z4546 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4831 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,(R (R Z5739 u32 32) u107 107),Z1359,Z1359⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6678,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3591,Z7328,Z3591,Z3591⟩⟩,⟨⟨Z328,(R Z5245 u15 15),Z328,Z328⟩,⟨Z1553,Z6002,Z1553,Z1553⟩,⟨(R u49 Z2589 49),(R Z6826 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3877,(R Z7518 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z5459 u32 32) u48 48),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1833,Z6216,Z1833,Z1833⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6987 u28 28),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z4356,(R (R Z7633 u28 28) u88 88),Z4356,Z4356⟩⟩,⟨⟨(R Z1143 u88 88),Z5582,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2159,(R (R Z6452 u28 28) u88 88),Z2159,Z2159⟩,⟨(R (R Z3182 u61 61) u64 64),Z7213,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩,⟨Z4615,Z7739,Z4615,Z4615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4854 u8 8) u32 32) u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1396,Z5784,Z1396,Z1396⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),Z6755,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3680,(R Z7351 u28 28),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5268 u15 15),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6052,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u116 (R Z2677 u84 84) 116),Z6845,(R u116 (R Z2677 u84 84) 116),(R u116 (R Z2677 u84 84) 116)⟩,⟨(R (R Z4006 u8 8) u32 32),(R Z7542 u104 104),(R (R Z4006 u8 8) u32 32),(R (R Z4006 u8 8) u32 32)⟩⟩,⟨⟨Z908,(R Z5486 u103 103),Z908,Z908⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨(R u116 Z2871 116),Z7055,(R u116 Z2871 116),(R u116 Z2871 116)⟩,⟨Z4415,(R Z7656 u88 88),Z4415,Z4415⟩⟩,⟨⟨Z1187,(R Z5632 u107 107),Z1187,Z1187⟩,⟨Z2188,(R Z6488 u88 88),Z2188,Z2188⟩,⟨Z3306,(R Z7236 u88 88),Z3306,Z3306⟩,⟨Z4668,(R Z7774 u104 104),Z4668,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4775 u8 8) u15 15),Z7825,(R u65 Z20 65)⟩,⟨(R u93 Z1292 93),Z5678,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2279,Z6552,Z2279,Z2279⟩,⟨Z3390,(R Z7268 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4890 u8 8) u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1484 93),(R (R Z5830 u48 48) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),(R Z6795 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3765,(R Z7394 u64 64),Z3765,Z3765⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z5298 u15 15) u48 48) u107 107),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1753,(R Z6122 u88 88),Z1753,Z1753⟩,⟨Z2762,Z6876,Z2762,Z2762⟩,⟨(R Z4219 u15 15),(R Z7576 u88 88),(R Z4219 u15 15),(R Z4219 u15 15)⟩⟩,⟨⟨(R u20 Z995 20),(R Z5538 u32 32),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1985,Z6392,Z1985,Z1985⟩,⟨(R Z2995 u124 124),(R (R Z7110 u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩,⟨(R (R Z4522 u32 32) u103 103),(R (R Z7689 u28 28) u104 104),(R (R Z4522 u32 32) u103 103),(R (R Z4522 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4813 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1344,(R (R Z5720 u32 32) u48 48),Z1344,Z1344⟩,⟨(R u109 Z2319 109),(R Z6604 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3531,(R Z7308 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z289,(R (R Z5227 u15 15) u103 103),Z289,Z289⟩,⟨(R u29 Z1505 29),Z5978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6813,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3854,(R (R Z7504 u88 88) u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z569 12),Z5439,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1814 u103 103),Z6178,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2783,Z6955,Z2783,Z2783⟩,⟨Z4318,(R Z7609 u104 104),Z4318,Z4318⟩⟩,⟨⟨Z1117,(R (R Z5561 u48 48) u103 103),Z1117,Z1117⟩,⟨(R u45 Z2084 45),Z6424,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3055 60),Z7181,(R u60 Z3055 60),(R u60 Z3055 60)⟩,⟨(R Z4566 u107 107),(R Z7724 u28 28),(R Z4566 u107 107),(R Z4566 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4838 u8 8) u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1382 u28 28),(R Z5748 u32 32),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2356 109),(R Z6688 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3632,(R (R Z7335 u88 88) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z334,(R Z5251 u15 15),Z334,Z334⟩,⟨(R u93 Z1580 93),Z6014,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6830 u28 28),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3881,(R Z7523 u104 104),Z3881,Z3881⟩⟩,⟨⟨(R Z772 u80 80),(R Z5465 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u116 Z1852 116),Z6224,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7000 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z4374,(R (R Z7638 u28 28) u88 88),Z4374,Z4374⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5601 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2166,(R Z6460 u88 88),Z2166,Z2166⟩,⟨Z3199,Z7217,Z3199,Z3199⟩,⟨(R (R Z4627 u103 103) u107 107),(R Z7744 u104 104),(R (R Z4627 u103 103) u107 107),(R (R Z4627 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4860 u8 8) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,(R Z5792 u103 103),Z1409,Z1409⟩,⟨(R (R Z2483 u80 80) u104 104),Z6760,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3691,(R Z7361 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5272 u15 15) u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6062,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),Z6849,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R Z4023 u8 8),Z7547,(R Z4023 u8 8),(R Z4023 u8 8)⟩⟩,⟨⟨(R Z931 u84 84),(R Z5499 u48 48),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1943,(R Z6292 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4442,(R (R Z7662 u88 88) u104 104),Z4442,Z4442⟩⟩,⟨⟨Z1193,(R Z5639 u107 107),Z1193,Z1193⟩,⟨Z2204,(R Z6498 u28 28),Z2204,Z2204⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7241 u28 28),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z4687 u107 107),(R Z7790 u64 64),(R Z4687 u107 107),(R Z4687 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4779 u8 8) u15 15) u48 48),Z7844,(R u65 Z24 65)⟩,⟨Z1307,Z5689,Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z6564,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3455,Z7275,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z233 65),(R Z4899 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1488 93),(R Z5845 u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),Z6799,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3810,Z7491,Z3810,Z3810⟩⟩,⟨⟨Z512,(R (R Z5305 u15 15) u48 48),Z512,Z512⟩,⟨Z1760,Z6130,Z1760,Z1760⟩,⟨Z2770,(R Z6883 u64 64),Z2770,Z2770⟩,⟨(R Z4227 u15 15),(R Z7583 u28 28),(R Z4227 u15 15),(R Z4227 u15 15)⟩⟩,⟨⟨(R u93 Z1070 93),Z5544,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R Z6400 u64 64),Z2001,Z2001⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7138,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,⟨(R Z4527 u32 32),(R (R Z7697 u28 28) u104 104),(R Z4527 u32 32),(R Z4527 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4820 u8 8) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1348,(R (R (R Z5727 u32 32) u48 48) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2323 109),(R Z6616 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3563,Z7313,Z3563,Z3563⟩⟩,⟨⟨Z296,(R Z5231 u15 15),Z296,Z296⟩,⟨(R u29 Z1509 29),(R Z5986 u28 28),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),(R Z6817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3861,(R Z7509 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z5446 u103 103),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1819,(R Z6188 u88 88),Z1819,Z1819⟩,⟨Z2787,(R (R Z6974 u88 88) u104 104),Z2787,Z2787⟩,⟨Z4336,Z7616,Z4336,Z4336⟩⟩,⟨⟨Z1121,(R Z5567 u48 48),Z1121,Z1121⟩,⟨(R Z2133 u107 107),Z6436,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u52 52) 60) u64 64),Z7186,(R (R u60 (R (R Z3077 u28 28) u52 52) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u52 52) 60) u64 64)⟩,⟨Z4595,(R Z7728 u28 28),Z4595,Z4595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4843 u8 8) u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1386,(R (R Z5763 u48 48) u103 103),Z1386,Z1386⟩,⟨(R u109 Z2361 109),(R Z6712 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3642,(R (R Z7342 u64 64) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5258 u15 15) u32 32),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1591 93),(R Z6028 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),(R Z6835 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3885,(R Z7531 u104 104),Z3885,Z3885⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5475 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u116 Z1860 116),Z6242,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2844,Z7017,Z2844,Z2844⟩,⟨Z4386,(R Z7643 u88 88),Z4386,Z4386⟩⟩,⟨⟨Z1158,Z5610,Z1158,Z1158⟩,⟨Z2177,(R Z6468 u88 88),Z2177,Z2177⟩,⟨Z3209,Z7224,Z3209,Z3209⟩,⟨(R Z4643 u103 103),Z7752,(R Z4643 u103 103),(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨Z141,(R Z4869 u8 8),Z141,Z141⟩,⟨Z1440,(R Z5803 u107 107),Z1440,Z1440⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6767 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3710,Z7368,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5280 u15 15) u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6072 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),(R Z6855 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z4042 u8 8),Z7557,(R Z4042 u8 8),(R Z4042 u8 8)⟩⟩,⟨⟨Z936,(R Z5515 u107 107),Z936,Z936⟩,⟨Z1960,(R Z6356 u88 88),Z1960,Z1960⟩,⟨Z2946,Z7086,Z2946,Z2946⟩,⟨(R Z4451 u48 48),(R Z7668 u88 88),(R Z4451 u48 48),(R Z4451 u48 48)⟩⟩,⟨⟨(R Z1198 u88 88),Z5648,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2212,(R Z6514 u28 28),Z2212,Z2212⟩,⟨Z3318,(R Z7246 u28 28),Z3318,Z3318⟩,⟨(R Z4696 u48 48),(R Z7798 u104 104),(R Z4696 u48 48),(R Z4696 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4801 u8 8),(R Z7850 u64 64),(R u65 Z28 65)⟩,⟨(R Z1329 u28 28),(R Z5700 u48 48),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2306 45),Z6576,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3489,Z7285,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z255 14),(R Z5213 u15 15),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1492 93),(R Z5864 u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,Z6804,Z2522,Z2522⟩,⟨Z3818,Z7496,Z3818,Z3818⟩⟩,⟨⟨(R Z559 u76 76),(R Z5423 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1770,(R Z6138 u104 104),Z1770,Z1770⟩,⟨Z2774,(R Z6924 u104 104),Z2774,Z2774⟩,⟨(R (R Z4234 u15 15) u48 48),(R Z7589 u104 104),(R (R Z4234 u15 15) u48 48),(R (R Z4234 u15 15) u48 48)⟩⟩,⟨⟨(R u93 Z1083 93),Z5549,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2036,(R Z6408 u28 28),Z2036,Z2036⟩,⟨(R u60 Z3007 60),Z7154,(R u60 Z3007 60),(R u60 Z3007 60)⟩,⟨(R (R Z4532 u32 32) u107 107),(R (R Z7705 u28 28) u104 104),(R (R Z4532 u32 32) u107 107),(R (R Z4532 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4827 u8 8) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,(R (R Z5733 u32 32) u48 48),Z1355,Z1355⟩,⟨(R u109 Z2328 109),Z6634,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3572,(R Z7319 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z300,(R Z5240 u15 15),Z300,Z300⟩,⟨(R u93 Z1530 93),Z5994,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2575,(R (R Z6821 u88 88) u104 104),Z2575,Z2575⟩,⟨Z3873,(R Z7513 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z5455 u32 32),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1825,Z6198,Z1825,Z1825⟩,⟨(R u63 Z2807 63),(R Z6980 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨(R Z4346 u107 107),Z7628,(R Z4346 u107 107),(R Z4346 u107 107)⟩⟩,⟨⟨Z1139,(R Z5573 u107 107),Z1139,Z1139⟩,⟨Z2152,Z6444,Z2152,Z2152⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7206,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨Z4605,(R Z7733 u104 104),Z4605,Z4605⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4850 u8 8) u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1391,Z5770,Z1391,Z1391⟩,⟨(R u45 Z2393 45),Z6748,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3651,(R Z7346 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z380,(R (R (R Z5262 u15 15) u32 32) u107 107),Z380,Z380⟩,⟨(R (R Z1653 u80 80) u88 88),Z6038,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u116 Z2660 116),Z6839,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨(R Z3990 u8 8),Z7537,(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1873 45),Z6254,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z7033 u64 64),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩,⟨Z4395,(R (R Z7651 u64 64) u88 88),Z4395,Z4395⟩⟩,⟨⟨Z1171,Z5621,Z1171,Z1171⟩,⟨Z2184,(R Z6480 u88 88),Z2184,Z2184⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7230 u88 88) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R Z4656 u48 48),(R Z7769 u104 104),(R Z4656 u48 48),(R Z4656 u48 48)⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z4877 u8 8) u103 103) u107 107),Z180,Z180⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5812,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2505 49),(R Z6771 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3719,(R Z7375 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R (R Z5286 u15 15) u103 103) u107 107),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1734,Z6086,Z1734,Z1734⟩,⟨Z2734,(R Z6860 u104 104),Z2734,Z2734⟩,⟨(R Z4198 u15 15),(R (R Z7567 u28 28) u88 88),(R Z4198 u15 15),(R Z4198 u15 15)⟩⟩,⟨⟨Z980,Z5525,Z980,Z980⟩,⟨(R Z1972 u104 104),Z6364,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2962 60),Z7091,(R u60 Z2962 60),(R u60 Z2962 60)⟩,⟨Z4464,(R Z7678 u88 88),Z4464,Z4464⟩⟩,⟨⟨(R u20 Z1208 20),(R Z5659 u32 32),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2242,(R Z6524 u28 28),Z2242,Z2242⟩,⟨Z3339,Z7255,Z3339,Z3339⟩,⟨Z4714,(R Z7810 u104 104),Z4714,Z4714⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4771 u8 8) u15 15),(R (R Z7816 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u93 Z1281 93),Z5668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6540 u104 104),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3382,(R Z7264 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4884 u8 8) u48 48),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u29 Z1474 29),(R (R Z5824 u103 103) u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),Z6777,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3739,Z7390,Z3739,Z3739⟩⟩,⟨⟨Z505,(R (R Z5293 u15 15) u48 48),Z505,Z505⟩,⟨Z1750,Z6114,Z1750,Z1750⟩,⟨Z2752,Z6867,Z2752,Z2752⟩,⟨(R (R Z4211 u15 15) u32 32),(R Z7573 u88 88),(R (R Z4211 u15 15) u32 32),(R (R Z4211 u15 15) u32 32)⟩⟩,⟨⟨Z988,(R Z5535 u32 32),Z988,Z988⟩,⟨Z1978,Z6384,Z1978,Z1978⟩,⟨Z2991,(R Z7106 u64 64),Z2991,Z2991⟩,⟨(R Z4496 u48 48),(R (R Z7686 u64 64) u88 88),(R Z4496 u48 48),(R Z4496 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4808 u8 8) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1337,(R (R Z5712 u32 32) u48 48),Z1337,Z1337⟩,⟨(R u109 Z2316 109),Z6592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,(R Z7291 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z283,(R Z5220 u15 15),Z283,Z283⟩,⟨(R u93 Z1497 93),Z5966,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),Z6809,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3826,(R (R Z7501 u28 28) u88 88),Z3826,Z3826⟩⟩,⟨⟨(R Z564 u107 107),Z5434,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1791,Z6158,Z1791,Z1791⟩,⟨Z2780,Z6950,Z2780,Z2780⟩,⟨(R Z4247 u15 15),(R Z7605 u104 104),(R Z4247 u15 15),(R Z4247 u15 15)⟩⟩,⟨⟨Z1108,Z5557,Z1108,Z1108⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z6418 u104 104),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7176 u88 88),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,⟨(R Z4547 u32 32),(R Z7715 u28 28),(R Z4547 u32 32),(R Z4547 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4832 u8 8) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R (R Z5741 u32 32) u107 107),Z1360,Z1360⟩,⟨(R u45 Z2337 45),Z6680,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3596,Z7330,Z3596,Z3596⟩⟩,⟨⟨Z329,(R (R Z5247 u15 15) u32 32),Z329,Z329⟩,⟨(R u29 Z1564 29),Z6004,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R Z6827 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3878,(R Z7519 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5460 u32 32),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1836,Z6218,Z1836,Z1836⟩,⟨(R Z2835 u127 127),Z6994,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z4362,(R (R Z7634 u28 28) u88 88),Z4362,Z4362⟩⟩,⟨⟨(R Z1144 u88 88),Z5591,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2162,(R Z6454 u88 88),Z2162,Z2162⟩,⟨(R Z3183 u61 61),(R Z7214 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩,⟨Z4616,(R Z7740 u64 64),Z4616,Z4616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4855 u8 8) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1406,(R Z5789 u103 103),Z1406,Z1406⟩,⟨Z2467,(R Z6756 u104 104),Z2467,Z2467⟩,⟨Z3684,Z7353,Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5269 u15 15) u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6054 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R u116 (R Z2678 u84 84) 116) u124 124),Z6846,(R (R u116 (R Z2678 u84 84) 116) u124 124),(R (R u116 (R Z2678 u84 84) 116) u124 124)⟩,⟨(R (R Z4007 u8 8) u32 32),(R Z7543 u104 104),(R (R Z4007 u8 8) u32 32),(R (R Z4007 u8 8) u32 32)⟩⟩,⟨⟨Z926,Z5490,Z926,Z926⟩,⟨Z1936,Z6278,Z1936,Z1936⟩,⟨(R u116 Z2877 116),(R Z7056 u88 88),(R u116 Z2877 116),(R u116 Z2877 116)⟩,⟨Z4416,(R Z7658 u88 88),Z4416,Z4416⟩⟩,⟨⟨Z1190,(R Z5633 u48 48),Z1190,Z1190⟩,⟨Z2197,(R (R Z6490 u64 64) u88 88),Z2197,Z2197⟩,⟨Z3310,(R (R Z7237 u64 64) u88 88),Z3310,Z3310⟩,⟨(R (R Z4674 u48 48) u107 107),Z7777,(R (R Z4674 u48 48) u107 107),(R (R Z4674 u48 48) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4776 u8 8) u15 15) u103 103),Z7828,(R u65 Z21 65)⟩,⟨(R u93 Z1293 93),(R (R Z5681 u103 103) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6554,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3434,(R Z7269 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4892 u8 8) u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1485 93),(R Z5833 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),Z6796,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3767,(R Z7397 u64 64),Z3767,Z3767⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5299 u15 15) u107 107),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1755,(R Z6124 u88 88),Z1755,Z1755⟩,⟨Z2763,(R Z6877 u64 64),Z2763,Z2763⟩,⟨(R Z4220 u15 15),(R (R Z7577 u64 64) u88 88),(R Z4220 u15 15),(R Z4220 u15 15)⟩⟩,⟨⟨(R u20 Z1001 20),(R Z5540 u32 32),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1987,Z6394,Z1987,Z1987⟩,⟨(R Z2996 u124 124),(R Z7111 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩,⟨(R (R Z4523 u32 32) u103 103),(R Z7690 u28 28),(R (R Z4523 u32 32) u103 103),(R (R Z4523 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4815 u8 8) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1345,(R Z5721 u32 32),Z1345,Z1345⟩,⟨(R u109 Z2320 109),(R Z6610 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3536,Z7310,Z3536,Z3536⟩⟩,⟨⟨Z292,(R Z5228 u15 15),Z292,Z292⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5980,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6814,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3858,(R Z7505 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5441,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R Z1815 u107 107),Z6182,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2784,(R (R Z6971 u28 28) u88 88),Z2784,Z2784⟩,⟨Z4322,(R Z7610 u104 104),Z4322,Z4322⟩⟩,⟨⟨Z1118,(R Z5562 u103 103),Z1118,Z1118⟩,⟨(R u109 Z2115 109),Z6430,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7183,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨(R Z4568 u107 107),(R Z7725 u28 28),(R Z4568 u107 107),(R Z4568 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4839 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1383 u28 28),(R Z5753 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2357 109),Z6696,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3633,(R Z7336 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z340,(R (R Z5252 u15 15) u107 107),Z340,Z340⟩,⟨(R u93 Z1581 93),Z6016,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z6831 u28 28) u104 104),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3882,Z7524,Z3882,Z3882⟩⟩,⟨⟨(R Z773 u80 80),(R Z5468 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u116 Z1854 116),(R Z6232 u64 64),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7004,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨(R Z4378 u32 32),(R (R Z7639 u28 28) u88 88),(R Z4378 u32 32),(R Z4378 u32 32)⟩⟩,⟨⟨Z1148,(R (R Z5603 u32 32) u48 48),Z1148,Z1148⟩,⟨Z2174,(R (R Z6462 u88 88) u104 104),Z2174,Z2174⟩,⟨Z3206,(R Z7219 u104 104),Z3206,Z3206⟩,⟨(R (R Z4631 u48 48) u103 103),(R Z7745 u104 104),(R (R Z4631 u48 48) u103 103),(R (R Z4631 u48 48) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4863 u8 8) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,(R Z5794 u103 103),Z1410,Z1410⟩,⟨(R Z2484 u80 80),Z6761,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3696,(R Z7362 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z440 65),(R Z5273 u15 15),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6064,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z6851,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R (R Z4027 u8 8) u107 107),Z7548,(R (R Z4027 u8 8) u107 107),(R (R Z4027 u8 8) u107 107)⟩⟩,⟨⟨(R Z932 u84 84),(R Z5501 u48 48),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1948,Z6350,Z1948,Z1948⟩,⟨(R u113 Z2927 113),(R Z7083 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4444,(R (R Z7663 u88 88) u104 104),Z4444,Z4444⟩⟩,⟨⟨(R Z1195 u88 88),(R Z5641 u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,(R Z6500 u28 28),Z2209,Z2209⟩,⟨(R Z3314 u127 127),(R Z7243 u28 28),(R Z3314 u127 127),(R Z3314 u127 127)⟩,⟨(R Z4688 u107 107),(R Z7793 u64 64),(R Z4688 u107 107),(R Z4688 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4780 u8 8) u15 15),(R Z7845 u64 64),(R u65 Z25 65)⟩,⟨Z1315,(R (R Z5693 u48 48) u107 107),Z1315,Z1315⟩,⟨(R u45 Z2298 45),(R Z6568 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3456,(R Z7277 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z239 65),(R Z5209 u15 15),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1489 93),Z5848,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),Z6801,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3811,Z7492,Z3811,Z3811⟩⟩,⟨⟨(R u12 Z522 12),(R Z5308 u15 15),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1761,Z6132,Z1761,Z1761⟩,⟨Z2771,(R Z6906 u28 28),Z2771,Z2771⟩,⟨(R Z4228 u15 15),(R Z7584 u28 28),(R Z4228 u15 15),(R Z4228 u15 15)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5545 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2003,(R Z6402 u88 88),Z2003,Z2003⟩,⟨(R u60 Z3002 60),(R Z7145 u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩,⟨(R Z4528 u32 32),(R Z7698 u28 28),(R Z4528 u32 32),(R Z4528 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4821 u8 8) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1349,(R (R Z5728 u32 32) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2324 109),(R Z6620 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3564,Z7315,Z3564,Z3564⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z5236 u15 15) u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5988 u28 28),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2556 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3864,(R Z7510 u88 88),Z3864,Z3864⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z5448 u107 107),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1820,(R Z6190 u28 28),Z1820,Z1820⟩,⟨(R u63 Z2795 63),(R Z6975 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨(R Z4338 u103 103),Z7623,(R Z4338 u103 103),(R Z4338 u103 103)⟩⟩,⟨⟨Z1127,Z5568,Z1127,Z1127⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,⟨(R (R u60 (R (R Z3078 u28 28) u52 52) 60) u64 64),(R Z7187 u64 64),(R (R u60 (R (R Z3078 u28 28) u52 52) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u52 52) 60) u64 64)⟩,⟨Z4596,(R (R Z7729 u28 28) u64 64),Z4596,Z4596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4844 u8 8) u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1388,(R Z5764 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2363 109),Z6726,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3644,(R Z7343 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5259 u15 15) u32 32),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1593 93),Z6030,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2615 113),(R Z6836 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3886,Z7532,Z3886,Z3886⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5476 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u116 Z1864 116),(R Z6246 u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2850,Z7027,Z2850,Z2850⟩,⟨Z4388,(R (R Z7644 u88 88) u104 104),Z4388,Z4388⟩⟩,⟨⟨Z1161,(R Z5612 u48 48),Z1161,Z1161⟩,⟨Z2178,(R Z6474 u88 88),Z2178,Z2178⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7227 u28 28) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R Z4644 u103 103),Z7759,(R Z4644 u103 103),(R Z4644 u103 103)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R (R Z4871 u8 8) u48 48),(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5805 u107 107),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u49 Z2490 49),(R Z6768 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3715,(R Z7369 u64 64),Z3715,Z3715⟩⟩,⟨⟨Z455,(R Z5281 u15 15),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6074,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),(R Z6856 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z4043 u8 8),Z7559,(R Z4043 u8 8),(R Z4043 u8 8)⟩⟩,⟨⟨(R u20 Z941 20),(R Z5516 u48 48),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1968,(R Z6358 u28 28),Z1968,Z1968⟩,⟨(R u60 Z2947 60),(R Z7087 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩,⟨(R Z4452 u48 48),(R Z7669 u88 88),(R Z4452 u48 48),(R Z4452 u48 48)⟩⟩,⟨⟨(R Z1199 u88 88),(R Z5653 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2213,(R Z6518 u28 28),Z2213,Z2213⟩,⟨Z3333,Z7248,Z3333,Z3333⟩,⟨(R Z4702 u48 48),(R Z7799 u104 104),(R Z4702 u48 48),(R Z4702 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4802 u8 8) u32 32),(R Z7851 u64 64),(R u65 Z29 65)⟩,⟨(R Z1330 u28 28),(R Z5708 u32 32),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6582,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3495,(R Z7286 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z5214 u15 15) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1493 93),Z5954,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),(R Z6805 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3820,Z7497,Z3820,Z3820⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z5424,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨Z1786,(R Z6140 u104 104),Z1786,Z1786⟩,⟨Z2775,Z6930,Z2775,Z2775⟩,⟨(R (R Z4236 u15 15) u48 48),(R Z7597 u104 104),(R (R Z4236 u15 15) u48 48),(R (R Z4236 u15 15) u48 48)⟩⟩,⟨⟨Z1091,(R Z5551 u103 103),Z1091,Z1091⟩,⟨Z2042,Z6410,Z2042,Z2042⟩,⟨(R u60 Z3009 60),Z7165,(R u60 Z3009 60),(R u60 Z3009 60)⟩,⟨(R (R Z4535 u32 32) u48 48),(R (R Z7707 u28 28) u104 104),(R (R Z4535 u32 32) u48 48),(R (R Z4535 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4828 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,(R Z5734 u32 32),Z1356,Z1356⟩,⟨Z2329,(R Z6652 u64 64),Z2329,Z2329⟩,⟨Z3574,(R Z7320 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5241 u15 15) u107 107),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1531 93),Z5996,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2586 49),(R Z6822 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3874,(R (R Z7514 u28 28) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5456 u32 32) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1827,(R Z6202 u104 104),Z1827,Z1827⟩,⟨Z2810,(R Z6982 u28 28),Z2810,Z2810⟩,⟨(R Z4348 u107 107),(R Z7629 u64 64),(R Z4348 u107 107),(R Z4348 u107 107)⟩⟩,⟨⟨Z1140,(R Z5575 u107 107),Z1140,Z1140⟩,⟨Z2156,(R Z6446 u64 64),Z2156,Z2156⟩,⟨Z3158,(R Z7207 u104 104),Z3158,Z3158⟩,⟨Z4606,Z7734,Z4606,Z4606⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4851 u8 8) u32 32) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,(R (R Z5774 u48 48) u107 107),Z1392,Z1392⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6752 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3672,(R Z7348 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5263 u15 15) u32 32) u48 48),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1654 u88 88),Z6046,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 Z2666 116),(R Z6840 u104 104),(R u116 Z2666 116),(R u116 Z2666 116)⟩,⟨(R Z3994 u8 8),(R Z7538 u64 64),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5482 u103 103) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1905 109),Z6258,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2865 u52 52) u64 64),(R Z7036 u64 64),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩,⟨(R Z4399 u107 107),(R (R Z7652 u88 88) u104 104),(R Z4399 u107 107),(R Z4399 u107 107)⟩⟩,⟨⟨Z1172,Z5623,Z1172,Z1172⟩,⟨Z2185,(R Z6482 u88 88),Z2185,Z2185⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7233 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩,⟨Z4659,(R Z7771 u104 104),Z4659,Z4659⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4878 u8 8) u48 48) u103 103),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u29 Z1468 29),(R (R Z5817 u103 103) u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),Z6772,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3722,(R (R Z7376 u64 64) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R (R Z5287 u15 15) u48 48) u103 103),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1735,Z6090,Z1735,Z1735⟩,⟨Z2742,(R Z6861 u104 104),Z2742,Z2742⟩,⟨(R Z4202 u15 15),(R Z7568 u88 88),(R Z4202 u15 15),(R Z4202 u15 15)⟩⟩,⟨⟨(R Z983 u84 84),(R Z5526 u107 107),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1973 u104 104),Z6366,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2965,Z7093,Z2965,Z2965⟩,⟨(R Z4490 u107 107),(R Z7680 u88 88),(R Z4490 u107 107),(R Z4490 u107 107)⟩⟩,⟨⟨(R u20 Z1214 20),(R Z5661 u32 32),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2244,(R (R Z6532 u28 28) u64 64),Z2244,Z2244⟩,⟨Z3341,(R Z7256 u64 64),Z3341,Z3341⟩,⟨Z4715,(R (R Z7811 u64 64) u104 104),Z4715,Z4715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4772 u8 8) u15 15),(R (R Z7817 u64 64) u104 104),(R u1 Z18 1)⟩,⟨(R u93 Z1286 93),Z5670,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6544,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3384,(R Z7265 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z194,(R Z4887 u8 8),Z194,Z194⟩,⟨(R u29 Z1477 29),(R (R Z5826 u103 103) u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),(R Z6778 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3756,(R Z7391 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5294 u15 15),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1751,Z6118,Z1751,Z1751⟩,⟨Z2754,Z6874,Z2754,Z2754⟩,⟨(R (R Z4212 u15 15) u32 32),(R Z7574 u88 88),(R (R Z4212 u15 15) u32 32),(R (R Z4212 u15 15) u32 32)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5536 u32 32) u107 107),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1983,Z6386,Z1983,Z1983⟩,⟨(R Z2993 u124 124),(R (R Z7107 u28 28) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩,⟨(R Z4515 u32 32),(R (R Z7687 u64 64) u88 88),(R Z4515 u32 32),(R Z4515 u32 32)⟩⟩⟩,⟨⟨⟨Z35,(R Z4809 u8 8),Z35,Z35⟩,⟨Z1342,(R Z5713 u32 32),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6596,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3506,(R Z7292 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z285,(R (R Z5224 u15 15) u32 32),Z285,Z285⟩,⟨(R u93 Z1499 93),Z5974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6810 u104 104),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3829,(R Z7502 u88 88),Z3829,Z3829⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5436,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z6168 u64 64),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2781,(R Z6951 u104 104),Z2781,Z2781⟩,⟨Z4314,(R Z7607 u104 104),Z4314,Z4314⟩⟩,⟨⟨Z1111,(R Z5559 u103 103),Z1111,Z1111⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z6420 u104 104),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7177 u28 28),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩,⟨(R Z4548 u32 32),(R Z7716 u28 28),(R Z4548 u32 32),(R Z4548 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4833 u8 8) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,(R (R Z5743 u32 32) u48 48),Z1375,Z1375⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6682,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3613,(R (R Z7332 u28 28) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z331,(R Z5248 u15 15),Z331,Z331⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6010,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z6828 u64 64) u88 88),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3879,(R Z7520 u28 28),Z3879,Z3879⟩⟩,⟨⟨Z767,(R Z5462 u32 32),Z767,Z767⟩,⟨(R u116 Z1847 116),Z6220,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2836 u103 103),Z6996,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4364,(R (R (R Z7635 u28 28) u88 88) u104 104),Z4364,Z4364⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5593 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2164,(R Z6456 u88 88),Z2164,Z2164⟩,⟨Z3195,(R Z7215 u88 88),Z3195,Z3195⟩,⟨(R Z4623 u103 103),(R Z7741 u104 104),(R Z4623 u103 103),(R Z4623 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4857 u8 8) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,(R (R Z5790 u103 103) u107 107),Z1407,Z1407⟩,⟨Z2473,Z6757,Z2473,Z2473⟩,⟨Z3689,Z7355,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5270 u15 15),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6056 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u116 (R Z2679 u84 84) 116) u124 124),(R Z6847 u64 64),(R (R u116 (R Z2679 u84 84) 116) u124 124),(R (R u116 (R Z2679 u84 84) 116) u124 124)⟩,⟨(R (R Z4008 u8 8) u32 32),(R Z7544 u104 104),(R (R Z4008 u8 8) u32 32),(R (R Z4008 u8 8) u32 32)⟩⟩,⟨⟨Z927,(R (R Z5494 u48 48) u107 107),Z927,Z927⟩,⟨Z1937,Z6280,Z1937,Z1937⟩,⟨(R (R Z2890 u88 88) u104 104),Z7063,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨(R Z4426 u32 32),(R (R Z7659 u64 64) u88 88),(R Z4426 u32 32),(R Z4426 u32 32)⟩⟩,⟨⟨Z1191,Z5634,Z1191,Z1191⟩,⟨Z2198,(R (R Z6492 u64 64) u88 88),Z2198,Z2198⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7238 u28 28),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩,⟨(R (R Z4675 u48 48) u107 107),Z7778,(R (R Z4675 u48 48) u107 107),(R (R Z4675 u48 48) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4777 u8 8) u15 15),(R Z7829 u64 64),(R u65 Z22 65)⟩,⟨(R u93 Z1299 93),(R (R Z5682 u48 48) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6556,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3451,(R Z7270 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4894 u8 8) u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1486 93),(R (R Z5838 u48 48) u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),Z6797,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3773,(R Z7489 u88 88),Z3773,Z3773⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5301 u15 15) u107 107),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1756,(R Z6126 u28 28),Z1756,Z1756⟩,⟨Z2764,Z6879,Z2764,Z2764⟩,⟨(R (R Z4223 u15 15) u103 103),(R Z7579 u28 28),(R (R Z4223 u15 15) u103 103),(R (R Z4223 u15 15) u103 103)⟩⟩,⟨⟨Z1042,Z5542,Z1042,Z1042⟩,⟨Z1996,Z6396,Z1996,Z1996⟩,⟨(R Z2998 u124 124),(R (R Z7117 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩,⟨(R (R Z4524 u32 32) u103 103),(R Z7692 u28 28),(R (R Z4524 u32 32) u103 103),(R (R Z4524 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4818 u8 8) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1346,(R (R Z5725 u32 32) u103 103),Z1346,Z1346⟩,⟨(R u109 Z2321 109),(R Z6612 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3540,Z7311,Z3540,Z3540⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z5229 u15 15) u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1507 29),(R Z5982 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),Z6815,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3859,(R Z7507 u88 88),Z3859,Z3859⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5444,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6184,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2785,(R Z6972 u88 88),Z2785,Z2785⟩,⟨(R Z4326 u32 32),(R (R Z7611 u64 64) u104 104),(R Z4326 u32 32),(R Z4326 u32 32)⟩⟩,⟨⟨Z1119,(R Z5564 u103 103),Z1119,Z1119⟩,⟨(R u109 Z2116 109),Z6432,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u52 52) 60) u64 64),Z7184,(R (R u60 (R (R Z3074 u28 28) u52 52) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u52 52) 60) u64 64)⟩,⟨(R Z4590 u103 103),(R (R Z7726 u28 28) u64 64),(R Z4590 u103 103),(R Z4590 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4840 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1384 u28 28),Z5754,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2358 109),(R Z6700 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3635,(R Z7339 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z343,(R (R Z5253 u15 15) u48 48),Z343,Z343⟩,⟨(R u93 Z1582 93),Z6022,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),(R Z6832 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3883,Z7526,Z3883,Z3883⟩⟩,⟨⟨(R Z774 u80 80),(R Z5473 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u116 Z1858 116),Z6238,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2840,(R Z7009 u104 104),Z2840,Z2840⟩,⟨(R Z4379 u32 32),(R (R Z7641 u28 28) u88 88),(R Z4379 u32 32),(R Z4379 u32 32)⟩⟩,⟨⟨Z1154,(R Z5604 u32 32),Z1154,Z1154⟩,⟨Z2175,(R (R Z6464 u88 88) u104 104),Z2175,Z2175⟩,⟨Z3207,Z7220,Z3207,Z3207⟩,⟨(R (R Z4632 u48 48) u103 103),(R Z7746 u104 104),(R (R Z4632 u48 48) u103 103),(R (R Z4632 u48 48) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4866 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,Z5798,Z1411,Z1411⟩,⟨(R (R Z2485 u80 80) u104 104),Z6762,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3707,Z7365,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z441 65),(R Z5275 u15 15),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),Z6853,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R (R Z4028 u8 8) u107 107),Z7549,(R (R Z4028 u8 8) u107 107),(R (R Z4028 u8 8) u107 107)⟩⟩,⟨⟨(R Z933 u84 84),Z5511,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1949,Z6352,Z1949,Z1949⟩,⟨(R u113 Z2928 113),(R Z7084 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z4446 u107 107),(R (R Z7665 u88 88) u104 104),(R Z4446 u107 107),(R Z4446 u107 107)⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5643 u48 48),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2210,(R (R Z6502 u28 28) u104 104),Z2210,Z2210⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7244 u28 28),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z4694 u48 48),(R Z7795 u64 64),(R Z4694 u48 48),(R Z4694 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4782 u8 8) u15 15),Z7846,(R u65 Z26 65)⟩,⟨Z1327,(R Z5694 u107 107),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R Z6570 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3458,Z7283,Z3458,Z3458⟩⟩,⟨⟨Z244,(R (R Z5211 u15 15) u32 32),Z244,Z244⟩,⟨(R u93 Z1490 93),(R (R Z5853 u48 48) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z6802,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3813,(R Z7493 u104 104),Z3813,Z3813⟩⟩,⟨⟨Z550,Z5421,Z550,Z550⟩,⟨Z1762,Z6134,Z1762,Z1762⟩,⟨Z2772,(R Z6909 u104 104),Z2772,Z2772⟩,⟨(R (R Z4231 u15 15) u107 107),(R Z7586 u28 28),(R (R Z4231 u15 15) u107 107),(R (R Z4231 u15 15) u107 107)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5546 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2031,(R Z6404 u88 88),Z2031,Z2031⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7148 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,⟨(R (R Z4530 u32 32) u107 107),(R Z7703 u28 28),(R (R Z4530 u32 32) u107 107),(R (R Z4530 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4822 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,(R (R Z5730 u32 32) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R Z6624 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3566,Z7316,Z3566,Z3566⟩⟩,⟨⟨(R Z298 u78 78),(R Z5237 u15 15),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1527 93),Z5990,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R Z6819 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3866,(R (R Z7511 u64 64) u88 88),Z3866,Z3866⟩⟩,⟨⟨(R u12 Z580 12),(R Z5449 u48 48),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1822,(R Z6192 u28 28),Z1822,Z1822⟩,⟨(R u63 Z2796 63),(R Z6978 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z4342,Z7625,Z4342,Z4342⟩⟩,⟨⟨Z1128,Z5570,Z1128,Z1128⟩,⟨Z2150,Z6440,Z2150,Z2150⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7203 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨(R Z4603 u48 48),(R (R Z7731 u28 28) u64 64),(R Z4603 u48 48),(R Z4603 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4845 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1389,(R Z5768 u107 107),Z1389,Z1389⟩,⟨(R Z2381 u78 78),(R Z6737 u28 28),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3645,(R Z7344 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5260 u15 15) u32 32) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1639,Z6034,Z1639,Z1639⟩,⟨(R u113 Z2616 113),(R Z6837 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3946,Z7534,Z3946,Z3946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5477,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1866 u104 104),(R Z6248 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2856,Z7029,Z2856,Z2856⟩,⟨(R Z4390 u103 103),(R Z7647 u88 88),(R Z4390 u103 103),(R Z4390 u103 103)⟩⟩,⟨⟨Z1167,Z5613,Z1167,Z1167⟩,⟨Z2182,(R Z6476 u88 88),Z2182,Z2182⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7228 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨(R Z4651 u107 107),Z7761,(R Z4651 u107 107),(R Z4651 u107 107)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4872 u8 8),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5807 u48 48),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2491 49),Z6769,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3716,(R Z7370 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z459,(R Z5283 u15 15),Z459,Z459⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u113 Z2726 113),(R Z6858 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨(R Z4044 u8 8),Z7562,(R Z4044 u8 8),(R Z4044 u8 8)⟩⟩,⟨⟨Z962,(R Z5521 u32 32),Z962,Z962⟩,⟨Z1969,(R Z6360 u28 28),Z1969,Z1969⟩,⟨(R u60 Z2958 60),Z7088,(R u60 Z2958 60),(R u60 Z2958 60)⟩,⟨Z4454,(R Z7671 u88 88),Z4454,Z4454⟩⟩,⟨⟨(R u20 Z1202 20),(R (R Z5657 u32 32) u107 107),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2214,(R Z6520 u28 28),Z2214,Z2214⟩,⟨Z3335,(R Z7249 u104 104),Z3335,Z3335⟩,⟨(R Z4703 u48 48),(R Z7800 u104 104),(R Z4703 u48 48),(R Z4703 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4804 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1333 u28 28),(R (R Z5709 u32 32) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2313 109),Z6584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3498,Z7288,Z3498,Z3498⟩⟩,⟨⟨(R Z270 u8 8),(R Z5215 u15 15),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1494 93),Z5958,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),(R Z6806 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3821,Z7498,Z3821,Z3821⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R Z5425 u107 107),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨Z1787,Z6150,Z1787,Z1787⟩,⟨Z2776,(R Z6947 u88 88),Z2776,Z2776⟩,⟨(R Z4239 u15 15),Z7598,(R Z4239 u15 15),(R Z4239 u15 15)⟩⟩,⟨⟨Z1095,Z5552,Z1095,Z1095⟩,⟨(R (R Z2052 u8 8) u48 48),Z6412,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u63 Z3018 63),Z7168,(R u63 Z3018 63),(R u63 Z3018 63)⟩,⟨(R (R Z4536 u32 32) u48 48),(R (R (R Z7711 u28 28) u64 64) u104 104),(R (R Z4536 u32 32) u48 48),(R (R Z4536 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4829 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,(R Z5736 u32 32),Z1357,Z1357⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3575,(R Z7324 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5242 u15 15) u48 48),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1533 93),(R Z5998 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2587 49),(R Z6824 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3875,(R Z7515 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5457 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1829,(R Z6204 u104 104),Z1829,Z1829⟩,⟨Z2817,(R (R Z6984 u28 28) u104 104),Z2817,Z2817⟩,⟨(R Z4350 u48 48),(R Z7631 u64 64),(R Z4350 u48 48),(R Z4350 u48 48)⟩⟩,⟨⟨Z1141,(R Z5577 u48 48),Z1141,Z1141⟩,⟨Z2157,(R Z6448 u64 64),Z2157,Z2157⟩,⟨(R (R Z3180 u61 61) u64 64),Z7210,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩,⟨Z4608,Z7736,Z4608,Z4608⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4852 u8 8) u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1394,(R Z5775 u107 107),Z1394,Z1394⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6753 u28 28),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3675,(R Z7349 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5264 u15 15) u32 32),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1655 u80 80),Z6048,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R u116 Z2675 116) u124 124),Z6841,(R (R u116 Z2675 116) u124 124),(R (R u116 Z2675 116) u124 124)⟩,⟨(R Z3998 u8 8),(R Z7539 u104 104),(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩,⟨⟨Z883,(R (R Z5483 u48 48) u103 103),Z883,Z883⟩,⟨(R u109 Z1906 109),Z6260,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u116 Z2867 116),Z7039,(R u116 Z2867 116),(R u116 Z2867 116)⟩,⟨(R Z4402 u48 48),(R Z7653 u88 88),(R Z4402 u48 48),(R Z4402 u48 48)⟩⟩,⟨⟨Z1173,(R (R Z5627 u48 48) u103 103),Z1173,Z1173⟩,⟨Z2186,(R Z6484 u88 88),Z2186,Z2186⟩,⟨Z3304,(R Z7234 u88 88),Z3304,Z3304⟩,⟨Z4666,(R Z7772 u104 104),Z4666,Z4666⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4879 u8 8) u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1469 29),(R Z5819 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2507 113),Z6774,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3733,Z7379,Z3733,Z3733⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5288 u15 15) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1736,(R Z6100 u64 64),Z1736,Z1736⟩,⟨Z2748,(R (R Z6862 u64 64) u104 104),Z2748,Z2748⟩,⟨(R Z4203 u15 15),(R Z7569 u88 88),(R Z4203 u15 15),(R Z4203 u15 15)⟩⟩,⟨⟨(R Z984 u84 84),(R Z5527 u48 48),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1974 u104 104),Z6368,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2979,(R Z7099 u104 104),Z2979,Z2979⟩,⟨(R Z4492 u107 107),(R Z7682 u88 88),(R Z4492 u107 107),(R Z4492 u107 107)⟩⟩,⟨⟨(R (R Z1225 u8 8) u32 32),Z5663,(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u60 Z2245 60),Z6534,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3372,(R Z7257 u104 104),Z3372,Z3372⟩,⟨Z4716,(R Z7812 u104 104),Z4716,Z4716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4773 u8 8) u15 15) u32 32),Z7823,(R u65 Z19 65)⟩,⟨(R u93 Z1287 93),(R Z5675 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6550,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3385,(R Z7267 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4889 u8 8) u48 48) u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5828 u48 48) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2512 113),(R Z6794 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3763,Z7393,Z3763,Z3763⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5296 u15 15),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1752,Z6120,Z1752,Z1752⟩,⟨Z2757,Z6875,Z2757,Z2757⟩,⟨(R Z4215 u15 15),(R Z7575 u88 88),(R Z4215 u15 15),(R Z4215 u15 15)⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5537 u32 32) u48 48),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1984,Z6388,Z1984,Z1984⟩,⟨(R Z2994 u124 124),(R Z7109 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩,⟨(R Z4516 u32 32),(R Z7688 u28 28),(R Z4516 u32 32),(R Z4516 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4811 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,(R Z5715 u32 32),Z1343,Z1343⟩,⟨(R u109 Z2318 109),(R Z6600 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3528,Z7307,Z3528,Z3528⟩⟩,⟨⟨Z286,(R Z5225 u15 15),Z286,Z286⟩,⟨Z1500,Z5976,Z1500,Z1500⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6811,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3830,(R Z7503 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u12 Z567 12),(R Z5438 u48 48),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6170,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2782,Z6952,Z2782,Z2782⟩,⟨Z4316,(R Z7608 u104 104),Z4316,Z4316⟩⟩,⟨⟨Z1114,(R (R Z5560 u103 103) u107 107),Z1114,Z1114⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7180 u104 104),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨Z4556,(R (R Z7717 u28 28) u64 64),Z4556,Z4556⟩⟩⟩,⟨⟨⟨Z88,(R Z4836 u8 8),Z88,Z88⟩,⟨Z1380,(R (R Z5745 u32 32) u48 48),Z1380,Z1380⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6684,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3620,(R Z7334 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z332,(R (R Z5250 u15 15) u103 103),Z332,Z332⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6012,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6829 u28 28),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3880,Z7522,Z3880,Z3880⟩⟩,⟨⟨(R Z771 u80 80),Z5464,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1848,Z6222,Z1848,Z1848⟩,⟨(R (R Z2837 u103 103) u127 127),Z6999,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z4370,(R (R Z7636 u28 28) u88 88),Z4370,Z4370⟩⟩,⟨⟨Z1146,(R Z5598 u32 32),Z1146,Z1146⟩,⟨Z2165,(R Z6458 u88 88),Z2165,Z2165⟩,⟨Z3198,(R Z7216 u28 28),Z3198,Z3198⟩,⟨(R Z4624 u103 103),(R Z7743 u104 104),(R Z4624 u103 103),(R Z4624 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4859 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1408,(R (R Z5791 u48 48) u103 103),Z1408,Z1408⟩,⟨(R Z2482 u104 104),Z6759,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3690,Z7360,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5271 u15 15) u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6058 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u116 (R Z2680 u84 84) 116) u124 124),(R Z6848 u104 104),(R (R u116 (R Z2680 u84 84) 116) u124 124),(R (R u116 (R Z2680 u84 84) 116) u124 124)⟩,⟨(R Z4016 u8 8),(R (R Z7545 u64 64) u104 104),(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩,⟨⟨(R Z930 u84 84),(R Z5497 u107 107),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1940,Z6282,Z1940,Z1940⟩,⟨(R u49 Z2895 49),Z7064,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4438 u103 103),(R (R Z7660 u88 88) u104 104),(R Z4438 u103 103),(R Z4438 u103 103)⟩⟩,⟨⟨Z1192,(R (R Z5638 u48 48) u107 107),Z1192,Z1192⟩,⟨Z2199,(R Z6494 u28 28),Z2199,Z2199⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7240 u28 28) u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩,⟨(R (R Z4676 u48 48) u107 107),Z7789,(R (R Z4676 u48 48) u107 107),(R (R Z4676 u48 48) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4778 u8 8) u15 15) u107 107),(R Z7832 u64 64),(R u65 Z23 65)⟩,⟨Z1304,(R Z5685 u103 103),Z1304,Z1304⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6562,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3452,(R (R Z7271 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4896 u8 8) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1487 93),(R Z5841 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2516 113),(R Z6798 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3774,(R Z7490 u28 28),Z3774,Z3774⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5303 u15 15) u48 48),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1759,(R Z6128 u28 28),Z1759,Z1759⟩,⟨Z2769,(R Z6880 u64 64),Z2769,Z2769⟩,⟨(R (R Z4224 u15 15) u103 103),(R (R Z7580 u28 28) u104 104),(R (R Z4224 u15 15) u103 103),(R (R Z4224 u15 15) u103 103)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5543 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1998,(R Z6398 u64 64),Z1998,Z1998⟩,⟨Z2999,(R (R Z7127 u28 28) u64 64),Z2999,Z2999⟩,⟨(R Z4526 u32 32),(R (R Z7696 u28 28) u64 64),(R Z4526 u32 32),(R Z4526 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4819 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1347,(R (R (R Z5726 u32 32) u103 103) u107 107),Z1347,Z1347⟩,⟨(R u109 Z2322 109),(R Z6614 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3545,(R Z7312 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z5230 u15 15) u48 48),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5984 u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2554 113),Z6816,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3860,(R Z7508 u88 88),Z3860,Z3860⟩⟩,⟨⟨(R u12 Z574 12),Z5445,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1818,(R Z6186 u88 88),Z1818,Z1818⟩,⟨Z2786,(R Z6973 u88 88),Z2786,Z2786⟩,⟨Z4334,Z7614,Z4334,Z4334⟩⟩,⟨⟨Z1120,(R Z5566 u107 107),Z1120,Z1120⟩,⟨(R u109 Z2128 109),Z6434,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7185,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨(R Z4592 u103 103),(R Z7727 u28 28),(R Z4592 u103 103),(R Z4592 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4841 u8 8) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1385 u28 28),(R (R Z5762 u103 103) u107 107),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2360 109),(R Z6708 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3639,(R Z7341 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R Z348 u103 103),(R Z5256 u15 15),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1590 93),(R Z6026 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),(R Z6834 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3884,Z7529,Z3884,Z3884⟩⟩,⟨⟨Z776,Z5474,Z776,Z776⟩,⟨Z1859,Z6240,Z1859,Z1859⟩,⟨Z2843,(R Z7011 u104 104),Z2843,Z2843⟩,⟨Z4382,(R (R (R Z7642 u28 28) u64 64) u88 88),Z4382,Z4382⟩⟩,⟨⟨Z1155,(R Z5606 u32 32),Z1155,Z1155⟩,⟨Z2176,(R Z6466 u88 88),Z2176,Z2176⟩,⟨Z3208,Z7223,Z3208,Z3208⟩,⟨(R Z4636 u103 103),Z7749,(R Z4636 u103 103),(R Z4636 u103 103)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4868 u8 8) u103 103),Z139,Z139⟩,⟨Z1412,(R (R Z5802 u48 48) u107 107),Z1412,Z1412⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6763 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3708,Z7366,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5277 u15 15) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6070 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),Z6854,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R (R Z4032 u8 8) u48 48),Z7550,(R (R Z4032 u8 8) u48 48),(R (R Z4032 u8 8) u48 48)⟩⟩,⟨⟨Z934,(R Z5513 u103 103),Z934,Z934⟩,⟨Z1957,(R Z6354 u88 88),Z1957,Z1957⟩,⟨Z2942,Z7085,Z2942,Z2942⟩,⟨(R Z4450 u48 48),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z4450 u48 48),(R Z4450 u48 48)⟩⟩,⟨⟨(R Z1197 u88 88),(R Z5645 u48 48),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2211,(R (R Z6504 u28 28) u104 104),Z2211,Z2211⟩,⟨Z3317,(R Z7245 u28 28),Z3317,Z3317⟩,⟨(R Z4695 u48 48),(R Z7796 u64 64),(R Z4695 u48 48),(R Z4695 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4800 u8 8),(R Z7847 u64 64),(R u65 Z27 65)⟩,⟨(R Z1328 u28 28),(R Z5698 u48 48),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2302 45),(R Z6572 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3488,Z7284,Z3488,Z3488⟩⟩,⟨⟨Z247,(R Z5212 u15 15),Z247,Z247⟩,⟨(R u93 Z1491 93),(R (R Z5855 u48 48) u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),Z6803,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3816,Z7494,Z3816,Z3816⟩⟩,⟨⟨Z555,Z5422,Z555,Z555⟩,⟨Z1763,Z6136,Z1763,Z1763⟩,⟨Z2773,(R Z6916 u64 64),Z2773,Z2773⟩,⟨(R (R Z4232 u15 15) u107 107),(R (R Z7587 u28 28) u64 64),(R (R Z4232 u15 15) u107 107),(R (R Z4232 u15 15) u107 107)⟩⟩,⟨⟨(R u93 Z1082 93),Z5547,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2033,(R Z6406 u28 28),Z2033,Z2033⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7153,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,⟨(R (R Z4531 u32 32) u107 107),(R (R Z7704 u28 28) u64 64),(R (R Z4531 u32 32) u107 107),(R (R Z4531 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4824 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,(R (R Z5732 u32 32) u107 107),Z1354,Z1354⟩,⟨(R u109 Z2326 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3570,Z7318,Z3570,Z3570⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z5239 u15 15) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1528 93),Z5992,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),(R Z6820 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3868,(R Z7512 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z5454 u32 32),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨Z1823,Z6194,Z1823,Z1823⟩,⟨Z2797,(R Z6979 u88 88),Z2797,Z2797⟩,⟨Z4344,Z7627,Z4344,Z4344⟩⟩,⟨⟨Z1131,(R (R Z5572 u48 48) u107 107),Z1131,Z1131⟩,⟨Z2151,Z6442,Z2151,Z2151⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7204 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨(R Z4604 u48 48),(R (R Z7732 u28 28) u64 64),(R Z4604 u48 48),(R Z4604 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4849 u8 8) u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1390,(R Z5769 u48 48),Z1390,Z1390⟩,⟨Z2382,(R Z6740 u104 104),Z2382,Z2382⟩,⟨Z3649,(R (R Z7345 u28 28) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5261 u15 15) u32 32),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1645,Z6036,Z1645,Z1645⟩,⟨(R u113 Z2617 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R (R Z3984 u8 8) u15 15),Z7535,(R (R Z3984 u8 8) u15 15),(R (R Z3984 u8 8) u15 15)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,(R Z6250 u28 28),Z1871,Z1871⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z7030 u64 64),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩,⟨(R Z4392 u103 103),(R Z7648 u88 88),(R Z4392 u103 103),(R Z4392 u103 103)⟩⟩,⟨⟨Z1170,Z5618,Z1170,Z1170⟩,⟨Z2183,(R Z6478 u88 88),Z2183,Z2183⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7229 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨(R Z4652 u107 107),(R Z7762 u64 64),(R Z4652 u107 107),(R Z4652 u107 107)⟩⟩⟩,⟨⟨⟨Z174,(R Z4874 u8 8),Z174,Z174⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5809 u48 48),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2495 49),Z6770,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3718,(R Z7373 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z5285 u15 15) u103 103),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1733,Z6084,Z1733,Z1733⟩,⟨Z2731,(R Z6859 u104 104),Z2731,Z2731⟩,⟨(R Z4194 u15 15),(R Z7565 u64 64),(R Z4194 u15 15),(R Z4194 u15 15)⟩⟩,⟨⟨Z979,(R Z5524 u103 103),Z979,Z979⟩,⟨(R Z1971 u104 104),Z6362,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2959 60),Z7090,(R u60 Z2959 60),(R u60 Z2959 60)⟩,⟨Z4462,(R (R Z7672 u64 64) u88 88),Z4462,Z4462⟩⟩,⟨⟨Z1205,(R (R Z5658 u32 32) u48 48),Z1205,Z1205⟩,⟨Z2215,(R Z6522 u28 28),Z2215,Z2215⟩,⟨Z3337,Z7254,Z3337,Z3337⟩,⟨(R Z4704 u48 48),(R Z7801 u104 104),(R Z4704 u48 48),(R Z4704 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4805 u8 8) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1335,(R Z5710 u32 32),Z1335,Z1335⟩,⟨(R u109 Z2314 109),Z6586,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,(R Z7289 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z276,(R (R Z5217 u15 15) u48 48),Z276,Z276⟩,⟨(R u93 Z1495 93),Z5960,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),(R Z6807 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3824,Z7499,Z3824,Z3824⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5426 u48 48),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1788,Z6154,Z1788,Z1788⟩,⟨Z2777,(R Z6948 u28 28),Z2777,Z2777⟩,⟨(R Z4240 u15 15),Z7603,(R Z4240 u15 15),(R Z4240 u15 15)⟩⟩,⟨⟨Z1096,(R Z5553 u107 107),Z1096,Z1096⟩,⟨(R Z2053 u8 8),Z6414,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z7169 u64 64),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,⟨(R Z4539 u32 32),(R Z7713 u28 28),(R Z4539 u32 32),(R Z4539 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4830 u8 8) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R (R (R Z5738 u32 32) u48 48) u107 107),Z1358,Z1358⟩,⟨(R u45 Z2335 45),Z6676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3589,Z7325,Z3589,Z3589⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R Z5243 u15 15),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u93 Z1535 93),(R Z6000 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2588 49),(R Z6825 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3876,(R Z7517 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5458 u32 32) u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1831,Z6214,Z1831,Z1831⟩,⟨Z2820,(R Z6985 u28 28),Z2820,Z2820⟩,⟨(R Z4352 u48 48),(R Z7632 u64 64),(R Z4352 u48 48),(R Z4352 u48 48)⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5579 u48 48),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2158,(R (R Z6450 u28 28) u88 88),Z2158,Z2158⟩,⟨(R (R Z3181 u61 61) u64 64),Z7212,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩,⟨Z4614,Z7738,Z4614,Z4614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4853 u8 8) u32 32) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1395,(R Z5781 u48 48),Z1395,Z1395⟩,⟨(R u109 Z2412 109),Z6754,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3677,(R Z7350 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5266 u15 15) u32 32),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6050,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R u116 (R Z2676 u84 84) 116) u124 124),Z6843,(R (R u116 (R Z2676 u84 84) 116) u124 124),(R (R u116 (R Z2676 u84 84) 116) u124 124)⟩,⟨(R Z4000 u8 8),(R Z7541 u104 104),(R Z4000 u8 8),(R Z4000 u8 8)⟩⟩,⟨⟨(R u20 Z894 20),(R Z5484 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1920 u103 103),Z6266,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2868,Z7054,Z2868,Z2868⟩,⟨(R Z4404 u48 48),(R Z7655 u88 88),(R Z4404 u48 48),(R Z4404 u48 48)⟩⟩,⟨⟨Z1186,(R Z5628 u103 103),Z1186,Z1186⟩,⟨Z2187,(R Z6486 u88 88),Z2187,Z2187⟩,⟨Z3305,(R Z7235 u88 88),Z3305,Z3305⟩,⟨Z4667,(R Z7773 u104 104),Z4667,Z4667⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4881 u8 8) u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1470 29),(R Z5821 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),Z6775,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3735,Z7381,Z3735,Z3735⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z5290 u15 15) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1737,Z6102,Z1737,Z1737⟩,⟨Z2749,Z6864,Z2749,Z2749⟩,⟨(R Z4207 u15 15),(R (R Z7570 u88 88) u104 104),(R Z4207 u15 15),(R Z4207 u15 15)⟩⟩,⟨⟨(R Z985 u84 84),(R Z5532 u32 32),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1975,Z6376,Z1975,Z1975⟩,⟨Z2982,Z7100,Z2982,Z2982⟩,⟨(R Z4494 u48 48),(R Z7683 u88 88),(R Z4494 u48 48),(R Z4494 u48 48)⟩⟩,⟨⟨Z1254,(R Z5664 u103 103),Z1254,Z1254⟩,⟨(R u12 Z2246 12),Z6536,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z7260,Z3373,Z3373⟩,⟨(R (R Z4769 u8 8) u15 15),(R Z7813 u104 104),(R (R Z4769 u8 8) u15 15),(R (R Z4769 u8 8) u15 15)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28857 ok28857)
