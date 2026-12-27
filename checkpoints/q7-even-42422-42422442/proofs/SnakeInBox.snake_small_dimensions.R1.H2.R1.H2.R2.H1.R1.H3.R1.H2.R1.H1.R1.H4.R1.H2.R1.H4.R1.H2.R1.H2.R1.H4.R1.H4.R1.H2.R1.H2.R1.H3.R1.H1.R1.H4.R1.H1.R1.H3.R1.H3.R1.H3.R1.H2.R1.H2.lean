import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s31248 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080144436) (lf 90117) (lf 90117)) (node (lf 11363716799950764785684) (lf 8265105209906579554348) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16711950553) (lf 738675560972320788) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583272) (lf 1153040261929697302) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155085) (lf 1135043453861691459) (lf 1155085) (lf 1155085)) (node (lf 1400987) (lf 7379562419573154644020) (lf 1400987) (lf 1400987)) (node (lf 15101272273) (lf 127553751547972) (lf 15101272273) (lf 15101272273)) (node (lf 141304358969537) (lf 1099008063799459948) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 118208171532435) (lf 9298059819944828796958) (lf 118208171532435) (lf 118208171532435)) (node (lf 127008023060679) (lf 9371846814931498893376) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 140754334629998) (lf 66527500509225) (lf 66527500509225)) (lf 3424567)) (node (node (lf 15436529798) (lf 1144024264971190312) (lf 15436529798) (lf 15436529798)) (node (lf 1062970472097464460) (lf 9372063005305799114848) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 738668408778031118) (lf 2007157) (lf 2007157)) (lf 3424633))) (node (node (node (lf 873778601320824964) (lf 12885450816) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 9002857884217955877012) (lf 9371756733043346669614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 936833944711200790) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 1044925280483311652) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9961448981879698046982) (lf 1144001175226744862) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16980123837) (lf 117659824472116) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 1130531063107223622) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 1108015258624950340) (lf 3227907) (lf 3227907))) (node (node (lf 153937533648916) (lf 9371909846634584522782) (lf 153937533648916) (lf 153937533648916)) (node (lf 57729259986953) (lf 9298276011418640646208) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 140749837500424) (lf 15772246187) (lf 15772246187)) (lf 3342661)) (node (node (lf 3020201997) (lf 1117015860944044072) (lf 3020201997) (lf 3020201997)) (node (lf 1728659) (lf 1130517864806744072) (lf 1728659) (lf 1728659)) (node (lf 16712114357) (lf 9076861011850404134926) (lf 16712114357) (lf 16712114357)) (lf 774706001822973982))) (node (node (node (lf 11074183301) (lf 963880277192015939) (lf 11074183301) (lf 11074183301)) (node (lf 12819292311) (lf 109962840309806) (lf 12819292311) (lf 12819292311)) (node (lf 16980386013) (lf 1130531060825522212) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 8560262117887677497380) (lf 2089211) (lf 2089211))) (node (node (lf 1712271) (lf 7527055295275178770462) (lf 1712271) (lf 1712271)) (node (lf 12953575599) (lf 7896071254737473241142) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1130534362313244752) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 9076861048134287851600) (lf 3178765) (lf 3178765))) (node (node (lf 14966579343) (lf 1144008871808172072) (lf 14966579343) (lf 14966579343)) (node (lf 119310502125705) (lf 9372081006510169096264) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307497500845) (lf 1153040260990173192) (lf 130307497500845) (lf 130307497500845)) (lf 3490135)) (node (node (lf 7449468943) (lf 9297969755648862617644) (lf 7449468943) (lf 7449468943)) (node (lf 48934106488855) (lf 1130493675819008012) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 891794094777991188) (lf 69826975031351) (lf 69826975031351)) (lf 100059182333987))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (node (lf 516147) (lf 9298122879135705120814) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 129754721378412) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 936857586492899398) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 172037) (lf 9371756724247253647390) (lf 172037) (lf 172037)) (node (lf 565315) (lf 139650191573046) (lf 565315) (lf 565315)) (node (lf 13208400242012188368966) (lf 1062977065811017832) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3440927)) (node (node (lf 99517413499013) (lf 12214255656) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 139654017663150) (lf 8781388846397831544844) (lf 139654017663150) (lf 139654017663150)) (lf 3408231)) (node (node (lf 532521) (lf 109962706092076) (lf 532521) (lf 532521)) (node (lf 1777753) (lf 140754333827084) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 1153011674626949142) (lf 140204310421687) (lf 140204310421687)) (lf 13087637548)))) (node (node (node (node (lf 548875) (lf 1144013269854871604) (lf 548875) (lf 548875)) (node (lf 134702322573477) (lf 9150593961442522431532) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 936833944576983060) (lf 778333) (lf 778333)) (node (lf 141303956300021) (lf 1153052356557783062) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 5167751181) (lf 1144052856904466556) (lf 5167751181) (lf 5167751181)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 130852286480452) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 140753864425588) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118209782210711) (lf 8265060166213724373022) (lf 118209782210711) (lf 118209782210711)) (node (lf 8486466154191170060422) (lf 9150503900445091135552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 828743704423596040) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3350935)) (node (node (lf 57727112224777) (lf 1117004865827602472) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448841) (lf 1130480481410842632) (lf 5436448841) (lf 5436448841)) (node (lf 13724918087124272316468) (lf 8707601871202370748430) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 1008913531800387648) (lf 2483101701) (lf 2483101701)) (node (lf 1396149973036711958) (lf 7896026214343152943150) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 7969885242734605287460) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671480971) (lf 7379472335485979164702) (lf 10671480971) (lf 10671480971)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1153035867104346182) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 9298275992726942973982) (lf 1269899) (lf 1269899)) (node (lf 57730333745221) (lf 123158724870216) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478797) (lf 1044909887320522760) (lf 68726792478797) (lf 68726792478797)) (lf 3260743)) (node (node (lf 130303739125925) (lf 6715398563727063498796) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564352149) (lf 1130531058946473992) (lf 14564352149) (lf 14564352149)) (node (lf 16443547829) (lf 828752501322055700) (lf 16443547829) (lf 16443547829)) (lf 810734798842003486))) (node (node (node (lf 1543577607) (lf 1144024264971190339) (lf 1543577607) (lf 1543577607)) (node (lf 106115288719541) (lf 112161863598126) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1107975678689460260) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 8781695104366632828964) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 114358739894408) (lf 9150368773764572102686) (lf 114358739894408) (lf 114358739894408)) (node (lf 17114325175) (lf 8265042165009354391606) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1130538760359821392) (lf 16443580645) (lf 16443580645)) (node (lf 3211535) (lf 1153049062452035672) (lf 3211535) (lf 3211535))) (node (node (lf 1843359) (lf 1135002771930857512) (lf 1843359) (lf 1843359)) (node (lf 128107132035209) (lf 138552156323916) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 6051171644292049518604) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539291)) (node (node (lf 16040452267) (lf 100067101294636) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415315) (lf 891797947766325260) (lf 135804250415315) (lf 135804250415315)) (node (lf 113038991888536552793096246) (lf 8560181044298291658772) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 112163272884264))) (node (node (node (lf 9740205152082650513412) (lf 16643981379) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564861) (lf 9371954891426951331886) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 138005085356148) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358953183) (lf 972891881070067792) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12147925125) (lf 8264961087021922041886) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 9371909859828724056118) (lf 1630403) (lf 1630403)) (node (lf 1908967) (lf 1099005862830047336) (lf 1908967) (lf 1908967)) (lf 3195173)) (node (node (lf 98967590576260) (lf 12885426216) (lf 98967590576260) (lf 98967590576260)) (node (lf 59928820162573) (lf 136354475212896) (lf 59928820162573) (lf 59928820162573)) (node (lf 909417) (lf 140749837533196) (lf 909417) (lf 909417)) (lf 3342697)) (node (node (lf 92487031301390908245950482) (lf 9371846803936382615596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901719) (lf 101165472792590) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 1062950677196406806) (lf 140204310192311) (lf 140204310192311)) (lf 819750793317302307)))) (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (node (lf 134702591025317) (lf 9372062976718496792620) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1044920335634071572) (lf 1827037) (lf 1827037)) (node (lf 141303956299993) (lf 936849888569327652) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 112711552835723) (lf 819741997224230942) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389140541) (lf 7896107282434980642868) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 17181139012) (lf 942183) (lf 942183)) (node (lf 9482770506747171569856) (lf 1044943972181000260) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 963870386419851410) (lf 117658348077086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 48933166964805) (lf 123158187999296) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 828752500516749320) (lf 136355080093896) (lf 136355080093896)) (lf 3473729)) (node (node (lf 90068884478223274941366282) (lf 15033172008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556937) (lf 738675560167014408) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549875) (lf 1153011674090078222) (lf 16980549875) (lf 16980549875)) (lf 3506557))) (node (node (node (lf 4630618117) (lf 1144019866924638272) (lf 4630618117) (lf 4630618117)) (node (lf 1396180759832092694) (lf 9371765740242601426990) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6510321741) (lf 138001058660388) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360888) (lf 1153030367264423972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745353871) (lf 8264916051025648255006) (lf 11745353871) (lf 11745353871)) (node (lf 8523358271) (lf 9371909858729212428340) (lf 8523358271) (lf 8523358271)) (node (lf 1089999768121016514) (lf 140754334302278) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3514795) (lf 9076861042636729712710) (lf 3514795) (lf 3514795))) (node (node (lf 156136825651212) (lf 819749693805658152) (lf 156136825651212) (lf 156136825651212)) (node (lf 48933703852041) (lf 9150548940839411433544) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429645) (lf 8560181037701221892104) (lf 68726792429645) (lf 68726792429645)) (lf 3391821)) (node (node (lf 846771849111306380) (lf 9371729710346070769708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134155184308434) (lf 1098963530357309448) (lf 134155184308434) (lf 134155184308434)) (node (lf 69827109511271) (lf 8560027921910960783380) (lf 69827109511271) (lf 69827109511271)) (lf 13087522846))) (node (node (node (lf 4764917767) (lf 963882476215304259) (lf 4764917767) (lf 4764917767)) (node (lf 105565532897460) (lf 9298077843139431333934) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523604055) (lf 108864000450630) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 1153052357497307172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659219) (lf 7084360459103108497438) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1130531064315183192) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 9076861061328427384936) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 12080021544) (lf 352291) (lf 352291)) (node (lf 1044949476249747592) (lf 9298122895628379537484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 3154485289) (lf 9371765739143089799212) (lf 3154485289) (lf 3154485289)) (node (lf 135804116164759) (lf 1044920335097200652) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538391) (lf 1153049057888632852) (lf 136905775538391) (lf 136905775538391)) (lf 123158389325864))) (node (node (node (lf 1006739467) (lf 17046683715) (lf 1006739467) (lf 1006739467)) (node (lf 2056381) (lf 7084369478396991160372) (lf 2056381) (lf 2056381)) (node (lf 15101321433) (lf 17181925560) (lf 15101321433) (lf 15101321433)) (node (lf 9445881521099734106302) (lf 140751448506448) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5838659603) (lf 7527136360068471586846) (lf 5838659603) (lf 5838659603)) (node (lf 97926681079912863791333380) (lf 9298276005921082507318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1130534364192292972) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 1026919682631049348) (lf 1135012667535654952) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 100344827939109294114947084) (lf 139654620758136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893009) (lf 1153035863212032012) (lf 893009) (lf 893009)) (lf 3482023)) (node (node (lf 12282388627) (lf 9150503889449974857772) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 972862741193359374) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968232630) (lf 936831191234412566) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1135014320159031342)))) (node (node (node (node (lf 1597575) (lf 1144021519950659638) (lf 1597575) (lf 1597575)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 136905775325369) (lf 140749837729828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552835717) (lf 10603528222) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107757) (lf 8265060178308352278580) (lf 8389107757) (lf 8389107757)) (node (lf 942115) (lf 1130517868967493702) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 140751447654468) (lf 3162371) (lf 3162371))) (node (node (lf 5972877333) (lf 139648580960286) (lf 5972877333) (lf 5972877333)) (node (lf 57729796874311) (lf 9150548936441364922432) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 936849886690279432) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 11745452171) (lf 1008923970718318632) (lf 11745452171) (lf 11745452171)) (node (lf 123159329734856) (lf 137997836648456) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980582645) (lf 1153035863346249742) (lf 16980582645) (lf 16980582645)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 13422362659) (lf 10000343173) (lf 10000343173)) (node (lf 16577405111) (lf 8265006131814288850990) (lf 16577405111) (lf 16577405111)) (node (lf 761933) (lf 936838892849070116) (lf 761933) (lf 761933)) (node (lf 9445854496202495295672) (lf 8781587017975575740452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1171597) (lf 6641611579735509680158) (lf 1171597) (lf 1171597)) (node (lf 4228243487) (lf 9298276004821570879540) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 1130531063778312272) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 8707908152260916215888) (lf 3211529) (lf 3211529))) (node (node (lf 1288081174635470870) (lf 11543085096) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 119311039013063) (lf 9298167929425630068808) (lf 119311039013063) (lf 119311039013063)) (node (lf 139104127639725) (lf 8560226073697495678984) (lf 139104127639725) (lf 139104127639725)) (lf 3178833)) (node (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134155184259220) (lf 698136016963354636) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440148023) (lf 1062950677062189076) (lf 66528440148023) (lf 66528440148023)) (lf 1144001175226966046))) (node (node (node (lf 13355786375) (lf 1135019269370642508) (lf 13355786375) (lf 13355786375)) (node (lf 136352328261812) (lf 136351119769646) (lf 136352328261812) (lf 136352328261812)) (node (lf 17114603743) (lf 118759605100632) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345000124) (lf 118759604551748) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 7896017198347805163550) (lf 14161207443) (lf 14161207443)) (node (lf 141300197728441) (lf 117659958689846) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 1130537661385048152) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 88255274414894044227608610) (lf 1135006070465789992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15772262603) (lf 9371954907919625748556) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 7305649320498383061004) (lf 140203773452463) (lf 140203773452463)) (lf 3539297)) (node (node (lf 532527) (lf 9150449846254446313516) (lf 532527) (lf 532527)) (node (lf 9076798002144061571222) (lf 1071941932861472780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672183) (lf 7305649325995941199894) (lf 140204444672183) (lf 140204444672183)) (lf 878307491996762156))) (node (node (node (lf 11476787339) (lf 1135024762163740739) (lf 11476787339) (lf 11476787339)) (node (lf 2056383) (lf 8264961099116549947444) (lf 2056383) (lf 2056383)) (node (lf 15101305049) (lf 114357464334404) (lf 15101305049) (lf 15101305049)) (node (lf 141304359002361) (lf 1062977067757174888) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 5838921751) (lf 109961766567966) (lf 5838921751) (lf 5838921751)) (node (lf 12027664485213765386246) (lf 109964048269376) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500754985) (lf 140754334613612) (lf 66527500754985) (lf 66527500754985)) (lf 3391797)) (node (node (lf 15503646855) (lf 963880277192015912) (lf 15503646855) (lf 15503646855)) (node (lf 1062970472298815690) (lf 9371954913417183887446) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7986913395) (lf 1153051256375050252) (lf 7986913395) (lf 7986913395)) (lf 3162487)) (node (node (lf 64324987412501) (lf 123156845821996) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622509769) (lf 1071941932995690510) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 8560181045397803286550) (lf 2039929) (lf 2039929)) (lf 900827139937992756))))) (node (node (node (node (node (lf 155653) (lf 13087703092) (lf 155653) (lf 155653)) (node (lf 101716973740197) (lf 9150548925446248644652) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885001) (lf 138001058529300) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988264583256) (lf 1153049058022850582) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5167489035) (lf 1135043458626453624) (lf 5167489035) (lf 5167489035)) (node (lf 2056363) (lf 7527136372163099492404) (lf 2056363) (lf 2056363)) (node (lf 17248821465) (lf 138004279394372) (lf 17248821465) (lf 17248821465)) (node (lf 141304358772929) (lf 1108015263054217324) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118209782145171) (lf 9371846796239801221150) (lf 118209782145171) (lf 118209782145171)) (node (lf 1035945575462789314) (lf 112163071557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108807751456828358694338600) (lf 140754334679156) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359035)) (node (node (lf 126456052433030) (lf 13690830888) (lf 126456052433030) (lf 126456052433030)) (node (lf 1062970472298815628) (lf 9372081019704308629600) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727597867123) (lf 7305649321597894688782) (lf 68727597867123) (lf 68727597867123)) (lf 3449251))) (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424645268) (lf 7379517380278345973806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 1044920335768289302) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 1107975676206022692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1215988393071165446) (lf 6420241643651337650206) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1062958374113345606) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 140753326932036) (lf 3293443) (lf 3293443))) (node (node (lf 153937533648904) (lf 9150593953745941037086) (lf 153937533648904) (lf 153937533648904)) (node (lf 48933703852101) (lf 9372062987713613070400) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 891787497708224520) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439)) (node (node (lf 7315234853) (lf 1135030259721961512) (lf 7315234853) (lf 7315234853)) (node (lf 16309215443) (lf 972862740790706184) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 6051207677487115059220) (lf 16980549861) (lf 16980549861)) (lf 878296495940796446))) (node (node (node (lf 738671712145571973) (lf 1117002671837872200) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 16577454263) (lf 7896107279136445759534) (lf 16577454263) (lf 16577454263)) (node (lf 1810637) (lf 1062939682415673380) (lf 1810637) (lf 1810637)) (node (lf 2056435) (lf 8781623046772594769956) (lf 2056435) (lf 2056435))) (node (node (lf 1155209) (lf 95668115193886) (lf 1155209) (lf 1155209)) (node (lf 17114341567) (lf 8265006136212335362102) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 1098992668690514000) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 1153051260938453072) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 11677319208) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147913) (lf 117661435084876) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 8707908112678497615880) (lf 139104127393965) (lf 139104127393965)) (lf 3359067)) (node (node (lf 61026049810447) (lf 9371756731943835041836) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 101165472776204) (lf 65426780905495) (lf 65426780905495)) (node (lf 65427854778423) (lf 936830091722784788) (lf 65427854778423) (lf 65427854778423)) (lf 109955994943523))) (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (node (lf 1007679) (lf 9371909855430677545006) (lf 1007679) (lf 1007679)) (node (lf 53332690018385) (lf 138004548485228) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902398014) (lf 972886383511928902) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 434197) (lf 7379517371482252951582) (lf 434197) (lf 434197)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 125906229502117) (lf 1008906378532012072) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710733) (lf 136353804124246) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017630382) (lf 9002749775282748817420) (lf 139654017630382) (lf 139654017630382)) (lf 3178857)) (node (node (lf 1369129474180087848) (lf 7896107278036934131756) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53332287348809) (lf 698139315632504846) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 936849887629803542) (lf 135805995245751) (lf 135805995245751)) (lf 1135014320024813612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519816441908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103916265447589) (lf 9298167914032467279916) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 1130517865612050452) (lf 761939) (lf 761939)) (node (lf 136905775554793) (lf 1153056754604359702) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9887797121270128132100) (lf 774706000279437342) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575925) (lf 9371810779537410097204) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 138004682096708) (lf 942181) (lf 942181)) (node (lf 141303956119745) (lf 140753998643318) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 118209782145159) (lf 9150503881753393463326) (lf 118209782145159) (lf 118209782145159)) (node (lf 1035945575395639430) (lf 9298077853035035983936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 1153002877594271752) (lf 136355080093924) (lf 136355080093924)) (lf 3375425)) (node (node (lf 7046766601) (lf 1135019264605519912) (lf 7046766601) (lf 7046766601)) (node (lf 6510223437) (lf 698136016694919176) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028083) (lf 8781388847497343172622) (lf 139104933028083) (lf 139104933028083)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 1116998268757762112) (lf 4630585349) (lf 4630585349)) (node (lf 1396180759832092722) (lf 8264961095818015064110) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1663131) (lf 140747891458070) (lf 1663131) (lf 1663131)) (node (lf 141303956054201) (lf 8560181053094384680996) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11745222795) (lf 7527046288075924013086) (lf 11745222795) (lf 11745222795)) (node (lf 4362592311) (lf 8265105214304626065460) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1098987171132375110) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 8560262136579375169606) (lf 3416479) (lf 3416479))) (node (node (lf 156134677839884) (lf 9372062969021915398174) (lf 156134677839884) (lf 156134677839884)) (node (lf 48933166948361) (lf 136352864600136) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501005) (lf 140746615717896) (lf 8389501005) (lf 8389501005)) (lf 3293511)) (node (node (lf 103915460010125) (lf 7084333445201925619756) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482329) (lf 1062934733338279944) (lf 16443482329) (lf 16443482329)) (node (lf 9298276040563618513076) (lf 738671707312914452) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 900806791725080606))) (node (node (node (lf 4764803079) (lf 1144024269602144328) (lf 4764803079) (lf 4764803079)) (node (lf 136901614297269) (lf 7896125293534955274286) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338135) (lf 140748495478820) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 1153049058962374692) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1204243) (lf 9297942726354516951070) (lf 1204243) (lf 1204243)) (node (lf 12819226783) (lf 9371846809433940754486) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 140751448268880) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 9076861052532334362712) (lf 3244303) (lf 3244303))) (node (node (lf 1843393) (lf 1144009971319816232) (lf 1843393) (lf 1843393)) (node (lf 128107668906121) (lf 139651667968076) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413930401964) (lf 1152999579327774732) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3318163)) (node (node (lf 16040583343) (lf 7896026213243641315372) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 1130512367516958732) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213253971785714155574) (lf 8560226080294565445652) (lf 113039213253971785714155574) (lf 113039213253971785714155574)) (lf 327715))) (node (node (node (lf 13490004103) (lf 16644595832) (lf 13490004103) (lf 13490004103)) (node (lf 1548467) (lf 9298276001523035996206) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 135252279517302) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887647) (lf 1044949475108126800) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 98966046916740) (lf 9150404802561591132190) (lf 98966046916740) (lf 98966046916740)) (node (lf 1663171) (lf 9150593966940080570422) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1108013062084804712) (lf 16577847527) (lf 16577847527)) (lf 3227941)) (node (node (lf 125356406571173) (lf 963875879145439272) (lf 125356406571173) (lf 125356406571173)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 909393) (lf 140746884153356) (lf 909393) (lf 909393)) (lf 3285391)) (node (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 85221681168398) (lf 66526963769417) (lf 66526963769417)) (node (lf 135805189939383) (lf 1107986673470193686) (lf 135805189939383) (lf 135805189939383)) (lf 878307492130979886)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 1062934734143586324) (lf 1810643) (lf 1810643)) (node (lf 141303956299961) (lf 972878685588357156) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11610988677) (lf 864777994169024542) (lf 11610988677) (lf 11610988677)) (node (lf 499765) (lf 8265042163909842763828) (lf 499765) (lf 499765)) (node (lf 843843) (lf 17180876868) (lf 843843) (lf 843843)) (node (lf 1157564759124213952) (lf 140750776483908) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 963870385950048390) (lf 123155906297886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 136352327729216) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080077512) (lf 7674584199774221926408) (lf 136355080077512) (lf 136355080077512)) (lf 3506497)) (node (node (lf 11745468587) (lf 16643981352) (lf 11745468587) (lf 11745468587)) (node (lf 14027432137) (lf 101165472743432) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 140749837549582) (lf 139104664576181) (lf 139104664576181)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 1144021520621748288) (lf 4630683653) (lf 4630683653)) (node (lf 12416639155) (lf 7527136368864564609070) (lf 12416639155) (lf 12416639155)) (node (lf 8389402717) (lf 90170355908644) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812229816) (lf 7969930278730879074340) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 96217938911371) (lf 9150359766565317345310) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228309039) (lf 9150593965840568942644) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 972891879123910736) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 864785690750451752) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 9298122893429356281928) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 8707754990291166740488) (lf 68726792429613) (lf 68726792429613)) (lf 3457357)) (node (node (lf 1062952877763674276) (lf 6715425585324827770924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 120960776290452) (lf 1107970729612066824) (lf 120960776290452) (lf 120960776290452)) (node (lf 69827109511255) (lf 891813891221798932) (lf 69827109511255) (lf 69827109511255)) (lf 1116979577060089886))) (node (node (node (lf 9597689991) (lf 963882483530252364) (lf 9597689991) (lf 9597689991)) (node (lf 1116998273120780468) (lf 9371864819434403758126) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6376054815) (lf 138001998348358) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653501) (lf 1153056755543883812) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013707411) (lf 7379508364282998194206) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028284) (lf 9150503894947532996662) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 1062968269717995608) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 9076870070726705397868) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 963869282075574312) (lf 417827) (lf 417827)) (node (lf 1044953874296258696) (lf 9371909871923351961676) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523735087) (lf 1153003977374351372) (lf 8523735087) (lf 8523735087)) (lf 3473761)) (node (node (lf 385069) (lf 7527136367765052981292) (lf 385069) (lf 385069)) (node (lf 135804116066455) (lf 1130531059214909452) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 9076861015148939018260) (lf 136905775538359) (lf 136905775538359)) (lf 138551552344104))) (node (node (node (lf 2885787659) (lf 17047249022) (lf 2885787659) (lf 2885787659)) (node (lf 1564851) (lf 7527091336166825705524) (lf 1564851) (lf 1564851)) (node (lf 15101321425) (lf 108862053597252) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099733975230) (lf 1044953873154637912) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2080563207) (lf 105563719991326) (lf 2080563207) (lf 2080563207)) (node (lf 11953940559313576148996) (lf 9372062982216054931510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023655) (lf 1130537662727225452) (lf 2023655) (lf 2023655)) (lf 3211569)) (node (node (lf 12282355847) (lf 1144019866924613672) (lf 12282355847) (lf 12282355847)) (node (lf 130306155323595) (lf 139654889193596) (lf 130306155323595) (lf 130306155323595)) (node (lf 860241) (lf 1153040261258608652) (lf 860241) (lf 860241)) (lf 3178869)) (node (node (lf 16308953267) (lf 9298077842039919706156) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 1044920335231418382) (lf 15101272279) (lf 15101272279)) (node (lf 9150697582724241866934) (lf 1044917583901917206) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1144009971319816227)))) (node (node (node (node (lf 1204363) (lf 918839882200645667) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759972) (lf 7896017207143898185774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 101165472858134) (lf 1827027) (lf 1827027)) (node (lf 141303956283625) (lf 891802890871013412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 918828891447050372) (lf 1008893184392364062) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1024061) (lf 9150503893848021368884) (lf 1024061) (lf 1024061)) (node (lf 106994141370981130044981282) (lf 972886381565771846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 1044953867785797700) (lf 3187075) (lf 3187075))) (node (node (lf 5972877321) (lf 8265105202209998159902) (lf 5972877321) (lf 5972877321)) (node (lf 44535120453641) (lf 9298122889031309770816) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 972878683709308936) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 15772016811) (lf 1117010363385823272) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 891797947497889800) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 9076770939857856561166) (lf 139104933028021) (lf 139104933028021)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669463) (lf 9298023799943902789678) (lf 135802102669463) (lf 135802102669463)) (node (lf 1024093) (lf 1130517866685792292) (lf 1024093) (lf 1024093)) (node (lf 1024123) (lf 9002947946860493013028) (lf 1024123) (lf 1024123))) (node (node (lf 14026924173) (lf 6715398556030482104350) (lf 14026924173) (lf 14026924173)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1062963871671484496) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 8781695128555888640080) (lf 3227913) (lf 3227913))) (node (node (lf 1288081174635470862) (lf 963864884028997672) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 128107132035271) (lf 9371954905720602493000) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 1153035862943596552) (lf 130307900154029) (lf 130307900154029)) (lf 3342673)) (node (node (lf 1062952877763625100) (lf 7896017206044386557996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184308372) (lf 698139315498287116) (lf 134155184308372) (lf 134155184308372)) (node (lf 69826975260759) (lf 1071957876316946452) (lf 69826975260759) (lf 69826975260759)) (lf 1144021518340046878))) (node (node (node (lf 1171591) (lf 1144026463994478659) (lf 1171591) (lf 1171591)) (node (lf 516157) (lf 138550143057966) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 138003206307928) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513899808129212) (lf 127555697705028) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7748434236364146507923) (lf 8264952079822667284510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559293) (lf 123157516910646) (lf 17248559293) (lf 17248559293)) (node (lf 7986864231) (lf 1130538760896692312) (lf 7986864231) (lf 7986864231)) (lf 3522845)) (node (node (lf 88255274378863047984037892) (lf 1144013269854748712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 9298276018015710412876) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663206) (lf 7674584201973245181964) (lf 139654017663206) (lf 139654017663206)) (lf 3162467)) (node (node (lf 4362444841) (lf 9298023798844391161900) (lf 4362444841) (lf 4362444841)) (node (lf 9076770979996205891734) (lf 1098963530625744908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775440055) (lf 7674584207470803320854) (lf 136905775440055) (lf 136905775440055)) (lf 918841537910636588))) (node (node (node (lf 13624270987) (lf 1135024766928781398) (lf 13624270987) (lf 13624270987)) (node (lf 1466539) (lf 9150404814656219037748) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 138002668585028) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002337) (lf 1071984267011932264) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 47830836371475) (lf 7896107270340352737310) (lf 47830836371475) (lf 47830836371475)) (node (lf 12027736542807803314182) (lf 7896107289032050409536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032777) (lf 1099009161364930670) (lf 8121032777) (lf 8121032777)) (lf 3424565)) (node (node (lf 12215238790) (lf 1008916274136809512) (lf 12215238790) (lf 12215238790)) (node (lf 990906280989769868) (lf 9298276023513268551766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577896691) (lf 6051207674188580175886) (lf 16577896691) (lf 16577896691)) (lf 3252619)) (node (node (lf 64324987297813) (lf 136350985551916) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930391) (lf 1130534357884059662) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 1153030366324899862) (lf 66528440393833) (lf 66528440393833)) (lf 918833285130903604))))) (node (node (node (node (node (lf 90119) (lf 963869282075697204) (lf 90119) (lf 90119)) (node (lf 101716973740181) (lf 9298122878036193493036) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930377) (lf 85222083821588) (lf 136904298930377) (lf 136904298930377)) (node (lf 1693419988264484952) (lf 9076861016248450646038) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3020005381) (lf 1144050653250650179) (lf 3020005381) (lf 3020005381)) (node (lf 2056347) (lf 105565196386356) (lf 2056347) (lf 2056347)) (node (lf 17248821457) (lf 129752774836292) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751841) (lf 140753327554668) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 100615985488007) (lf 112160789856286) (lf 100615985488007) (lf 100615985488007)) (node (lf 963880284776317062) (lf 7896125303430559924288) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 140754334695542) (lf 136904835915977) (lf 136904835915977)) (lf 3391803)) (node (node (lf 2751766537) (lf 963882476215304232) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 9372081032898448162936) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 7674584203072756809742) (lf 68727329415221) (lf 68727329415221)) (lf 3187075))) (node (node (node (lf 872488965) (lf 963875879145463872) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 7527091332868290822190) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 1062934734277804054) (lf 2056403) (lf 2056403)) (node (lf 136905641107641) (lf 140748494766116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1215997189164187654) (lf 6641602572536254922782) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980091061) (lf 136351522422836) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1130533262130511942) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 9298167906335885885470) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 9372081002112122585152) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 936823494653018120) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 7315234829) (lf 1144037459110920232) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 1130522262853320712) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 828744804740546580) (lf 139104664461493) (lf 139104664461493)) (lf 783713201077731358))) (node (node (node (lf 1105927) (lf 1135017065582231619) (lf 1105927) (lf 1105927)) (node (lf 16577388695) (lf 9150485876150976970798) (lf 16577388695) (lf 16577388695)) (node (lf 2072797) (lf 1130533259848810532) (lf 2072797) (lf 2072797)) (node (lf 2056427) (lf 9076770951952484466724) (lf 2056427) (lf 2056427))) (node (node (lf 1712269) (lf 7895990176750040891422) (lf 1712269) (lf 1712269)) (node (lf 12819292335) (lf 109963377180726) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 1130537660848177232) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 1153052360450097232) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140077751713934) (lf 963865983540641832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107668971721) (lf 123158993305676) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930598604) (lf 1153049057083326472) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391835)) (node (node (lf 61027123585039) (lf 7084369473998944649260) (lf 61027123585039) (lf 61027123585039)) (node (lf 103366625961301253300994070) (lf 138001058463756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113039213253971786519593046) (lf 1044916484390289428) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 109964249595944))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (node (lf 417835) (lf 9150593962542034059310) (lf 417835) (lf 417835)) (node (lf 12986944728738600517712) (lf 130854233006190) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 1044943977549987910) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3556941829) (lf 7527091324072197799966) (lf 3556941829) (lf 3556941829)) (node (lf 614467) (lf 9150548930943806783542) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1071984265065775208) (lf 16577798375) (lf 16577798375)) (lf 3522847)) (node (node (lf 125905692565637) (lf 1135007169977434152) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162629) (lf 138552827412566) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976913) (lf 9076536751577721241612) (lf 7449976913) (lf 7449976913)) (lf 3211625)) (node (node (lf 1466419) (lf 8265042159511796252716) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 698140415144149006) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 972878684648833046) (lf 140204310323415) (lf 140204310323415)) (lf 1144008871808360492)))) (node (node (node (node (lf 1106053) (lf 878307492667850806) (lf 1106053) (lf 1106053)) (node (lf 103916265447573) (lf 9371954890327439704108) (lf 103916265447573) (lf 103916265447573)) (node (lf 778315) (lf 972862741596012564) (lf 778315) (lf 778315)) (node (lf 136905775554745) (lf 101166076166180) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11610988683) (lf 783713199668396062) (lf 11610988683) (lf 11610988683)) (node (lf 4362575917) (lf 7527172400960118521908) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 134150821412932) (lf 827459) (lf 827459)) (node (lf 1157564759124410592) (lf 936857579513495620) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 819742003734659206) (lf 9298077834343338311710) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1646665) (lf 9371864829330008408128) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 828744803935240200) (lf 128108541542600) (lf 128108541542600)) (lf 3408193)) (node (node (lf 1400875) (lf 1144026463994478632) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 698139315229851656) (lf 6510223433) (lf 6510223433)) (node (lf 16712114419) (lf 9002749776382260445198) (lf 16712114419) (lf 16712114419)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 1135012667535679552) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578646) (lf 9150404811357684154414) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956932425629850) (lf 140754333909014) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 8707755005684329529380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671480967) (lf 94568603549726) (lf 10671480967) (lf 10671480967)) (node (lf 4362592303) (lf 9150548929844295155764) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1107994370387132486) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 1153040265150922822) (lf 3449251) (lf 3449251))) (node (node (lf 156136825323532) (lf 9372080983420424912926) (lf 156136825323532) (lf 156136825323532)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 7674737322161552801800) (lf 8389500973) (lf 8389500973)) (lf 3424585)) (node (node (lf 130304812884133) (lf 95669054717996) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832836757) (lf 1130533257969762312) (lf 14832836757) (lf 14832836757)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543)) (lf 918821190502998046))) (node (node (node (lf 1543626759) (lf 13690830915) (lf 1543626759) (lf 1543626759)) (node (lf 136902151184567) (lf 8265060175009817395246) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523620447) (lf 140754334023716) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 9076861023945032040484) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1543675923) (lf 9371729702649489375262) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 112162400469046) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 140754334384208) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 1153051261475323992) (lf 3408153) (lf 3408153))) (node (node (lf 15033958558) (lf 864790088797028392) (lf 15033958558) (lf 15033958558)) (node (lf 1044953874766045382) (lf 8265105227498765598796) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9298226494919463764140) (lf 6051198665889813790732) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375457)) (node (node (lf 16040452239) (lf 8264961094718503436332) (lf 16040452239) (lf 16040452239)) (node (lf 119311441649815) (lf 936833944040112140) (lf 119311441649815) (lf 119311441649815)) (node (lf 113039213249465437307715638) (lf 1153035863748902932) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 1597480))) (node (node (node (lf 13490004101) (lf 16912449603) (lf 13490004101) (lf 13490004101)) (node (lf 1548459) (lf 9372062977818008420398) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 138005219573878) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358887615) (lf 1062963873617641552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1237015) (lf 9297978755151535980574) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 9298167919530025418806) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 140754334580840) (lf 16040911047) (lf 16040911047)) (lf 3309861)) (node (node (lf 125355869642884) (lf 1008911876090232872) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947140) (lf 139653010145376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315726417) (lf 1153030365653811212) (lf 7315726417) (lf 7315726417)) (lf 3408241)) (node (node (lf 12148170899) (lf 7896125292435443646508) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 891797947900542990) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363734) (lf 140749837615126) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 13087653934)))) (node (node (node (node (lf 1138823) (lf 1135007169977540662) (lf 1138823) (lf 1138823)) (node (lf 103915996881045) (lf 7084360467899201519662) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 136905775456473) (lf 1044936279626416164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13758472325) (lf 900806791724859422) (lf 13758472325) (lf 13758472325)) (node (lf 8389107765) (lf 112162266251316) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 17181925444) (lf 843811) (lf 843811)) (node (lf 1157564758855778496) (lf 972891874627551300) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 963870386419851398) (lf 136350046027806) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 40136939708425) (lf 138551351017536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1153011673687425032) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 11611234443) (lf 16912449576) (lf 11611234443) (lf 11611234443)) (node (lf 15101206733) (lf 138001058430984) (lf 15101206733) (lf 15101206733)) (node (lf 16443662517) (lf 140747018371086) (lf 16443662517) (lf 16443662517)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 918844280247222339) (lf 4630814725) (lf 4630814725)) (node (lf 12819308727) (lf 105564793733166) (lf 12819308727) (lf 12819308727)) (node (lf 794717) (lf 891802896575283236) (lf 794717) (lf 794717)) (node (lf 9187586568371679461560) (lf 8560226089090658467876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 96217938911367) (lf 9297933719155262193694) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228309023) (lf 9298167918430513791028) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 1130522267685158992) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 8781623070961850581072) (lf 3383707) (lf 3383707))) (node (node (lf 1288063580368977934) (lf 900814488306286632) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 57730333745161) (lf 9371909869724328706120) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 1153030365385375752) (lf 68726792233005) (lf 68726792233005)) (lf 3490125)) (node (node (lf 1062944631225090188) (lf 7084360466799689891884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854691476) (lf 140747891343368) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69827109511223) (lf 936849887495585812) (lf 69827109511223) (lf 69827109511223)) (lf 1134993975838007326))) (node (node (node (lf 10134560903) (lf 1008918479804039244) (lf 10134560903) (lf 10134560903)) (node (lf 136351858475188) (lf 117659421818926) (lf 136351858475188) (lf 136351858475188)) (node (lf 8523603999) (lf 114361558589520) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 108863999754308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 7527082316872943042590) (lf 14161191059) (lf 14161191059)) (node (lf 17248559295) (lf 9298077847537477845046) (lf 17248559295) (lf 17248559295)) (node (lf 7449944167) (lf 1071975468972752984) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 9076897092324469669996) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 1008905279020367912) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 9150593979034708475980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438324271) (lf 828752500785184780) (lf 69826438324271) (lf 69826438324271)) (lf 3490145)) (node (node (lf 4362461225) (lf 105564659515436) (lf 4362461225) (lf 4362461225)) (node (lf 9076798002144061571270) (lf 1062934733606715404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672231) (lf 828752501456273430) (lf 140204444672231) (lf 140204444672231)) (lf 878300894926897196))) (node (node (node (lf 9597722763) (lf 1117010363385823299) (lf 9597722763) (lf 9597722763)) (node (lf 1564843) (lf 100067638165556) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 138001997414468) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099197104318) (lf 1071975470918910040) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3691241495) (lf 8265006123018195828766) (lf 3691241495) (lf 3691241495)) (node (lf 11953940561512599404548) (lf 9372080996614564446262) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892551) (lf 1108015261108060268) (lf 1892551) (lf 1892551)) (lf 3244337)) (node (node (lf 15503646895) (lf 918844280247222312) (lf 15503646895) (lf 15503646895)) (node (lf 130305886871693) (lf 9150593984532266614870) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479568) (lf 1153049057351761932) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3228021)) (node (node (lf 1089971177462849682) (lf 9371864818334892130348) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564384969) (lf 1130531059349127182) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957162926262) (lf 140747555242006) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1144021519413788718)))) (node (node (node (node (lf 1597579) (lf 918839882200670272) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424759956) (lf 8264952088618760306734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 85222218039318) (lf 1827019) (lf 1827019)) (node (lf 141303956283609) (lf 936838887815807012) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1171471) (lf 1116979577059868702) (lf 1171471) (lf 1171471)) (node (lf 12953559221) (lf 9298077846437966217268) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1130522267014070342) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 140751984590916) (lf 3195139) (lf 3195139))) (node (node (lf 5972860937) (lf 9150548917749667250206) (lf 5972860937) (lf 5972860937)) (node (lf 57730333745223) (lf 9371909865326282195008) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 1044936277747367944) (lf 16040943819) (lf 16040943819)) (lf 3227973)) (node (node (lf 1053937981860438154) (lf 1135024762163740712) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1761491) (lf 1130512367248523272) (lf 1761491) (lf 1761491)) (node (lf 16712114405) (lf 1153040261392826382) (lf 16712114405) (lf 16712114405)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (node (lf 12282388631) (lf 9371810776238875213870) (lf 12282388631) (lf 12282388631)) (node (lf 1843421) (lf 972867689868099620) (lf 1843421) (lf 1843421)) (node (lf 1040507) (lf 9076734923155465437220) (lf 1040507) (lf 1040507))) (node (node (lf 1171593) (lf 7084333437505344225310) (lf 1171593) (lf 1171593)) (node (lf 8523341855) (lf 7527136373262611120182) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1130533262801600592) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 1153049061915164752) (lf 3293449) (lf 3293449))) (node (node (lf 10671546511) (lf 1008900880973791272) (lf 10671546511) (lf 10671546511)) (node (lf 114912455614601) (lf 9298276015816687157320) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 8560262102494514708488) (lf 139104127590605) (lf 139104127590605)) (lf 3359063)) (node (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 698140415009931276) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 1107986673335975956) (lf 65428660084791) (lf 65428660084791)) (lf 107213926793256))) (node (node (node (lf 13355835527) (lf 1144026468625399884) (lf 13355835527) (lf 13355835527)) (node (lf 499763) (lf 139649654702126) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 127555698122856) (lf 14967038111) (lf 14967038111)) (node (lf 9335178535360133824700) (lf 129754720993348) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 9150395795362336374814) (lf 1220629) (lf 1220629)) (node (lf 17248559289) (lf 136351656640566) (lf 17248559289) (lf 17248559289)) (node (lf 7449927751) (lf 140751985139800) (lf 7449927751) (lf 7449927751)) (lf 3359007)) (node (node (lf 88255274414891845003001860) (lf 900819985864507432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772246155) (lf 9372062994310682837068) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 7969732107153134878732) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3260771)) (node (node (lf 368681) (lf 9371810775139363586092) (lf 368681) (lf 368681)) (node (lf 9076798002144061472918) (lf 1130537656284774412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775308983) (lf 8560027923010472411158) (lf 136905775308983) (lf 136905775308983)) (lf 11543085091))) (node (node (node (lf 13624500363) (lf 1144031961552699459) (lf 13624500363) (lf 13624500363)) (node (lf 1466523) (lf 9297978767246163886132) (lf 1466523) (lf 1466523)) (node (lf 17248821469) (lf 118757658394692) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 140753059119208) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 47832447049751) (lf 8265042151815214858270) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032745) (lf 1108016360619688046) (lf 8121032745) (lf 8121032745)) (lf 3359031)) (node (node (lf 15436529838) (lf 1117002666804314152) (lf 15436529838) (lf 15436529838)) (node (lf 1062963875027697804) (lf 9372062999808240975958) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16309182643) (lf 1153003977508569102) (lf 16309182643) (lf 16309182643)) (lf 3277175)) (node (node (lf 11363464594523139899412) (lf 138550008840236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136903762043081) (lf 1107970730014720014) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440295513) (lf 8560226081394077073430) (lf 66528440295513) (lf 66528440295513)) (lf 918841538447507508))))) (node (node (node (node (node (lf 548871) (lf 1135006070465912884) (lf 548871) (lf 548871)) (node (lf 99517816152213) (lf 9371909854331165917228) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570696) (lf 891797948303196180) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988130267224) (lf 1153051257046138902) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5167489029) (lf 1144052852273938499) (lf 5167489029) (lf 5167489029)) (node (lf 9224227824150015983770) (lf 8265006135112823734324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9445746397716005191888) (lf 138004547862596) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304224751809) (lf 140753461772398) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 118208171532423) (lf 7896125284738862252062) (lf 118208171532423) (lf 118208171532423)) (node (lf 1035937878814244998) (lf 8265060184905422045248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 9076437670186895654920) (lf 136904835899593) (lf 136904835899593)) (lf 3522875)) (node (node (lf 7046766629) (lf 1008918473160097832) (lf 7046766629) (lf 7046766629)) (node (lf 53331750395977) (lf 698134917183275016) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867061) (lf 8560027918612425900046) (lf 68727597867061) (lf 68727597867061)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 963877535526600768) (lf 1409359877) (lf 1409359877)) (node (lf 65424633258007) (lf 100067235512366) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728667) (lf 1071941933532561430) (lf 1728667) (lf 1728667)) (node (lf 141303956185305) (lf 7674737337554715590692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1215997190170861574) (lf 6715389548831227346974) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1071965573368102982) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 8560226107782356140102) (lf 3326211) (lf 3326211))) (node (node (lf 1269907) (lf 9371954882630858309662) (lf 1269907) (lf 1269907)) (node (lf 44535120437257) (lf 112163608428616) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501035) (lf 972852292208853000) (lf 8389501035) (lf 8389501035)) (lf 3227975)) (node (node (lf 59926403915789) (lf 1144052852273938472) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443449555) (lf 1044920334828765192) (lf 16443449555) (lf 16443449555)) (node (lf 16980549813) (lf 1153003977911222292) (lf 16980549813) (lf 16980549813)) (lf 878297595452440606))) (node (node (node (lf 1006706695) (lf 1135017070347386952) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925142) (lf 9371846805035894243374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 1071946881670430756) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 1153040262869221412) (lf 2072701) (lf 2072701))) (node (node (lf 1712265) (lf 8264925058224903012382) (lf 1712265) (lf 1712265)) (node (lf 12819292319) (lf 7896107283534492270646) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1107999867945271376) (lf 15906709733) (lf 15906709733)) (node (lf 3162383) (lf 8781695132953935151192) (lf 3162383) (lf 3162383))) (node (node (lf 1581215) (lf 1008901980485435432) (lf 1581215) (lf 1581215)) (node (lf 119311039013001) (lf 136353133035596) (lf 119311039013001) (lf 119311039013001)) (node (lf 1135037413930598572) (lf 9076861008551869251592) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490139)) (node (node (lf 11745452175) (lf 7527091331768779194412) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 85221546950668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113039213253971786519461942) (lf 7674737328758622568468) (lf 113039213253971786519461942) (lf 113039213253971786519461942)) (lf 112155286634531))) (node (node (node (lf 4899282953) (lf 15033983072) (lf 4899282953) (lf 4899282953)) (node (lf 11585104751533025017898) (lf 9298167915131978907694) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12986944728738600517712) (lf 138004682702958) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953199) (lf 140750777417798) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12147925139) (lf 7896026205547059920926) (lf 12147925139) (lf 12147925139)) (node (lf 680003) (lf 9298122883533751631926) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863)) (lf 3178789)) (node (node (lf 125906229436549) (lf 918839882200645672) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 139652339056726) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 1062950676525318156) (lf 909421) (lf 909421)) (lf 3309929)) (node (node (lf 3691421747) (lf 9298059827641410191404) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 738675560569667598) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 1044936278686892054) (lf 140204310323383) (lf 140204310323383)) (lf 1144021519279570988)))) (node (node (node (node (lf 1138821) (lf 918834384642531382) (lf 1138821) (lf 1138821)) (node (lf 101716973625493) (lf 9298276000423524368428) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844770111562) (lf 1130522263658627092) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141303956300009) (lf 891813892295540772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 13758472331) (lf 810734797835272222) (lf 13758472331) (lf 13758472331)) (node (lf 532541) (lf 109963242962996) (lf 532541) (lf 532541)) (node (lf 827427) (lf 135250333057092) (lf 827427) (lf 827427)) (node (lf 1157564759124410560) (lf 972886377069330500) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 963857191810515078) (lf 9371864810638310735902) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535120453701) (lf 117660629778496) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 1153003977105915912) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440961)) (node (node (lf 3154485291) (lf 14362001448) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791060552) (lf 698140414741495816) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 136905641320629) (lf 9076536752677232869390) (lf 136905641320629) (lf 136905641320629)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 1135014321366990912) (lf 2483134469) (lf 2483134469)) (node (lf 1396180759362289686) (lf 9297978763947629002798) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1810525) (lf 101166076878884) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 8781541981979301953572) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11745222791) (lf 7895981169550786134046) (lf 11745222791) (lf 11745222791)) (node (lf 4362592287) (lf 9298122882434240004148) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 140750777180230) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1153049061244076102) (lf 3482023) (lf 3482023))) (node (node (lf 156136825651220) (lf 810742494416699432) (lf 156136825651220) (lf 156136825651220)) (node (lf 57730333810761) (lf 139651399532616) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 7969885227341442498568) (lf 7315497005) (lf 7315497005)) (lf 3457353)) (node (node (lf 130303739076749) (lf 9150368781461153497132) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449493) (lf 1071941932593037320) (lf 16443449493) (lf 16443449493)) (node (lf 69827109511283) (lf 7674584206371291693076) (lf 69827109511283) (lf 69827109511283)) (lf 10603749406))) (node (node (node (lf 4764852231) (lf 13691805772) (lf 4764852231) (lf 4764852231)) (node (lf 136902151184565) (lf 9150503890549486485550) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338079) (lf 12349300804) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 1153051257985663012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 6715425577628246376478) (lf 3422724115) (lf 3422724115)) (node (lf 17114325151) (lf 7896125297933001785398) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 1044953871208480856) (lf 15906676901) (lf 15906676901)) (node (lf 3424537) (lf 8781713156148537688168) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 918833285130780712) (lf 303139) (lf 303139)) (node (lf 972891882211819656) (lf 9150548943038434689100) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1135037413527748780) (lf 828743704692031500) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408225)) (node (node (lf 1071961176664260750) (lf 9297978762848117375020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 972862741059141644) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672243) (lf 1153040261795479572) (lf 140204444672243) (lf 140204444672243)) (lf 117660831105064))) (node (node (node (lf 109960357789828) (lf 16913031292) (lf 109960357789828) (lf 109960357789828)) (node (lf 1548443) (lf 9372080992216517935150) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 17181376667) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099734106334) (lf 1071971072872398928) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2080563219) (lf 9371765731446508404766) (lf 2080563219) (lf 2080563219)) (node (lf 11953832472922519257092) (lf 9371954895824997842998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958119) (lf 1071986464089030764) (lf 1958119) (lf 1958119)) (lf 3326245)) (node (node (lf 125356406513796) (lf 1116998268757737512) (lf 125356406513796) (lf 125356406513796)) (node (lf 100344237589254090412032012) (lf 138555109113976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893033) (lf 8707800028486463782924) (lf 893033) (lf 893033)) (lf 3457393)) (node (node (lf 16308936883) (lf 8265060173910305767468) (lf 16308936883) (lf 16308936883)) (node (lf 8120967257) (lf 936833944174329870) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 891795194289618966) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1008913530592428078)))) (node (node (node (node (lf 1204359) (lf 1144014369366499382) (lf 1204359) (lf 1204359)) (node (lf 134702322458773) (lf 7527082325669036064814) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1107970730417373204) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 1062950678135930916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13758734477) (lf 918821190502776862) (lf 13758734477) (lf 13758734477)) (node (lf 499757) (lf 7896125296833490157620) (lf 499757) (lf 499757)) (node (lf 942147) (lf 936857584546742342) (lf 942147) (lf 942147)) (node (lf 1157563659344150720) (lf 1044949469739221060) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1543675913) (lf 138549069316126) (lf 1543675913) (lf 1543675913)) (node (lf 48933703852103) (lf 139650862661696) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 891813890416492552) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 15772000427) (lf 17046683688) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 85221278515208) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028069) (lf 9076734911060837531662) (lf 139104933028069) (lf 139104933028069)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 918844288233209928) (lf 9463472261) (lf 9463472261)) (node (lf 12416639127) (lf 7896071250339426730030) (lf 12416639127) (lf 12416639127)) (node (lf 8389369933) (lf 1130512369127571492) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302006923448) (lf 8707800041680603316260) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 783713206178758790) (lf 9371720695450234617886) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8523341879) (lf 9371954894725486215220) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1044949473161969744) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 1153040265822011472) (lf 3178761) (lf 3178761))) (node (node (lf 1288081172555022350) (lf 918828887084204072) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 99135754527527676485877828) (lf 9150593976835685220424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104127639757) (lf 7969930263337716285448) (lf 139104127639757) (lf 139104127639757)) (lf 3539277)) (node (node (lf 1062952877763674252) (lf 7527082324569524437036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134154915823764) (lf 140754333794312) (lf 134154915823764) (lf 134154915823764)) (node (lf 66528440279127) (lf 972878684514615316) (lf 66528440279127) (lf 66528440279127)) (lf 1135014319085289502))) (node (node (node (lf 1122439) (lf 1117004870861127756) (lf 1122439) (lf 1122439)) (node (lf 136352328261814) (lf 123156980039726) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321431) (lf 138002669437008) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 114361557975108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 12953559225) (lf 9371864823832450269238) (lf 12953559225) (lf 12953559225)) (node (lf 7986815079) (lf 1130534362850115672) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 1153056760375722092) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 1116991671687872552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766045320) (lf 9298167931624653324364) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 140203773485231) (lf 738667309266403340) (lf 140203773485231) (lf 140203773485231)) (lf 3514795)) (node (node (lf 385065) (lf 7896071249239915102252) (lf 385065) (lf 385065)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672215) (lf 738672806824542230) (lf 140204444672215) (lf 140204444672215)) (lf 819749694678155308))) (node (node (node (lf 13624254603) (lf 1117010368419266646) (lf 13624254603) (lf 13624254603)) (node (lf 1564827) (lf 7896026217641687826484) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 114359611818052) (lf 141302345474265) (lf 141302345474265)) (node (lf 9408965512754617893054) (lf 140751985377368) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5838725143) (lf 9298023791147809767454) (lf 5838725143) (lf 5838725143)) (node (lf 1630279) (lf 7527172407557188288576) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 15503581319) (lf 13422362664) (lf 15503581319) (lf 15503581319)) (node (lf 130306155323533) (lf 9298167937122211463254) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 9076861010750892507148) (lf 1990771) (lf 1990771)) (lf 3309941)) (node (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 1062934733740933134) (lf 16711885015) (lf 16711885015)) (node (lf 9372058511608756486326) (lf 7674737329858134196246) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 864790088998453300)))) (node (node (node (node (lf 1597587) (lf 918841539252813888) (lf 1597587) (lf 1597587)) (node (lf 9002839869819446395028) (lf 9297969756748374245422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 891797948437413910) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 972867685371641892) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 25840603750411) (lf 1134993975837786142) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953559213) (lf 9371864822732938641460) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1044943975603830854) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 140753058463812) (lf 3219847) (lf 3219847))) (node (node (lf 153933104447496) (lf 9298122870339612098590) (lf 153933104447496) (lf 153933104447496)) (node (lf 48933166964745) (lf 9298167925027583557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 1062950676256882696) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 1417261) (lf 1144031961552699432) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 936833943771676680) (lf 1990867) (lf 1990867)) (node (lf 136905641205941) (lf 1153049057485979662) (lf 136905641205941) (lf 136905641205941)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 963880277192015907) (lf 11074117765) (lf 11074117765)) (node (lf 16577388723) (lf 7527172397661583638574) (lf 16577388723) (lf 16577388723)) (node (lf 15101305037) (lf 1044925283906158628) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 1153035864822644772) (lf 2072827) (lf 2072827))) (node (node (lf 14026924169) (lf 7379481342685233922078) (lf 14026924169) (lf 14026924169)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 1071971070926241872) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8781713142954398154832) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 1135001672419213352) (lf 14966579351) (lf 14966579351)) (node (lf 128107668906183) (lf 9372062992111659581512) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590573) (lf 8707836055084459556872) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)) (node (node (lf 3154468879) (lf 9150395803058917769260) (lf 3154468879) (lf 3154468879)) (node (lf 65426915254343) (lf 738675560435449868) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975162455) (lf 140749837598740) (lf 69826975162455) (lf 69826975162455)) (lf 95660598951971))) (node (node (node (lf 1237127) (lf 14362001443) (lf 1237127) (lf 1237127)) (node (lf 1007677) (lf 9150548926545760272430) (lf 1007677) (lf 1007677)) (node (lf 17114587295) (lf 138004280049768) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 17181376580) (lf 2089087) (lf 2089087))) (node (node (lf 172051) (lf 9297969747952281223198) (lf 172051) (lf 172051)) (node (lf 1153027620231151800) (lf 138550679928886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 140754334449752) (lf 7986798663) (lf 7986798663)) (lf 3408159)) (node (node (lf 88255274414894044026257412) (lf 918834384642424872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053954476615417994) (lf 9372081008709192351820) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 8560027917512914272268) (lf 131407344877742) (lf 131407344877742)) (lf 3309923)) (node (node (lf 532525) (lf 7527172396562072010796) (lf 532525) (lf 532525)) (node (lf 9076798001593970114710) (lf 1107970729880502284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 8781388851895389683734) (lf 140204310421719) (lf 140204310421719)) (lf 11543273516))) (node (node (node (lf 7453250302387237781643) (lf 1135030264486920288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056371) (lf 9371765743541136310324) (lf 2056371) (lf 2056371)) (node (lf 141302345441489) (lf 138003205521476) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358969569) (lf 1071986466035187820) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100615985488019) (lf 9150485867354883948574) (lf 100615985488019) (lf 100615985488019)) (node (lf 12027736550504384708614) (lf 9298059838636526469184) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047028777) (lf 1130538762373087342) (lf 7047028777) (lf 7047028777)) (lf 3408183)) (node (node (lf 15436464262) (lf 1135017065582231592) (lf 15436464262) (lf 15436464262)) (node (lf 8707854109071898132620) (lf 9372081014206750490710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 828752500919402510) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309943)) (node (node (lf 11363716799950764785700) (lf 139649520484396) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101272265) (lf 140754333843470) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077785) (lf 1153035863883120662) (lf 66528306077785) (lf 66528306077785)) (lf 12080021539))))))
set_option maxRecDepth 524288 in
private def p31248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c02b8e35040a1c7a7f6c57b0bd90816689805f1bb6400402f8ddb1c2213a471380451fd218b408b8daf040a0b8c11c8e3d1fda3f32102c2e3187630e412a825702fa081410682c1050e072471c90231fdb1c943c3871b1fd940962638ffc9fdb3fc47f6502389ba0bea810c4ab0abd0eee17483baa03704646ed471f8e3e344c71a901b203f0ba427383bb86860c1a1dbc3b708260eea80ec5dd07b5406e713871f1a2638d4708901b1fde376a80dc0c31ab602f46c2807100a20b8c274818102fe08e40de8e3d202e3f3280cc2fb202f029480ac6cb0e4d404e24f855ea023108c20e83d4a01f02f46c24ff1875e3fc2806c20d04b1402e11d82569f8f139c174833f1f8d40261d0842ca00f12a40104ff38f0e1c6c179471f9c6a1c7c7f984b3200b13a428550038b9e12c2121c04b1fc908fe11f8243050d3ffe24186969fe338ec2608e1c9fcf01a408d811d004638446ed8daf0426153a38fcfe71c69173626f82e31f9a0f0c39585cd0e961dfa352c6a50e3d1de63c287789fcf3ffc7f38ff11fff389c708804b05c613a47b181811bb608e471e8fcd0e4a1e1c38d8ffea003046c7194fff85c63fa47f64ff39fe638427fec5170a913fee11c81809ff3145c2af4ff7898e142a7aac3cf1ea93fd6170802b05e53f9e71984e71fcd3fce3148e3e8b971a6c36f45c783360a1a248c5cb0922171a7f8c4e705d20cfc1834fef89d23d8a7f6c2f31c393fae0de80b69fd300ac70e4fe79c223d8c08d8dda9fcb0b8c26f83bf05f93f8e24184069fb33f642034fe185e63f7e79187249fbb18ac71f4fdb883a0de27ecc4831c7d0bc601582f08ec73e443b14fd785c2130417943dd8bde155c25843db87b6106c1ee4fd580c63cfa7e9c39d07b13f4618685031f9f12dc70e4fcd89be0f0c17e4fcb8e961af27e4c05500dd188626486210a1d1dee26486230a1d1b2e3bd86ca9f8f0f341844fc5802200340864fc3801a043a790c57b0c1a17ca181c2e90605088e02e8306843f088c135821e822b018c7904111822a005c0884fc18bb23d7a7dfc03f02d1153e06880ea8a97153c24f854a9f7b13642814fbb8af616aa7dcc0d1021d3ede5a180f712091a462bd8fb08beb190431f86908be317c425385f49f6b13cc0c14fb385823cda383c2670e2e1c1a3cdc22d0f361c063c187009f6313ac33385ee9f5f17bc2f6824507ad3eb61cf857e9f5706540104f9d80963e7217dc2e305f53ea60f582869f4f09bc14081b09f4b13bc2584fa389de3e8602b817e9f3f01a4374c6e90f0e1ae237ac77b0de91ce67c887389f3b0b8c17d80690e461e1435b4f9b86660c645ce4f9989c6142a3c5c14f1e36057a355c78b0d563e5e3a784689f2b0ab41694781851e0b4a356c6ad0f013e4e17082f09f231e143914f8f883210ac1bd415b829e056a7c6c2e1096e0c941784f8b8abe064c1434f89896e0ca42814f878b4e19627c2c45f059e19d27c1c44306f53e06320845b0bd219ca7bfc2b501ea04e27bec5a30b2212c27bdc63d0b6619827bcc2990a6a192a7bbc7550eae1c4a7bac63f088a166432e4f73858619d27b8c73f0dc1196e223865a9edf18fc32c865b0af61334258469f80761344108816e8d3b002c34f869c861701841854f6d8c82173c339841b0afd3dae23586651ed31e543a646cf8f061b3a185c2e907a613c41854f67859a19da7b2c4cb0a193d8e11b81809ec312e40ad46ef85d21bba7afc2c90ce13d76264850a9eb707cc1434f5988860dfa7abc5a10c693d5606881128cef190433b4bfb873a10b23bbc19303611a96352877697f32fec5fc842c9ea71d2c38f4f518f0e1ba27a7c33b1e9b139c7a546ef879a0ce418446a98d521bba03fc12900fd0c1617483049e970ba41834f3f85d23cfa7a4c18109d213d41a94f39889e27e236ecf390db93d1e2a881ce8d6b1ad436e4f45899e15227a1c5170ab53d06320818309de13cc33b4f3f89ea0c1a79ec4f303013cee068810c9e731e5c3a64f378326073a79ac44307653cce174830a9e633c742354f2f85d213d41854f2d89ea060a795c43f07220dea794c39d07713c9e38e86c58ef61b125adc67d0d022d6a792c63f0cb53c8e3c3871a9e4313d40c0473d8f2e1cf278fc69b0e9d1ad635a874d08d53c76775874e8e831d5c3a0473f8d5a1cfa78dc71f0e961bb278cc44707013c5e14f8f028ce319043384f158b0e0a543244f139e1a3c4628b85468a271bec3c1878e8a23144424e85129e1f129c255855a9e1b127424f855a9e171ac43c84f09810214947814f0789d617ba3b7c0e907751abe357876e9deb0a5c77a4f058f2a1e2277fc2931dfd3c0e0c981b69e0318fc15385430cb9158e31d85629dff18ec21d85870c911bc638a82d28da71c3434dc78d0da5064634d86f103211be63c686f89dfb0bac176842c9df7080c7784ef981ba16041da4ef780c20c1a77ac43b0a5a192a779c1eb1de3064c15182869ddf10ec09747159dd61c322b1c43b0c9115862b084a50ac51ace35987148eb71a6c3ad849a9ddb0e741da4eeb8f1a1e2a774c70b1dcf1e5c36e4ee58f3a1b8e3ab86e28f2b1e5c3ca4ee3810206da770c2a303653b7e3ca87970e151b6622789148d631ac436c4edd886a0a3c097446f889e0abc09c446d86b20de2204c46f081211b276dc38b168d3b6629182810859) (ReplayFast.packedGroup 6 0x191476c476b863a3bda3b0c2e31f991d7e0a78f608ebb18ec7bc47578c7e3e1a3aac4511ef51d2e221876e8c9b18ec3264159829e05620afc14f02bd05760a7815c85df0b8417742f585c20bd217ec2e305f9198e31e86628cc318f433047498c763bd23a3c63b1e29192631d864885f30b8c17c42ff85c60bfa325c63b0c95199631e86648e2f0ca471d46e58e2e1b9236dc7170db51bde3ab86f68e6b1d5c3aa47098eae1cd2353c7090d4d1afe38486be8d471d2c351472b8e961caa399c7710e651cbe3b8872e8e5b1e0c39646fb8f061bea350c78d0d41099e3c682668e631e3439847058f2e1c1237ec7970df907a63b581e88e8b1dac3be46c38f0e1b0a34cc7850d3113863b084e089371d7c24d47438eba126a207c749081d1c163a1840e8def1d1c20746a18e8a103a133c70504cd07a637b81e880171a8400546998d32002a351c6a300151a9e353800a9c3b13b41814e11809e408a121c31f0485088e17482229bb7190c7d6465b8c7e196a6d7c6411ee51bbe03086ee9b0b13a47b240db824e036a2bfc6430afd19be320866e8ce7190433946758c8219d21afc2eb06bd148e32285228cb318fc32c46578c7e195a32ac63f0ca90c261748308828b04940a2465d8c7e19722b1c29b0ac5356e02f8f3c9877017c7f74c3985923e0216cc6411f0908ce0318f2c8377111c780413f827e389c119804f037508361ce83d4827f04fc7f48e10840b1b1c38c41bb9fce36120dac1b504da06ea09fc13f00ae081471982d9041a08ca16cc13f040a38cc02b8ddb00a2389c106c4f506823d2a102c13f1bb60814026900e840b04fc02b8ddb023236bc38f830d040a387409f8e111c6e38cc6ed8c3b187204646d780391ab604cc2b48e3f1c720b747d1820d05b203ac30f814d01aa11f41d84d5b827e08cc02c80c31ab602f46c280710062081425b82e109ea05fc0de80a11fe61b22790c0591e9538f603880a49c7700cc1794e37827e08cc1029039068201642e4c4ed1e9508ce1028e271c6e08cc2e485f9040a38447aa8e330bfa17fc71e8e3b1c7e08ec2bd8f209f9f145c2a24f55846617247088f551b5e38740198fcf1c4e0b8c7f08fdc9fc73f7c17d42339bb63f8c6d781191c6608cc7084fe38b9238442fc813f204e40fc71e4ef3858a3bca2e4c2051c4e172471bc3131c391dfe06b81128b9304fc1028e2709b238dc6d78e11204e3f7471e872b0e961dfc7ff8e33077e3f8c09f90271c7a015c1028e3f0c3e38ec2bc85c90ad2089480d8e389fc704fc1028c3b18723f8c71f4fff827e081461d8c391c7e18ac7f1c2d920723e8e02b8fa309de07240e5900a85b30b648064e37827e015c1028e11046638cc7f1903a846738fc315813f00ae081461d8c390ade15a471b8e391f4613bc0e481cb030208cc14382d90ca63ffa7eec13f204e38f402b82051c4e136417182fd1f9a0ef46ed8237030205ec2778fdd1c713f3e7e78204a04f015c7fd4f55827e081402a83af1c7617ec71e823b1ea9406e2778180a01706047f8c233050d3c8679082049fcf02f409f472389d61c8a7f1c2372035122e24585c49fbb06f408881330162361481187270d96029a7ecc45b1ecd3cf61228f3c9fa308e47dac4f302f93ec63158fe29a27018c7a542f385c212dc17946bd85c61af23b4c2e105e51c8e33385ec85e3017c1228fb4827f344c178813f077a1c8c3b48e269e433ec481c4723840a0cd40c582e309b2012c17e872b0e461d2c3c287670d6e3bdc7f38e3a9def12d42ff8fbc827f344c178813f0ed3384408d8ff0827f081468982f107c213dc71383551c2208140c5833512f20efc71e83c11bb608ec1f0811107d20f944be897b027e184c38dc43d090d1af61e082fc85e338cc1788fdd1c210bc6689820505e20cb470e42f18d7a38cc6898ef71b5e0bc41e6902685e3344c71986bd1dee36bc7089033004e08140c581171bb63f6438d8e3d00d21ae417886be8e370184278900b04760b5c12a81131e42035c11042f18f0e1c2438d876905e13bde35e8e331a2608140c58e111dee0f2c1e68e3d1bb6135c024903f12fa40ac7e8503f840a17ec71d8e3f04260b7412c4ef7a0021af2178c20503163bdc70e836105c212dc178502ba0563872819c0491fe3376c7f4c23702291af67198d13040a062c71383211fd2384430c86251c7a38ec81e87670e961af481985f900960814190818b1fe238748158fbca07b12d42fd8fbca077060427790398ad238e27f4ce271a26012c7f44ffb89e63fea81bc5170cce156a81ac519085940ce6d7804b040a0c840c5802700d140ae0158205031640a63b3874b0d7a01a2800c0631e5d3fa610284f706a23f647f482051c4e13641718321077a0bf439187850d6e062c0344ef7840a135c7e885fb0ade15a471f8e3b1c6e38e426685171c6b193c2a24205a05608141868e3509ce0ba477b8e111c6a40a43168e332056081418681191b5e400468980590e3d40067088e35200240a27e3c0611f8d0ea61d4842ca063139c183c2e9060d3bde77b8ddaa05f110c1da4307861a0c1a7b5c44d1ed5404e809850ca057389c1028e3520523844316902aa05b13042c4502b9c660c4470e46c78f0a1b1a814c205061a144471a5027822e376a38fc03900dd1c0e3cb870304cd081638f8063040940063169000840b)) (q (ReplayFast.packedGroup 6 0x358e27a817e9abb0e0c6a38d5d030a39326aece830706351c0c58ed1099630ec0b78e05041e356608b8dd28707030c6ae8d770706381475082e100620d9c6ac80bd1b4201c40268057070638146bb871f00de374c01d80cd1c9a053c0d08d618d321b040454d599ac20d2c6b143839ac235641a3834b070535666bb8ea11f9200ec72681b51ab206846ae838506ce0df449b4e2f805e06840ad4e2d869600ec7e44e1b89a205ba6bfc1eb058a091a6b0cd7f1ac20cf470d83829c4f00ec0374e23893a05b270fc2a31e05386e41f8d7e9c1b025c1be4d7f9afe35866b08e4d1bbf00ec6ecc05700dd375e271850c9b17132c0b64d7f9aba01ac6b08e4d007633dc67a83851aa20d326b1c5731da135867508035098a3b2c05e80c7018636847608d77064606841b380711c1935760638ec09ab3061c7688d5798763a0a1c1c3831da1354627484cb1a9b06040bf816f1de605b261bc275036d20fe02c901e8f8700ec0b443838ae63b021bec37d082a0e0a3c3c6671c4d1e0e01982ee8307073427781828d7b07343c343ad858e091a1d4c3ad0751194e02886bc814f162c25840019afe1e0c02b80c309d205fc0de80a706860d2c186813f0ca6013c6ab8c371ab200046ae807106ce00c43e1400180ae13a40bf81bd01863564027883f1ec235445df8bc105f21c943938f230d96029408c80011a9a3f5c6b18d550c46084c7d182d704b120fe02780710062029441f86cb07821c9c17c4d59809e375c6ef901505f130de6ab8653009e04fc3c18057018613a40bf81bd014e0d2c1868c37009e362c39386cb014a01c42b58d609aaf194c027813f0f06015c06184e902fe06f4053834b061a30ec6ad8d571aba391403884df2031355e6ab8d55009e3c526abc04f1aae388c03890171fc930de7218d5d1c2201c480b46538f06029c1a18e1b00ae030c6ac8031027e0d9c03884e902fe06f41868e1f039238ac71685170ca6376402682048ca7131c02b80c30686356470d8c37186a13a40bf8181058a0c3409f823d050e00c41b382ef0e3a38c436286530116067c2a34e1f827e15ac7174dd79c3e0f046eb420580e20812710c2bf05bd357e23486a10e9d1e0e09f80a7061a015c3c185731c42013c71d84ef018605fc6af81bd1e2b01c4018820586ce0812780c04f1c22070480b4ef78ae604fa6c3c1eb04311e0e09f8d870f0538f60f98dda9bbf375c6ab804d1c7936460cd84b09b17013c70882f90782377a6c4c4a50a89361e02b8f2e9aff04fc2b985710ad6361c6c48d911b1636a43148d7e9c8316841d84e3381de1a72715c4bd00e200c40d28e0d81163c9c7c94ddd8d8e3e126d8c461029936b67868f989b53138c7fb4d8f85920a1a6c6cf0f0bed360e109861f04b1360634d8edc9af701547dc4d4989da3cca3c2c7050da11c8e21e83b283b715ec304872283a310fc1bc40a7827e029c3c28057060a07446bd8d8300a201bc0118037007236046a4836703b6361c2748da90c4235fc6c690270982363c17a8fdf0ec1076e0288f790786363c7fd8d7e83a304fc053878500ae0c140e8806f004600dc274817f037a20fc01c89771b5236b4316850f080e131c0a581b513c2076c57c4dad809a06f409f8e0d1aaa3c540388205814a08141774da989d236a43bd83b69b5336a408c8e12907f37646eb8d51009e01c41b387c39e0202920e8c057060a1e14053813f1bba01340378023006e00e40e887c3107e3ec42b98e4a907f20fc6d68e41023236c26d6c4d905f61c946d5cf2305e520fe6d581191c3d1f0e70a8d551dee38320e8c04d1c56386c6ac8dad05c238cc1b38071019a1c6438e86c70d321b1441f87c3011603dc0e880a09f0f039c06d4e33806238ca6eec057060a01bc01b8ddc9f0b03bc05048e381f203dc4714e0f92f203dc44a47858f0a04fc02b83051f0a383c31685109f0b015c1828e288017002c0524e299c5204fa3c2c785027d0bfe07b82fe9c1f383c1878e0c9f0313943058fec9ef712247c9400b8d96002a7bcc03109b238cc7ef82fc9ee70ecc7b2c42306f53bde0188e3309b23f8a6eecd511bba37646eb84d9009e00c47f18e328f0b1e1402c83091dee387c1928e409ec335441e08d5c9c7f01641824e3988be05126b2c35b00fd20e661a8c370859029e09f80551f9200440118037107238e408781331c7e029c6b24f559e460bba6b2cc3b1afd029e0278d5b09d205fc0de80a70d921b2c791872705f6122426f8e231aca3cb61b38f929e031b243658f230e4e3e4c24482fa9c7f3f2402a8e3910720c2401b8023027e360c6ac8e1b00e20d9c27482ef0e3a1b1404581a51c5a131c2864e3980aa20e4184813f0f0a38e409f8e31061e389241cc13f1c7e01547e4801102263cb409f80371e0200e40118839107608dc7078d551c1a36a470a804f00e238cc06f86990e313cf64bd838b12e93c0602a8f009e5b01541824f159c1a0d9c6aa4f01860a38a67148e2b064a386a77bc32f0646388277ac70b05a53b663b28e499e461da271fc5731b0d38ee2b9856b1c9138e62418e378c4e101a719c3671f1938a618c830f1c41389e78787228f2f3bac3a4478d89c63d0a3c3c4ef02fd1e163c28e29061e387a3c2c323062e386a3c1c5731c550c26273830887bb13ac1ee477d89e63eba3b8c0531e95173602885cc8edf) (ReplayFast.packedGroup 6 0x9f42138ffb21b11dbe85d801304de0a040db842b0842106413e84270ede433486581850316159c6238ce518ca132c2748ffb09624366858857ea1970a0413b90cb039e159c86c50db817a073a86cc0bd175d435e5cb803b18654336140826f036e10ac20c83810ace433286acc05022e307462790d3846e3f12868c3450c4143365ec8c89034a4342865c26f050206dc8668567219542162279084977b2eec08b8bbca19742d4215841917b2311c1c08c8906d624dc0c390caa1a30dac49b50cf86d60bd2866d0bb04de0a040db842b083200ec1c0856719122f645d7836b034a24dc0c590cb99ca4326274817ea18f3d4c17a50bb84de0a040db90c1217543162b48ce0a18703040e750bb84de0a040db90bb216b430c85a8bd4a18706840d28c42a183049c094816d0946008285fc2af05a542f685e836906ca2f1a85ecbcd06d631da85dc12702521f8401050b98ade2f4285bc56f190142d60d18bbea16703dc09b4757888a0a943ab50b1842205aa857c089026142b626683b0a15710cc378864aa1530aac11482d30e021c3a853c645214b147421650a3886a1482850c5a1076d427e080810700414276226863d086a1a8284dc39d07bd42661ce83f5076541f610b907ca12f06640e7509585d60de2849c5930b4a12c2848c44d1fca423e7b48468a11b112c2268b1ca1170d5c1a784e71e653f9615b8fe4a1133c7c23450879e3e11aa842c13b21071b7423450819d2e34e418a8ea6a0ff14641af507d89a205c283dc2cd20f3175c83bc45b0ce541d6359840ea0e70b3433a507189a205b23a3c4330e8d41be1508f24a0db104c1ec506b8aa641a615e84550cc9419e27e8606a0cb133c0b6501981ba4062831c4370c95418610985aa9e8f02747a3505f899e05aa82ec5d90ce51bfe13386ff045107fe0f381fe9fcb11347f2475d886e1d7282dc68520b3166c32c50578a4a197282ac2b12067114481950538562198a3a0c741078d40ee22082a708b219ec1648f250ce619d429c903aa09b024c826505183260b340e7504f8aa61992826c08d0041412e0f5821ca08f16648234fe788aa3f9a824c3b508460dfa823c2a70d0a110432c47098e120db2822c4fd0c09144e14a85130c91410e38086e0a08313bc0be503f80b6073a81dc4eb1edd40e63ca8664a06716cc331502b8362408e267816ea0430a6c21d85250c95407e1ce83d6a033160410e501780b6008280ac097036d36362758d8ca01f13c4181452181c604ba289c513040101f60db807d0a420d7a806c27b0365402e1ce83b09fff09d40d94371881a0dc27f9c2c1039d0e9e1d3842c9fdf17043314fed81f208b27f3c2b71fcb16d43314fe38162073a7f0cf0d1bad3f7e274817c8c031804356878e8d9b1b3408f47418e821e72384c7090f213f76268816a9f9b0d7c21646cd8d361b327e3c1b1032e15127d8c04102d13ebe07685ad048d3d8e265816a9dab01841824ed1898a38ba765c03b02d936862648da09d431adc7c882fa9d073e7c717418380b6060a726c0291f3e3b02702c183039a042405b4d519aa21af40e54da189c6186c2854d5980ba17226a3c02b05e51af602d86bc9a27129c8104383804e0cac3b441cb8706351c0e58ed11d0630ec7028d5903963b4474183831a8e35dc72681851a263a826bbc0411f5d344e0e58ed11d063ec41c18d471b42011c68986ed1f9601a4186832b0a2218b47654d139aa2072c7688e831a263b542618fb10706351c6d080471c5e35dc7e386be9ec300fc0644d138992188c7cc41cb9aa213bc68983831a8e072c7b04ed780be3d8a0e5cd5109de072c689c05f030208dc74141cb8706351c7ee8d130706351c6d08047031601a435c8f2303963b5425a87691d41344e6a884ef0706344c6a341cb8396084c74141cb9b4233dc7268ed7039603aa76bc3831a8e062c01e8d771d423b0419686ed1f96374a67bc04109a2085c0b741cb9aa213bc67b8cf5002e034c0bf818103960724123828704260b5c12c861f1dad3b4e26c818b1f393b0625c8e2e9d6312dc35f4e499c921ae271dc70d05a5344e18683211a263ac26e9c0251abb011c0344d519da635442b48ed09aaf083c0754d519ba60e0c6a38d511d62357418d8d569abb3a847698d511d6213741c18d471aba00ac7ce4d5781823b026a8c3831a8e35440248d571c09354671d8dd304463b041c18d471f9a35447eec02b1d413f361c18d47064e3a826a8cdd304463b0402e8d5d0706351c03486b91e4635447e68d769aa335440208e4d1e5a3a826a8ccf719ea3a847968d511c993f3605c8dd39da60e0c6a38da1008e07046e986c7014a01c46bb80c50ad63b026e9ce831f620e0c6a380471aba1adc37380691f9a374c08b8c3b1c093f367e38d77061a0e0c6a38ea1062a0cac7588ecb075e3b542608e2f1e9a39340068fae9f8f3a841c18d47064e03147604fb18706351c0118029004e39346e98faf89963eb6107816e9f47132430d85089f1b13147c9422389ce088a796c4c51e593e1626e8f79804a3e72291c3590a4539160f582468d7f1da439086bf00d138ee7228dd29abb357471d8ed10706351c0c28e831c9a30ec0208f619ab23812793c62d068a1442111c33b04453c56273862d067e143a722c3831a8e045c08e8e051f8e3b2a721c62d0a1538ee1c1818b1a8d))) (q (q (ReplayFast.packedGroup 6 0x3226a3c0251da533f60c5842b0842106421388391c9a15a40238ca70d7a2fb2637c18b1c9a15a40238cd521ba2fc2635cc05216e045c60e4745804a374c0348049216e43745f2457b8af61cae2b48bae8e5303045cf45ff80e23c022bdc1db1746001428b857b172613bc0c086bd1ff63b5c1128b8b17662e3c02680c90ede2e6c1e187610e52156c3a2865f09fa12422bdc005176a2e5c0ed8ba3170e090c28b8129024a1dbc5cd84d909e22ecc2bd872b016e2e2c02785fe8e5717fc02781cd171517fe09381250ec20bf45c783bd021d15ee01884b70e4a1cac7918f510ece3e4c245903d06c22e445d884cf1c6913c6275903689ab19cc2ad448b830e3b02121c573173d076e26a8b97000a062c2788bc70af615a42b98c8918ee324428b85ff0d6e3e443bc81db18e613b479990370ab60ef4647865f09ae122c85e41db89b2090c3b58717191e32341de81da97fb049c20c8427025243145efc02100820eca2ffcdd301822faa2bdc02503161d9c7e580690236012c6278c1d1fd231ca278c3e1000a17e42ff85fd09e108ee11d810c89e310642138c4f191a32442bd8c8e89ab0f8400284d50bf217fc2fe8bdf031613c25efc419084e2e4c5d88bb5176615ee266857b0c9e41841d944f1800a13542fe85ff0bf20f845fe8d470e323e442b48c6f09e22f7c1f4871697bf31ac65544f197be13b42788cfc98df001426a8bfd0ad217f42fc83e10832109c26984d907622f7c635c421084e329c6568caf0cce15ec3be4bfd805612dc724471780960bf226ac71703162ff435c8fcb1e461d9c26a8f8897fb1c5c0c584b71a8e3c8c3b285691f1242f47de84d318d62f7c5e48ca7195a374c11c818317d92f7e1f08421084e04a47998c6f07b233f45ef8e051ba62ff2637c30b18de40dc08d8c2698df046c6154c6b98ca31ac81b8c6e8e2f2e1c5c9803121a2061c5c890d70e2e3f5c5c68cf71761435e7fd8bb309ae0f8421084270e323e442b48baf09de3b5c5c783d90ca63ccc5cd50d1a1a2135c7fd8bb2a1a300c425b8ed90a05135626b84d509a612dc7fa8baf219f2ecc81b8bb4a19b145c7d250c7818e0d32862c2e906a542f626b85fd0a0542ee2528548a16f049c09283cd021d33be0b081b08c4318846775007824e04a480350318c360ec27aac0691eaa1ae27a9c4c7068a1422677c6270cb11e2e26883b882bf057c86386ec8ee30c3407182238f163e4a002d0bb04de0a040db8005190a088c5d5803b216a1dc403680c7194632ec18789e08ee3001485d822317561dc403685c88ee3001467790c5000a42ec1118bab0076310c6428bd50ee2008c8188f528ee30a0413b818719c213a40bf83430ee2073a7a9ced10dda3d4c7968c07818e32ea111c00504de0a040db90bb17aa008c1118ce1180e43742b48cee980f00141378281036e42ec642802317aa088c670832d031612dc5fb8e491ba51dbe19c85c8844732141118c43099605ac63084e9219e0602111c1851da21bb47e5876f19c2088c651804b062a01a23b7c1851da21bb47e5832d1ba615a45fb90dd19dd088e0c28ed10dda3d4c7e590311ba63cb45fb8223197512fe08e8cd2800b42ec25f8005084e10641c1c0390765001685d876f000a0e0c603836b172d301e002876f217609bc14081b7070612fc60385c917362e8c0d290b7172d42e6038808aa16f10ac20c83110702277a603c30d21761dbc0028383216e03045c58e2b172d12fe1378281036e42ec3b78005097e301c85bc571173d301e002826f050206dc85d876f097e0e0c0d28023180e12f41b580c1171601c404586c50e3a0bd2603c26f050206dc85d876f000a12fc5cb4bdb830e2e4c7938ba6897f0e0c2158419070212fc86b80c7034a42f449b818700da2f6c64044bf883210ac1c08039034a12f41b58501097e15c460444bf86d610642158381068e17244ef8c07062612fc608450180da2f6c4ef803b0072437c011893701c626dc17a85a10e4227c4354850102be30fa5edc039097f437c271862087072e1c01c856f17a2138c86f8383069618821c1c419084e0eca002c005217200141c18bc91e9e43321c1c0050ede42ec2b78bd109c643ac1c18315178d0e0e011856f17a2012c03486b91e463d441c18bbf097e42da1c1c02300822f1c5dd84bd1f260e0c7eb90bd179e43445ed50eb97a209bc14081b7030a2efc5e18181099605ac867c24b0a1542de85a815b177d00163b78005219a42dc867856f21d343745f950e5862a3202867c56f19020c5471550b7a16e15bc64f50b789da3d2c18690b70182433a85bce2b216d433e2b78bf2a19b01943b78e2f8252049486c80c8800b1dbc85d8023219a12fc0c290e5000a012c74183150dd70c6c63b400580ca008c002830d019235648674005830a12fc71786eb0d8a06947418005217a022a872d0cd030a12fc71786ed1f961dbc85d8023025204947a790e51d06374c02590d917d9439618690cf062a0c7c8728c7ca1cf18a462c50e5883210ac1c08c9108fe0e62867c185097e38bc3768f530046433a871c627195d433e8678c72a1c3326c1958c72a1bf106421383b8a1bb04a409290d9839a02da866c76f09c609bc14081b70d7a060486684cb1ec6142c6c2824b061a2fa46278e2b86d638aa866c6bd00ca30bc61d8c1901923c9c08d8c3ca197) (ReplayFast.packedGroup 6 0x2c9c1a78bb50c4e36a2177c30905de0c6c1938c7285df0c1c00281db06122a3426382ef17922fa40c28bbf179e2f0a5f4c04b0f9e2f1c5f2c0690d723c8c5f28f9285df076c1838309151a0014215828104de106401282ef02aa061424c81b106f631cc8128f8519110bbe5f8830703b60c24546800508560a0413784210832109c17781b110722fa426a8c3b1ff630641ef8c4907863e3c4f64be99f0a311c7c7902485df0c1c5f881db06122a3400282ef098e2f3e2748d850a1618b41a742ef804a0bbc38e86c521722fa435e8bce85df0bbc6274bf1804a0c1c00281db06122a34263842b0832067c0d08bf10d721adc7918f9117fa0dec812856b191231947eb90b119f52ff621584210832109c41c8c2f009630ec7fd8c190ec231225f8c30703b60c245468bf10096012460f8c3b18a12fc601281dd00d12fae6238c651aee3052546c42b024e1064094812517a22e9c65b8c9f06362fac54681a1187e0dec1a8883700420104608811717be3172546cbd1174e32dc64f8beb063610ac093841902522fc461f837b06a2277c41b80210082058460880e315192fc65f5804b063600940948125030a3e140348ce50d721b0c85c90d917e52fae1b38c8097cb12247ce430983b60c1c1848cb7174e2f44094812705d200840118c81093230fc0208c110af63fa462e457b822e308a24cc327093215ea184c307000a0c2426382e90a2e3e94215841904fa109c08a8da90ba60dec2bf858b0a890c2600284c7060e10842138be51fd23c547fd83d921160c225f2c30718aa2f3e2b58c648ddf15ac5d746ed898e09f421385171b5212c431186170afd126678d8f2c860f076c3778bd1174e12645f282e9024e04a427a80210082320461f81851da21bb47e58bcf060e374a5f2c1db0dde2e9c24c8f3f18220ce408e8cce8933076c3778499193d2f7e8698c228933076c3778ba7093233945e88c81062a17fc5e7c0c117e51f3e012802b178d1bbe24c828104ee430c86444d5830a30ba24cc0050a2e126437784d48f07438418f831518f91c960148025177d1bd62ad867920b91bbe2638ffd0a8e138c137842104ee10642ad83930a1219e432c860b0ce515ee0c28ed089ab001424c81db17a22e9c640802509aa15ec61f8ed10dda3f2c3778dd321d11bbe18683150b92327a2bdcba7099e15ec377804721d11bbe2678ffd06c2135464080690d723c8c7c984c119d21bbc3c18c108ddf010483e44d58a2e061461f8c5d09de133c86090cb002612c224cc00503b60a0413781b1099e15ec37784d517a212646678c5d09de3b5c08d8c2289333204277876f193e012c17080250a2e1bd46758c5d0d7a05fc0c08ed717e606f41128c2300e21d8439287270d96156c050865f01de173424c869c8deb3fec62e44d5800a09bc14081b109c613543e786f50c2a3d4a3e7c4e3000a133c28b842104ee1d9c33987cf0c4e3d4a3e7c4e321ce142a3b3c4e30ab5135627180050a2e09bc14081b1084209dc1f086f50ece135421383e1083240c23b3c42109c6133c28b8277024a14241c985450ab619cc33d867d02991bd6271800504de0a040d884cf0a161064213860b0761173e2e7855a8ddf076c002826f050206c409481270832109c5d386ef17be3d3c37a4745821e091a37ac0130dde2e8c5cd84e3099e1084213850b02de1bd45d983d5077e1f3c0f08827049e2e4a37ac61717251bbe27186ef1ea515ee18685c90af62e6c5cb8ba70622138c2848ba30ddf189c5da457b861a15ec18a832b193e326c27190e30a1115ee1868c7319020c7c271850918fa189c64841db83b615ec377830d0b921cac19a832d06421bd2395cb9b06262e5a377c57b03b60c343778b9f063238145cd46ef83b615ec18683330642381464b457b83b61cac19684d78ad232220edc1db0af6062c3a28bcf004a135c377850305e7012c03486b91e4615a41798c888ddf135c0ed87450dde0ce479f46ef8ad2335235dc04700922fc43778be48a0715a465344d783b61d1461e86bb0dea15ec5e78005099e062c5f58bfd0ede13bc25b8517004a157c81b8cad09ae307435c8fcb1e461d9c7c9850306c217ec2a2864f195530766e981cd17d92ff60ed8c3d0d7613dc64d8bfd0b912fae28b84cf084209dc5f58c9b05d213b42588f330ab6177c3394beb8ede32ba37acc7d0ede31ca35dc0050a2e15ec0ed8745187a2f3c01284cf0316136402580690d721adc35d8fcb0d863e4437a87670e2e0ef46618c7d183a12d46468c910252049423f861d0c9e151c2a28697033e0d8416890b903c63fac5f54c1d89b2049c09285030bf232443c38c8f0ec2043c60e4cc38af6076c3a28bcf031600946614bcf979e2f1c2b48bd900561dbc67e8bc8987b1d142bd81db0ad230f45e78bbf17b200a43b78bc9178e33f6025818b1d6130f62b487450af6062c0ed8025187a33f40258e4d00d21ae47918c6f85e630ca61ec18b0856108420c8427187a1dbc6238e4d008e03045fc4c3d98de30f23a2c7450ae62f323a2c57b031600943a28573192e31dc661c04b1d611d1621584191a8e0dec00284cf0af600940c581db1c6a145c2a28ec10e8a1ae4791857318ee332c7eb864f19853b062b98cb29c6b15cc2b48cbe9a8f15ec0c581db1a8e33f477b8ec10ad231bc3768fcb0ae61d1465f4e059ab2)) (q (ReplayFast.packedGroup 6 0x2eac6128bcd031606146708bdb18852f365d98057175600ac0318ca3179a0114006828104de04a403486b91e463d445e7848909b23e4c67083611b0a310c0d9815b013642d25e7cbb300c6328c5e68057175600ac02280690d6e3e4402f8c25039632ec21584190ca6334c2408399018a0e025e6cbcd17560c546518bb30032003426f4bcd8396301a5d9c1cb19762ebe06281da89bf049c09480630041072e0e58c4317662f541c2842b050209bc20c8129190a0de401a8baf19460c3c0d9809b179e00345d5818518c23e7426f8ffb19e92ebe0e58c43190a131401a8385083210ac1bc8bcd17ee2ecc5ea8bcf17560c9c0238baf0d7d2f3e140826f025200dc0d9809a975f072c621818919c22ebc6304b8f898a00d4183cf9f02b5072e0e58b8f1756015c18382e9190a0c3c6514b8f971e072e0e5805700c6017c6128bcf17562f6e6308d77022e304a5e7cbab19c2062c1c2835112ed072e5d98bd5007e049c0948021179a20f4094812717662f5401f802105d20e140618c611ff6072c5e78c3b06a12f3e1748ca30842109c1ef8c250786218a5e6cbb301722f525d9c08117662fdc5dec05b03b512660128498860f049c094830697672ecc5d5808100ae00125d9c09d070a020403280c89763046c6124baf987613a4210842700c63fec7a58f33067e0f625c7c32719092e3622a813a971701048604b8788760a6c325472b9dd20b4a393c32d066a31f2365c0631ac5173621d864a8aef1b6c3c9864a891f11547f38ee51efd0ebe240814c8007076c001805b17150bfe272860f0a150bd681b8f6e844b139430b850a814b006427186ec8007076c00180631735000e5de8ba3170e0a04137800303622e440d082ff17b624e2001c00303822ebc0de9041014a2e9c11284ef03b6017c5c782f7170e00645cb872b1c562eac28b84cf0aba3e9432f85770bc217345d940a583b6017c0068019050209bc6c58bcd036d000e5c38b970062076c5c38bbd1746017c5c780a50502027413b81cf05fe01140bb82f50726000a17acb9709020e6418683451c562e9c5d584b7075e1c6417a43af9f221d848674003972e076c5c382f7177a2e8c02f8b8f05fe011400182e300e20034215841906c20e041d7872721721b0434c848f029e3e4c3658b908e4f067c5f443af8e321c7434c86c5029e022c5c8819f20c9000e2408071008a000c0668b8d075e2e5c5d884c105ea377438c46cb9b0a1cac5d342ff813a0322052c1db00be2e3c5c38071008a049405286cb0e4e2f3c5d784dd05fe230a5e7c4ef1ff22e1c140826f036e2eac0d289ac85eb2e5c3b482f5061a0d841cc4bbd83b6017c5c783c107c2108421382f707ae2e1c140826f177a06f40e08baf179e06dc5d581a513ed2f3e2778ff8979b145c277827704fa131c3768da91f4a174c1234bbd83b6017c5c783e10842109c17b83d7177a05cc5e683c1170e0a041378125036e2eac0d289cb01ea22ba5e6c281013a09dc0e781db00be2e1c022800d179e2f345f4c1a120ca2e425e6cb9706222e3c1e083e10842109c17b83d713c62f348128352979f0a0404e8277039e145c0ed817700be2e3c1e08b87008a003400c826f083209f4213819f0362133c7d2816f179a1514849857f206e19625e6c361172e00c418890b90d821b147c8871d1ef60bf25dec3e10842109c17b81db00be0f5c5c783c114a92a362eb83d48deb049c01387251aae2eea280c4850cb10c2625684a3072615220edc2ef018e076a177c005085610641bd830909de14041778cb70dea0602177c1db0a02001420c842705de133c01d816f18aa1a7c41cc20f07710bbe280830903b6001428b842b08320dec140826f084e06c441c813f030e0bbc01c8549099a0ee23b8c319064a31ca280c573000a10ac20c81db06f60c2427781810dea2a34140812704de04a4640836700622ef41748021007600e40d88c3f1822068426287710a02277c1918cce977b32040938129193e0c3c4278bcf164d1bd62778517084209dc37a4a8d861213bc0028517085610641bd842104ee06042b98bd10deb131c6d486f50a890c265de8309197e15a465b430983b60a0413b83090076401c546430983b62ef4184828104de06c4215841906f627ac49c8bcd06ce2efc0c38bd0979b32040c38c328613067c5e6830910712f3601d90c086130c245e6832517a2068461f4bcd824e04a45e68bbf17a2061c3e68977179f01b40104bcd834215ac6234bbd83b60a0413b84e9151b436c0bf4839979a068409f430986122f1a3dec42b084210642138bc9034220e23a2c6790cb11bbe1878c8086130684619430780760082177c12702521ef401041db860e076c1848a8d05de2e7c64b87cf177a13a43778cbf09ba012c00284c718ee060418a80690d6e3e4438b83bd179e1d146ad8c210ca632cc30a850a8e8b049c13b827d024a1d125e7cc3b1ff630843b08cc6977b061409f8c551aee30ec604811718411bbe002851703b60c1c1848a8d09c6157c0e680c885df1bbc3e786ef06120bbc5e4831b060e076c5468bbd09ba38bc5ec4bbd9f3a06145df8bc31aee30ec5de42ef83b60c1c1848a8d05de0d9c1b08005098e15ac6448c910a2e138c2ad85450cf236a2377c2ef170e0d9c5cb42ef800a076c1838309151a10ac20c82ef06f61bbc5cd8b97061e) (ReplayFast.packedGroup 6 0x10ae17a8029005630cc3b481ca85fb00a401581290f9e30cc1bb82fc85eb0bd4215804b013213540e58769017201a435b8f91176a012c26a80690d723c8c0948f9d0d7e13740cf809b06c23e3464442f58856072c01184c70a2e0bd42a280970a8d0bd601181cb0a2e131c17a8fa509aa1f322e7c01909610bd62718517095e0bd2215c1cb00460264215848983b6131c27180190a2e12c413e84271b5212242bf858f0b1605bc7d385468913131c27180190a2e173c258442b8096135403486b903b60b8c011842b084210642138bbd00be3e74244849509ba2f645fc8c271d0601c434e80cd17d51ba67c98f1b02b51aee1b0876081330034011828104ee13a404c86bb039e05fa35fc6b90d6e3d447c882fb091213740ad8c468d77003434cc0b903b5026601184e9001a076c00981cb098e145c04c8fa48bff108413b867b0ce9026604c851700260bd613784190ab60bd437a44d789ae0c541938c9689af1bac63940998a8a02642a342f3884e003427380130396108461d86ed17620f6479740fb801a3d32011c0fb00460bcc190832d0e4e31cc1a3800d007a31aa1a3c2e909bd0bce01180fb19020c9c0628cb6809300fc0104023804603ec092834705d2137c1798c5d00922f7a179c02301f632041a382e909be00fc61f84c505e50d1e640802b09aa072c0948c9f00960d1c61f81af007e026c1b08be4868f3204262804b05e700ac26a86be804703ec0e58023005600a4179402381f6008c1a382e909be00f426b434781f6008c17484df007e00f427a8063096e15cc26a81cb1db217fc6008c090ad20ddc60a851721ba1dbc5f18c0d008e42f45c78c17033e40dc1a345ff89aa008c07d84b70ae6392427a806300d2011c08e869921ba15a42ff4699808e1aec5f745ff8856108420c842717f202ec65f44d7824a4352179c7691865008e07d82f309ae008c01580290ae6072c0948699013606bc61944d78ae6135c26a81cb0dd2012c03486b91e461d7c1b085ff0d311d7e26a804b00d21ae47a88f23039604a404d819f035e1d7c63746e989aa072c0948c9706ee02ec04d8bed033e06bc0238c3500d21ba43af4503808e02e45f644d78396145c0498095007e00f426a812509ae1ae4034804b0092307c8698c5089af13540e58f511b56301461984b902ba15240fd84cd19190bce26b850309aa0bca3b0c19f01351a661bb8c7689af00ac26b42fd835e026a07dc1db00b62e4407d82fd0d32327a37ac42104ee09f4213857f0c9e19ca34ccbed09aa2f240e58bd51ba61ae4361802500e2133c0ed800d003209f421385030a2e13bc7d2855b02de05b40cf808b06c2151437a8cae85fb076c022800d09aa0bf419084d91ef21a6237ad0930cce15fa34cc4d9064213545dc8ea10dea2f0a2ffc4b71f250bf60ed82fd00be308a17ecbf317a2076c07d81cb001a2f342ff8ce509de0114267801905fa067c0b642fd8396145c038802509aa09bc20c80690d721adc3618f9101161d841b08ceb05ea151207dcb9103b6011426a81251f4e1c945ed80690d721adc7a88f910f7a0b8c4a181bd02e6017c34c8c3f17a22fcc611814f1d060684038869d0912222c07d82fc8d330b8c0ed804509aa1c9403486b70d8e3e4426c82fd178e2f9c5df8c1900e2028407d80fd0f821a625e3c1db008a12e426a8e4d179e2f1a3decc9f0f7a1d7c61a4bdb979a327c5eac32d18e52f3619090e4928713547d38942976b2f9c7088c46928724e40e989428deb01a46e986f497573cc43254b9180c6076a2bdc4ed0abd13560e580a5814a13545c884cf0ed2076c006817d02de083c02f818b0af630425c8c18b030a30fa26ac0a50676000c5d38769030e2e420bec18b18b9029626a87690676000c5da80a509ca05f4263850b0c2a2eaa5dac0a5098e0892052c0a502fb13543b4805f03b5029627484d50ed2076c00684c702de2ed4052850b04960a0413b805b039e05f25dac4c709aa1da40ed800d02de0064140827704fa109c1238ff700b605f40e785170962163c2bf4769807e1da226ac33b09d213545c98bcd176913560c284d509d2312c5e6c4c7176718a42854bb1850209dc7e8903f1ff52eae60d811b18b11a96352902c8ca7194c65b4769899e06bc0b646ef80d60bba329c6ef193d0d1e13784190a96152426686588677015c177c0c701860bba11dc4eb0abd072e0e58cbb17662ec4621833b17560d2467081871766072c65d833b17560cf4651834919c213641a38cd3190a2ec462184c5061a049c09287690e323c8c7c887650ca642f46128cf500aa08ec6304769976632145d88c43098a00d425fc30d0ed10cee6428bb11886131401a8bb3061a392419d8ca3009632145d88c43006a2ecc186818500d10cee6428bb1188600d45d9830d039632ec19d8ce1031212fc0348bb118862ecc64284c5006a0c3472444bf897e304c174804509be00f400244bf839632ec5d98339097d2ec65d8803b175601046098125022e31848698c2497632ec46708bcd1aee31825e6cbb3176233840e58cbb068a334c1a48bcd17552ec65d981cb197610642138bb117560d1c1d88bb117561a7c6304bb19766072c65d812702522f5465182e906720084669806117612f560c58bb300963214015830d1d612f3e025802b0d7d2f3608e8c12976732145d9805700be)))) (q (q (q (ReplayFast.packedGroup 6 0x47c3874ea1888e196c29b8d469d0716e47f64e4d8dc23926367812099030b1c6404e4390aa008261fc455057a3b9c3ca8c3e9c730864268821c928707ac4a14e358436133c6044e338dc2047e367811e9c5f1e7437184d69c231e54331422b85661bf411587029c0b0fdc7764ddd88ba05126e9c7150ac536ae22e81090289193636d864c9b23109420b83b29ac7117c77e4d578da60b4a104c27b041206ca6a3c63f075e0b6422f84eb1891342e7ff82de99fb18fc1518bc903661064108865c999f0a8c1018cce99f712a4256855a8abb13bc2ae4cf58546169429f865699d7154483445d185363bba2c7c3a30ba2163c3924ce985b22f0c309869698870af422a8c4320d133966a281871a29338628b8bc8972705f45c94cd5862634b25f7c29b17dd32ae0408caa986b0a6c21d8c3499a70464685464d8f261932667c1a9050d331e3ca86ba99873e6428584e50ced32fe13d81b09977142c7cc84e50ce132de22982bd0d7603f462146cd85361b347774cad840e0a1a655c6b10675329e02a8112868f058c1a34ca3a0823ed43384c9f839e13bc64dc0570301325e06e8220991f3b948344bf7859a2fda646c5d9075d32262288652990b0b2c7784c818bba04241234c7d81ea08b2639c4551efd10de21b83690c9505ee7da823302f6017c1ed4c5583d6167c779864318a931be15582d297df3bbc2b180dd17dd316606e8c5898d7110c824418388be0b3c0c14c6585221922630c5e90ced317620c905700053166040812a98ab3bcc32287be83730a8c0dc821898a315647b34bf78ab2155c5fb4c4f899e0882624cefd1edd305e2ac84f31785060e60b81831785311e327821e8f3f2e9c3cf4c439dca04e261fc6631f5e04e261ed0691e8e2e3261ac64b1e160cea619c645032e0a1a2cfc2a302c6167c10d426583ca1c0a115c265045530be09381ed1de102d621d829b185e04ba059c0b5016530be7858562984f15e42fd86a4984b017c0bf4c239dd204d2610c5810c05307e2218378983b0abc39584d69837145c0d94c19854609ec10381b0982f0bc47a0805b05dd060e0c18f4100be051260ac0f90241304e13d826d05022fa2608c27b04da086a059c0b30041303657180f711d11c960f7857e8d4b1a943924c0984360874603c04102d9301629689ee9803175c7ec4bfd83da00825fcc59f0c612fde77881ef09611f3622187cd07612fce1438beb08592fc63b4822097df16041104bbd8bce2ef25f6cbe5039d2fae1ac835b03392fa66c8828697cf0abc15588e897cb016c0c04be383de0a1a5efc4a1093a17ca5e4c2a317912f6e00d811297b308ec1d74bd586ae0d3402c8f3297a3015c0bd4bcd83260a8c0018efb036101e603c819c979306cc5e3c203050d2f0e22f82cf0ced2efe2ac84b0977b17842584bbb873e0ec25dcc1970a452ed620183b697630aac3784ba78d660b4a5cfc56301ba16041db4b91855e04ea5c7c5570a45250e16382868f9f03f422981388f9b108c1bc47c18a56418a3dfc175096106e613d81b88bb7081c0dc45d38ba6176c25843ad83d60eb23dec1851d051dc631e8f6a8edf0a4485546538576413a17ac2f50ca51d8622990b28a430a4c29041e982a607a20c8c15103211bb614b86ec8cc7115433146bb856e1aea1bbc2a506ed0cee14d833a8ebf00d47c6472789a242c2392c0331fad1bd615e8ee70f2a115433181390b5a03b41ec46ef88620e2c23546ed887242ba375c43905a61b4c85746e9886a0a4c1f784691e3e428a331c2bd0cc51afe14d843b0d363bac09790190ac51aee2288fee8d6f116416486728d3b113423445038896137e21a846889af114c07b813889ab113c31e846b1ed61d342a88ee71f66027409d448988d23da433143af88be0b3c33943778b36195a03ac1cf00ea405a1a3c2a3201a086a19dc43b02610bf62a1865a85e7175480142ef859e38e2118c4cd219908be1188261045d090e27286150a1d01260938129009103ee276855a80d311fc34640238b321962001c00300460cec07d806917360ba426f82f3172501a619d802300d2000c26a8ba3173e0c5c17b834f12ed03ee19d802300d202ee5cf8573174d01a619d80688133026464d8c97064631ca04cc09918fa0c5c63b409986220c3c6594027898a02ea001c003004e016417740038046000c013833f174e0ce412140038046009c0018ba701f60d1a001c0230006031412140278046026400180c50132008c121802685eb1dc464b831318ed02660638027013215cc64b409989aa026401380c712ee0c4c18c8c76804f009c011833b174d02663778098817700d43744099804e0d44034c023018a000a013c023004e0d2c0e584c71726011e2748e42804f072c26384e90a19008e013869d0f06009c34e84d7004e008c186851104de09dc313862d05be04941d7402781320d1c04c82f5004e31cc02381db00b6009c0e5802301320bd4639804717920bf426a81db008a01a435c86b70d8e0b84140827717da12240388ca7039e0704050805f0f7e38cc60f404789aa072c09483770176026c5f681af008e1aec61a42f58d3a009c0e582f50ed230d404c84d518e6140c35dc02900d21ae47918129171e1aec7c6469d85d2026426f442b80563d5217ac1db00ca016c064402780460bd4012802708561c945dd8d771785) (ReplayFast.packedGroup 6 0x46361f78408a3170b4c8908712a1f71a1c87d5189859a19c2181c4e70605461e20185050699148e29b8522a30b14f42d1865ca3070a2c16951818cfa30e28bfc2bb091145f60b4816b001a12740c049db851e276a2cbc2a70b2d1a463048690971f066c5c750a38526428a8bdc2810006149413781b689ab0af426a4bab88662eaa8b7c28f22dd45e6155876e868f13241a347a785761e9a81cc44d207211a28bbc2b1055a0aac518512da28644b48bacd27064a34f28b9c3ef07ca280a8b8c2970261276e14b89da938b1bb44e2516f9aae04c28b6c44d089e112c490516b9e161d728b4c2af09ad3b8e35f833b04f63b8a2bfc1ef0b2a15fa3c0c2af0f01459e36e846aa2cb13d425849e987da27a28b1c3ef07da2cfa8b0cd5b07a9457e0c58e5b062a39928aec423082a0ed28adc297025d4566152865ca07340e43a6515784e609a410d515583de376a8a9c40306a945461588770a29f09ec0f58bec93b70a6c4ed514d802207b40738ef69f0f0e847c3513383de44ca8a5c32d1d29250e09289428dd70a5c3755149972a062c62f5147851e04c28a1d1431d360c547555145a286349c1898d2ea2870c841968e8ea28314940014d6f834606846b74e739a36062c739513f8992132c10d42098546082289ec2a521261972244c44d091144ee22383788d6b0ae48414137889e1ad409b51399702026a89bc09500413e1e0f68f869d97133c765513584220ee2899c5951bb544c61f783e507da2cc21d5c3b3042e0ec21d3c3ab074d276658486ed13b144be34d86eca25b3a9475983211a6d1b7636e8138a107113c8418138978f2ef433b420b84162f1a6c7c64103d6363a895c3ef07da25f2894c43308622c2a893cbfd050d449623586dd0275448e1558a2ca2431cd4204511f87de181288ec3e507de2c625edc01517b512be25784a90be530f63ca8ee703260b1461e50578572415a7e5c58d1f9541f6222907ca22f03dc1f482b9222d446e15c84d6a233017c1eb5111888a3df432c50e1857a03d488845cd85361a6c775833b0b9a020487051179c9a135a88ac6531e0a1f02889c4390a41444677d8c72a21f0e7437a510d9e0a192a885c43b1fa21d22797c4c7099a18c2606cf2f181944262638f10a20f13442d5510588b619d22cbc53f0b2e195a750c1251d4103f615a80fca20711141d8505d81ea4172880c45d1fa540de1629036a1ff3f7487ed05f1f7e3ec47aa4e33856e115407a8e330271431615f90c4a1970a8415f90caa1f70a8401150f98516080287bc2910c9531f663985b50dc21c0463e50f5856a0af45774c7d83ce31f2717c2bd1c5e40ca879ceeb0f8143c66028b570a5e282a602c52b18090bf615382fca1df0a9c2c58658a1db0a9c14350eb8362145c874c4cf0a89439e29c853f1779351e0928d471e4943062eb90c0a1cb176433b4d478a72351a871c4430771438629281b4a1bf03741dc4c1587d230520fec29301c607f429050dd807a03aa86dcf090e1915f62be83a503e943667d78656a1af226c818c2c1053e40c286ac2b1219d3ba615e8ee89e2b0ac478a50a983ce42a26e6cd3b1b9a045c6ff50d39dce1e5461e5061851642da115c1e704553bbe777856301ba4182868c2950f81433e6ab8520a1971a1c862c24d05bd008e2228022a1872db42a98a568f3703e43cd50c187ee3f4a85ec7990d361482115c63d0b6a08aa85bc2b105a542d615582b115dd42ce07b8120a1630bcc857c4470a7a165c32a4c6185923182053c4470cb6196429b853d014d42ae27384b0a0fb166432a4c8d8cf232326d5c2c71b55418e3408672a0c31604702505d856a415e37e82289c93392436a504f87420e7c0fa5017a02e401a3cdc2b70b821e6c35d50498362133c81e504383e20a1a81fc1931e0606cc01f84cb02dd40f601d816ea06f3b9c3ca8c3f04f630f2818c1931e121e6436f8c3ca05b13241db501b8aca192a80ccf3508463e0a80bc6db0f263bfa806c59d0b1a2efa803c43b0a41400e2748be49e130a6c21d869b1dd63c2261ec2bd18793ffe36885209ffb00e407547cf856a1f3a784c33b1e12192a7fdc6bb15553fbe34d812e845b062473e41fd8daa1bec0fe40fd81fa114c116904302713fb60ab8e189fd713242d54fe785820b7a7ecc5631faf10ec7e8c7910d6214827e5c59d0961193621d829b0c9a0cea7d7c1b703663e9e01f8e1a9f3f061c0c28d1c9f3b0bb41d84b81807e00f410c4b799f3a2e042dc8b789f3b16d42e08b749f23172c3764e119c221c2a5dfc557177d3e3e08282ee9f1b13bc2ad4f89854a38d432e4f85843a010410d4f7b88aa0af409c4f79854a169c222865c971b0af45c64f6b81d23cd27aac4430702108c1dc4f53987e1c2a7a6c4a70a153ba61698ee918e53d1e20d81449e7f0c041aa4f318996132410f4f2f81f203d448d44ab895612942f94f2d87ea0e7479a4f1b899a151a0b3c167043d3c563cf86649e03116c33b4efba08608a277bc2191c7205b2647cc8f18e53b9626785468b8f19142e34ed9873a0fd4675c4430761089e263850b094a151a0c6c79519d618f415a8ee70f2a2e34113809d0e0606340e74ed3820a03fc0104ed180be2fea760c4431c09089e15b84550cc6089c09c4be38c862f8a758c03d007e087a5fdd01b039d1d16152859b0e891c3e2218bfa823f)) (q (ReplayFast.packedGroup 6 0x130467940539aee132c5ce841f04f2190413f8425069638b44c0871f04860f7c029824712f205144ae88e30b8230a25e7cb9d17c21da45e78bac98b7132c5ce86450c8618fc320836512ea1f244c6840307ea0ffc2588989130a13942d9868d1a091d962fd80690eca32e46bb8c568ecb01a42148c0f0ade32f225ac7650969303e322863f21d12f8626586450c7e15145eb4bc581862f122fdc417084a0ee46c89107180501a603483e120a601a41f091b680d301a462d8be100d217ec23f8bff0c2231b25ffc63f0c821a32034cbff0bf6303c0348d048beb18ac2fa4c0f981e2ffa633c417084a437a2f7c6430c8213cc11c85ee981f441c20b842507721864107823904a92ffe2fd8417084a336c1d8860d236117ee5f086a50bf501a631580688d4b18fc32082dd090a1a4a2fdd1a90bf62f848dd91a7070a2e740638c5b08fe190431f9149130225fc4bd8433089a1dc412d856f175517ee2fd8be100d218ac8dd86450c823e3463345fba376469c17b8b9d0c82334463f8cd706a600ec62d869f19b215e42fd8f0d1f5a05bc60781f70d492f868dd91a719da340464a8be10ade33e25f0c4b7173a191431f8769099e15147728be106c2067c0188f930e3a1b1485c86bd17fd3eb60208faca37715a48d4d1a719a233b48d48068a35733b42fd8d0280d318fc3208068a35318ac62f51a79b0a0d148abd1b720a733dc6c84e278aa62cba65ac6450c7e1512214c429082e0dec3b48378973b32d48d58ba5173a0c34288862722ad2e767138cb52356414a5ccd1a917322e727cdcf9b17420c8464c4e27996a389c1908b9986262e62713d1ab196a469c5ce4cb580ae0c347134c9da37646f464e830f196946f61918311193146ee63a8c7b062e31fa8dcc28304e205a40b784cf036d1dd62c487730eea1d6c3628009011542ae26590aaa3570c347ea51658c8a190c17491649feb190c3208ff4896b12d47de85f923553fd627985ec8ecb1d947918ff4a36f105c21283b0a363190c31f91b09feb12dc7fa4cc18ad233028dac57318f53fd61968ff4a20f190c31f82110c4a441a8d9c573198146c610891068beb0b742fa51af8b6634128d6c485196942ae322864305d242aa8d5cc5b21ba31c28d4c321234f0cb463a51579962325418a8bb6a1bb18fc32084830d192e9686e8ba5193a0c5463f50dda1ba2e6418f8c74a1bb0c441958b9ca0c7418c18c832518e9418e64c831318f5416e2b48d00a0a73284641831517513e9e1c5852b17553d962218e899eca0ee2726cf7718dd364e2a987709ad30a642968baa97ef19045fb4bc7853e3c225abc2c5178d2bfe152844120b52bde1619062950303d47268f7e82bf13140af49e584223e9a49dc2a31de230cc2af43bb80aa1c7a1a4c349077634d230ac61512763ab418d8eb692770c7c1988ea88c2b350469d83171a6908161028ea91d260c8c75643bb9d260cac75643498692350418a8e9c86930c4418f8d2a840b081474e830f1d6d081617b83171275009e30786170c2a39dc0138d2102360d22013c9e50c2e183c72f84e5004e39c40618d69040a399c02c83ba840b00c42b58e871ab6015c0bf86bd1bda06f46c9805104090d266ad8dec804f009c27283490a19279630b860f1cbe185473b84e5061a279249dce9906223aa2013cb57004d088e7318e550656345a013c93b098e141c3078027044641f457f4223804e131c283860f03c241f44bf40278c1e185c26584c70446397c7428e190a5614b401342238c1e185430586170a0e132c263893b044607845408e891d0a386429581fb15ee36fc20a844307620e0406a90dc844707dc2598e5f1d0a3864295852d006a088a790c44307011e7e3cf905296af183c30a86170a0e397c2728e7713cb0c441958d211e42399a49dc4c70996141c30b860b0c2a183c49d89e516ad38ce21e83b096ef113c2358f690cc52d5e8cd8d0b16ae07744f34b5796ee469c063814b1a16466c602915716ae0e3475b4b5794162ad45ab8157071204fa5bbd19b0296051c03383ed07ce2ddc49285dd0bae0edc5768b8301ba38ca8d3c0671a35105621184150761467e21e83b1233b106c2434e699a3e061470b49e5898e185c30789e51d09301606380c306f927963078615180a182c28384cb098e39a429691a32342467c4f283e5233a278a8cfc3ed07ce46745004c059cd2131c26585070c2e183c8cf814b0a5a14ac6028d0b07da277a602cd0b1809467e26386170c1e3a12734c6170c2a183c73b493b898e141c30b86150c1e39a48cf91a11275342e14f8d0a9277183c30a860b0c2e141c26584c71cd2467c73b8e850a5a469c8d1893507c6110c805893aa34f24f48d1c0970369467e0a5919f0a563a128cfc975130e0fb473b4e698c16131c30785070c2e18548cf814b233625fc4d183ed2336262c4bf8399071239a28cfc5070c16131c307919b12fe18548d189a3071a467c22183b707620374211839d07022674040844b086a04b478f8466a2af0a748ab82dea34b04bc14b893ea347131c307861523430e5421f8fdb090d467e1f1899d233b110c805519b8542195a8ccc0f5056a420a776c43d07e63bb28cbc43b08ca3c742b15035a15a151432290348b9717442e58138a32b14842e584d6a3270ac48c8c46b231f2e9c3ac50b18cf241f41d785372161) (ReplayFast.packedGroup 6 0xba43e8830f064a34bc69a876d1a611f4618684a909460ba46958d271a460c643b68d288f931d9c326830d0952128c17487d10f921d3c2fd8409064e0c6c1998e931d1e1db474845fb865617ea3e4c64d0d363bac414833b170e0204292837d00ce1f223e8c64d00ce1f42414c64d061a12a425182e9164e2e7c2fd8e991d1a0c8474a87efa1021db6313850e8ecf19345e280c70fa21d9c0338013003e007400c8e430fa20c3432384ad0952128c28685450a5613fc6a14767978a193432384430ece1db43e88385095a128c17580c501820e04292854709fe15d40eb81e10aa21fbc7d98828906f20dc2e84bcfa2d61bb25e2c64d061a0e645e2874f1dd62e1c29280c517970bac7904bc5870a19341f6840897671d3c204426782a2054c133470988761c245c34bad8902120c23884791996333477e4ba19966121466e4b3da35a337a42bc2eb0f17110c1c9837a8c9b19342068b3d10791936206878b10cd1036326883d0876215c206884f107a1d3c34d8eeb06762e1c0408525151b0e4c1be440d881a2a343a78b9f8d363bac19d836b170d2a36326883d0876215e204846b10ae0fbc43548578892215a4bac09d0ec11036206864d0e3220f421d8a8d12ea1d3c433885708d52e262218f9c951b1124326843b151a11ac3a7883d12ea1032546c64d0e32219a42bc2e905da112c226886310ae21ca4bac40312e9215e1fe8a8c881b193438c843b05d6219c5cf8b8906761b5c34d86db0e661d3c3c9846b170e1034292836f183e215a5c4c081173e0bac5c48f83109d2e2632687191712219a5cfc64d0e32219c41e83931712213a5ced18d10d5215e8c6885697130a6c21d8fa70f8214ac20687088e332e24242847b0e312e2674c8c7b18ee2cfa471c4831d31193641e864d11c62cf61ff886693cb0a6c3e048e38c9a10ec4f2874f11c5279634d8eeb070a0cec5c380810a4a0df44c448e387c20fd459e84688c9b0e14174834d0952128c28589e5070a0ba41a6878b070a191c25684a3003e0064009801d0c9a151472188e30a563a8c3148e5c967f11d423e8efc967b112c431487787de0f9443b4b2785361a6c7758437067527961c2864d13130e2c42749758d363bac5cf85d091c70d9c1b28c34906f3c2c5c3478b85da10f43c583b30f8f160406e80b48f170bb471947698c82116477e476785da1a6c77585d10ac603742c083b88ecb020461a4719992232542398efc8c9b0bac17684430762307c1bd85810a4a020432645fb85d20cc418f8e8c8beb108c60f4235846a3fc22b6c5170a36073a260c49d217512f602b871e860f012c0148306896b3d2416290c888530a6429684330c950ce630484cd0c9e3eea121c38b164d03ee59b8b3f167a11348cb406985361bc45c34053890617d2019c03300c613d4855806900ca014c1c28fd51e660fd41ab403380d201940298385085200cc5ce8c7501f632841a88339194a1da45e5836704850ce60198c7501f63284029838500d201941a88429173a0d94121c18b12e903ee034803318ea0194029838508522e743228643099603ec65283650aca32a427184b1106e3e646588627069d01a601980692156014c1c284290ae2303c652406980d200cc0298ca101f615b465240fb80a60e142148c0e80d3014c1c2842900d203ec6078bac81f7455c02c803b01f501a65ce80690486320c05e8bf5018638ac5e942438ada014a07dc34100dd01a6029856d1751014e034803300a63284265824309d22ecc6584053a15601a462f80fb00a5090e0198c5280d3014c2b7806881f7107c21284f5022a018c7f482391e963ccc19c83d880d300cc0348ca501f6328432286410ad23e3465440fb899e32d41c98d8480d342ac07d806919c503ee322864101f615a46788069899e4592029c6450c7e10a425a8033193242ac38c403380d200cc02984c1097a32e42fd8cc50eca2e743b484cf03162e8462b803b204e3eb48dc8cc90486302a3b2c4c100d232f425e87198ade32e22fdc18b17421a7c62b44bd80d210a42658cb50996191432184bd09d212c225ec0131b161304034828304e2105c21281b718ae35dc25e44c18982134e32286411f1913062b580690852303c2b88cf0897b27941dc424383ee309a029c0690852191431f82431906132c0298243190601a463d86450c8215943b38c8a848701a48da40538a8a321a019c069006610a4322863f00a643a4643405380d200cc2b88c7a806701a421482e3173a1914321863f0c82014c0198243097a130426585fb06ca25d44c587c90f8e26347c984b10e32134c28284e309ca26242b2852719fe16bc3ad45fb80a603740348c671b22441c62b44c180a6037420b84250f16090c03484290c8a190c2608cb906ca1f242b28fa519cd13062b7824380d210a4322863f048612d68748cbc8487014c06e8d9100a603740348429082e10941dc8573173a12d41218993080625da25ac3f507e63cf2121c243131e19042d9899684871344322863f0a8a19046718f811aa1014e03484290eca014c1b3898280a71d942fd8cf7084a105c1d8806908522e7431f864100a6090c1b2897508060ffc2b6868d19d9090e02982431f5a133c17bc57319c5090e67b824300a60f845e28c63173a1da45c484b517a5090e679876917b9014e67b82f718b6014c5f08bcf0ed2))) (q (q (ReplayFast.packedGroup 6 0x641758464908f103425684a30a8e149467d884710ce000c6a1484799f610343e28c67085e36c23e9c3131a891f1625684a319b615220e5c64108b211e425684a30a8e0bac77e8381108e072a217ccfb081a190432684ad0946006417587c50fa61a0c33e8547028e10bc77e81cb108e11965d78378885f110c217886707c208143f188590f6e113c6528464908f21543f1852f10b11f4e3e28cfb0c8219343e98c0f088a450483747d3881a12b425185470c9a0f843e9843d08860d9443347d38fa6052c43347d3881a1f1467d86411dfa19341f0801905d62ebc60f87d28f8b33ec22c88670cd61044206864d07c21f143e9c4ad0946152483783648f8b12a467d845910ce200c326845b080e128c17482eb07263e0c0618b26895f116c203440d99f6190432684ad0952128c00c8013175a219c401840d024a319c0a3855f032602c417784af075e1a5c15386511ac510365d6814d108e33ec3e98bad10ce200c32084a909460ba420687c5164f142c1a847c5853e064c3e2440d853e064c43388030c8212a42518509081a32bc3e2c0c31a7910364018843081a19f475e84fd0f89211e25684a90abd12be1e78245095d1f4e59384ad0952211c2af83930fa633ec32084ad0952157c1538193094600640098d4d1ad703140d84d639a9a06ca3e9c4ad094615146b1882903c21f4a6b1c193053e03140db4847975a2c9c67d886710061904326840708b63bf42218398881b103442347d3840a1f4a6a8c0811e31350e22087689a7f19f417e4d3d8952128c00c801303b635340d84bad975a1932699c033036533fe15e90388fab12b425185491ef21f52679c2a520b1303e17582ed07520e9c6074cf1852e06940984ce7840a22223ddc44d089e1eea671c2a10cfa0b7a66dc4470a8d200e4018ba518cd33661458c6e99af10d46434c9987ca2bde2199198900736c4161868118ea1a041618af705be0a8425684a3053e151c009801f01d6322c176843519ae32641d983e108ce1d3c34d85211005335e21a868105862bdc16f8c8b0886262440190870a413266175838506f2262257bc01f002603ac66b8af708220bb464c83b299af004c00f80eb0c3218341db4cd58d020b0c63ac29d18e9332616185d9049a091c1358cc58d02431265ac29108963e9a3f8c2050fe132be1748caf21020c4c659c3211a4932be1748e8d0eda3a9a654c3e501ee420a652d12f0e9d319e0928c669107081444147f990861fe41f78c869933007c00982ed049e189430c80eb19313276167907899330ee42088af68ffb061c73547d58ffa1bb43ea4c9188b612ba645c44f0f61321e2338c7f9e3e428a63dc3ef233131de1f2919898eb093c16f4c6d80663532633c6411ac5144e289879304c22e9a38ac715217d318e1458c1c98b709247104c5785223072629c5b91bd52f1614e8bc498530a9410e4c2785da169c607c4450771302e0f385b901f92fd61758543012e3c625f0c2ed17bb11141d946d38da604ba5e9ce9906d635c25e2c1eb049208725d9c29118dd2e96222886e97470a3c7ca486f840a21ba1b2c20510b212b42518013003a026c2a687e301121bb46b58d790d360d945d94ba19e3e10225cfc4fd223d2e6e15d903890f702641ff887a972f0ac42444803853a200a43fcf6908c91c6e22c871a8c9b19342fd887e97130a4c86a4b3d8872465243fcb3d10fd2cfe22084590cf6121a326c2230c9a21ba59ec4a30952142a43fc2e910fe431c1a94b2780322eba43fc223107921ee102884690ab14ac29687da90a7115c1eb4829840a20ba111c223061a0064009806e88f7030c0da42239052088c23d82e91cc60c5472c422385d211ec18f822310530ba423d87ef061a128c25485090c520d223f7d143063e0cd41958e908f070c4418e8d288bf71664429415f806a057a23dc30d09520ba423d85fb228a1fbc69e45fb88f617ec174830d09520c4419487ef1a6111ee2fd847b095a128c174878310520c441f18b8910a621542a2887f0a5634ca414cb89061a20a423d839890a70bb48814783894612a4186887b05d2451469e8509095a0bb45c483b1082211142a28d3f10a61e0a43dc5fb095a128c17482ed062221ec5c483b1088a15143c18d3290f7128c254830d05d217ec18883291a62142417683b10822214e01383d48fdf3e8c1a4478390a614ac43d45fb861a128c2548d2705d2348c18e850d1a5111ee1748ba50fde17ec3c18311063e2e5c23d47838fde17ec1748ba50f062e6c23d47838fde17ec1748ba50f0611ea3f7c2e9174a1fbc414847b85d60bb423d482985d220a46938d2f061e34da414c2e910520c6c1938e8e90530ba474a83151d491fbe174878317451f2622782b522cd1d9e72684088e3310fc84a42058c9a1d9c04cc71905d20bac1768099175a120c2388479061e32bc658842c81331c6417487c9040a02641c2848517420c4465747c98e320ba464e8385090a2cf41888cb0840b0ba417582ed167e081423dc47b08e610b238cc2e905d60bb438c83850f92081423e8475193a026421647c9890611c423c8c9519223bf22fdc5fb05d21fba3b6c32d19a91d9e326830d0032004c03787670c9a0ba43e4876d0fdf1f4469183171a491f4619183111a591db618684a909460ba43b68d371a4a34ec69683130fdd1db618684a90946) (ReplayFast.packedGroup 6 0x17bc64180331882131401a82f700aa191432184170c7e109402985fd0a9a0d843af87210d5205740fb83b10c3e16aa2fec417084a42b22f7c57309a6330217bc18905ee15bc2b88cb889b30c8c0298cd085ef0bdc65e44b9834a2f020c4c18900a9107e5b3855314a9072e7138a40831318fc320862905ba1a3a02ac05519da31c40c487b7082e1094274877a831301546768c711faa32c40c48c95061e0c446668f2719bd062602a8ced1faa32c4638864103120ef40e58ff5130246bc4be41cb8c2e18b468283bf19bd062602a8ced1faa31c44bc841f084a30ec1ef81cb07ad015682d8fd51962015466f831d09b231c40198c4d0c86107c320842509de12e43be8239204e18342fb8bb71a060ef40c487170ec61daa25cc0050c8a3f54658805519be13bc18e84f7083e109468283d5077e17f45988fcb0c5d01566388055039718642f7405580aa2edc68287bb1faa32c400283210066313425c84f70c86072c7de91ab0ad215bc680823119f1072e1908033189a012c014902880ab1eec638828304f21f5402a82371f922f440e58fc48fab34147ea8cb1083e109461683df07863f546588979062632523ddc033030e31323bdc77b07711ede0198c4d030a12f45db47b1873a0fcc1d8464d800a0b140f58ef3185e04a48bd8b8102e600822fdc2c31e01128e002808f226d119668b8d1d063234621c3c005099e4332176c0050092076a174c0111f85090e1c68242840b0d841c38242834f02c40a64143851e31ba0a0c1eb187d026638590be803f1a543ab401d886a1a7400ccf7705d5004e6c0874e800b19341f080990292219c23281a7086a423c04c814910ce10d40028ba508ca069c09282ed10de17ec2cc83e107ee0ee426f80dd0e9e1a6c76e8204800b2e9404c814910ce11940d38125003a21bc31f8efd08ba21dc26f874d0eb200143ca86b3002620cc5d187f480270074411886320aa21aa002c00501322e94092886f0c7e3bf40a181411e6e0524232845d003a128c174801f00260bb43a787590d361acc34a875701d60ecc203801910ae0e4c06187a3a00a0d4200cc01d00321f9c83087d48bff02c41658f3688cb219c00e800505b211946334099813200740a6864d0bfe21ea04cc0990c9a0fcc00e814c813302643d84729a31e11a204cc8630c9a1ca4433840107fe02644218e2f10951ca600e8db08bff00142ff8d428cd70b2c7f14205840a007400f801305da209c419882f0c7e11141dc80dd01d61aec0978c89101a0a5c3f58ef30fb10de622c866e85d70a3c85b413788b6407a00ec7f91006052c433814705d61eec235874d0f2a007409b820519ce1edc32984d50fe104de0a3863f0f621fe4401814b10ce051c17587bb08d61d343ca81370cd6194c43941378ff2200c0a58867028e0bac3dd846b0e9e1a6c3a68ee7003a0a7c00282c11f66064c26a809d026e04ec7bf90a301da096c40c880b025e0de411f8117017a1ca2335c7950fea1e8c3354803829610d443342eb85d619f443742eb8296219c1618803003a0a7c002822305d608e416f47f9803a052c433898917ea21ba3f6c45f02e11f8e21a86208fc30afc1bc47c5889a194a338c3ef0819188615d8d92895f0b0c67144ad81ea1f22254c87f1fc90c2606e812e82e319f46d7401d8fc2052c4338435003a0e1425490fb095a1d3c34d844509460ba400982ed052e45c4097808101ba0ee45f08c2702e20c24439844d095e0e4c5e587f90c9e031c0d08d151c620c5471244af895210d414b812f01ba2f841f0840d0fa90c26150801d0296001433e8f251b5e0c2425744ad803a0e140a58b9d10cd12a621a84ad0946151c10287e309521a6c3a7918d08d6220c2268803111112a6376917110b202045e5437984923912175c005058619d46488223858619c200ec7e1003a1f14111814b10ce020417480c3028e0d3c1f08c8b086a0a5c8448130844720f400e8223088e21ba111c01d103e188411184ad09460bac1bc8547054212a2310c7ed195d12a625484a30c42142240fc01d01861f16175837b0f8a0df23f6c14b071a219a0d3c44d10e5007625180130fda00740b6813e803b12b425185490fda00740d381a30fc1069e25684a30a921fb416e8e6c81373afc2b48eb8803b004c00e8ec301362f4c0d38d708fcf217437687e68fdb052c4c488668fb702e40e746ab8d56192a0d3c1a70fb51f4e1418d328f4f0c641998d228f47154c3f64769806606c238cc0b11b5519ae83487a70cc911de14e8c5a885f0adc3b8440d9742428a1b2cd2b0fa634d20e8d10d20d1072e0588bfa800b0bac32683e119f600141c281cb10ce0d9443784472276319c1bd85430102322c0e843658396219c4c4800483a310d4234874f0d3604c414b87e0839700141c28cfb039610fc38c91410ed1072e32683ff000a20f41c4884e800b0014423840d19f6193400982eb003a0d9421781cb01360e540e8442f8882350c1378f2486cb0d94423842f081a19341f0886708121d6435984770fb21e043d1447788121d3c10284770d36077c1758019052e10d46a8813088ef20a40ef87e286cb00142068cfb0c9a0f840a4886718ce110c633844506c90016423842f081a33ec326866b000a11dc43384659006111434b40198fb21bb440f40058c820064009801d1dfa119404d800488cb)) (q (ReplayFast.packedGroup 6 0x10cc4ca482f8cf620ba5efc2a70a8640525ebc63f21d92f4e166828697a302e40d84bcb971a07048344bc1889a421a5dfc74f0ddd2ef61478439025d2ec6071887a975f1a6c3a78858975b1a443864ba9972617444b0c58112c12e9683684868e3719fc38d4ba3852242fa5d0c44f0e552e762278f7e973310cc6324b95a21e1c2a5c9cdd305a52e061f7909096af0fbc00e4b399a82380408b8dce9663115c1f98486964f14b43b74af7889e0fbc219846892fb0fbc57b496181ba3bb23d8c43d0f61257e1ce83f707612226155843502f9220e3ca87ef889a19923e8ce1105d51e8e14c852d071a2eaa3cdc3ed23311e0e3cc86918d36428a2d5c0c30b551a2e70b81a11acd143e21d84659fa22e1a17ac2ab02f909f6157883c842f0e4424341af8b3238120bec293219d04de22d90c081771d7c7af405b8bca211a024c1270252008201fc88305820a7416f8193185e02ec01f8125084e09f4210917b1702086410e8075009219346d0805700c61a445c9814b012e017c1ef898f1322016c218889918ee258202dc89712be03d41f282b5086a420a01fc05b012e220c160819302fa3b840b1805b185e00fc03a877d0aa204dc7798147035e0e2c5668905191e2d2a0d7c88300b60b0461780bb01860314306805f035d078e2278fa6835f378c6da81171a3105f602d82c103260a745f180bb035e087c26680b902b31c5c0e7413780b602ec160829d05be04dc0ac81af188d05667bc813780b60b044418ef103ca3bcc14e8c2f03260b7c09b8ee102c600fc03a85510efa0564802868b0c1e189c0a3860d00c6017c1ed8b6d181a310c48d879b11d105660c981371dc2058c02d8883058230bc01f80750efa0a7416f815902961a3406180c50c1a018c8a9415980b602e40a382c10326220c779805b026e3b840b18c2f007e01d43be814b17f6015c03180c502fa05644d290d7134505f659c8b3b206223f20acd15f08c904de02d80970176016c0d7821f099a0b042a280b90ad9016e4418ef305823bc40c9829d0362058402d87f101562fea02dc29d03260b045f1838700b63eca05dc19311060a7416080bb183245ec14340bb8582064c09b8ee1053a220c10382870092015c10b8c5d0842106421381250c9a058c01e8c2f00ea0b7c0a580c509de045402f83b101760fd41ef83f70a1e199c17a8b9312fa225205dc11501761e8c20340bb824a0b0414e82df0806189c17a81e302fa02ea09bc0c5110614940018ef3035e222424e853f098e05640c08c9b022a017c1a989890296051c379889503c604dc4be46f38fde44b43e887831a45078e4ae897f112a25ec64c897882b30b0414e88890a82131c24e84b3110614940018ef305be06bc0cf81f7037a120c1688c9b022a0d444c481e30de63d440ac8e291e7a04fa4c4cf9f1c2a062c688497d930240c44bf48898582220c292800303260a745f1803d185e1c5c03a4883853a09fc019821b05820b7c31f864102961684346487f83d6193432180330fa608c410d487b9c921742395c72b02710ece21e8f2b07fe108c1d94877889e10d41f68c8690e713b41cb8f4a8a47066c291486f8baa15648c4486b87ca11a2433c4b10ce5218e1d2810107b121762f285df04f121661f2850290af0ac48198edf05d51a7621a869c870f064c1c3485583263cdc1c3cf03070e06c2427c5251ef11b4e14786d305d5212e34d8eeb1ddd211e22d866e90870ac441ec28b0876433a419c69b1dd6174477c8648905f11642208673096219d20d6cc3b1fd20d320d4c1a9035a0a1a30bc65908220bcc3394225844a185c5ef4829834a022a413c5a71e511aae25284a7093a1aaa411cecb06f9207e15390ef0b2e3c9440cc53904f112c62758f250a2e12c2406c5d90d6d202e02e83049007145c27682788dbb115c1064467889e1b7423345ed8be6363c2f640778a3201dc1af4005800a42c23fcc00516ad1fd6002913c8fe300145fe47eb800a449a3f3c00522211f660028fca8fab001487347bf800a3b4a053c005014d1eee0028bbe8f6f001480640b3800a02ca3bec00517ed1dee0028be88ed700146094763800a31523afc005177901d6002807485e700141794049800a012238bc005219908c600282308d5700143df45d3800a174a352c005213d187e00290928c1b001482645fd800a40ea1eec00507b915760028faa89ef00147d244d3800a3df2258c0051edd09e600284b080430014010405588661134355405380aa13dc02982792292134c4bb427980aa09e40638569236509e613c855c89a7015426980c71faa418a2aec6450c821572269c0551faa2e6213cc4d300a601547ea84f7050609e40e780bd229203047cd89768bdf0a445d88c648a9b3c1433144178f221ac48514189831214b429589b683132a7429789c080ab062402a84170a9916ae5ca8033030a30c22a6c05500a618fc321854d09b246da2a6c03304e209fc10d861b0a21136630d8fea897b00cc6188c6903f6300a25cc4c70a8d105e31390dc85ef13a464d418998be014e02986a500a90576019815d097231120aec1a303422f5a029c189006617bc6208cb919061314029819f02ba2ea41938185060e3f54650415d850609c401980c30361014e0c485ef190632e402a84d9031217bc02a815d00a600cc6208185175212f46c8415d8312) (q (ReplayFast.packedGroup 6 0x1b6c3768c6f0fad1c4617082e5194117f62fe814903be1e8233dc1490f690db65ca884d09ae0a3c436836d0cf61c44640863d10920e2424282e118f11c4634282af09ae0b841718455109222141c484fb05a60fc435bc7110e5e0cda33dc2af08721d5c33d8caf190119ee31e817d10110db621c828f167e0e1433d82e10d6e397c3ab82d105c20b9412990bf20fa1c34292836c8d6f19ec26b82e105c630e435b900f1d25320621c828f19612e5626b87090a562132384c83b109a0b8417283890e11135e26b885782921eba42ac70d05d51f7e0f58c808d1332242c087cd082a14943b28f828d07160432585250f99135e34183ff09ae0e5c59f44d790e21a0c26b86891042135c23a86830d0a0ffc398c86910ae0bac5ca886089af0e5c1ff86830882121c22b8cab057a213443082fd0fbe0a5c26b86df0d3621521b6c73106d932ae1ff868319a20e5c220848708ae052c6554cd18d061a2422a863d05ce0b9421c87050e160bac4104cab9956115431e82e705ca2094175843920e932ae22a82bd0c7a03dc21c873e8d070e5c436843b19a2336c34183ff10da10f4243845910fa03dc224863b0e7e0abc6554cdb99a2336c07b886099b7115415e886d0c7610ec39f4cd18d062cc239fc2e705ca103c37281388d43114c8b483e90dc21cfc1e2468390da1a0c65786830d41333e3858ba28d4318ec1ff82e705ca10ec14d87050d421b4438587890dbe174429086491efe03742c08ccf19a203dc85f8eed104933467bd8139055e20c2667c0dd199e3dec4048bc5102d333e08c82dd05c23962341c63b05ce0b9421d829b0d060e5c04c82af07fe114c14d8b9305a601a42c0870d0a4a1a6c3e685d101ba3bb429588508d071a0c4104cc18bd23f4a65cc43b197132f62928f16842f10fc10b4cb9852218ec658c2e705ca02663828098995f11544384cab829620c2650c52b0e11326622c867f090d0f1617382e301ee0f1264ac29d1f5132462ca8278816702cc0a24c8f87de2c4a5f8cf790b4e2fc2196c32d1d3e0c54757432d865a0c847494bcb9dce1e545e54c2983d630a2645c2e505ce1a82095cd5702552eae14d8baa9913110c05a856301ba1e446558f72990f14dc13c4c85888a300a433c2c30542111c4334c83833201fa111c68104450de633f837898fb133428c827898ef06a40b64c598bae2f0a5d8c5991db109de13b84210ce92ebe295806897430e741f983d893270b2c5eb497180820eda4b6c11522c1256e223865c8cdf41047da866e92a705843f84241848208f4143487f804206642ae8e2302fd002e02680710015215620e841b1f06316479a46398c66009c31c480d80220034089447f88fe0d1471b46f1824e18348bd4661889a3c520d5c2c5032605cc6348f3710fe21542a88c67035645ec143829f0cc205246d586f112ae203421d895b129a25544a982b107ca40e24adc43b108614844b68baf12d5255e4ad89a5133e25465d790a2901b25c44ac89a3134e0ac44ab46f18cc236ac0a482c5032605cc42a8c69035645ec143829f1e6e21fc63382ef1ab60ebc34b899512a203b4378880c92f7112c4c7480d9332038c43d87b71bb60f841f387bb0c6a141c4bd46f181da263c1f28bb08cc30b140c9817310aa31a40d5917b050e0a7c4b4866111321bc4406495797c205f2406cc6713291bc615782c5032605cc42a8c69035645ec14382891e6e21fc378843b101a03b412385d902fa255a406cba1132220344c94ba1855e2e82378c2c502e62154641843b055e0b1479b887f02fa256a330c2c51e6e21fc63386610de2227c80b888e8de30b140c9817310aa31a40d5917b050e0a2479b887f18ce1bc463b8c7d12b6320e61f870b05d531de4ac89a71ea64182378c2c5032605cc42a8c69035645ec143829f05123cdc43f8c67132a0abc2fc8c7d08761bc434b8955187232a44a946f1855e1bc43e08b8718ee253a63ec2af0b0e2e4a63bc525072a0df2330c2c5032605cc42a8c69035645ec143829f1e6e21fc6338971202e25320d5c2c5032605cc42a8c690c1a049c143829f0356024c046809701023cdc43f855118ce31dc63e8c8302921efc1778247028a16b422486611316268c4d3843907164542330c5cd186a1e64330852b1319320e44f8c71112d31f663b8c7d1316256421c82af02f931f663b82af186a14ac41e894e98ef25c44b38c718a5630d23fec7fd027d31a616286430c823cdc3228f0d09ed2156162826b03e207cc306885498cf0b140c981730c7e0a9c633860d024e410a633c2a70c7e0b140c9917b1eb6215243fc2a310fd3196147870b0e1a3b9c34d846f023204ba62fcdb7022e346a62ec2c504f607cc0ac41a9806606a262dc12519091db6192876c966310f459841af888a06ba36ec3f30db9218e22e886298ab0a7c7f3403d807a153a626c44723091dae13a876a901b19fc406407786ea01da3e9c4cb207909c613887d2977314ec5dc4c4980663132623c29b1ddd311631f8c4898830b147f84c3184e6453a616c28b2151309e15a8c7c8f7b00cc667476384961d8a017c02f0f790d1e2638346841700cc1054c19854e351a3b5c2830ed525de1c689769827116c7b3852310b9303e22d885d0ce5300e22d8bfd85420b0c433c67d10ce05c25fbc67900452fd6161868120f12fa634b8c3897c3) (ReplayFast.packedGroup 6 0x148477585630b121dcc3bc85c50d8e0b94173870b0c761c141b68edd066e016c00480070bae04dc1fb813d0146366c231811d1b2e031c683436d8e261cd43868eeb0d3602643d08859104a0e741fb8835105a2794623844310390da62258860866f016c3d7426f8f420b8417184fb071a1cb419b409980b6051c3d7405b8f4210d4227805b04de02643c284690c76098c3a6874f21063b9c34d80ed0f6a20b407b85211efe21e4403881504ef17a43f04099813218ec13b409980b60b9417387a1086a113c37b879106d202642c0856310d90da63d0844f086a322c3a782e505ce103c36d826f00b603741e28edd10b20fbc3d2888081331e8421a844f05ca0b9c20786e500b602641478293053620b44038bc51efe205204cc09905ca0b9c3d08435089e1bdc3c88525170e09de02d886c81331e8421a844f05ca0b9c20786db026202041f0915d19161d3c23583850dee1e4402d8f5901322e1c43640998f4210d422782e505ce103c36d813119161d3c23583690132207413b82b5101e2f1485187fa84ef1e8421a844f05ca0b9c20786db025e046439f409985ca0b9c3d08435089e0262137c05b0f42113c2b2843505ce0b94443863b05360f1420786f719161e1406e86db0f221d3c1f081310ac6192c2358081086e1604292838518d6216a02dc7a1089e159421a805b0f0a11a412f874d0e9e3b9c34d812f01ba09bc2908f7f1012205c31285a7178a20c2137c1330cca1114601836c80b719941ce844507c21d141f5845b0caa42b413786590b2212c4423805b04ed12c6258880307a909be22d826904de19d48538c0e8cab116c1ce84450c7e195479285a304d209bc60790a50ce90fae3a284450cca1e8422785650fca22141f588491056037484c482b8aca1d5c40482930f4210d417082e705ca04bc3688c930e091f962b290fb004620c415381df0fc91d163a287b585a204cc1b6c36d02991d162b2874510ca20ac33e88848ccb2e5433287a10f6a2e541f087a1089e159421a82e705ca43ec5d4840f0dca1b6c5fe883122d221f25fec5990f4210d45fb8289025e03741db4ba98f4210d41318ca910c12e5633287a1089e159421a84690e9e1a6c2228b95214619ea5cac7a1086a1e141318ca88ccb04cc2b287a1086a0db4432878504c6420c0a6866501ee21f2432c3ef0f411996170867d192515963d0844d086a0b9c172863d1abe0fbc43487a1086a219436d85210cca159242ac5dd0fc119963d0843510ca1b6c12d8131010204bc06e8855089a0b9c172909d0e9e11ac1c2863d1abe0f8437b879121f640643328875100e10dc3fd46658f4210d443286db04b604c415b844d05ce0b9484e874f08d618f437b8791102a10dc407456585ce0b943d0909d0f32113433284350c7a1d3c42c885508d61bdc3c88565170e2e5487d8878972b1e8421a82e705ca219436d85210c7a11346af8b9507da1ea42d088009743168476c4b958f42113417382e5213a2efa42ac8210f420b9c172909d10a9258622284d30ca921d62d08bc490cb1e8421a82e705ca18f4226840e86173ccc185805d05dd215e124803e878b0b9c17283c490a313047fc4845888a196432a826b0a7a14dc3af80bb1bb61eea392c2a10cfa19621d1c3a30e4909de320867504ee09a4622842d0a323c923d5cbc3073a117c17787ab07b1210622e86a5028920ee0cb81951f9920d62228599076120161f288608faf0e4c3dcc41506f51ed61f288748a270a44219851317311ece2c08bc48f5b116c1ce82cf0d4a2f0c0a291010f570f7c1fa8d588f53213476c883a8f4b21e45fa882c8f430db4432478585ce0b942278d5e8e8b1a1c33c88308e5b102439687508e6f0ebc1e783d31d5902a605680a90041189617382e508d218943a6825f0e091a862a18e0c8c4b0b9c172872904c6357a2fec44517f9135e312862b0cb10f9e1258c2886db0db40a58820878b174421d878486df04642e8436d87ce0dbc26b836d106a0f140a483950f560abc350828f05a62104385870d08ae0e7439886f50bfa2112398ceeb0d3617444b085628bfb2cfc42443c587ce0db426b83f310821a842fe436d90ae0db415783e70bf20e5414783f1078a218422b83f30e620b4c438870d167e1a6c5d4886c8e23115c5d0436d86da0f841b783f30e6d0f9e1f388688d6f169c0dd43e786de1adc0a484010e2210f464c83e710b51c461ca871087cf0e5421f86b70292135c42487b90e8a0f9c43e8b310d0a221c6578cb88e8b1ee4157828f078a21f45988685110e212c71d4737878a2142397c68516611ade42b87370e5e1d1459886850d6e21b23a2c3c510c11cde0a4843d0f5e1adc39783e10e6e115c243868510d91cde26b873710751ade22a843b0d6d1cde1f388608e5f0dbc1ca884c8e230dbc1b687ac8e1310e40be46b785220b94173863d013119ee43e88050e8a21d21b7c36f06c20db433d83e1078a120c21c82af02fa0fcc3ab8804878b114c1e28f7122d119ee26b836f0cf60a3c1b0836d07e6307443c467b86c214ac384436f89ae19ec1b7843909ae0b84171871102921ed43dc87ab056205f43d48aff0f6613ec1f886b705d50dbe1b784d70cf70e242fec1490f550dbe1b782cf059a07643d2436f8e2210e417082e50cf620bc2fe82a70e5e1cdc1b7808902921e82397c28f0d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6540cb835e948b03bc00349b58cce33d442e48d18a422342404c44f11e51abe4ee8bcf161919b621a84090e9a1d3c3ca869b13b219b45869091157919b637689c51fca27722edc6ed0a4226d22bac6af0aea29142ed866d14a6294440482b1089a0a442358acb0eb2293c35991831766285c2f58a248cdb07544c145db948a292452286af0aea0ab42ed89eb164e2d222edca450aea1b94156845d024a10d4147817d15962a545a382a3073a175c64e8c590b420fdc1ea84ed0cda3fe42ed83b6948b15d43578ad7086229141568431051e2ebc5b9844d23212b5e0ec8a5b02121f7c5d74acb87de462a357c575135a10c4357857503b2291652e8019889a006423549ad83b22922357c5750d5e07640ef89ac8d5f1dcc31f857503b229641478671231a28643ac86af0d661f7c169484f8eb20a3c5d345758aea44a44278b0313272c5414d87c10f221ac41fb85d10a4203748508a84909f15d45818c8f162a10243a9c29b21e61d3a372c2cf0126023405c88408aeb15d458146af859e11740928c6103d613bc49d4575946a15d43b984310c422c5a2baca350aea10c4357862116451abe2ba856108c21a544c98ec5018236ac1f784090ce21d343ca84610d2a1b943ab8a8a8c0b0a942d286568aeb2c4c647918d0ce21d4c3a88a850d5e1ab452285750aa22f0c2d686048aeb213c2ba4a4589fa25a250dc3ef0953113425449ed8a56284a4c9ca350aa62c5a4bec3f51fa5192677586488b9f0a7c0f58c951866157408585cf1c8925c614d8fa690d3045c0c58e028c9340843244821853e116c3638c610bd213bc612817f10d2157c3f0800d1041221e2a98b9a90d321a42af48858316061472546a38d4637b2440c3ed07de2912272c4e50a1521f62ae81b090f309c414f8bc905bd21c614f85610c820b0c16f886104aa065c670486d8586303a434c1971835219684d83d501da0f8423348618ac208ec83b485b96e22dcc4be8ae0909b3dfc565462b802218aa328c6510a723f32424c20b0361211e1ce8bdc905720ac52c44e5860213941ed483188223f6a06dc27b01b615721ebcff907ad20be22d8c60905b243c8cc8ad6905729748488a268f43065403f43d78f42157a178c2f107ad15160db880f0a89209622d8f4104664462410c49f02dd20760c9829f20563c5a213c49d1b111096213842490330b040c9829f1e2e203c2b685448137026c40bc5670ade3aea40acfc70369204e45086211119203e0db84cf036115f60058540884b10942be8286901310cc2188a508403079c0718200900f0cd41948d24900b0fbc591480388b614e429f877d10ba3d9a400c0e71e691ed633387b48ff716a467547f7873a0f540308fd28fcb0ac415588ee8fbf0aac1568a268f8f111c3fa47b5977221723d7c7bb18251ea676c87c71e591d9e1e587668f4b064c4c947738cf232722f1c2b90ee502462f1809100411e860cb81b68f0b19040c98bd28cdb19043368c331f1507d624e84a1093e07d47c54773889e44923b3cbc31ab20bba3adc5a310b91d163be80748def042c08180208c5707d425381808bd7092c3ef45db84f6176a2a0c5410a7609e22f1c6f70041173e2f585e30b9d187630e862b043918de31782130c6d1d0e0198cac8e7f42043b68cb31d191416282850704f102ce16580b28e5b39dc6f6811b1a410d9670d83b0865b0cb41b24705a14e2ee237bc55d1ac91b965898fe5157d1b1e8208fb50bf51a9e8518aac8d47045c6df468387220ffc1a74023854e008a33dc59705e5199617991888bab19e42cb881f21de1eec2ea91888cab14fc40c44b1889e244224dc4b10935192634d8ee28c4b14ac29689ec8bdf0e441ff87cc8bdb0ac41558ae88017190c7ad4007800e002a2e2c0070d4d126e003849a8b13001c3a14565800e1d6a258c0070d45125e0ca87be89273ccc1a84113985e3bcc089448d855a05f2231c3ef16c510de5f185ec881f0a547d343eb8d0619221e2c1eb0d7d0db62908a7686d303b42d687e114350cde12490370e990c2e153882e85cf169c1db40d781ae017c08942e5849e00fa171c3e10d1109be5d5856722a1097e34d8eeb000e0a6c21d85d102621f04066802d1ac104f60b48fdd12e104de2d687e08147329437740998dbe1e643318f7b00b716b407687e08013110c2518f72800f00243d083ef000e21a2004c00710d2028c04c87a1086a0b9c17280091abe18ec131825f0e5220b2004c0a301321e8421a805b10da208414d8009102631bc155870d0e261dbc2f7916f0d363bac39a85250b0202042e8840901ba10dc7aa884c81471e8409b813d051e09bc051805b00121ea4409838b0ecd028e051813c85c302048b7413d8132208209bc0990f4204dc09e85a70dd21fda09ec7a1086a189409bc099104204f409b805a827b1e8421a82ab0b4e05f44004137902600260048337021317a408487aa81471e8421a86248013159443840078aca21c4004886d000e0cdc0518137021202644108bb31025028e004886d0c761e8421a82e705ca016c4028d5e80b70da43d04009866e0b841718679075e32742ea830b1d25001e386869b0f420db476e80dd0e261cd42fc843510b214840038009035e21b2004c56510f2111433d40078f421c4c39a885910c2124c2fc84970f421c4c39a88590aca1234386869b086a) (ReplayFast.packedGroup 6 0x504294824308661cca121c1410a52090c1fec1471209090e43881410aa61884621824301da03d41fe8acc90e30504524843505762d1c426c553164d20862908a168e6743ec5a446b58fc21d1c54a4371909a11a20a0c38b028105ee3998370828305040bd8529028e230a0a0c5290d6a2fd40bd8141028e10c4410846b104b113448c482188621d3c775862111451ad60bd81410a521ad40a383ef125214ac36c8baa8d6b05ec0a08529028e10243a78eeb13ca245a0e5c9e5184105ee0bd81410862113c235874f1dd6072a2e7c43113ca22e20e5c9e514b505ee218844f08d61d34773817b0a520ae409c80ed03962fd47bf83fd0c422b821fec3fd0d9640720e5c529039610c4227846b0e9a3b9c15c813901da1ad42e783e1038a0b0c1ce88248b9f0f840e2845b1981103e21885e30eba173a0e5c1410a52072c2078871117e0a74218844f08d61d3c77585e30eba173c32482dd1996208245fc5290282103c2188adc90e3103c0e58431089e11ac3a78eeb0bc61d742e78add053e1d3c062917b0c92208622d82dd10e236ba2f1d19915bd173e8cc89c8881f072c227843108d61d3477382b9027203b42f487e103a620844dc840f13f9072e09984610d1a178a0e2c3ef16e105ee29485cf02f622fc0bd85290282173c20481470e9e3bac4f288ca82f714a40bd85cf17ea07140e583ed148d072e218844f08d61d343ca81cb20d10716218844f08d61d3c7758529028205ec2e78bf5038a279453741c5886205042e781c5117210c4227875308d50716218844f08d61d343ca86630b5a3b9c7bd80ed0a5205042e787e10862113c235874f1dd6071245fc1470ee30fb445f46c7857e0934862826b187d173e294817b17ea173c21887710d8d213622783ed109920ae1f68902902b428c46b46c787da2cba2e7c52902f60504204874f0b9e1ad47758bf5028e228a2e7c5cf0a5205ec5fa8141102a093c14e84090e9e10c435a86c6902b10c435a919910551ad621886208b9f14a40a0817b028e10243a7869b17ea014c35a89970bba093415f8e450206042c0f5829d028e2fd4432859f0de2183440a81610b9d265e204874f1dd610c431088ff925a434447046b582f614a42ee84310d6a03b43f0844f02822fd43108b73081e2aa245cd199145d1b1e363885ba3322bd2363c4310d3619248cc88768cdf0fbc1f688fe8b5f3bac5378a6d0eba1d1c4d88649144105ee45c85af07c205ea2d7c5af0d8e116c45c866e8b5f10243a688b90a521b1c0a38141132e216c204874f1dd61a6c3a687951dce10c44cb8c4523322e3433190691ef628b43f48a2f009a136c2d780ef010522e629484310d8e30e445c84090e9e3bac0a3814108ee07142f1c4310c42178a42dcbcb10b5265e204874f1dd610c44cb88a393ca24b2432c8a313fd1b1e0a0852908c21a3443283e10d8e0e7422d85e9105e1fdc2e483d490cb14a40a38c47028214a4230868d073a1b1c230868d0cce10243a78eeb18d6071422d843110421b2c4328c0e98d70b0c1248e4518cb13bc6124c6193ca227a623c46102821a34294882f0d8d059e2d480e902cd2b7615c919915ba29d480b8ade985304a489c81da9843103446f4c0f83a610344524a1f8a5614bc45a41c5881a279450f41418a5243ec0e28c21086205041c588b99102458c3b8c2bb0ee2072e1f681ca89530a8421888c9114612a420688bb11720afc7bc85a7049207ac2aec21b0a4a000c0d441658c1a19540db81b5032e15740b28278973f103447048658572219243bc6ed13a120ae2068a7e85e303a4010420585e20f520a0c1c5184214a4218820510ee051c3108141081a1d5c50c4141881a0b740a082bf10550506204874d1056230c0a08a1890ef07146108529028e081421885e310ee0b542334877840a0a8431f843118c2291c4668c4510ee0afc51082dd1ef2169c0f585250a7e2f147c2800301ce173a4ffc6ed116d265e31088c9095219c445d84771171228e218844d0c42028c4514467919a26c422780a2838b0e2c29490fb184214a40e284668bc724648cc840d15c211dc554446788ce0fbc0a38431105611dc2f18621081a28622f1c40d155107166108529181e071216ac1d313fd071623383ef05ba0b540e24467886230a20e2cc65188e10243a68431185207144618a5d187e10340f58a18838b10243a886ad0862178c2a981c51232119c20680ed15521f844cb85ad173d31962b083f51ce93186218862103ae265a623c4311055204e0eb8812985329643108b708bc718842f18918905720ac3108c28988b28c48cc88cc985324648cc8ae0984332142944c1b8cfa1954610919a981f051c294462b801a18aa3ebc4430fad2fc61528bf097fb133c63b4989886a319240bc2dd13111d9e2b888168e870f343b342018526080210ac2150e8519ee33c867a97bb0afc64a47e5855e1f92425c29b1095185e33c861697270a3c5c9472b855e1caa326c2a30c992f4e15682ab14492f264858b57121d2c8e15682b1055e23324d6c3ef0e5114a629489ad16452ee61478f14975310d45d3c28f0e5114a61c585289737038c2e54b958dda2752593c3ef20712c8e294838b16052b7623380f515b915d637689dc8a6314ac87b45298aea36c2041c33b170e021c04185290a62126a56bc1df1351294e0668006949f)) (q (ReplayFast.packedGroup 6 0x19c454f9181153a1d245e389b682f710d4121817b0852215c4f844b391560f7614b84b2866f050400c83dd120a3b6c2478acd07de113421a86e908d20cdc54a43dd80320f7448244b3825e109606e85a717890f765a383ef08121d3477387951ef6198c07683dd091e16b43f08acc87bb19c454a43d3a14629ca1a9c52111a905ee2908a9a82533bac4f989f10e8e0f144db402f91aa1ba44854019871600640948141016236ac01783530ee605ec1e982ab0dd62eac3b789fc87a728444e44353805e04a40a08bcd03be02c46d589fb07de10243ac86b3028627220bdc0b105de041c6d582cb15e500be094814702f600bc45c8b1282f704a40a3817b00310a364f28a8882f71dcc2188992805f00640948141028e00bc4ea8141016236ac32082cb08c2064c372874520a20a9c2128c170aae326c0648bbf073100be0a380b105de36ac2308697075e0b642ef83dd079e0f4c2598b1307de1cdc75b8d9d009e031406383991ae63504186802f1c8e132c1a94089889a2c5a00cc38b028204a40448bc1051a02c46d5801902f60e741fb883482f7077c4f689d122f2284a00cc431003105962778ddd0202041c0b24089871605040948bc1028e10c433689dd0aea14bc051808902f61b5a336c14102522f04218844d08d61d3c34d86ed028e2752146c12902820b2c0588ddd020e051c6d5866d179a0e2c1464bcd828204a45e0c2cb016236ac6ee810715e505961538f0f02c919b62188af3071619b2579c19317f528465e78ade851b10c4508828d1782303c5798089055645ba5e0c28d086211348c94a11803228444e8828f179919b633683ef100a2f044ec4c1b889a0ac44d64c0f87de2b2c20482ab0e9e1a6c43b4bcd85562b2a5dfc44509a60fd41d84bab8a5627f25cfc2dd206d2d6e1628fa895bb078444f4a7f83be22b2516c0ab015e008250dc1e112c927060ef81e1125d26fe4078158825304a46d84989849635fa326c24b0c9923fe1478989217d200e166845b20e619cc2ef85590c7e064c15387450caa43623a2c2a7059a064c61787450832000c8bd852501263b8432e807502c6164c3dd4745859a064c4018e1f1dc2024c0b1874490ff245c5e788ac882f160483342418a421bb44e0412982522fd420b8141048221fc87d892c90ff0904348c44d21f6178c37782e50e9e1a4446f424197ea090422790fb0862028c3778a130e9e0b9434d85211575090687d844f058221fc77390d31efe09ec0c98a1b048121fe22788fe8f931d343a78ee70d363dfc43b41718a421bb44df4129882e050409482c110fe05c451687c907de0e2c8c6874f0ea21a6c35689ff0dda116c33e86730b5a411444547c98db21f22516c929116a0e2c45cc8b90dd905c643f82c1053e064c48b863f145a0fbc1c5918d0ea21ab40b88b5b173d28b6642892a91731a6c3a7918c90ff10c4226887f117224c43e483ef2122028c45349318c7e11341608431053e064c48a83ef21221ba45ad88ce917310c447688b9125121fe22684310a521f241f784690e9e1a6c37688ac8f93028c45945e3814622d2294c2c108620a7c0c988570a52319c05786f117ae07940f8860d036205542f186e911ad178e0fe88dc8a53237c3748928895b0e2c2564129889e105c0a082c1086228b42f181290f9214a41f7919908d21d3c3a8869b0d5a1bb443b845b0cfa19cc49885ad208914a62278c850a511f2622784310f920fbc8cc82418146273a094c44f0862090431f82a1230229fc1f784690e9e1d4434d86ad0dda285c0f5824910fe2f74094913902e6076a43fd181054209240f583ef128213f488f86070b5a16043f08c111f0a05cc081887e94ff028c5084241889e10c456e87c907de11a43a7869b0dda284c4e08641105e09dc14e81eb0492017c0e48c2904811f260518a0e8bc7113c0a082c108620a7c0c98a7f0bc618fc3e483ef08d21d443568171132e2d6e01f88a3985e33f4292853f00062f345f1860d015e05620b8c2c108b619f40b886730ab216b42ef8c1a8f9310c45ad8521114603d476d87c891472bcc53d867d11452d6e2278b5a8bc7050453f843117560fbc2f14bab9db612b45784add889e2b725adc69b177d29fe0c9829f058210c442b8a7f2302319c05786f117ae07940f8860d036205540fe8aa894ff113c53f83ef15722b7663f86ee94ff113c21884690e9e1a6c2908aa6945b113c1608431145a1d343a78ee70f2a434c34d8f7f1ef6198c0c985210dda03b42d689b90fc22722516c44f0ddd1d4e29086ed1149105e3a98417028123fe3a686ee882f2fd43238bcf03c6105c45b844d0716287c5d5441783c62fd432382e512e2113447f841711c1286e1268c3e942f148437689c2936b03d415a8b9a932f1d343a78ee70d363dfc45fc52114fd1d4e0a08753117d078e14d81e2917f22fc5e78971089e22ca45fc431053e1b6476d846b1e121d3a3a9c3ef0ea622fa481c3ef117f0e2c20448b98716286a451c45b058619cc2f285df180610646d789b50caa065c43c452995e628447c88f7e87fb14844db424396ba2d6c61c8ad2828305045248243028214a41fe843310e10ff612181410a520ff435acbf516950ff6294814104860ff435a8871969232145a546b585722d1c5a583ef15ee4664841874f159a03b477585e90d69090e0a08a4910e2) (ReplayFast.packedGroup 6 0x10c41f2844b08d21d3c775874d1dce0a7c0e58761013a20640b9860d0de207c43c241cb8716072a2dbc5b7028e12c22dbc43108c616263a7869b055113e6041801909f216dc2c4428da1460a322dbc4f9028e2a14218844b07ca16be63f84688b13051c58744f989f210c422583e508d21d3c34d88150862112c1f284690ea21b3c254864d01c6286227cc3630962118a24bc9031239118e218846908c62c3c1b4c29f19890d8e3a7869b08620aa62908aa084c72c8c8c140db83be22da041c49706d2006404180db051e098c42c874f0eb21a6c3598c6f10ed098e2f681d58dd6281a06dc49706d200640418b670862112c1f284690e9e1a6c1688461142e3b7406e80db06d210c422583e508d21d3c34d84970dda3bac2988a12810710c4041826303aa112c1f284690e9e1a6c151828f026202041b18ba7055245dc3f28193016204947bc8be3137d0d8e14784690e9e0a8c39482ab22ee3c2457a41d58862098c15185ed15d20a3c637916f0e1a1c4c040869b1dd61cd476e80dd06c62dfc32581d50a4a3c0c5314363871610241f082e683ab07544cf426384c6112c1f284690e9e1a6c5d382ab117d098e2f68588810710c43aa8b6708960f94234874f0d36020c16884611dba037406dc3e7003d020e218844b07ca11a43a68ee722d21d8c3a7869b03d60a3c09880810106228406d894a81070a3c218844b07ca11a43a7869b026202043a68ee722d21d8c0f582a30f92036c537808304961afa06dc2a303261da462d4083854610c422583e508d21d3c3a68ee722d21d8c3ac86b30f920a3c34d8131010245ec169826305523b7406f80dd0ea21ab47758a6f0fe616bc5368b990c9617342c1836302c2082c6af819507361efc06d8045010616dc27c911e8f9324b478488cc8ec70ab45d3475588c207844ab458982fa2ac20f4c1e90b111d061488fa6892f1d041b443ad892e0eb23a0c2eb089a1c4c39a86ee87cf166c1f346918b821d02294c7e105d2017c7dc8ef689530f948594467998e1d32217c9d703ba25aa1b4c01908c20da4217908d163a053442c83e50716028c092874f19ae27747758a8b13ca0a8c59289c908ce0b2c058819317c63cdc27786551ee9119e51e81d712e510be00c8431028e45b421783e508d21d3c775869b08ce12a44f285290d221b1c3e489fe8d8f00fc16e87568d231d3c34d8521132e2382294c85b125912a60a38431085e0f942548c4488cf10c48b6842f07ca11a43a7869b0a421bb47758467037a27944db82a109aa285c34889fe89ab432c21883e508d21d347738c6712ea14a2233c43122da10bc1f284690e9e1a6c1c584d508ce193443244d5886245b421783e508d21d3c77589e50d361484376829f09aa233451089b70d2332a4124825b025e03742d3904a89ab10c4254c38b0c9a204a217d16d0862248437780a30e9a1d3c5038ee70d363dfc2908ae91562215c53181d7133d0da6218801908c211341b4814d085e0f94234874d0f2a1aec55f82c7086211341f284690e9e3bac34d874d0f2a04943768521095202c44f289d51e6e319c2a88a890eaa1d8c59044a988620e2c3108a34885f1134218838b0dde1884051874f146e275c77582cb0162279479b8b1b0aa2319c2178ac086d31134218814706d20f9441a84690e9a1d3c3ca869b1dd61aec25486ed071618844f288a7117623b43488930895310c422683e508d21d3c775869b106a1bb44f284a90d2214a445644a9886211341f284690e9e3bac41a89e50716188446590cb09510da60a3844d08620da447383ef07161bbc31080a30e9a1d3c7738eeb0d8e279450184d51efe272a363c8c5137612b21b4c147089a10c41b486ef01461d3c36388af0d36215c4c446c78e9a1d3c5cf9037187a1a6c363887086d31134218838b0dde18843a6874f118a3b9c34d8b771ef614841b449f180be044a4e4c461003d26de55d8a6f10ae284a256c431095a2722473c431136e191c4f888e70716188484888c514071a4448e49f1886211a43a68795057a46648429069013a15441c58621014628a47d989ca936f10c4234874f1dd627248cc89b6939325c457349bba1f6297a4dbc9e5123d264e4f288ec9313148446c475d962a1d744ea48b987de2dea438c4310a421bb48b98a031376424412489ca906b0af4654476fa1f605321b7c74f0d361d347738f7f1ef60dbc573466d88962d9a326c2b919510a163b182850c990cde0f0898a82830aac15788e4821744a48cc8abc8033050419b810b00322f043364745851e10d422782af11fe1ca2085c10b00322c0a39bc52115051cce07689888daf31bc0ef89c68d6b2c0c336c1df13d515d621a919887bb2f244784337821636c2121c68719e5042e0a3801902161ad400c8905021610d422681410032090c19b8acd1efe03d439986df18860a6c775901a866f432c1268b49206e40c43c4874913d5090e226846b09aa1d3c4f58eeb0e921cca0bdcaf702533c74214410b866e04a476d83ef0032241421a9199159a3b6c1f78019086a241422784690e9e3bac0a088711dfe042c54a4129866e006448280190282113c21a846b0e9a1d3c7738f7f159a3bac34d817b0486042e42b84770d3610d4085867d07ba27d2085c85708ee092414e869b08c21a34094882f04ee45c40e4810b0102076c6c742439dd6))) (q (q (ReplayFast.packedGroup 6 0x7ac8258f85043630cc2cf82150ba60eb2089c44b10d5028e0ef89f68107062408980a3010600640e58679051e10c41548c8d081e21643a787590d361acc376852118de1d5c4d9440f851e27dc376869b0e1a31bc56c42a98e8a10c448888590e9e1a6c3ab87528397028c0898019039621643a7869b0dda07840898938839727dc376869b0e9e240c5b141898146044c00c81cb08620f9422584690e9e3bac34d86ed0a62078449f41138032020c0518113055207640c4840f07ca112c20b843108d21d3c34d8bbd01ba1d64359828f18de289c1c5c2a70715118e06b82ee881f020c0c4845f024a10c400c80a302260aa41f2844b08d207643a7869b054e19048a38081081e1e142318445209e02c460c8f0305de2f6c328446383260b3c09282a700163c0c60b8654881f10c4234874f0d36148450c438b8b4e07ac2f68220855313541c5843105520764207841703c2251220bc2cf024a1904231440f8e8a2442154c2a9055a0aac157840f08fe0fbc52f841715c911fe2c48408882f02c4633440f89622364374891c85530a3c1698acb0e1a1a6c35341138146020c32084310032044c22583e508d21d343a787591dce3bac3599169196a0aa4151840f0326105c4a1828f18de286a20bc1e118c1103e0f081d912910aa6218844b07ca11a43a7869b03c214844ac428d8eb21acc3a7869b051e14846378a7c8313028c1688db0822719042188189024a0b3c14680b105de017c0898b6505523c2c298428d83b229520f1c5ed0b99062625887410e8a247a0bccdff05ba378a051c1790106006405181e3051a2c3c0c4843108960f94652846883130624152843108960f9423487510d9e1d3c34d874d0e7a2fdc2d3844513b2103c4e280f9182a16e406e83c707360ee2207cf79054a19044a1851b0a92133c25481991266075c4d5428d9b62078e0a38083014605e40f1836301060b0c14683998d0231d2146c44b051a25c42f1428d88620f9422584690e9e3bac146843107ca112c234874f0d361bb42188ca904b60f9422584690ea21ab43a7869b1f4e283c49f812f09fa03743d9860683c7028c0bc808306c6006425886ef0e9e1a6c1cc86ed03c628121ccc6ed115d0626218844b07ca11a43a78eeb0eb905c61868d5c814705e421880190146051c587844b07ca11a43a7869b0bb5028e230814d02f2020c00c818902e2028a120c1851c8d05c621883e5089611a43a886ad0e9e1a6c376852121f611140b88725082e24ba0c4c0190146112c21883e508d21d3c34d8eeb048214840c48b86814712c405189f6851b103c43f41cb93ee2f3c5b2417982f2072c146839886ef0a8c33c859b06ee165c29c86168733020c6d882cf024a190400c839908c702c44f882ee8733020c0c18db086db12ac11d428d828e0a3400c811106da1b1c01f843107ca112c23487510d9e1d3c775846108c603e48cc8121024631841c582dd1bfe380443483450731118e21883e5089611a43a78eeb0d361d3477384af13250db6041836301060b0c651828d08620f9422584690e9e3bac256899301f2006408887510d9e0e2c16e8c61024637946f1818b08fe379a146c1470106006414683638cfa1d5a146c463123e0e2c4f287910d621cd42e8918d0812037424b891c839705e40418019039610c4587836d08960f940c982cd08d21d3c34d8eeb06c64664468812501620bbc146805f0efe2f5a1b6c36d161d135633c802286db10c422583e508d21d3c34d90a3142a075c4a64363a14629c20e5c17906c60db4218844b07ca11a43a7869b0e9a3b9c0c9829f010600640a38111039619f427c838b09aa03e46158dff0f0a031478b81b10c56408a27cc761013a41442ab85590fcd072e0a3843108960f94234874f0d361d3477381cb095f32a43b0825b013a2064040813086db00640a384b108621bbc3a6874f1dce1a6c1b68f7f13110d8e0bc808306c612bc87d825489ab1484467436380320d8c2568147039710c41f2844b08d21d3c77581ca895b10c41f2844b08d21d3c775864d0b9d0d8e0a3836309621bba231c44f095905e6041864108c213540f5817910ae316c0a6417988c6135400c84f90546020c32085b702f2250c2f68195095307ac2d38713044105e604185b708620f9422584690ea21b3c15182c90032169c7bc853f0a721f5471e82790952412c72281791f7112a62d381eb05461d5411080dd095222f40eb88928eab083c7bc8bf122f606a22dbc43107ca112c234874f1dd607ac15182c90c8211842db8125128617b4619819503d61c4c10c824b19d21a5c5ec47299dd61a6c5f745b7886227942db471381d2039c3df80a905dd17b632082a31286065416481eb024a30cc0b181610ebe1efc5e186bd05dd16de51d864d11ed13e651b81d712d5125e1f090a088c71354231824901060da42578147092e10c41f2844b08d21d3c77582a30c92232c0eb8c60892f10c41f2844b08d21d44356874f1952193412d869b04920a8c324812f14d603745e2858120ce2522231c4d50492020c00c8369095e051c27c8463089e125a27cc0190e9e3bac27c82a30c92075c4ce44f993ca298226ac4f900321354587843107ca112c234874f0d361d3477385b7013a02c43b088d08b6f3bac34d8c670519135627c8083003216dc0a38083089617b432384d48bdb) (ReplayFast.packedGroup 6 0xf2633a86731a2613ac11d85f30792429a1dac43d07690eb686d8ba287170a6c4194379890a39aa104c2091f5d0d4e153853f0992197219bce971d660cac69c42f584b22d6c12b42c78ad63a1a15bc35709ce0d3a146c00d016d085633f907a83c7175c1bc41cb81da1c42085c0f701070854290402f805e042c152801317ee078c25681410106072a0f1c4ad08960a340a0802f02160a940f180130106006455e828f086a21643ac86b317ee2b4c4d686d7082e2f4a146cdb1028300bc08583630025042e2568435051a050404181130eb21acc08582b702862c2a15bc0f902261d64359874f1dd61a6c3a686fd0bf200bc0fb80831766206c19d85d1170e158c07084bb0a5a149c163822e8217020c0f1828d095a10d4089874d1dce1d64359810b0e9e3bac34d83e508962b5455e90f7005e078c009808300320ada085c3e502160cdc212846f17662392146c141005e33540094141810600641468b430282072e07c843502261d3437e83e508960bd40e58b088283020c0f18435051a0064009802f16860504089874f1dd61a6c1f2844b15aa2af487b82b797522f4c6788417138d0506089874d1dce0f9422584250816042c148814113590a360a384350032020c0f1828d02261d3437e83e5066e0adc8cc890b05eb16e411742b7886a044c3a78eeb0d362b544728ad3170e193419d8525144a020478b817b138d0a365678b4f07de466415b402f83c6020c00c802f028e0bd41f2844b12a20a3217acacf086a2a5c17a8b04851b29cc54181cb85562ea2017c1cb03c6006404184610ede0a3422583e5005e0d4c0718a810dd22b4a1a9c57514e50a364838a97169e113c37441cb886a072c0f1808306a6044c3a787590d361acc0a38737051a2ecc1e943538032020c0f181cb16a22b3c54b90a30d361c345d983ac866f03e407b88e48217042c47841cb83c6020c00c843503960f94089874f0d360d4c8cc83d283972d44567890703962a5a12dc43321ed078e00980830032078c12d833707ba21643a7869b07fa3b7406e81e103be0e2c49b43fd8e9e1a6c21a83fd0c820a944a181eb0862274c14b812f01ba3de42d3851b189e1522218c3fd03d6190462d8a3303ae259a1eec3dd07fb190415289430cfa1fb412483af0a3e179c3af861f0c0a133c608433783c6004c12d845f0106006419b843508fd0cde2fe801284b7078c230825b029a004c33e847684b7020c00c843504b60cdc089874d0e9e3b9c34d852107f90cde5828745120d096e21a81e300260b243208083003219f41508b4302261d343a78ee70d360d4c3268761104202742fe844508421c9483785910b46319c62e84c10ef5078e21a80190106004c12d8b43022610c425483370e9e3bac0f184af0e9e3bac5c3869b067606940f08936895f10a44e944a9886a0064041825b08ff2d0c089874f0d36148454181e1129d10c612d8db0884b24348b48b0a88172c248b4890a87fb2a0c8b4835286df17645e184ef03d6049416486411275096e0a384350032020c5a1825b03d6092414e81130e9e020c35f890d0c9a294442b89f303ba262a12dc4350032020c5a181130e9e3bac34d83531952193412d88210a4204c454e80810852192c65e83fc856f051c48340138106004c15b8b0d03c2263215bc0190106004c5a982b707ca10d40a3882c858f16f42e18774856f004c0418019056e0b1c4878125054218fc15f8b53086a21643a7869b0a422a7c12481eb0952250a163cb53086a2164654874f04b61a6c290812f084a2a7a15bc0190106004c5a98b5f0866044c3a7869b1dd6158c2e885210b0203745e28a9e8027004c04180191686016c0418acc80b70f9422682b70b8211fc2058488802712b4218805b06de18fc0418013024a0b1c25782a503d6250c12584a8895f020c21a81130e9e1d6434d86b30e6e418454a4013895e0f9c06e8435106a044c00988f0895f10d441a88f117122352218c05b06de020c00c84610d2a1d5c21a811308623c7c39b44ad810600645a144a99ef2169c28d821b03523d1224bc44508cf169c7c4405b828e0dbc041801900b612a404183e5089a119c205849708fe239224bd0fb092d119e41a811308ce2392254c907159e123c87d8b4e80b70dbc041805b086a20d4089874d0e9e1e5434d87c506a6230442b84b280b7020c2268019086a241c02d90cb169d0dbe21a801901060dbc25681130e9a1e5435d874f1dd60f94257833709aa12a455e4337866e2c2a26aceeb0d3604943e2842909521cdc51989d303d63bcc15180330e5112be0a3836e895b2d442268147160a0ac4137857100d112a615890f70ace40e21eecb0503c226121b7c43501060dbc41a8113121a1d343a787950d363bac35d87c506a61d2447288c11156215c15182a907b90dbe21a844d010600645a8890705361d14582805b169e12a425585210ba22a5c06e811910ea0dbc621856b08d512ae22686d10d361b6c3ca874f0f2641a480d846a89530a6c67f80550aa618948188a4a892f32dc7178ad288ff1aec07c8690886310c41f28113172e1d642d986b320c22a6a218ca97169e0a2c60d440f8c7a0aec8bf87070b7616fc0f443c5833200821d6c14716090aa612583c480b70af41f790910dd212248418acf00b62a5a10ac0e31c91072e22789b483130a8c09282c70496)) (q (ReplayFast.packedGroup 6 0xa9416781250b4e3de40dd853715ae07ac6c78221033a003c5fe42d18152058c14785f905a2118434b82d9075e13ac21a844304b608ec7fc83d70a3a1d3c34d813101020e021f3cec90ade3b320b1c0a902c60026320845d024a00247bc83730e1d058e0b180a996ae2972002c02f03b215740548a5908be00142ec824b07f90016002825b07ae1d64359851e87af140c52a425b8b260e4c1f285968153296414784350b420f5c29183e101521d3c34d8eeb02623b7404080dd07ce296c12d859b8a4a3d52291c5a107ae062412581eb092e168416883d704961184349863887af148c76e80dd176a0f5c05488590b2f0fb4521459387c20f943448a608b173e1c07380d9205d15760ec855d096629622aec55d0bd629622aec28f22ee15748c780a88abb148c76e80dd084a3cb444045238d361c3428fc143144d0f5e8bb884e81531a7452e4009854a117c1678641024a169c7bc8c4d0e1e0f5c76c80090a6e0d6c074874310ba02a21ebc447104d06e604b82a3075e0b6427583d682c70b4423085f90d2e147a0b0c1bb02c616941528ea106ee117c16781090f6a095c5e180970a860a940dc816117be0f5c0ca84ed01511486152859b0cf2195c16c8ea110a1147e16c845f059e190409284f98e1e0d6443044d587261a22259c1250c82117c2eb8c590e1e2e841fb87f70b924042254c44b16c50f7e07f8f868013117c32081250e1e0d6c1ac839d0ff621743d687f710c603a400443a58b420e84073861d205d02a642086a507be0e9405443eb88060faa23fc3ed07ca2d045d08b7e86ef0b3c1bb44258b423b02210cba1165906fe5d08a22826b03d477d8135037e1bfa1f4cf2f1e2109961328c3e87a73fe424e8f10856b3e0c1ac837d1e361f5a115c22b051b0a344038336851b0c8c19783311a5108ae8ba8d36841322c425488da835f003c14641a780da01ac01040fd9d8e15cc75a40b3884a02cc2a18f79084a02cc07e82fd05ba109405980fd054e025c2a18f031a7e430c2b08aa30a3e109405981638a86468c67b81ba81fb109405982a7012e150c781815281671094153863f01fa058c09281a7032619ac16587a517c60e1c61780930c1a13bc02f8655016608242089158834f058c0a3815282c703f421282a70c7e05340b18193007e0b04451416381fa1d5c0a681630d0e19f40d781a7118d06be0d7852314d2075c4d241af9456075c4b141a783ae226a0b2c1e11349058e21280fd03d6053412482bf054e169c2ae8f7881fb058c0a390fb02c610940b282a7035e069c53c8ab311b6123c55b867d10062aac2dc80fd03ca17f42108784834f069c0d7816302ca0b04212819316da08ac0f382b516aa248c21c905d1ffd0ad6613891284572b44474843921a63ffa0d3c1af02ca10940b1867d10063034489822b16aa2bac0d38b7484571354568847f15c506be0b18165058210940c983d282cb058c87d8164834f10e415a919482cb06bc0b18165034e29e455b81470a46236a0d3c1af02c6069c0a383e904562da21f4c4f9118d08ae1f482930456309c368911312110fa656884b311d1069e0d7816502c629a45ac8aef0872051c0f389270a4203d482b86d082cb06bc0b18147190a303455180e3034e10e40b2808312460fa448d41af82c6051c0d78aa2896710e485e906a835f2d1448981af087212cc0d78b6c896714843688795218641a2231c00d01d506be0b1814723022a8c07181a702ca244a0d3cb55149a242488b8b4c82cb10e45b484b316c1058e5888153084a118c0b181a70b16059454c8ab70872050c369870b01ba1e540d78ffa82cb10940a9846302c6069c2c58193029a19ac05882cb02ca30b407c8b608b1742d42c5446382a6069c1298463216a1a542c5814d084a064c33580b105963c3c7838e8b02ca2de22c5ca790e122b42231c153034e118c5518153029a02c417780ed1859118e2128193054e29e456884390e1209845f381fd024a02c43d2815508c61b940d841a7884a069c633407d885a194403e415382a62c4223fc43908fd162605590968a93128c1be4531849207ac89f900489e3169c7bc8c4d09e2356c5e144f189e245543dd437f83360dfa291cc730dc61e74247906b14c9147e0718dba89f328ac50e8c2714c9109621289f889ab302c5b044b381ee11fe1f48082817711fc42285370a7a16443dd80ba895f169c76c44ad817203043f584470b4e03a4744437f8862111c8ac87c70b4a15643fc407997d6111c17780790172030429b837e8953055c44d447f971e21144b085a30ab202ea218c45f0a6e14f421887f9075e1eec3278e3c874711fc29b853d0f5e21742c983a288ff111c8ac8b8f0f8e16942ac8c1288df168c675445388a62d82053c2cd0cf242bc23780a704d611fc3dd852304f111fe33c858b1ed911be25285590cc910c629b853d0ebd10960ee89908243325c090427384e6106613d81ef83de0562205c15712c50f763278e34810f0a3c158863d05d61c341338455051e10e415882eb22de1cac369870b010e033477380070275058e33c83dc80eb0a9c0c981b31e060b343208c2f02c601d42ac85570efa10643fa42c9859243921fec2c91c8a319433b43dd859a175420890730ce6155c33d43d3854e319c05c80af0d323c0c00581750ca9054e0f081d9128d05460a881530e05) (q (ReplayFast.packedGroup 6 0x28e00f81f70012118434b8189082e028a050c361072644c46ce8ead009e009606280c71ae63504038802501421b24361808b105206847668ee51c8d028e0518b0e831302c417783af05b2155c00c83cf07a21fec42e401f805e11840c4801e83732c3c5b38b5716c5062615281f7001202c475084f105dd04de0cc8d6481f30e747b540a9894212742fb40098152003c0948009000a003c05480f9026e06e40f5802f0026093c1f2829d086a044c0c486bf0e9d06e614e8cc4826f00bc0048005001e02a407c8013049e04dc0ce843302261d3c77583e5053a221c2148649116d0676476805b125904de66a80f981f204a621a864c81f300bc230813701f204a435b819c825303e409b802f08c204a40cec68d08ed04a612481eb0886119a07cc13707ca0ef423081110be206e40ce868d025210cc44388ef01f216e4705419d805e1adc0ce41b991d6016c495419d87ca06e40e988b6826f04dc21981130e9e3bac34d802f02c72e1c2e8833b0ac6149406e80810b023d5209bc363122d04a60eb889e8247420c0768b7f2332122409b8ae68153003c0028009015204a40ce8911053a00bc1198123049e2d9c3e282050f31048e21a84610d1a058c23b8887024508ce66a816316ca217c02642058c922d920cec6b7005d04a600780a90251058e1f0913107261a2445c412983a627da091cb7d18f62ba2054c009033a003c09480a90246006415c844f07da058c12181391efe2e8407688551589063e255812e82c71b7c1f08433073a110c1c541238866113c234874f040a0a7409140a9803202a40c786b702c507161f7847f1709063e05482330d6e0062054c019031e02a40b1c3ef07da10845b740a987c200640098163038a1e641ce85a7086a1a6c81780dd025e0a5c054423383722dca0c7c435110e0b520b1c019002612bc83591628253006422d8129012e45ec0c7816308660ae484180ed04ee08168cc88110099058e1f0839d08861c140b1418f8032116c43382b9073a110c382816307c210d41024163873a116c3fd885d02c617ea094c01908b6219c11981290fba063c0264129846600645fa812904870fbc11dc3ed0f522caa094c433089e04a42344233886a006422d886717ea0ae45b783ef040b420c8cc80ed04ee2b7a0dfc55312310676004800f000a06745fa8019002606fc21a81e50c422e8409041e5803207945d0882a83cb110c42588251f2d06fe21a801903120fb45d08900833b00240078005033a006421a81bf03ca1ea433788871231079649483ef031106fe0ce81bf003210d422d839d0886245c3d4866f024210243a7838b024210243a78eeb0ac6160434d85d101ba2f1419d808105860a74456917b0c920b741e441bf833a006448b891508521ea41f78791024244820cec1d3033906e621a8886833b00642238c03095e1adc09087e3116d0626443892c82c310a444f409f84660812026c4350572113c841908508d2013404f874f1dd61d2412f4121871a23e2007ca19000a003c004814100263354461812104b60fb40a0801314b606241f68141049e0a740b081bf03d61afc04c41898f52291a0b0cb9d0dbe110c4254121849e296c219844f08d204843a7829d05510486227843308d21d3c14e86490866113c8cc846913521e5c3a7407985521d3a007c0050012296423088c300f2003c346847707de10d48cc8a26801f050435b800f03d6092424b400f889e0fbc21a919908d2003c3f48a310e9e0a5c15e869b025e04c4841908501be0384003407991860fbc14e8363024210cc57b91990e9e01e451382490c9101e657b874f07de10cc8cc829d00f2048e0f582490d7d04861b18a5a815b0a5c1844079945e05ec4d440099b6200160028009028e28d2009c4470485003e4d889af170226a2004c14700120014542400980260014017814708c20024151800f00f2079435b869680f3058434b81b8801f0024017837706de051c2d084b3157e2c54587896901f20f9442c887b0ea203743678bb50246019c57c4009805e051c0928461073600240f58109223a0f7c05682a50b4e3de46268d8f0a6e01e40ce80ed07ae003c3a886cf02da0482056c0ad0946110c0a3869705b20ebc1e9823b0a3a0e02004c39b005e051c22f82cf0c820494230844306da1a5c152800907ae1d3437e873d223a2afc5898b0f089606221b6c45f059e190409282d9075e13e41b643d790b22c3a1e3c42321c50e6e0a3852107362c54587843302261d3c775874913a90e6e259802e85a3031c1be41e5859e049416c83af047613ac0cb843683130acc2dc80f91d060f1c0f2839b17e5033e775869b05360cec2e8864b010203742cd4013800a004c21a802f088e0b4415d80cf19e61a1c2a9862120720e341f28af917422c3a067c461028e007a054c2bb109a27ea009c013000a0b441eb8147089a168458a80a9161e016c0678abf03122752054c443086a212c5d0874f01522be2067c3e5019d0f5e00282d1086a051c15d884d16250b460a38b16831f27f41f687a913c1033e15d863d031e0a5c21a8503207245fc02a874d0e9e1d642aa85c10a661c0c34d8267081e033c0974005800a076450c41638abe13b41ea41438e9e02a61f68468800b076400280a9005d02b60568f8e8153058c05482d107de0f5c3a787590d361acc76e814301ba) (ReplayFast.packedGroup 6 0x44c408883931f0e069c800834e81530b74160829d073a07bc3fd80a8811f0664055835b011e01fa051c0af0831007e2308019029a07dc004829d05820b7406781ef06c6007c24e85a90146101c28883b701ba068464d8e728147007c2d48019019e07dc0048461029a0a7416082dd022206e47c3839302ee028c2638f3106fa0374040812d886a11a43a7869b025906e622584b082ef02f4035820481470e4c097401f88c200640a681f700120a7416082dd019e04440f783631f0e06e42c48203080e144400f8c090e9630c40bb87f0803f00640fb800908c205341608581014639cc05e80c3018e007c1be40a392f62f84234874d0e9e3b9c77580a30ac626743e78964840716241c981a7025e142c66184a50a8e20c2097d00106a1033e0fb800908c200640a6829d05820b740f781610746110c05485a91db23ca428880dd0342326c40b8207019e04bc22784de825f048420440cf80321d3c06784350d36456c35f9199139d033e34d8435019e04bc14b88b483432f840d0874f08d2113c44c41a18d36033c8d240a982c2068489980a883df2ffc34684971ef214940018c4d04f6106405580af095907b60f5829d0a51068616686670bbe082a0b0c5590bca17ea0a2c1eb05820a743f0817502e6040c3bd84a303b504de236855a82673b641098f2c826341c409841019976089479384c7106219ca06bcd0d0316379a054c7bb0bf5028e0b0888a814307ac5ad80330435006601781f70012028c00c802e803b3fbc3a7401983ee002400c80b1003a0bbc09b824b05963b440a3846103da0724674402587260d3200ec019026e092c0fb8009020202c416590010422007431684e9187614340a2841b0ff500760fb8009003204dc12582cb020202c4800821108c2051c0f686930b42087c1b08133037a035c2c5862f0142363405480450cd605b40cd8057020e07bc30a801d07c600946ce40d783ee002400c813704960b2c08080b1200208442d0821f1bb207dc0048019026e092c1658101016240041088461028e07b434985a1043e049406b83850262041c1c681ee8263110c101820f17fa17d41dc40d783ee002400c813704960404800821108c2051c0f6869301ae03147548d3b1d7a0c840c581ee81af0f84204874f0d3604dc00c861903ee002412582cb020202c4800821102b211840a381ed0d26168410f812501ae08840838be103de276c098801d0342378472983c31c6106865f081a112662504137893e8443080c11040d783ee002416580190b42092c10f812501ae0884083832d03dd08861078bfd1ea9087e22180e9101a3d1c1dc421188060e4c1a682f7069d07b600c8137049607dc00484430162168416582a50eae3de4626853709ae07b4309874b014244cc0bb8278803b25ac4cf83ed003907be120897882b31134336413783ee002400c80b10b420b2c2308159026e07bc17781f700123b44136914d00be08120f7c2cb0b4202c40ac813703de040422181470d26084209bc0b107be05cc09b802084230844335827b04da087a108c21104b507be16585a10162056415287571ef231340f74159888603a40b3822104ae0ee41cf815882030fdc07c810084b73634318421f9812087c0548bf883db07b41d2425781d23ac47aa42439d6e37fc1e08ea88483257402d898084171dac5f641c7820e071c1054107910a3392080c0b1059637740838101108204de251813684671a8c690422184f609b47c2421fa27e3022108c4e322123f846c6855b0c660d1423641ef82da0f7460881ee840b2fec050827b1f0904161208d4081cf00ec7b040a1878a2fea021c297086a04ba00cc1f7001202c400c82ef040a356c1d7401983ee0024058802f03ee002416580e7028a107400c83bd0422051c10280a30142010c136821e80873e1c1de82cb014602840a28411083640040928461020a07ac2e382210a8e42b40218406844305cc2a44105883a095c082827b043f073c7868f11183d04160828e351061041600f883081cf039c01740ff9f0a059c64840e78422081400c83bd03ee002416580a30142039c13681cf00be13bc5fd8ed701fe128c09b80c90f7e0b444118039003e087a073c1f7001200641de82050422028c05082cb024a400411981eb020a03fc2e385490946007c77280e701920eec11040a188c20e4c20380a0846707dc0048019077a051c0518257101a2f6c8a6805f004108463ab8205840a00ba0dcc7bb073e06e2102c1f7001202c40fb800908c2051c34a845f0d2e0a945ff8019077a0494102825706fe0bd2102c4610d2a0bbc34b84470b4e3de435b8f890862035a0dcc7870afe1eea00cc147003103ee4bf87491269028605882cb026606f41c98fd52262028424f84a50ada14241f340a3859604940c982a30bfe025c5f18386803f15b478d4019803e028c00c81b881cf04dc7c1837d06b23c6c2a38f65098e03a407383510f7e329a021c393083a20c41bd80c30ada12e41a8401983ee002405882cb024a117400c8ddd020e04042518137108203e40fb80090032128c0c48137079a010c07d418983260a8c67740fb894603ec029870f0886152407483591e363ca207dc1a706fa089c1a8404387c200642308697070a031c1c9840900a61d44387844301d21ab41b98f29008616041088511065a03ec303856f1d09))))) (q (q (q (ReplayFast.packedGroup 6 0x160433e86030b5a46242ac84d282c725440cc414182f62fd40c7814100262a820a0c02f02c605040c7c17b17ea06244a890a30db61e4c21489f682f7004c0c7814711ae26e4553817b00262a920a0c013154d04a60c9829f1e2e45ec2be404d809a0504002800f005e0024433845b154204a446b4141809a43ec026814112a2219c224845b03331ba45b1404d80120664002800f086a01345fa819b154205040b1c8590e9e1a6c77581628337237c3268aae809b2a9c55283ef11ae1ffc0264199828e063c0c490a30db61e4c5c385250d361d3c219895102821d245fa81b913ee11ac04b838506f9063e0c489510282051c851869b0e9e405c0c6c4330db22d8c11d8468831325440c48bf516c906260a38917089e1ba45b7417787260ad20b6c0bd0001059e04b8543054e3c0a0a2c45f05b20b2434b4143871a2cb2099c1e1130504c62888ebc825f0e141f540758c820b340908c2f00ea28b4292853f04e6000c778412d853a14c201bc03705a1048e1f0828c8243024c0c44113889e114a082c00f143900260fb8008820310d413740bf817e327a07fc58703fd03ee39390fc81f331341c982b70a160d5a067c1bf11850076227801d08d1033681b8788814714b45af4043889e10d42348887008502161c68af880871d347738f7b0e9e1a6c21a8297008645c404280cd000f3b9c31e82bd02a2001a04ccb95160502562258b0e80f327b44fa405b8a0a18d2003cf7b000e2e3202acd21045a3862023c44f104900fe34b83ae803319041668c2f0546025c00c917b0f0900661518193012e023c0c481b7101e028c010401388c207dc0048019002600bc0a682a303260b0401f809722f6212200fc4db1dd6158c2bc8eeb0c760a6c5c3856304ce1c0c25d851503d1004e017801908c205340fb8009003e004c160839880270a74009801f008e016c02a8079140e284c1f28859086646643a782a913a101e62d082bd00f210cc41a80ad01ba21d45da89cb0f36278a03cca05086a32a202ac05b008e004c00f805500f210cc21487910e6a044c5b3407996fe071421a811323321d3c03c8af480ab016c023801f0026015404c807990ea1a6c03c4055857a113c0fb80090582025421984290f460a642968ca90f1201540c683e109aa2b1a04ac4350b420af40fb8009058232a40918ae707da0a5c0c68b330da22ed403cc0dd0085016e023844f0026007c02d8079142610cc2d084431db20e741fb838b13d23e5a03cc01f049e0a7403c81eb012901e600f80130b423b6421280dd00f202b6219829b031d01e64e789e7086a1e6a02dc01f0b1e011c0fb800900f2016c22785a11db2109406e843500861b4434d8ee70e9e0dc203cc01f0b1e07dc004807900b71aac2ee805b04f219140a24079803e004c21280dd00f210cc14c818e80f310d403c86d122b501e67738b9d15bd011e14e8013003e006421a804701f202b445788b500f2044a056d16d086a033c48f81130e9e21d434d80ac81f3011c0f5801f049e0a7404ac05b0b42302202dc5dd03d6093c14e913f07ee3d5a023c019002610d4023916d012a033c45788a700b622da067c4291ad21e441c2873505c611a204ac19d123d011e00c8013086a007c023844d012a22d42d084431db20e741fb838b028622a204ac44d003e00642d08ed9084a0374090843508d61d3c34d915a808f00640098435003e07944964013805e007c00980191b61007e00f802e808b0e84400401f803e110c0228511008e0f84898912b01f20e741d58dd9020d011e0fb8009003e118400c814d008a144406780470222101c7008ec9012a350406385731d6d02560c58e0f06423f54756404783ee002400f84610032053406782c10eae011c05e8c9f0336030c64d849d0a8e0b42023c39d03ee002400f8461003205340228511019e0b0414e82df0886011c882845b0aae19cc43685a90ff60ee41e5820f065a041c4ae85751129011e0fb8009008a007c2308019029a1444160829d05be1d5c02380af01821a640e3851112ee3af42b4856f1d8a3c4c761404783ee0024022839d003e118400c814d019e0b0414e82df0886011c2888443070a032404a8977020e05b42688838808f0e7428884090e9e3bac08a80fb001a011c083816d09a2083c79440fb822a14440c0849d008e041c6039134808f14443ab832d01f501160fb8009003e118400c814d019e0b0414e82df011e0e4c09981111f0e069c02283e1056e0d5c28584c9098e1f32022c01903ee002400f8461029a033c160829d05be04cc0888f870eae023c0d380ff0946011404a8393061a0d840238cdd1a823a7409881050855011e0fb8009003e118400c814d05820a7416f8133011e033c0888f87034e0e4c0238101025d011e00c81f70012007c230814d019e0b0414e82df026604447c38757011e069c07f8081072645b48008351008e13242638c1f078e037409640ff87263e0c1be80c906b2151c26380af093a124a067c2c5053a092416f40a9827e061469d401f88c22ffc00c81f70012053400f80a9019e0b7407f4161815e1a6207fc1eb05820a74047914d03da17842f381730946076c01081670ef5033e2308019029a007c0f582dd092e1a32054c1eb05ba0b0414e808f03de20bc13b81610aae03fc37b401f88c200640a681f70012023c00f83e10152) (ReplayFast.packedGroup 6 0x149c295869b0ba203940fc870300e6022c36081d90321011e00289f880870014489402f8456048c0178337064e3a6a017c333229500a60028208804b0014588401d8d0a207a007c005001d004e296852b13a5003e20589cc800b004c00e814700521134002829b004a003c5424005803a051c0078aa7005e003c00281670086077c5424043801e26e200ec01d001e235a00ec029003a113414d8435005e00140de80ad0956037407080df0676001c040874d08d211ac1f08385203100760078aa7003a003c02183ef21f62a92021c029008e003c02189b8808f00bc007800502ce2a9a014c029001e2aa2012c1010ad6198200ec00f11ae003c3a28a84801f0074017800f07c20f941f680e3016a160422184d52016428c149843500522cd442184ab15f6051c47d401d803a003c21a83e507de428c34d874f008e1134235814321461a6c386804720c21b44017800507262d9476c8b150582051c5b780250b3a16343b590d3122d011e0148b72804b0c048c3401d803a43ec00e802f000a0a84160800f07c225441f783ed16c62cac626808f0c7e3cb476c80f90b22069c09380d101a61dec27283010049007600e8435171200140178167086a0074226800f191e16644a890a30d361d3c235842f1db2021200ec00f000a00a40178167008e0f9485183ed0d3600743868cd903be2742023c02f000a059c1f283ed003a23fc53f8719014d0076014880516022ec458e400f801e0074014843521461a6c386874f08d22b8466c804d028e011a026c0290111007600e800f889a003a00fc0971e2d00761498435000a00a485180e30d3600743a78469003e1c6448c401f80520562007c4350b5d0026201805a800b007c0048005009a003c5d69060801f003c51a404d809a003e0078009000a0aec85186d10aa6220a00fc1470011003e0048147001200140b18082801300a4017801f0012003c466844d086a428c374869b11921c343a7826308d222f41f0877121f613544654009803e002446b80bb0576007c01480cf0f061fba05dc01f0052246200fc02f003e003c05d82bd021210cc14a8ca901c6007452a83ed0f522902084c01f001e113c3a286e9146a296487d8a5a8177007c026c02914b9007e2278009005e0ae405d843302120a6c41a804d15421ea454783ed003a40e4234919922fe421406f874d0e9e070c00f404d821202ec2278433106a1d1414d863b057200bc85180e30dd21b4434d85cb003a3b9c3ca874f01ea0f841f68b8d20d2063426a8ac50386013457c4109817610cc2278009005e00a414d864d0212428c07186e90d361b6c00e874f0f260fb4235818d025e2cba084c029155102ee05d844f001204243298783154d04263a284350572042454290fb0aa62c9c5524109a1462f2c36840bb80522dcc227800900521d1458b90fb00522aa43748b70814f00a45b3408380522c5a026c24d057e099201fc6f707b100a6009804d0052270401f804d01060b3405882ef0326017c5fd80b1046e02560f081aa810700a4026874511ad01360268029150900fe01f802903b2003a01fc029009a0024542402981060254053843502fa09840fe90a30db61e4c5c381a301c61b5437d90f90b0a130c0a7869b0e1a33643a28951007e17e432f81e10ace15bc2938571081a0fb444c80b105de03b43668029060e056c37387790aca124427040a7810610d40be82ad12a2029c3ef810914a9029e041843502fa0ab43a288c2812b020c017803f03c202540538994812b10d4041817d0e8a00fc15687df14b632344614083805e0134041803f014e2c5422180e3016a16044a8895f161d020e4a8802f007e013404a8083161d025604a90a30d361d3c4a88435005e01344048b0f08d61ea4042409592a202ec01f804d162a1dcc587408388be049432085d718b21c3c1fb83590af6404201fc03f005e0254041817b02ce077c4fd417b812a020c52c8163886a12320a0c1df116502560c48083807e02ec0418951005e19c41c2838d0282042404a83f511122b120a0c02f03be1a844fb409588be0494320839d0e1e11bc1ac885d1786404420a84ed09a5020e01780bb007e117c092804d0c820fbc3388085086a1ba4041809501da1c3c76c87ab06b21d6a01fc02f009a11840a0817b0312058c05d8199007e02c417783cf07a2049422d86410e1e10540c78f3483330624219810902fa0ab4891418f81ba1604289416382f612a40b14189809a2c4a0bdc14107de161c3a3878f0f221ab439a86070ae610220a0c04d08c205040bd843512a205f45bd82ab17d22bc20bdc461009a05044a88b6501760fbc0fb810904a605ec01f80b105de0f3c34b8e7682f710d43ef817c8283013458a40bb9b620136026802f028e02ec14f8097003234fc09480c1028210d40bd8f090dbe235c5ce8a7482f72ae453e8c7b11bd030604b812903260a7c0db853b101e0064161868105e619cc40e8411083a00341bd80c117f5050605d804d005e025c0c9829f036e149469f84350526428c2bb818882530b0c0ba8128817701340a3802f028219f4053886708b6063c009843502f62ab446c83ef233202ec53b417b886a01340a3802f02820a8433e80a70cb6063c22387250a6e004c1f288590ea21ab40bd88dd233202ec53d418f828200bc433845b08920134053816282f7)) (q (ReplayFast.packedGroup 6 0xdc80386d10db61e4c77f874903da079481b8223028500de0dc81dd03dd00460a580b31f660a7c05c8f030a4a038c41b819a80130284162800918aa051c0a582df054209ac1238173006e004402a406983de07b410281431e720af45cd40558296051c02a816902d60ba461c8f0c80ab152c1328e69018e030c03482bb03d100de0768c55037207140e381c3200e038c36886db1dce1e4c7bd81ab18723ee42968eff033a0fa46dc4011858a00240ba8c5502e6028416f826b048e0a840a5814721fe03b401b8fb9088630e40518f0d002100de01b8c39200205ec7f681ef03da08ac21d80e3021636f41df8db2806f15440108fed025100860f68c430285004606383931bae0152005c52d03f900260b982db029602cc0e480a100120044010800b0a9600dc037826500ff39e40c3818b1c2e00ec68f406f806e152c0bd8da11ec6099470b8e8102ae07ec41b81ee806f06e40e28bcf0341002e00480110946076c01080a1039a43fc162800b014201bc0638039006e08c47b2406f829602cc06483930092205c28886811fc101260dc81c52216071a010c2c503261bc4306800b070d0026050804904f607cc0f880eb004228b4047823d016a0024306881c8013052c059816902f6152c07480c300de054c03f835d001103a62a58265041d00260f790170012079205ac14b0166136470d8231036602d4061806f00fe10740a580b31c3602d406180c704ca39e44be816d030e15cc6b781c4816b205c10781b9038a14d40d040498092052c05981470aa20b140508247039a0724076854f050e002c320803318d204a425e858109b203a4061881701c602d2094c213188607e2074c581046205740f78fd9040902861628857053a07ac1248477029602cc09480dd02e603a40e480a10b0233dc6d080b5102e030c0ed85c7001616a427b40e982ca05d407487e082cb091410e8129029602cc23b8249053a215c33381c90142182434640a182e607ac10d8b8b014104a609484f3053a09240b9817c82530a741248d8702521f840b9817505da2f740e480e983d609240b9829d058a05940b98147058a16247dc80e90ded02d605a81b8843b09240b9829d058a16240ba817d1f0e0bc20bec1eb058a05960948d87043a38e417685950ef5054e0618068828b384c6ea811b1a21048e091812f0b6a092a092c53d190d02562958764800b02540a38004812b054c023809505920a6409285ff1e1a3c3c38b8271028a3bcc0b2884302f5051621d826305c2098c70f817d02f502c604b8a8c812b02c404a8153052e011a04ac2c9012a05120a9c1df059105160f08152812b02cc0a381450ab202c417782c91dae0252164c147004904e614d82c90271021e0ec80868273115431e813885a3142c15b8510822f380c6a281171ba10b3e2418ebc85970ba47e4428185021cfc3b687a68593115488a42bf9bfa37e41878df28577397473683671acd0ae65a5855314910a0639f8281064e0c3c69842819a520c6c7484195850220ea046c195011a01fc1ae8544856b10f422c81e30bae32643fb88730db90ab606e883685570a3c60e42a98b660ac43cf42a58b423bb214cc0b303350a5e17782cf03263b42146c20b03b2097a13fc52d106d09de0ec818e83a7075c0e981c484e70524093426f89f613f44bc41398a5604e210fc1e502ae07fa10cc1c50a5e14b40d0895b0371083e6f48db9022e347a09bcd0d1bca04746d240a39e8604da03cc0790a5e028a0aaca1f115614b4486412984fe00cc10c40ff8166007c0ad8525087603fc1728465042503fe0c9829f012e06c40aa80b302b60a6c00f8525041e2e1c3c786fb04de1a3400c8129042603fc10f426f83260a7c04b81b122f6007c05982c105be1ef4109815b202e083a0a9c1df0389054615182870fd6254c0498152827714ac41b41398536279441b8c350f1200b477381510272294c09d409b8ece026c2b585731d9d08860ad89e50441054e1358cbe800b00140a94165800a0592059c005016509b60028c0c84cf001487a4265800a43c2131c0052169098600288c684bf0014533425d800a0e3a12dc0051689095e0028a2a84a7001453c424b800a2b22120c005158508ee0028aec845b0014577422b800a2802112c00511f908860028908843f00144744213800a236a108c00511e9083e00289228417001458f4209800a2c1a103c00515f9081600289bc8407001454341ff800a2aca0fec005156907e60028ab683df001450541ed800a22c20f4c00513dd07960028a08839700144cc41c7800a25520e2c0051279070e002889a837f00144b141b9800a268a0d5c005134906860028986833b00144d0419b800a2daa0ccc00515b506460028990831f001452b418d800a28e20c4c00514c905ee0028aa282c700145b4415b800a24920acc00516b1053e0028b8282870014506412f800a2cea093c0051651048e0028b36821300145494101857a115439887990dbe198c09c85ad039503e622a82af01ea3ba47bf825d1df503966e18dcb0626371a068c19321d63c0a01fc5e9007d02ee2f28c50815b01fc0d340a7898e3f3a045c4410d0a121a044c6430c8a09e2042c405072e1c6a00ec4410039020e265850a80e709a461b40698d16068c0d28d5480b7171439d404d88760a4431d878122de2e4c034870b0e1a) (ReplayFast.packedGroup 6 0x2cc23a801501860154153863f073a065405d81b6800f02cc59f807d01ba001c00a80b30292052c03280d116262454066811f0f01001e00a80070b4e030c03a80b308ea01dc05e80d1082a1e840d3804d1c7e0fc427d8511018101f61738007802a030c03a80b308ea01dc59f814901a20a9c7fe8007076e168c327816f036901de8bd8055054e18fc00d83a100f901d60598055054e3c9429f8089167e0054061814b01a20e0c3ab825902de06c40c9856100770b1c7384007812601b401d82e90362013471f8511032601d400385610232033c07e401581a2015400a802f06a601da05bc13718be046408d8d0880f716445dd407785a200ba00ac05501660a9c31f80150192120c2388f250cb2149403b8003074d005600a80af015602cc35080d100aa0ffc7ea809f06a61424252835f08e21bc402a80b3054e18fc1d380e4802b02cc1f983ff1016015405982a7002a1bc40a4863f016e01ec241847101d1005602a809f06a602cc1ff80d10a12129435082a70c7e00541af80b9090611c48bd80e9874e1962067c0cf01ee107a072c4830cb103860498777035d037e0a580b281a3411c059402f805e0d5c02640cd81ee2d3c58c808716f903161c4804c802303140088378818b15cc2b48e6e81833a6c759830f1d5502ee3d8864f166102d6002814c814b071c4da81be801702d40b1817b17ea0b0c3208005016602ec000886f04da044408a818119362f9400b800d01d6002c14f80c11e6e207406280a5207e027a052c0a503ea3f3a005c00522fa033408980d1136a002a068c0e31b4503360ee81ec81772fd400280bb03ae098412b8113136902ee7e08c65199102d61618c7502c5019e033804c81430d54379804c813f0d44140804d813e013457c409f8296049a02ec39d206901360ec8a41009a067c02e404d814201340f08980809b0b34093804d06162782026c04d0e1a09cc3c088f8809b2cb4139805d001e02d404f82af0099027e139805d001e02d414781270e62027a05ac69b200e234a050c1df014202d405d808713bd02ee05a828f01763ba456240bb817602d414782b1187a3bd205dc0b503b202840438a3e816b09cc47c40a183be0a3c13989e111f23ba40ec8ac51482059c61e8ccf1659027e60e8a90805b0a4415882d30e161e5483484551dce2e44395870d1dd61a6c2e88b870ac60cec25d8583005a1f4407980ef00e216c428a849a812b10041db40898826467203fc457174901d607280751b920c3c6e24075863201d2003c0071bfa37c41898df680eb0c946e0406f88a20aa202ec1df13c100de11b805f030201bc02e8037187608dc02f8f3f09ea13cc379807508ba083203ac0ed021a03641ea844908ae0894097824b04ce3dfc3708701045e08a409181e70212093c07c820680df00dc11b806f12da11747e281ad1f9101be1ce803680bb00dc11b805d08b6017c0c1809f01b2043202ec03708b608dc02f80bb030100de11b81110053052400240279ce215cc73e401f853e40fc2639004803301746a4400f803e052c0908641059a30bc516819300ea0064151808d001e017c1778029169224140138b028053007c0a5807500522c54019c1e1132900a60908641059a30bc516807500320a8c79b809501a1009e15183ac803f048432082cd185e28b403a801905463cdc068808104b631c40cd400f8de20542005c00f04a500262218208800f0afc19283191bdd00060a5800b00020024050800703f2038c41b85250a56007c0ac4007804e1e640a380070b5a198c021402780020a7c78480088003002c00480070b5a00040e281ab053610ec0a3852d0c9615340e14001828e0284019824d000e009c0008e7d0316061c69087c31c31000605080070066093401385dd00160024308813d102e02f406380010ffa00a40ee857100de050a019c009014203340bd400b801202cc00385ad01421764005803718aa00cc02440378472001a019c1dd040a079477f858709fa1802005c0070cd2199c2f485d90c82002405082c105b60b740058033032641440b0823e80670b7405980490066417c0b4807f21fe0992019c0b300920b7440b80c702da1ff410f84fd002315ac73d400b8166330c26584c7207e01240058e7f1cd2031c2b58e6c8017004480b800b0409004629681e4801302cc0dc80b3014207f400380e3001200cc0b9823905da00440f7829f032608fa008c19f20be3d8c7d88fbf02d201fc0d28d4e801302cc01b8007047205cc14f819303621bc42d5823e800f052c0598007001202240f7819302e61bc414f81b905ba0044074810b1f6502260ee81b880ab11040594007816a00240a380a1011206f402a81c90252001c2928c0501f6041a003c43b0536192c61a88370f12038c07080df0426001c0fc41298c8e05ec132850e820f093432380490d1a041c80284c70252087c0a9d01702f504a672885671c9d0156050864701120124126868d05ae042c7f98f0d01d201540b5821f1895042e16b8161017a08d45db8185189102261628193053e05cc37880e9039e02e40ba8235101e0222074cf0d02ea022411a40cd81c6405c13f81e4816b191c004824d01420044024805503fe442c0f24055a02e0774102401183260a7c0b986f10012190462040098142052c0bd814b0166051c004801100a901be0668b8680ab))) (q (q (ReplayFast.packedGroup 6 0x5263978004810b0214002408b81160012080c1010009007600e8004828b238c002412d8e620012090cc9900090476598800482370ecc00241138f620012088cb3f0009041e776800481ff467c00240eba342001206bc457000903461f98004817f100400240b787fe001205ac3f9000902ce21e8004815f116400240ab872e0012054c39100090296243800481431214002409788fa0012047c4790009023623a800480fb11cc0024075887e0012034c1590981017e23880048093052c002404789ba049a021c005087a0d92010cb390042334c6874021823a046c6d3401f8906001200ac4810009003600280a1070a0342005c683000b005405a800d008e0014059800b02b6084c07f8fd70441002e05a80150002002c00680b3003e07f40a7823b03ce438200fc0b5002a0004005800d008e40c40fc81130459002e023800b003e0da405a400b801a002c0b9401f801a05ca005c00d00160014059800904da044400f86811c0615cc0bc80c71a1e062c0e180a50371007e0028009022209b400680470016007c0c982cd04a2379c2b98de3017e035c0c8401f84ee02cc146863b001a0014108818d0482080c0b28074801b003400ac19103ae063a006c047054602cc006808f01560232006c047001e02cc05a82e50d1a000402182c10326002c002800d015e015c7688d0f1c06062c0a681c2801b011c00780b3016a0b9434682c1000204840c982a30de21fc45fd887903522f42005c4e9016a00540058001049a3e840bf8c25001a005c11984e9184a3e8403e400d88ee183c3f0400b802a02d4274800505ee3f7c801811503020b04006805f003e362c024800b049e31d4313860f0d020f6c136814502ba159c0d18020809302cc263856d0a8d002e2748181003e017c17b80150bf202d400280b3002e012403e81dd008607bc005806880fb189c31480b6803f13a40c0800d20063f7c00a80b501660a7c1728fb3103a40fc04b80a6802b02d405980a90d1a03ac7ef801f09d203ac17b80b5016602a434682c31fee144403e82dd029239a413283930ae20052075c0b5025a05ca054c4e91fee01f405a80b301520a7c0d981931fbe04b408340a989d202d403e85111fee054476b80b303a603ac09682f7015209940218e06815300140598393151a02040548c3502a6381a054c1610ae202a2075c0b304aa000407541519a16054474283930ae239c20bac0c31519057670386291bd1044e0f3815d200d029608980a48293001405981b90386067480b81c7053a04b40a6804302920d1c26484c71e6208641564149833a06fc0028f9902923c040e5811118a505ce059810682c302cc0dc852b0a5a06848d181c4808f011c0ee819082a302cc2a582651d09049e0a881268213042407780251a4503f60b080fc80ab049402a4139857a04e20b5c391087e0d2c24380c3083a3caa0aed05d0da101d60f38074820b39f472f80e91ccd03ae12f815d020901360268e9d01d6350200fc00f003d05961458295041503f60b58e98809b059407e804d1d2503ae0758eac82df05bc74a8d2501fa3a320b7c16f009a03ac752416f9a5a039469b4147818a0304167814682db10141a741638d0a41f20b0c16101be03e469541619a6a0434749401380262c5207ace6b1cae03a47304043800a010c07a819882a7056c07a823a820f058c0a9819a81a30284242816101a203f40838ec882d734ec0758ea881a334d47548eaf09020344756416988061f6422187b882cf12dc01884be82cb34ac0728d3482c335046a280fb1a69057680b818882b3001c2134123809e054409141578112214a0a8c739025d04ae147812a829b06740d5848f037d052617f8cba828f03140608eb2828709bc08f899a80e709d48248072827b030408f889c826f0a8c0db4135945a320a097c30d04b904a61868f92824f0c3417d4123861a0be2026c32b0099047e27f804c82330ca4026410d864e0132085c32500990426198804c820f0c8402640fd863e013207dc31d009903e618d804c81e70c6402640ef862e0132075c315009903a6189804c81cb0c4402640df861e0132068c3350099033e199804c819b0cbc02640c189f60132058c5410161024e1418194807f116c01f4083818e05b203dc44500f501f6274808280ab01548ac407795fe02ca03ac2b30269005e00b846280770ba42a7400980760022012c3230099002603a8bf5004a300414c80770406038c1fb87b7073a20dc1d8852b001101de002807703c2070a03bc075053209f40bd4025831e07645fa802480eb2fd405a85d70cfe0fec1528637010a078c2718215202500ee1fd82b480471a140594015827e061468c4007800e031c0598007072e0134011803b002a12143ab8349060a3b5400b800d01d602da01dc0b3000e12040598457000e0e5402a82a70c7e0e748818195108e33dc6b540238166001c02a82a70a02001c0598055054e008c2428f24804700ec32780228077193c06f875704b100560598481000d0046306887c800f001c15380550166120c32c8f250a7e14e4008859109ed004615380550166001c241865905fa11c400a80c322f618fc00881b1149e0e9a008c2a700aa02cc00384830cb2005434f80b3000e120c01d400781662cfc00a8075000e150c0b381bb2346158435b869f0fa60042003c00700ea) (ReplayFast.packedGroup 6 0x36541b380968057003405e85731b31006e006802b013602541a5800d00563af474c8ccd1996014405a806d00d600a4061808f00be043c6b8801b01b2028c1b5842d06c241fc761402b8186014404f8095016a0d2c0358029017a043c05080cb009e15cc74f8d7500620d9c038802b00b604ba028c0bd013e008404a834b00da01ac00680c303b6014475e8e991b3235c4051836106d63b0c052872102cd02960068ebd0d52122c09f84cf00d231b2051c071006212dc00681290e3a1c8436286a9217220a4245819f1d86419409f405180a202842b98e9f1aea00c41b38071024600ac09780f100b7125402d40a18ae6367a04fc09506820d2c0068ea90ae63aba04dc0bd1b31025e04b834b0129025e012800d000a00a4044807f0107020c0a840939d5235b41b38e92810704746bd40139ae202540028e9900fe004c1b580a71d8501fe0a980291f6e0082032c09500c23a7401381530042030c01480051ae60d9c7db4061804e054c2b9802700423b2475783c10092012e4c7803f83c22c3a013c095067a0d0c013902700fe4002010c021001a37fa010c0211be900ae0278126804300ac01085711c0e01d41c2803f1c1236a4041878c807f00ac010804b000a343c030803f200237ea025c02b070a0434032883f1a1d00fe025803f004100d605b80891e69008601080c31aa60d9c0248133160500862b88e07004202fc015856b1b523822015c5731c050086687802b021a0e1401780210e5a35dc6f08499098a06146a980b91afa05c435c8f230069018e09c8a8a80c3035c05a814a80a702cc251837520110136096870c808f024c09b4019a17e0abc6114001812a0064000800a807f0d840234019801a0254000803f003201840124019803200340618f8306b21414802403f809a0d32000c4f5012a018c5468097024a026c3c5835b084602a480081150d9602d4017800100a601b401f4001815201d402b882f00021a3a04dc78b06b202a40b4409789ce1e2c54683590a0a3fda031c095012e025403180c3015200ba031c095067e139c41f80a900ea026c13c846d0a36145c03186cb096a1f6a04dc4c9098e056a04bc0b52001025602680248087022c068828b217e1c2c04580d7221e02545ae8043000e27ac0ee898c812b022c006814900120a4c04a82af012e20f45af4097a17e1c2c22a8ee91e2a0ae435a8c3d1599025658681011615022e5818c631685021605b8110810702fc0904079869e0332021d01716bd00d625f803500563452016c4a11e99007600e885f16ce2c3c5b2802d1221007600e8b171c5e23ca00ec01d16e6315c48c401d9c5e01bc14889168033131c0ba40138026144405b800d022236b4009c013003240940ac40138032004c00e802902a9007600c9025002602fc01280850052007430d80970072010c03680c3012a0ec421180d501161582021c629001a39a46c586bd01cd00e644f8897179e222a00ec0bf001a00e47424013817e0094042804900321544009801d010601e200ec08316e60a3c21d87150c95004e2a88013162a0a6c357843b03a10066271801d014e02fc01280b30032026c0368e41008611ea04dc0bf004a003400c8157016602fc012800d0762368402b9000803302fc01284e30a0e108c1ce83a1073e09e40cb809b003218340318423001a0e8404d815680330034064801902ad026e06180bd0159022e09a81a6810711545dc407d8b4e03740834067817e022a032c0cf1bf5016605b80fe80af035c05a80a480a701d427680a2809b014c00f8049001a02fc05b809b009a1d5c12c807d01e9013605b80bf001a0124029809b003e0134033837d1f06108c02c80570e3e438c0688ddf01060d641b08f1b033e01940af80a1020901960a28e9301e63a7a030c0bf0a2101660068053003e02dc07e4053809a007c00680d1016e202c02c80c8809b034405b809f001a0c0c026809f001a02dc00f80d100be019c18180e100c2014c061852506ea000c1d48dcd022e01940858d2a813f026c061800d013d02860fb825880cf007c02480bf01a202dc03380a10156047c060896e815702dc05f800d00ce007c09840a18a2200a40068ebd02860aac09e4067816e034403381e1005203141478985183a225a033c0bf016e1444024800d07c2019c4b7814712cd019e02480bf016e144400f802901a2019c062811f160a23c407b8d4501ca380a02cc05901c1026e05f80b70a2101f603e80df0216399203ece5b01e63952026ce1d013500e631180fe804b3f5400680cd004a13a46ec850d007240b200ac7cb148a2262006c0ab002a01f4006804d1e9e0c0c08987f70c161442026c0c701420054055804c801b00340558fd4801b02ac00a80c70019033e6fa80df1bfd01960328dcd019e045a070c11d06090046070801080e709a40394025804a03a2072c029059503360b7810902de033469380df1a5d03360b780f9021a3a3a012c025019a03ea012c0e501de009474840e59d2e039475340fb81d203ec08c8e8c80bb035c059805c81d303a474a8e8f01e63a6a074c15d1d4a03a4759415d81be042c755400582d600120adc5ef0009051e0a3800482b3058c002415782da00120a9c1570009025604a800482a31c8c00240bb817600120a7c2a5000905361da80048297085c00240898112001203fc07f0009)) (q (ReplayFast.packedGroup 5 0x2d0a009c005051e000460e8011055e2d443758709140a2abc007899d03ae2982008c095001a0212005c68f0239001604a80b700020034008800b02b2052403b806700461664034841b000a053400b8f3300f1002e0008029120a004401480150016004c175870d0d360ac4147806f000e077c3848bbd115e01f44524015812a02dc00680110222001c005802901b5004e0088029000e050400540118166003404a80490022004c3478057009200a400e8914802700a40058001002600a448b802900160004482802913ca04ec3c980e30d6607845d981d9002a223c014828511210056014888c802300a400080110016004e0f08038802300a404a80b7001a02cc090800b00020044485890d202e235400781d911810046005801100522b72008c029001614ac41b80e303c207644478029001e2232005c049005223ca000c0010092002c00d8b148017005404a800d016e01ec09282b7000a030c32787d6800300441de8095016e01d400680010f72030c0054001812a02dc00a800d0002004c2c6802d17a9002e04a90010015004600d801100320abc0108025003e023404a8049008a009c2d085950d1e1904015806b00da02f4061809102ed00ae00a800d012a149400182b718fa1c3c5b2402780ea00341db87b901ba020409540258042007c008801500ea0254006864f00f61ee402a80c3056d00860088757001a02540028015016e016415b802f0b42165405882268033004400d80290032247c08985950001006604a8029095e2442008c01b002a14940018075005202540068011016e0084013808d002e006448f863f0c9e014c3dc4019802a00a400680bb122d004600d80150052025400680b7004202340138017004a02ec089839d06720f640768f3b0a9e040c01e806d008203240bb809d00220a2400c40278042025405b8015001a046c79a83b701860e7c32784d9005d009604a80b7001a005c845802900760a3c0108095016e0054024800d01863ff47c187d701a642fc28c85810c9e133419c8d830e1a151c55786f900e608041238ae68043025405b8075001a001402b8035002e422a00dc095016e00343444015812a02dc0068095151a030c01782b701d6056c30d8f5c8027129c0008068800b006c00680890052020c00d8025004e001400683430186012401081530026019403f80930782012a009c00d00360094013834302a6008401580c3005201240098d711d32090c7628031038200fc00a4027801a006c0128037004e0d3201bc00d009e006c01b8e70809f003400d80610ae600dc73e402b817a013c0158d9e809f003400d80c3017a352c6cc80250686) (q (ReplayFast.packedGroup 4 0x2cc05b812116261f045e790170f1227545428ee7001e446c51a40038006002c00080491605000e00380af001600040248095001a2c3c05a800902222c4c58a90170a562f3c5428003186a2754059839d00ba0204023400780160054046801f0026005c0028001001601240038b17073a1bd43688098802f002c002800100922c543478017161a04ec06e80e3029e018a00bc10100090056005800d023a004e0248b0e8017004c0028015012a004c05a800d00160444019400b802e004c024800d001600141478013217e1c2c0008095016a035c02480190086443c000800d153e02ec7bc4019800e001414790bf0e1a1a6c15780870dd61c245de807d1385005e009800d029200240f080050002005c4d380871315005e0028015851e013485f40138026005400b8013000a0a3c024868f000e30740ef80050002281c04389ea802f004c00282af051e307400b80070032021c0ea4019800a0004024808b0eae2a5a00bc005051e000460e8017010e2d0a00ac005051e307400c8015002d0066002828f217e1c2c7738001183a01240ec87d1010e3ba47bd85ad01162b3c54b87331495005e00282af00022d4c5d78b7e802b00141578001000e01dc00a81d516a5005600282af0002077c4fa8b3d1385004e00282af051e000460e8013175e) (ReplayFast.packedGroup 1 0xe000c0058005000201245818b1708720af409c8e2f232a2c5458980771509001e001800b000a00040248095001a004458a829b1606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31248 : (runProg 6 (evenMask 217) (s31248,get4 s31248 0) p31248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h56 h64 h72 h76 h80 h83 h84 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s31248 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4439 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1330 u28 28),Z5494,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2280 106),Z6178,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7382 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z247,Z4723,Z247,Z247⟩,⟨(R u93 Z1496 93),Z5598,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2479 80),(R Z6546 u98 98),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3297,(R Z7724 u28 28),Z3297,Z3297⟩⟩,⟨⟨Z551,Z5275,Z551,Z551⟩,⟨Z1799,Z5716,Z1799,Z1799⟩,⟨Z2648,(R Z6700 u64 64),Z2648,Z2648⟩,Z3575⟩,⟨⟨(R (R u83 (R Z986 u81 81) 83) u84 84),(R Z5381 u84 84),(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R u83 (R Z986 u81 81) 83) u84 84)⟩,⟨(R Z1975 u98 98),Z5867,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2946,(R Z7085 u98 98),Z2946,Z2946⟩,Z3860⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4523 u39 39) u103 103),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1358,Z5520,Z1358,Z1358⟩,⟨(R u109 Z2321 109),Z6262,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,(R Z7525 u98 98),Z3092,Z3092⟩⟩,⟨⟨(R Z321 u8 8),(R Z5207 u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1530 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,(R Z7761 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5302,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1828,Z5750,Z1828,Z1828⟩,⟨(R u113 Z2726 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3641⟩,⟨⟨(R u24 Z1107 24),(R Z5409 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6000,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2988 106),Z7165,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u83 Z1403 83),(R (R Z5543 u39 39) u103 103),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 Z2358 109),Z6380,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7546,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5226,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1581 93),Z5657,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z6616,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3372,Z7810,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z759 80),(R Z5326 u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1853,Z5788,Z1853,Z1853⟩,⟨Z2779,(R Z6868 u64 64),Z2779,Z2779⟩,Z3722⟩,⟨⟨(R u24 Z1158 24),Z5441,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2198,Z6048,Z2198,Z2198⟩,⟨Z3018,(R Z7248 u98 98),Z3018,Z3018⟩,(R Z4265 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4627 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1473 29),Z5575,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,(R Z6514 u28 28),Z2435,Z2435⟩,⟨(R Z3232 u64 64),(R Z7697 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z5246,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5686 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2600 u19 19),Z6654,(R Z2600 u19 19),(R Z2600 u19 19)⟩,Z3463⟩,⟨⟨Z926,(R (R (R Z5355 u39 39) u84 84) u103 103),Z926,Z926⟩,⟨Z1924,(R (R Z5823 u39 39) u103 103),Z1924,Z1924⟩,⟨(R (R Z2837 u103 103) u120 120),Z6955,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3786⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5465 u39 39) u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2242,(R Z6100 u64 64),Z2242,Z2242⟩,⟨Z3038,(R Z7319 u64 64),Z3038,Z3038⟩,(R (R Z4340 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4467,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1342,Z5500,Z1342,Z1342⟩,⟨(R u45 Z2297 45),Z6202,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3079,(R Z7394 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u14 Z267 14),Z4732,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6554 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,(R (R Z7731 u28 28) u64 64),Z3306,Z3306⟩⟩,⟨⟨Z557,Z5280,Z557,Z557⟩,⟨Z1815,Z5722,Z1815,Z1815⟩,⟨(R Z2675 u120 120),(R Z6753 u28 28),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3613⟩,⟨⟨Z1005,(R Z5387 u84 84),Z1005,Z1005⟩,⟨(R u56 Z2042 56),Z5956,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2970 u42 42),Z7090,(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5526,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,Z7532,Z3096,Z3096⟩⟩,⟨⟨(R u72 Z328 72),Z5212,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1553,(R (R Z5631 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7775 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5310,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1832,(R (R Z5763 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2742,(R Z6842 u98 98),Z2742,Z2742⟩,Z3647⟩,⟨⟨Z1128,Z5419,Z1128,Z1128⟩,⟨(R u106 Z2166 106),Z6008,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2992 106),(R Z7204 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4587,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1440,(R (R Z5551 u39 39) u103 103),Z1440,Z1440⟩,⟨Z2382,Z6394,Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z7553,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5232,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1592 93),Z5667,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),Z6624,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3384,(R Z7822 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5338 u84 84),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1863,(R (R Z5794 u39 39) u103 103),Z1863,Z1863⟩,⟨(R Z2783 u120 120),Z6887,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3741⟩,⟨⟨(R u83 Z1187 83),(R (R Z5446 u39 39) u103 103),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2218,Z6066,Z2218,Z2218⟩,⟨Z3023,Z7259,Z3023,Z3023⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4639 u39 39) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1484 93),Z5580,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6524 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3243,(R Z7705 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u106 Z505 106),Z5253,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5697,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6662,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3489⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (R Z5365 u39 39) u84 84) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1940,(R (R Z5829 u39 39) u103 103),Z1940,Z1940⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6991 u28 28) u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3800⟩,⟨⟨Z1278,Z5472,Z1278,Z1278⟩,⟨(R u12 Z2252 12),(R Z6126 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3044,(R Z7348 u28 28),Z3044,Z3044⟩,Z4373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4481 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1348,Z5507,Z1348,Z1348⟩,⟨(R u109 Z2313 109),Z6210,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3084,(R Z7514 u28 28),Z3084,Z3084⟩⟩,⟨⟨Z283,(R Z5196 u84 84),Z283,Z283⟩,⟨(R u29 Z1504 29),Z5611,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3313,(R Z7735 u98 98),Z3313,Z3313⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5286 u39 39) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1820,(R (R Z5727 u39 39) u103 103),Z1820,Z1820⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6795 u28 28),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3617⟩,⟨⟨Z1065,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1065,Z1065⟩,⟨Z2067,Z5974,Z2067,Z2067⟩,⟨(R u106 Z2978 106),(R Z7094 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1385 u19 19) u28 28),Z5531,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u45 Z2331 45),(R Z6360 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3100,(R Z7538 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u72 Z334 72),Z5217,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1557 29),Z5642,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6600 u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3337,Z7789,Z3337,Z3337⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5315 u84 84),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1836,Z5776,Z1836,Z1836⟩,⟨Z2751,Z6850,Z2751,Z2751⟩,Z3672⟩,⟨⟨(R Z1142 u88 88),Z5430,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6018,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z3004,Z7209,Z3004,Z3004⟩,(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4599,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5557,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2394 45),(R Z6498 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,(R Z7563 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z434 65),Z5236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,Z5675,Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6632,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3451,Z7835,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1867 u98 98),Z5805,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2787,Z6918,Z2787,Z2787⟩,Z3760⟩,⟨⟨(R u24 Z1202 24),Z5453,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨Z3028,(R Z7282 u64 64),Z3028,Z3028⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4647 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1488 93),Z5587,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2468 80),(R (R Z6532 u28 28) u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3259,(R (R Z7711 u28 28) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u12 Z516 12),Z5259,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1735,Z5705,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6676,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3517⟩,⟨⟨(R Z934 u81 81),(R Z5371 u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1948,(R (R Z5836 u39 39) u103 103),Z1948,Z1948⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7015 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3830⟩,⟨⟨(R u93 Z1292 93),Z5478,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2262 12),Z6142,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3048,(R Z7354 u98 98),Z3048,Z3048⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1354,(R (R Z5513 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3088,(R (R Z7521 u28 28) u64 64),Z3088,Z3088⟩⟩,⟨⟨Z292,(R (R (R Z5200 u39 39) u84 84) u103 103),Z292,Z292⟩,⟨(R u29 Z1509 29),Z5620,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2503 49),Z6572,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3317,(R (R Z7747 u64 64) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5291 u39 39) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1824,Z5740,Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z6831 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3632⟩,⟨⟨(R u93 Z1082 93),(R Z5403 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5992 u98 98),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u106 Z2984 106),(R Z7151 u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4557 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u83 Z1395 83),Z5537,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6370,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3104,Z7542,Z3104,Z3104⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5222,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1567 29),Z5650,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z6608,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,Z7803,Z3352,Z3352⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z5319 u39 39) u84 84) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1849,Z5781,Z1849,Z1849⟩,⟨Z2769,Z6857,Z2769,Z2769⟩,Z3689⟩,⟨⟨Z1146,(R (R Z5435 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6030,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3009,(R Z7243 u28 28),Z3009,Z3009⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5563 u39 39) u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2411 109),(R Z6506 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3207,(R (R Z7690 u28 28) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z447 65),Z5241,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1645,(R (R Z5681 u39 39) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2578 49),Z6644,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3456⟩,⟨⟨Z905,(R Z5350 u84 84),Z905,Z905⟩,⟨(R u109 Z1905 109),Z5810,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,Z6950,Z2831,Z2831⟩,Z3764⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),Z5461,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2238,Z6086,Z2238,Z2238⟩,⟨Z3032,Z7311,Z3032,Z3032⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4687,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1492 93),Z5593,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2474 80),(R Z6539 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3291,(R Z7718 u28 28),Z3291,Z3291⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5269 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1787 u39 39),(R (R Z5709 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2637,(R Z6688 u64 64),Z2637,Z2637⟩,Z3564⟩,⟨⟨(R u83 Z982 83),(R Z5376 u84 84),(R u83 Z982 83),(R u83 Z982 83)⟩,⟨(R Z1971 u98 98),Z5856,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u49 Z2895 49),(R Z7030 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3850⟩,⟨⟨Z1317,(R (R Z5483 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2273,Z6154,Z2273,Z2273⟩,⟨Z3052,Z7364,Z3052,Z3052⟩,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4440 u39 39) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1335,Z5496,Z1335,Z1335⟩,⟨(R u106 Z2282 106),(R Z6192 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7387 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z256 14),Z4724,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1497 93),Z5599,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2480 80),(R Z6548 u98 98),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3300,(R Z7725 u28 28),Z3300,Z3300⟩⟩,⟨⟨Z554,Z5276,Z554,Z554⟩,⟨(R Z1812 u103 103),(R (R Z5717 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2652,(R Z6708 u64 64),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1976 u98 98),Z5868,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2947,Z7086,Z2947,Z2947⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R (R Z4524 u39 39) u103 103),Z35,Z35⟩,⟨Z1359,Z5522,Z1359,Z1359⟩,⟨(R u109 Z2322 109),Z6270,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,(R Z7529 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5208,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1531 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6582,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R (R Z7762 u64 64) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5304,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1829,Z5751,Z1829,Z1829⟩,⟨Z2731,(R Z6839 u98 98),Z2731,Z2731⟩,Z3642⟩,⟨⟨(R u24 Z1108 24),(R Z5410 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2121 109),Z6002,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2989 106),Z7174,(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4196⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4580,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u83 Z1404 83),Z5545,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6382,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7548,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5227 u39 39) u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1583 93),Z5658,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),Z6618,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3373,(R Z7811 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z760 80),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1854,(R (R Z5790 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2780,Z6869,Z2780,Z2780⟩,Z3733⟩,⟨⟨Z1164,Z5442,Z1164,Z1164⟩,⟨Z2209,(R Z6058 u28 28),Z2209,Z2209⟩,⟨Z3019,(R Z7249 u98 98),Z3019,Z3019⟩,(R Z4273 u84 84)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R (R Z4628 u39 39) u103 103),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u29 Z1476 29),Z5576,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2440,(R Z6516 u28 28),Z2440,Z2440⟩,⟨(R Z3234 u64 64),(R Z7698 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z5248,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5693,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩,⟨⟨Z927,(R Z5358 u84 84),Z927,Z927⟩,⟨Z1934,(R (R Z5825 u39 39) u103 103),Z1934,Z1934⟩,⟨(R (R Z2838 u103 103) u120 120),Z6956,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3793⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),Z5467,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2247,Z6102,Z2247,Z2247⟩,⟨Z3041,(R Z7345 u28 28),Z3041,Z3041⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4468,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1344,Z5501,Z1344,Z1344⟩,⟨(R u45 Z2298 45),Z6204,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3080,(R Z7397 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R Z270 u8 8),(R Z5193 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1501 29),Z5607,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R Z6556 u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3309,(R (R Z7732 u28 28) u64 64),Z3309,Z3309⟩⟩,⟨⟨Z558,Z5282,Z558,Z558⟩,⟨(R Z1817 u103 103),Z5723,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6763 u64 64),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3614⟩,⟨⟨(R u24 Z1008 24),(R Z5388 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u56 Z2044 56),Z5958,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2973,Z7091,Z2973,Z2973⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4543,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5527,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R u109 Z2326 109),(R Z6290 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3097,Z7533,Z3097,Z3097⟩⟩,⟨⟨(R u72 Z329 72),Z5213,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1554 29),Z5638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6590,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,Z7776,Z3331,Z3331⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5311,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1833,(R (R Z5765 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u56 Z2748 56),(R (R Z6847 u64 64) u98 98),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3649⟩,⟨⟨Z1138,Z5420,Z1138,Z1138⟩,⟨(R u106 Z2174 106),Z6010,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2994,(R Z7205 u98 98),Z2994,Z2994⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4588,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1443,Z5553,Z1443,Z1443⟩,⟨(R u45 Z2383 45),(R Z6398 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),(R Z7556 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z406,Z5233,Z406,Z406⟩,⟨(R u93 Z1593 93),Z5671,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R Z6626 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,Z7825,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5339 u84 84),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1864,(R (R Z5795 u39 39) u103 103),Z1864,Z1864⟩,⟨(R Z2784 u120 120),(R Z6900 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3756⟩,⟨⟨(R u83 Z1192 83),Z5448,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2223,Z6068,Z2223,Z2223⟩,⟨Z3024,Z7266,Z3024,Z3024⟩,(R (R (R Z4281 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4640 u39 39) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1485 93),Z5584,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6526 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3245,(R Z7706 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5255,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5699,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z6666,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3491⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R Z5367 u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1943,(R (R Z5830 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7000 u64 64) u98 98),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3823⟩,⟨⟨(R u93 Z1281 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2259,(R Z6130 u98 98),Z2259,Z2259⟩,⟨Z3045,(R Z7351 u28 28),Z3045,Z3045⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4483 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1349,Z5508,Z1349,Z1349⟩,⟨(R u109 Z2314 109),Z6214,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3085,(R Z7515 u28 28),Z3085,Z3085⟩⟩,⟨⟨(R u72 Z285 72),(R Z5197 u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5612,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2497 49),(R (R Z6567 u64 64) u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3314 u120 120),(R (R Z7740 u64 64) u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5287 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,(R (R Z5729 u39 39) u103 103),Z1821,Z1821⟩,⟨(R (R Z2680 u84 84) u120 120),Z6798,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3618⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5394 u39 39) u84 84) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u72 Z2069 72),(R Z5986 u28 28),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2979,(R (R Z7127 u28 28) u64 64),Z2979,Z2979⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4552,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1388 83),Z5533,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u45 Z2332 45),(R Z6362 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3101,Z7539,Z3101,Z3101⟩⟩,⟨⟨Z340,Z5219,Z340,Z340⟩,⟨(R u29 Z1564 29),Z5644,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6602,Z2522,Z2522⟩,⟨Z3339,Z7797,Z3339,Z3339⟩⟩,⟨⟨Z724,(R Z5316 u84 84),Z724,Z724⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨Z2752,Z6851,Z2752,Z2752⟩,Z3675⟩,⟨⟨(R Z1143 u88 88),Z5431,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6022,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3005,(R Z7239 u28 28),Z3005,Z3005⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4600,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1462 u76 76),Z5558,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2395 45),(R Z6500 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3199,(R Z7566 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z440 65),Z5237,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5677,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2575,Z6634,Z2575,Z2575⟩,⟨Z3452,Z7844,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5346 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1868 u98 98),Z5806,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2796 56),(R Z6931 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3761⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z5455,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨Z3029,Z7285,Z3029,Z3029⟩,(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4648 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1489 93),Z5589,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2470 80),(R Z6534 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3260,(R Z7712 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5260 u39 39) u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1736 u42 42),Z5706,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6680,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3546⟩,⟨⟨(R u83 Z979 83),(R Z5372 u84 84),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1953,(R (R Z5837 u39 39) u103 103),Z1953,Z1953⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7021 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3842⟩,⟨⟨(R u93 Z1293 93),Z5479,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2269 106),Z6146,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3049,(R Z7356 u98 98),Z3049,Z3049⟩,Z4417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,Z5515,Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R Z6250 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3089,(R Z7522 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R Z298 u78 78),(R Z5203 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5622,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2505 49),Z6574,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,(R Z7748 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z574 12),Z5298,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R Z6832 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3633⟩,⟨⟨(R u93 Z1083 93),(R Z5405 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨Z2985,Z7156,Z2985,Z2985⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4559 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1396,Z5540,Z1396,Z1396⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6372,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7543,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z383 72),Z5223,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1568 29),Z5652,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6610,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,Z7804,Z3353,Z3353⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5321 u84 84),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1850,Z5782,Z1850,Z1850⟩,⟨Z2770,(R Z6862 u64 64),Z2770,Z2770⟩,Z3696⟩,⟨⟨(R Z1147 u88 88),Z5437,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6034,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3011,(R Z7244 u28 28),Z3011,Z3011⟩,Z4252⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4619,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u29 Z1468 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),(R Z6508 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3208,(R (R Z7691 u28 28) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z455,Z5242,Z455,Z455⟩,⟨(R u80 Z1648 80),(R (R Z5682 u39 39) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2586 49),Z6648,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3458⟩,⟨⟨Z906,(R Z5351 u84 84),Z906,Z906⟩,⟨(R u109 Z1906 109),Z5814,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6951,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3765⟩,⟨⟨(R u24 Z1212 24),Z5462,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2239,Z6090,Z2239,Z2239⟩,⟨Z3034,Z7312,Z3034,Z3034⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1493 93),Z5595,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2476 80),(R Z6540 u98 98),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3293,(R Z7719 u28 28),Z3293,Z3293⟩⟩,⟨⟨Z525,Z5271,Z525,Z525⟩,⟨(R Z1788 u39 39),Z5711,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2645 56),Z6690,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3566⟩,⟨⟨(R (R u83 (R Z983 u81 81) 83) u84 84),(R Z5377 u84 84),(R (R u83 (R Z983 u81 81) 83) u84 84),(R (R u83 (R Z983 u81 81) 83) u84 84)⟩,⟨(R Z1972 u98 98),Z5860,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2921 113),Z7054,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3854⟩,⟨⟨Z1327,(R (R Z5485 u39 39) u103 103),Z1327,Z1327⟩,⟨Z2274,Z6156,Z2274,Z2274⟩,⟨Z3054,(R Z7369 u64 64),Z3054,Z3054⟩,Z4435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4447,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1336,Z5497,Z1336,Z1336⟩,⟨Z2285,(R Z6194 u98 98),Z2285,Z2285⟩,⟨(R (R Z3077 u28 28) u64 64),Z7390,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z4727,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1498 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2481 80),(R Z6550 u98 98),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3302,(R (R Z7726 u28 28) u64 64),Z3302,Z3302⟩⟩,⟨⟨Z555,(R (R Z5277 u39 39) u103 103),Z555,Z555⟩,⟨(R Z1813 u103 103),Z5719,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,(R Z6712 u64 64),Z2662,Z2662⟩,Z3591⟩,⟨⟨(R u24 Z1001 24),(R Z5384 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2030,Z5872,Z2030,Z2030⟩,⟨Z2953,Z7087,Z2953,Z2953⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,Z5523,Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z6274,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3094,(R (R Z7530 u64 64) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5209,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1533 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,Z7769,Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5305,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1830,Z5752,Z1830,Z1830⟩,⟨Z2734,(R Z6840 u98 98),Z2734,Z2734⟩,Z3644⟩,⟨⟨(R u24 Z1111 24),(R Z5411 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2122 109),Z6004,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,(R Z7177 u28 28),Z2990,Z2990⟩,Z4199⟩⟩,⟨⟨⟨Z88,Z4583,Z88,Z88⟩,⟨(R u83 Z1406 83),Z5548,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6384,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7550,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5229,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6620,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3375,(R Z7814 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z776,(R Z5334 u84 84),Z776,Z776⟩,⟨Z1861,(R (R Z5791 u39 39) u103 103),Z1861,Z1861⟩,⟨(R Z2781 u120 120),(R Z6873 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3735⟩,⟨⟨Z1168,Z5443,Z1168,Z1168⟩,⟨Z2211,(R Z6060 u28 28),Z2211,Z2211⟩,⟨Z3020,(R Z7251 u98 98),Z3020,Z3020⟩,(R Z4276 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4631 u39 39) u103 103),Z141,Z141⟩,⟨(R u29 Z1477 29),Z5578,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2456 u64 64),(R Z6518 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3235 u64 64),(R Z7699 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z5249,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5695,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6658,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩,⟨⟨Z928,(R Z5361 u84 84),Z928,Z928⟩,⟨Z1936,(R (R Z5826 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u56 Z2843 56),Z6957,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3794⟩,⟨⟨Z1254,Z5468,Z1254,Z1254⟩,⟨(R u12 Z2249 12),Z6106,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,(R Z7346 u28 28),Z3042,Z3042⟩,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1345,Z5502,Z1345,Z1345⟩,⟨(R u45 Z2303 45),Z6206,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3082,(R (R Z7512 u28 28) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u72 Z276 72),(R Z5194 u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1502 29),Z5608,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z6558 u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3311 u120 120),(R Z7733 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z559 u76 76),Z5283,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6768 u28 28),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3615⟩,⟨⟨Z1042,(R Z5389 u84 84),Z1042,Z1042⟩,⟨(R u56 Z2047 56),Z5962,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u106 Z2975 106),Z7092,(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1383 u28 28),Z5529,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2328 109),(R Z6292 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,Z7534,Z3098,Z3098⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5214 u39 39) u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1555 29),Z5640,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6594,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,(R Z7781 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5312,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1834,(R (R Z5766 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u56 Z2749 56),Z6848,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3654⟩,⟨⟨Z1139,(R (R Z5423 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u106 Z2175 106),Z6012,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2999,Z7206,Z2999,Z2999⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4591 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1446,Z5554,Z1446,Z1446⟩,⟨(R u45 Z2385 45),(R Z6400 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z7559,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z408 1),Z5234,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z6628 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,(R Z7826 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5341 u84 84),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1865 u98 98),Z5802,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2785,Z6903,Z2785,Z2785⟩,Z3758⟩,⟨⟨(R u83 Z1193 83),Z5449,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2224,Z6070,Z2224,Z2224⟩,⟨Z3025,(R Z7271 u64 64),Z3025,Z3025⟩,(R (R (R Z4284 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4643 u39 39) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1486 93),Z5585,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6528 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3246,(R Z7707 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z512,Z5256,Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6672 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3495⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z5368 u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1945,(R (R Z5831 u39 39) u103 103),Z1945,Z1945⟩,⟨(R u56 Z2852 56),(R Z7008 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3827⟩,⟨⟨(R u93 Z1286 93),Z5475,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2260 12),Z6134,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3046,(R (R Z7352 u28 28) u64 64),Z3046,Z3046⟩,(R (R Z4392 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4507,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1350,Z5510,Z1350,Z1350⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3086,(R Z7516 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R u72 Z286 72),(R Z5198 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1507 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),(R (R Z6568 u64 64) u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3315 u120 120),(R Z7741 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5289 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1822,(R (R Z5730 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6805 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3619⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2071 72),(R Z5988 u28 28),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u106 Z2982 106),(R (R Z7136 u64 64) u98 98),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1391 83),(R (R Z5534 u39 39) u103 103),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6366,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3102,Z7540,Z3102,Z3102⟩⟩,⟨⟨Z343,Z5220,Z343,Z343⟩,⟨(R u29 Z1565 29),Z5645,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6604,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,Z7799,Z3341,Z3341⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5317 u84 84),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1838,Z5778,Z1838,Z1838⟩,⟨Z2754,(R Z6855 u64 64),Z2754,Z2754⟩,Z3677⟩,⟨⟨(R Z1144 u88 88),Z5432,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2185 106),(R Z6026 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3006,(R Z7240 u28 28),Z3006,Z3006⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4604,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5560 u39 39) u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2398 45),(R Z6502 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3205,(R (R Z7688 u28 28) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z441 65),Z5238,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u80 Z1642 80),Z5678,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2576 49),Z6638,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,Z7846,Z3454,Z3454⟩⟩,⟨⟨Z883,(R Z5347 u84 84),Z883,Z883⟩,⟨Z1869,Z5808,Z1869,Z1869⟩,⟨Z2802,(R Z6948 u28 28),Z2802,Z2802⟩,Z3762⟩,⟨⟨(R u24 Z1206 24),(R (R Z5456 u39 39) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2236,Z6082,Z2236,Z2236⟩,⟨Z3030,(R Z7309 u28 28),Z3030,Z3030⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2471 80),(R Z6536 u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3261,(R Z7714 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u12 Z518 12),Z5263,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1737 u42 42),Z5707,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6682,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3547⟩,⟨⟨(R u83 Z980 83),(R Z5373 u84 84),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1960,Z5854,Z1960,Z1960⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7026 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3845⟩,⟨⟨(R Z1304 u81 81),Z5480,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u106 Z2270 106),Z6148,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3050,(R (R Z7361 u64 64) u98 98),Z3050,Z3050⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1356,Z5516,Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R Z6254 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3090,(R Z7523 u98 98),Z3090,Z3090⟩⟩,⟨⟨Z300,(R Z5205 u84 84),Z300,Z300⟩,⟨(R u93 Z1527 93),Z5623,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6576,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,(R (R Z7753 u64 64) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z580 12),Z5300,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1826,Z5742,Z1826,Z1826⟩,⟨(R u113 Z2719 113),(R Z6833 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3635⟩,⟨⟨(R Z1091 u81 81),(R Z5406 u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5996,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2986 106),(R Z7157 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4560 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z1400 83),Z5541,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6374,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7544,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5224,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1569 29),Z5654,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6612,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R Z7807 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z755 80),(R Z5322 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1851,Z5786,Z1851,Z1851⟩,⟨Z2777,Z6863,Z2777,Z2777⟩,Z3716⟩,⟨⟨Z1148,Z5438,Z1148,Z1148⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z3015,(R Z7246 u28 28),Z3015,Z3015⟩,(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1469 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),(R Z6510 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3209,(R (R Z7692 u28 28) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z459,Z5244,Z459,Z459⟩,⟨(R u80 Z1651 80),(R (R Z5684 u39 39) u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2587 49),(R Z6650 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3460⟩,⟨⟨Z907,(R Z5353 u84 84),Z907,Z907⟩,⟨(R u109 Z1917 109),Z5815,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u120 120),Z6952,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3771⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),Z5463,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2240,Z6092,Z2240,Z2240⟩,⟨Z3035,Z7314,Z3035,Z3035⟩,(R (R Z4337 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4691,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1494 93),Z5596,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2477 80),(R Z6542 u98 98),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3294,(R (R Z7722 u28 28) u64 64),Z3294,Z3294⟩⟩,⟨⟨Z531,Z5272,Z531,Z531⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u56 Z2646 56),Z6694,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3572⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u84 84),(R Z5379 u84 84),(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R u83 (R Z984 u81 81) 83) u84 84)⟩,⟨(R Z1973 u98 98),Z5861,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2939 113),(R Z7067 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3855⟩,⟨⟨(R Z1328 u28 28),(R (R Z5486 u39 39) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨Z3060,Z7371,Z3060,Z3060⟩,Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4463,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R Z2293 u76 76),Z6198,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7391 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z4731,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1499 93),Z5603,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2482,(R Z6552 u98 98),Z2482,Z2482⟩,⟨Z3303,(R (R Z7729 u28 28) u64 64),Z3303,Z3303⟩⟩,⟨⟨Z556,Z5279,Z556,Z556⟩,⟨(R Z1814 u103 103),Z5720,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2668,Z6746,Z2668,Z2668⟩,Z3596⟩,⟨⟨(R u24 Z1002 24),(R Z5385 u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨Z2959,Z7089,Z2959,Z2959⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4532,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R (R Z5524 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2324 109),Z6278,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3095,Z7531,Z3095,Z3095⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5210,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1535 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,Z7770,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5306,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1831,(R (R Z5753 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u56 Z2736 56),(R Z6841 u98 98),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3645⟩,⟨⟨Z1114,(R Z5417 u84 84),Z1114,Z1114⟩,⟨(R u106 Z2165 106),Z6006,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2991 106),(R Z7187 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4584,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z6386,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z7551 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5230,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1591 93),Z5666,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6622,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3382,Z7819,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5335 u84 84),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1862,(R (R Z5793 u39 39) u103 103),Z1862,Z1862⟩,⟨(R Z2782 u120 120),Z6876,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3739⟩,⟨⟨(R u83 Z1186 83),Z5445,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2212,(R Z6062 u98 98),Z2212,Z2212⟩,⟨Z3022,Z7257,Z3022,Z3022⟩,(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4632 u39 39) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5579,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2457 u16 16),(R Z6520 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3242,(R (R Z7704 u28 28) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u106 Z495 106),Z5252,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5696,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3488⟩,⟨⟨Z929,(R Z5364 u84 84),Z929,Z929⟩,⟨Z1937,(R (R Z5827 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6987 u28 28),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3799⟩,⟨⟨(R u29 Z1255 29),Z5471,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2251 12),Z6114,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,(R Z7347 u28 28),Z3043,Z3043⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4479,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1347,Z5506,Z1347,Z1347⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6208,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3083,(R Z7513 u28 28),Z3083,Z3083⟩⟩,⟨⟨(R u72 Z277 72),(R Z5195 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5609 u39 39) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2494 49),(R Z6562 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3312 u120 120),(R Z7734 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z560 u76 76),Z5284,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1819,(R (R Z5726 u39 39) u103 103),Z1819,Z1819⟩,⟨(R Z2678 u84 84),(R Z6778 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3616⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5966,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2976,Z7093,Z2976,Z2976⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5530,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2329,(R Z6358 u28 28),Z2329,Z2329⟩,⟨Z3099,Z7535,Z3099,Z3099⟩⟩,⟨⟨(R u72 Z332 72),Z5216,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1556 29),Z5641,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),(R Z6598 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,(R Z7786 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5314 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1835,(R (R Z5767 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u56 Z2750 56),Z6849,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3656⟩,⟨⟨Z1140,Z5428,Z1140,Z1140⟩,⟨(R u106 Z2178 106),Z6014,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3000,Z7207,Z3000,Z3000⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4592 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1452,Z5556,Z1452,Z1452⟩,⟨(R u45 Z2386 45),(R (R Z6494 u28 28) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,(R Z7560 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),Z5235,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1595 93),Z5674,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2555 113),Z6630,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3434,Z7833,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1866 u98 98),Z5804,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2786 u120 120),(R Z6906 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3759⟩,⟨⟨(R Z1198 u88 88),Z5452,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨Z3026,(R Z7277 u64 64),Z3026,Z3026⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4644 u39 39) u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1487 93),Z5586,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6530 u28 28) u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3258,(R Z7708 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z513 12),Z5257,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1734 u42 42),Z5701,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6674,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3496⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z5370 u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1946,(R (R Z5835 u39 39) u103 103),Z1946,Z1946⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7011,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3829⟩,⟨⟨(R u93 Z1287 93),Z5476,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2261 12),Z6138,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3047,(R Z7353 u98 98),Z3047,Z3047⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4511,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1353,Z5512,Z1353,Z1353⟩,⟨(R u109 Z2316 109),Z6226,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,(R Z7517 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u72 Z289 72),(R Z5199 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5619,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2502 49),Z6570,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3316 u120 120),(R Z7742 u98 98),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5290 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1823,(R (R Z5731 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2708 113),(R Z6830 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3620⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2074 72),(R Z5990 u98 98),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2983,Z7150,Z2983,Z2983⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4556,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z1394 83),Z5536,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u45 Z2337 45),Z6368,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3103,Z7541,Z3103,Z3103⟩⟩,⟨⟨(R Z352 u103 103),Z5221,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1566 29),Z5646,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z6606,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R Z7802 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5318 u84 84),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1839,Z5780,Z1839,Z1839⟩,⟨Z2768,Z6856,Z2768,Z2768⟩,Z3679⟩,⟨⟨(R Z1145 u88 88),Z5434,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6028 u64 64),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3007,(R Z7241 u28 28),Z3007,Z3007⟩,Z4248⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4612,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5561 u39 39) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2409 109),(R Z6504 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,(R (R Z7689 u28 28) u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5239 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u80 Z1644 80),Z5679,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2577 49),Z6640,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3455,(R Z7848 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z894,(R Z5349 u84 84),Z894,Z894⟩,⟨(R Z1870 u98 98),Z5809,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2828,(R Z6949 u98 98),Z2828,Z2828⟩,Z3763⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),Z5458,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨Z3031,(R Z7310 u98 98),Z3031,Z3031⟩,Z4323⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1491 93),Z5592,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,(R Z6538 u98 98),Z2473,Z2473⟩,⟨Z3263,(R (R Z7717 u28 28) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u12 Z519 12),Z5266,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1765,Z5708,Z1765,Z1765⟩,⟨Z2628,Z6684,Z2628,Z2628⟩,Z3559⟩,⟨⟨(R u83 Z981 83),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1966,Z5855,Z1966,Z1966⟩,⟨Z2893,Z7029,Z2893,Z2893⟩,Z3848⟩,⟨⟨Z1307,(R (R Z5482 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u106 Z2271 106),Z6150,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3051,Z7362,Z3051,Z3051⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4520,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1357,Z5519,Z1357,Z1357⟩,⟨(R u109 Z2320 109),Z6258,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,(R Z7524 u98 98),Z3091,Z3091⟩⟩,⟨⟨Z314,(R Z5206 u84 84),Z314,Z314⟩,⟨(R u93 Z1528 93),Z5624,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,(R (R Z7758 u64 64) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5301,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1827,Z5745,Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R Z6834 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3639⟩,⟨⟨Z1095,(R Z5407 u84 84),Z1095,Z1095⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5998,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2987,(R Z7162 u64 64),Z2987,Z2987⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4565,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1401 83),Z5542,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u109 Z2357 109),Z6378,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7545 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),Z5225,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1580 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6614,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,Z7808,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z757 80),(R Z5325 u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1852,Z5787,Z1852,Z1852⟩,⟨Z2778,Z6864,Z2778,Z2778⟩,Z3719⟩,⟨⟨(R u24 Z1151 24),Z5440,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2197,Z6046,Z2197,Z2197⟩,⟨Z3016,(R (R Z7247 u28 28) u64 64),Z3016,Z3016⟩,(R Z4257 u84 84)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R (R Z4625 u39 39) u103 103),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u29 Z1472 29),Z5574,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2424 109),(R Z6512 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,(R (R (R Z7696 u28 28) u64 64) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z5245,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1654 u88 88),(R (R Z5685 u39 39) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2589 49),(R Z6652 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3462⟩,⟨⟨Z908,(R Z5354 u84 84),Z908,Z908⟩,⟨(R Z1920 u103 103),Z5816,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6953,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3773⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z5464,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨Z3037,Z7316,Z3037,Z3037⟩,(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨Z244,Z4704,Z244,Z244⟩,⟨(R u93 Z1495 93),Z5597,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2478,(R Z6544 u98 98),Z2478,Z2478⟩,⟨Z3296,(R Z7723 u28 28),Z3296,Z3296⟩⟩,⟨⟨Z550,Z5274,Z550,Z550⟩,⟨(R Z1791 u39 39),Z5715,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2647 56),Z6696,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3574⟩,⟨⟨(R (R u83 (R Z985 u81 81) 83) u84 84),(R Z5380 u84 84),(R (R u83 (R Z985 u81 81) 83) u84 84),(R (R u83 (R Z985 u81 81) 83) u84 84)⟩,⟨Z1974,Z5862,Z1974,Z1974⟩,⟨Z2942,(R Z7084 u28 28),Z2942,Z2942⟩,Z3856⟩,⟨⟨(R Z1329 u28 28),(R (R Z5487 u39 39) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2279 106),(R Z6168 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3066,(R Z7376 u64 64),Z3066,Z3066⟩,(R (R Z4437 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31248 ok31248)
