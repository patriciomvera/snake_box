import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s42183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135805928259766) (lf 7305703363693911605260) (lf 57349)) (node (lf 15637880997) (lf 1080958479508570156) (lf 15637880997) (lf 15637880997)) (node (lf 97926090784102505085681668) (lf 1008900880974069804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321741) (lf 1130512367516958732) (lf 6510321741) (lf 6510321741))) (node (node (lf 73735) (lf 3522841) (lf 9076590799171296296980) (lf 73735)) (node (lf 97318524510351) (lf 107215269249088) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 819754093462863924) (lf 128107668906121) (lf 128107668906121)) (node (lf 1597603) (lf 1130538756467507222) (lf 1597603) (lf 1597603))) (node (node (lf 12013723795) (lf 3408201) (lf 1044949473765949476) (lf 12013723795)) (node (lf 134702859460757) (lf 1135023662652096579) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1135007169977630774) (lf 5839167571) (lf 5839167571)) (node (lf 15772246187) (lf 114362363895876) (lf 15772246187) (lf 15772246187))) (node (node (lf 12819095703) (lf 3375481) (lf 1071975470918910040) (lf 12819095703)) (node (lf 9224227824150015983770) (lf 954849988058923038) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804250415255) (lf 963886874261880910) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662171696) (lf 936831194992132104) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1062963870664851468) (lf 1335443)) (node (lf 11611234443) (lf 963865983540641827) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 810743595673223214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826911) (lf 1130493675953225742) (lf 1826911) (lf 1826911))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 8707908119275567382548) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 109964249645128) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 8265042163909842763828) (lf 1679437) (lf 1679437)) (node (lf 15638241445) (lf 1130500274633703462) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087049461892) (lf 3391829) (lf 936857585284857894) (lf 954862087049461892)) (node (lf 11437512780695877238806) (lf 6641602572536254922782) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327403610133) (lf 9298059838636526469184) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057873101) (lf 1062958374113345606) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1368227) (lf 3408255) (lf 1107999870696734788) (lf 1368227)) (node (lf 16980091061) (lf 7527055302971760164908) (lf 16980091061) (lf 16980091061)) (node (lf 5973401685) (lf 8855446079352376918102) (lf 5973401685) (lf 5973401685)) (node (lf 16175145169) (lf 1062950676256882696) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 11074084997) (lf 16175079617) (lf 7231916388498450808846) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 963869287243235380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 864786791201767470) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348696) (lf 1130531059349127182) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112161729912970) (lf 3211569) (lf 114361558548502) (lf 112161729912970)) (node (lf 16174686381) (lf 112163272900684) (lf 16174686381) (lf 16174686381)) (node (lf 114912724033677) (lf 8855392017465150701620) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798663) (lf 882802294390292528) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615985488007) (lf 3375457) (lf 7305793455477668479024) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 6715425577628246376478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 9298167925027583557696) (lf 134704738771141) (lf 134704738771141)) (node (lf 8855504637150434525356) (lf 1044953871208480856) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 125906229502117) (lf 900806791725080606) (lf 1071975472529522776) (lf 125906229502117)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 123709622509781) (lf 1130511267736879112) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007157) (lf 1107999866670202888) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 9076861011850404134926) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 1008913531129298998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 954858784151945262) (lf 110514274869385) (lf 110514274869385)) (node (lf 843843) (lf 1044920335634071572) (lf 843843) (lf 843843))) (node (node (lf 783713206178758790) (lf 3350935) (lf 828759099465662500) (lf 783713206178758790)) (node (lf 11363464594523139899412) (lf 117658683621454) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 61028197523471) (lf 7527172402059630149686) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161865) (lf 1107982275759226928) (lf 7584161865) (lf 7584161865))) (node (node (lf 153937533648916) (lf 3342697) (lf 8781623053369664536624) (lf 153937533648916)) (node (lf 1414164371881738282) (lf 7527136360068471586846) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 65426781003847) (lf 9298122893429356281928) (lf 65426781003847) (lf 65426781003847)) (node (lf 7449731119) (lf 5460866824533992112136) (lf 7449731119) (lf 7449731119))) (node (node (lf 127005875364007) (lf 878300894926897196) (lf 9076870059731589120088) (lf 127005875364007)) (node (lf 12953526449) (lf 9298023798844391161900) (lf 12953526449) (lf 12953526449)) (node (lf 1810643) (lf 1130538755527983112) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 8559955859918876213260) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1106053) (lf 1112522164304265398) (lf 8707655913298387664908) (lf 1106053)) (node (lf 15637815433) (lf 810743593928343587) (lf 15637815433) (lf 15637815433)) (node (lf 117111747322053) (lf 8855392013067104190508) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 1130522263121756172) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490004103) (lf 3473693) (lf 972878684514615316) (lf 13490004103)) (node (lf 131403384971407) (lf 963875884313002048) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 8855256909476329340980) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3391821) (lf 1107999868549251108) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1135024764781297750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 8265105215404137693238) (lf 14430150867) (lf 14430150867)) (node (lf 68726792478765) (lf 1044942876092203076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 8191210140077751713934) (lf 3539321) (lf 1108013064030961768) (lf 8191210140077751713934)) (node (lf 532541) (lf 7896161313535881281566) (lf 532541) (lf 532541)) (node (lf 135804653068487) (lf 1008923970718318670) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194349) (lf 828752500516749320) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 872488965) (lf 16980549821) (lf 8707836057283482812428) (lf 872488965)) (node (lf 15771984011) (lf 1008901980485607470) (lf 15771984011) (lf 15771984011)) (node (lf 47834057990151) (lf 8855247898978539700270) (lf 47834057990151) (lf 47834057990151)) (node (lf 6510338079) (lf 1130500273023090702) (lf 6510338079) (lf 6510338079))) (node (node (lf 5167489035) (lf 3211559) (lf 6493992586751244533782) (lf 5167489035)) (node (lf 7583703087) (lf 963880277192015939) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285601153092) (lf 7822338320538517733428) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845))) (node (node (lf 3691175955) (lf 3408215) (lf 8781623047872106397734) (lf 3691175955)) (node (lf 105015777091735) (lf 7822194193255813709854) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 8855355995265201438784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 130307900154029) (lf 1130537660177088582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10773132750418740527108) (lf 3539327) (lf 972891882009591878) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 5973401673) (lf 698134917183275016) (lf 5973401673) (lf 5973401673)) (node (lf 1990771) (lf 936856483759947784) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 138554573062336) (lf 972878684111962126) (lf 13221601413)) (node (lf 97318390292621) (lf 1008913530995081268) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 9298023799943902789678) (lf 57730333745223) (lf 57730333745223)) (node (lf 193520556802136) (lf 1130537656418992142) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 3154239499) (lf 3424565) (lf 936856484699471894) (lf 3154239499)) (node (lf 3691421747) (lf 963882483530252364) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 9298122882434240004148) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 114361021718576) (lf 16577798375) (lf 16577798375))) (node (node (lf 819742003734659206) (lf 3490145) (lf 936857585955946544) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 7896017198347805163550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 8265060189303468556360) (lf 121510330671253) (lf 121510330671253)) (node (lf 1957999) (lf 1130534362850115672) (lf 1957999) (lf 1957999))) (node (node (lf 56628540203047) (lf 86866653634590) (lf 1071984268622545000) (lf 56628540203047)) (node (lf 1581121) (lf 819749695416352812) (lf 1581121) (lf 1581121)) (node (lf 1008925627905638600) (lf 138002669043720) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 8389566565) (lf 8707908112678497615880) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 9597689991) (lf 3358987) (lf 6493992585651732906004) (lf 9597689991)) (node (lf 1433647) (lf 1135007172595253302) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 7896161322331974303790) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990885) (lf 1130538756333289492) (lf 1990885) (lf 1990885))) (node (node (lf 3288440841) (lf 3473729) (lf 7969786163542802956324) (lf 3288440841)) (node (lf 101716973740181) (lf 131952334995534) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879339913230) (lf 8265042165009354391606) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15638257865) (lf 138001998348358) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269907) (lf 3342701) (lf 114362364133444) (lf 1269907)) (node (lf 1548443) (lf 8855301933377975222302) (lf 1548443) (lf 1548443)) (node (lf 103367511432038939215151126) (lf 963882476215320652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 131957436268774) (lf 7969624018563054534664) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11208532105) (lf 918828892922937388) (lf 9076897092324469669996) (lf 11208532105)) (node (lf 1597507) (lf 7896107278036934131756) (lf 1597507) (lf 1597507)) (node (lf 1827027) (lf 1130484879725854732) (lf 1827027) (lf 1827027)) (node (lf 1135041812513849524) (lf 828744804203675660) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 1597573) (lf 7852597337) (lf 1044936278015803404) (lf 1597573)) (node (lf 1044931881714614408) (lf 864786790463569966) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 9298122878036193493036) (lf 117111478853765) (lf 117111478853765)) (node (lf 1024093) (lf 1130533258238197772) (lf 1024093) (lf 1024093))) (node (node (lf 1006739467) (lf 3408159) (lf 1107986673335975956) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 1008911876090257472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 864790089736650804) (lf 5302231115) (lf 5302231115)) (node (lf 7315693637) (lf 138002669273124) (lf 7315693637) (lf 7315693637))) (node (node (lf 696341) (lf 3359055) (lf 9076861023945032040484) (lf 696341)) (node (lf 1499191) (lf 1080987068958376032) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 9298167919530025418806) (lf 14430134419) (lf 14430134419)) (node (lf 62129722466349) (lf 1130534361507938372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 15033958558) (lf 3391869) (lf 936857587298123844) (lf 15033958558)) (node (lf 8389107765) (lf 8855401012569777553438) (lf 8389107765) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 1135030259721961550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194321) (lf 936839991085285384) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1409392645) (lf 210014640652382) (lf 828743704826249230) (lf 1409392645)) (node (lf 59926672416811) (lf 1080971124630487086) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217821735768159698950) (lf 7527091332868290822190) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 778319) (lf 1130511268139532302) (lf 778319) (lf 778319))) (node (node (lf 630797) (lf 3326247) (lf 9076536757075279380502) (lf 630797)) (node (lf 11216124835161333678124) (lf 1008916280780783688) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724082885) (lf 9298077846437966217268) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892455) (lf 1062940781927301158) (lf 1892455) (lf 1892455))) (node (node (lf 5838659591) (lf 3539287) (lf 882806693846089776) (lf 5838659591)) (node (lf 135802102669463) (lf 9297933719155262193694) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 1080969471202017344) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104396091565) (lf 127557308735592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88255274414894044026257412) (lf 878296495940796446) (lf 1098992671576195142) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 7084360466799689891884) (lf 4228309039) (lf 4228309039)) (node (lf 6510288981) (lf 738675560167014408) (lf 6510288981) (lf 6510288981)) (node (lf 13651122103080490516530) (lf 936857583271591944) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7969876223440722624526) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 864791194952532022) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166948361) (lf 8855337970971087274030) (lf 48933166948361) (lf 48933166948361)) (node (lf 1843423) (lf 792718756500865044) (lf 1843423) (lf 1843423))) (node (node (lf 43433863667727) (lf 3408183) (lf 1062963871335940118) (lf 43433863667727)) (node (lf 12148170899) (lf 1080976068271767619) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 7379562420672666271798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911047) (lf 1044931880975925296) (lf 16040911047) (lf 16040911047))) (node (node (lf 963870386419851398) (lf 3195235) (lf 972891880533196848) (lf 963870386419851398)) (node (lf 12953526453) (lf 7379517371482252951582) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834406036) (lf 1008916274136858696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856897071) (lf 1071986464089030764) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10847144912192639614982) (lf 1008913529518686238) (lf 1108015264664830060) (lf 10847144912192639614982)) (node (lf 1441187619047702576) (lf 8855256905078282829868) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (node (lf 7852433461) (lf 936826797213990924) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10134610055) (lf 3457297) (lf 828753600833699860) (lf 10134610055)) (node (lf 61026184060943) (lf 900825483422752832) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 8265105211006091182126) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990887) (lf 882790749182656534) (lf 1990887) (lf 1990887))) (node (node (lf 149536802717704) (lf 3178821) (lf 9076590807967389319204) (lf 149536802717704)) (node (lf 134702322573461) (lf 138551552344142) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353741) (lf 7896125297933001785398) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145161) (lf 138004280049768) (lf 16175145161) (lf 16175145161))) (node (node (lf 156136825651220) (lf 3408241) (lf 1107994372333289542) (lf 156136825651220)) (node (lf 1564827) (lf 7896107270340352737310) (lf 1564827) (lf 1564827)) (node (lf 119311441748167) (lf 8855392030659290234956) (lf 119311441748167) (lf 119311441748167)) (node (lf 131957436235950) (lf 6493920521460625080328) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 15637815463) (lf 954857689941966892) (lf 15637815463) (lf 15637815463)) (node (lf 680003) (lf 918828887218683948) (lf 680003) (lf 680003)) (node (lf 1728715) (lf 747682759690207244) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 828752500785184780) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597575) (lf 2056435) (lf 936856484028383244) (lf 1597575)) (node (lf 1400875) (lf 918841538044854318) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 6715425586424339398702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 1130538755796418572) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3522847) (lf 1044949472692207636) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1135012667535679552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 6778560549) (lf 1130534359360454692) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283269) (lf 3539279) (lf 7969786164642314584102) (lf 117110136283269)) (node (lf 65424633159703) (lf 1135039058432458864) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 7822320312737077985344) (lf 64327135158341) (lf 64327135158341)) (node (lf 110016824881924623630630988) (lf 138002669551686) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 319523) (lf 3506557) (lf 1044949475913433156) (lf 319523)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 9076798001593970114710) (lf 9298122900026426048596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856721) (lf 7969786148149640167432) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630683653) (lf 1720439936224313406) (lf 6493992582353198022670) (lf 4630683653)) (node (lf 59926672416781) (lf 918841538447507508) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 8264961095818015064110) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321375) (lf 138002669092878) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552835717) (lf 3359023) (lf 936845489583030294) (lf 112711552835717)) (node (lf 12953460911) (lf 1135017065582231619) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 1080962874132250676) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546408279781031942) (lf 3473755) (lf 1044936280431722544) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 7822203200455068467230) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 8855392024062220468288) (lf 117112149942421) (lf 117112149942421)) (node (lf 130307497500845) (lf 130855843618926) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12148056197) (lf 810734798842003486) (lf 9076770970644182138950) (lf 12148056197)) (node (lf 516143) (lf 7822230229749414133804) (lf 516143) (lf 516143)) (node (lf 6510288969) (lf 1130500272620437512) (lf 6510288969) (lf 6510288969)) (node (lf 16577880275) (lf 1044949471886901256) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 1062963870799069198) (lf 2617319431)) (node (lf 130304812884133) (lf 100066497511478) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532535098123517960) (lf 7896125293534955274286) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15101272273) (lf 891797948303196180) (lf 15101272273) (lf 15101272273))) (node (node (lf 86871016292486) (lf 3391803) (lf 8707908120375079010326) (lf 86871016292486)) (node (lf 16308920467) (lf 116553870327843) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 7896071254737473241142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15503777959) (lf 1071953478740197424) (lf 15503777959) (lf 15503777959))) (node (node (lf 5972877321) (lf 3342691) (lf 1098992670099800112) (lf 5972877321)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 8265096218100487585864) (lf 1761367) (lf 1761367)) (node (lf 7449960527) (lf 1108015261108060268) (lf 7449960527) (lf 7449960527))) (node (node (lf 15503581351) (lf 783720896249823267) (lf 9003056061838852423768) (lf 15503581351)) (node (lf 12953575601) (lf 864785691690139692) (lf 12953575601) (lf 12953575601)) (node (lf 778315) (lf 1130534357481406472) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 828743704692031500) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13355901063) (lf 3375385) (lf 8560081965106489327636) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 918841539252813888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 9298167915131978907694) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315))) (node (node (lf 5570224147) (lf 3162439) (lf 936857585150640164) (lf 5570224147)) (node (lf 101716973625493) (lf 1080980466318344227) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430988) (lf 954863182198456374) (lf 131956429430988) (lf 131956429430988)) (node (lf 15906726091) (lf 138005085356148) (lf 15906726091) (lf 15906726091))) (node (node (lf 1288063580368977934) (lf 3539313) (lf 130855843856494) (lf 1288063580368977934)) (node (lf 2056371) (lf 7822338308443889827870) (lf 2056371) (lf 2056371)) (node (lf 135804653084887) (lf 9298122895628379537484) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129856946225) (lf 6124994647185017716744) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416589989) (lf 1008900880973791267) (lf 12416589989) (lf 12416589989)) (node (lf 1728707) (lf 8855355984270085161004) (lf 1728707) (lf 1728707)) (node (lf 1663131) (lf 101165472776204) (lf 1663131) (lf 1663131)) (node (lf 7986667575) (lf 9076536751577721241612) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 155653) (lf 135805928128694) (lf 936845488911941644) (lf 155653)) (node (lf 15637717129) (lf 1080971124496269356) (lf 15637717129) (lf 15637717129)) (node (lf 97926681079912863791333380) (lf 1080958476085739564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389402717) (lf 114359612309516) (lf 8389402717) (lf 8389402717))) (node (node (lf 4899020807) (lf 3375389) (lf 882806691967041556) (lf 4899020807)) (node (lf 131403519221903) (lf 954868685058244672) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 7822239241346715402292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 792723704772952100) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161207443) (lf 3457353) (lf 1062963872275464228) (lf 14161207443)) (node (lf 134702322458773) (lf 1135023667417153620) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933395) (lf 8265096208204882935862) (lf 5704933395) (lf 5704933395)) (node (lf 9224444023324234301610) (lf 138002669535300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14966579351) (lf 3408249) (lf 1098997068683182168) (lf 14966579351)) (node (lf 1548349) (lf 963857187447881758) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 1008922871206674510) (lf 135804116164807) (lf 135804116164807)) (node (lf 1657386792662138928) (lf 7969669054559328321544) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1597587) (lf 14020088509751603462204) (lf 1071971069919608844) (lf 1597587)) (node (lf 15772000427) (lf 963865988708352046) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 7822230230848925761582) (lf 1630279) (lf 1630279)) (node (lf 6510338135) (lf 747682759824424974) (lf 6510338135) (lf 6510338135))) (node (node (lf 1155085) (lf 3309861) (lf 9003056024455457079316) (lf 1155085)) (node (lf 62125695688749) (lf 954873077803057219) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551710789) (lf 8855337974269622157364) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443613413) (lf 138001058676774) (lf 16443613413) (lf 16443613413))) (node (node (lf 116560313360516) (lf 3424597) (lf 7969885243834116915238) (lf 116560313360516)) (node (lf 11437512784544503480342) (lf 6715389548831227346974) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51132995510293) (lf 918839882334961728) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057873069) (lf 1130533262130511942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1400995) (lf 3441023) (lf 8560262135479863541828) (lf 1400995)) (node (lf 16980091053) (lf 783720898397323308) (lf 16980091053) (lf 16980091053)) (node (lf 6510288983) (lf 9298167937122211463254) (lf 6510288983) (lf 6510288983)) (node (lf 16175145137) (lf 1071957875511640072) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 13221568645) (lf 16913400032) (lf 936845489046159374) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 1008905279020367907) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 7822284274044454305838) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457348696) (lf 1062934733740933134) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891447050372) (lf 3244337) (lf 972878684648833046) (lf 918828891447050372)) (node (lf 132504104607917) (lf 954875284275494988) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301325) (lf 9298113875234985246772) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798631) (lf 1130511270421233712) (lf 7986798631) (lf 7986798631))) (node (node (lf 118208171532423) (lf 3408225) (lf 936856486444302384) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 7379508364282998194206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 9298239982621621616704) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298240007368015970476) (lf 1130531064315183192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 125906229436549) (lf 918821190502998046) (lf 1098997070293794904) (lf 125906229436549)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 119311441764553) (lf 891797947497889800) (lf 119311441764553) (lf 119311441764553)) (node (lf 8389566579) (lf 8560262102494514708488) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 6493929535256949604372) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 1080963977066709046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013063) (lf 963865983540903982) (lf 119311039013063) (lf 119311039013063)) (node (lf 106994141370981130044981282) (lf 1062934734143586324) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739465) (lf 3375425) (lf 7231916400593078714404) (lf 1006739465)) (node (lf 11363716799950764785684) (lf 117653516173379) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12322920488879339946054) (lf 900819986267308086) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13282160193960349040712) (lf 1130538758212337712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 153937533648904) (lf 3178861) (lf 9076770958549554233392) (lf 153937533648904)) (node (lf 1564861) (lf 864777995108745246) (lf 1564861) (lf 1564861)) (node (lf 65426780905495) (lf 8855446071655795523656) (lf 65426780905495) (lf 65426780905495)) (node (lf 110620845065368920025317422) (lf 5534653800828964536328) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8486322024707295297670) (lf 819749701120606252) (lf 9003074085033454960744) (lf 8486322024707295297670)) (node (lf 12953526449) (lf 7527172396562072010796) (lf 12953526449) (lf 12953526449)) (node (lf 1810635) (lf 698136016963354636) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 9002677717688710758412) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1138821) (lf 7986913385) (lf 9002803818478277361676) (lf 1138821)) (node (lf 15637880969) (lf 878300895061114926) (lf 15637880969) (lf 15637880969)) (node (lf 125907840344261) (lf 9298113870836938735660) (lf 125907840344261) (lf 125907840344261)) (node (lf 761941) (lf 1044920335097200652) (lf 761941) (lf 761941))) (node (node (lf 13490004101) (lf 3490077) (lf 1062950677062189076) (lf 13490004101)) (node (lf 105015105872015) (lf 963875879145463872) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769480) (lf 9297978767246163886132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258181) (lf 891802896575283236) (lf 7047258181) (lf 7047258181))) (node (node (lf 172051) (lf 3457357) (lf 8707836070477622345764) (lf 172051)) (node (lf 9002839869819446395028) (lf 1135024762163740739) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 8855401025763917086774) (lf 16309199059) (lf 16309199059)) (node (lf 62129722662957) (lf 1062957274601717828) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 15101075615) (lf 3187075) (lf 1108015263054217324) (lf 15101075615)) (node (lf 8389140541) (lf 8265096195010743402526) (lf 8389140541) (lf 8389140541)) (node (lf 122609976533143) (lf 1080981565829988430) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107217) (lf 936838891573641224) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1409359877) (lf 16980484317) (lf 9076770938758344933388) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1008913530592428078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98530627489893313900199942) (lf 9297969756748374245422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376054863) (lf 101165472792590) (lf 6376054863) (lf 6376054863))) (node (node (lf 3020005387) (lf 3227943) (lf 7305649325995941199894) (lf 3020005387)) (node (lf 4362477613) (lf 963880284506996808) (lf 4362477613) (lf 4362477613)) (node (lf 12249052438445024641036) (lf 7896125296833490157620) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443547813) (lf 114360350629926) (lf 16443547813) (lf 16443547813))) (node (node (lf 5838659603) (lf 3424599) (lf 9076770953051996094502) (lf 5838659603)) (node (lf 135802505339063) (lf 7895981169550786134046) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 9298077853035035983936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057823949) (lf 1130538759688732742) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10773348927599370608674) (lf 112163272884259) (lf 1044949476047650886) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 8855220876281263800364) (lf 4362592303) (lf 4362592303)) (node (lf 729175) (lf 698136016694919176) (lf 729175) (lf 729175)) (node (lf 7986913395) (lf 7969876220142187741192) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 16107962560) (lf 1071957875914293262) (lf 11074183301)) (node (lf 95119232770189) (lf 1080962874132160564) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 900815588220796974) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321433) (lf 1130538755930636302) (lf 15101321433) (lf 15101321433))) (node (node (lf 3154370575) (lf 3506485) (lf 936857584211116054) (lf 3154370575)) (node (lf 3557187603) (lf 1008918477656555596) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 8855446060660679245876) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 138002669371440) (lf 15638257863) (lf 15638257863))) (node (node (lf 963857191810515078) (lf 3514795) (lf 7969885249331675054128) (lf 963857191810515078)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470204565) (lf 9298077857433082495048) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211051) (lf 1130538760896692312) (lf 7584211051) (lf 7584211051))) (node (node (lf 10846928735012479320070) (lf 107212987547678) (lf 1099005866386817128) (lf 10846928735012479320070)) (node (lf 1441187619047702576) (lf 7822239236948668891180) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123159866687700) (lf 972862740790706184) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389566549) (lf 9003074032256896827400) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10134560903) (lf 3490059) (lf 828752501322055700) (lf 10134560903)) (node (lf 26941189349415) (lf 1135007169977540662) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502125705) (lf 8265096203806836424750) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876163) (lf 792718756635082774) (lf 1876163) (lf 1876163))) (node (node (lf 1225005487863463944) (lf 3506497) (lf 8560081973902582349860) (lf 1225005487863463944)) (node (lf 134702591025331) (lf 131948912164931) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364644899552838074382) (lf 8855337975369133785142) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789388489) (lf 13960151195) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1269899) (lf 3244399) (lf 972885284000301124) (lf 1269899)) (node (lf 2056381) (lf 7527172388865490616350) (lf 2056381) (lf 2056381)) (node (lf 103367511405016791359471638) (lf 1008918473160114252) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1080995317913796782) (lf 8707493781512778776584) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15637733541) (lf 918841537910636588) (lf 15637733541) (lf 15637733541)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 1827019) (lf 698140415009931276) (lf 1827019) (lf 1827019)) (node (lf 1103514964915290292) (lf 936831195260567564) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1138823) (lf 206716105818200) (lf 1062950676525318156) (lf 1138823)) (node (lf 1044936279761125512) (lf 900815593925050414) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125907571875973) (lf 8855446056262632734764) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305045) (lf 1071941932861472780) (lf 15101305045) (lf 15101305045))) (node (node (lf 9814001136676590682123) (lf 3440927) (lf 936856484565254164) (lf 9814001136676590682123)) (node (lf 8781505959783715651750) (lf 1080969474624847936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 7822284277342989189172) (lf 7181279307) (lf 7181279307)) (node (lf 7315693605) (lf 1062939682415673380) (lf 7315693605) (lf 7315693605))) (node (node (lf 5704687637) (lf 3408207) (lf 828759099599880230) (lf 5704687637)) (node (lf 30239992635415) (lf 1135030262339436640) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 9298239977124063477814) (lf 16309182611) (lf 16309182611)) (node (lf 68726792429645) (lf 1130537660042870852) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 15033958558) (lf 3416479) (lf 7969885260326791331908) (lf 15033958558)) (node (lf 499757) (lf 9298122870339612098590) (lf 499757) (lf 499757)) (node (lf 9076798002144061571222) (lf 1135039055815114830) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194289) (lf 8707610875103090622472) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 2483134469) (lf 210014640652350) (lf 936830095883141134) (lf 2483134469)) (node (lf 24741897609229) (lf 1135002774548742190) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 819750794927980590) (lf 127008023060679) (lf 127008023060679)) (node (lf 6375989279) (lf 891797947900542990) (lf 6375989279) (lf 6375989279))) (node (node (lf 5167751181) (lf 3375405) (lf 7305658333195195957270) (lf 5167751181)) (node (lf 11879702701) (lf 1080973869248479299) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323595) (lf 954862082686828596) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944167) (lf 1130533259983028262) (lf 7449944167) (lf 7449944167))) (node (node (lf 5838921751) (lf 3359067) (lf 891813893100847152) (lf 5838921751)) (node (lf 100617327796375) (lf 6641611579735509680158) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771155) (lf 1135012667535769664) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057627309) (lf 138004280246376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12148121765) (lf 783715955963707422) (lf 1107999870830952518) (lf 12148121765)) (node (lf 4228309023) (lf 7379508371979579588652) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 747682759421771784) (lf 5973385289) (lf 5973385289)) (node (lf 16577896691) (lf 7969885227341442498568) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1105927) (lf 3195139) (lf 936857583674245134) (lf 1105927)) (node (lf 103915728511117) (lf 864791188510081078) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 9298059828740921819182) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101305049) (lf 1130500273425743892) (lf 15101305049) (lf 15101305049))) (node (node (lf 96217938911371) (lf 3424567) (lf 1071971070590697494) (lf 96217938911371)) (node (lf 16308936883) (lf 1135019267223158860) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 7527136373262611120182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911015) (lf 1130531061630828592) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026205551422750854) (lf 3228003) (lf 1044949474571255856) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 7527091324072197799966) (lf 105565532897460) (lf 105565532897460)) (node (lf 9002984002601856041108) (lf 1080973869248528456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211023) (lf 1130534364192292972) (lf 7584211023) (lf 7584211023))) (node (node (lf 88859811120685952352403462) (lf 1080950779504255006) (lf 1108019662711341172) (lf 88859811120685952352403462)) (node (lf 175926223028272) (lf 9297978762848117375020) (lf 175926223028272) (lf 175926223028272)) (node (lf 761939) (lf 1062934733338279944) (lf 761939) (lf 761939)) (node (lf 68727329169461) (lf 7969633027961332547596) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 828759098391920660) (lf 11208351879)) (node (lf 61026049810471) (lf 918839882200645667) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 8855401021365870575662) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 1130512368188047382) (lf 1892547) (lf 1892547))) (node (node (lf 149536802701320) (lf 3195205) (lf 114361558663204) (lf 149536802701320)) (node (lf 103916265447589) (lf 963886874261880899) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353737) (lf 8265060179407863906358) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080992019110461640) (lf 129754721378412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 156136825651212) (lf 3457393) (lf 118761215950936) (lf 156136825651212)) (node (lf 2056383) (lf 8265042151815214858270) (lf 2056383) (lf 2056383)) (node (lf 135804250415315) (lf 9298113888429124780108) (lf 135804250415315) (lf 135804250415315)) (node (lf 131407344877742) (lf 828743704423596040) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416508041) (lf 954870334929666092) (lf 12416508041) (lf 12416508041)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 2056403) (lf 1130494775330652172) (lf 2056403) (lf 2056403)) (node (lf 974935) (lf 936838891842076684) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1204363) (lf 2056427) (lf 936857583540027404) (lf 1204363)) (node (lf 3154485291) (lf 95668451000366) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7084360467899201519662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353237) (lf 698139315632504846) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3178789) (lf 1071971070456479764) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 918844288233209928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 900818886755680308) (lf 13758980235) (lf 13758980235)) (node (lf 15906709733) (lf 1130537657895387172) (lf 15906709733) (lf 15906709733))) (node (node (lf 98966046916740) (lf 3162451) (lf 114361558679590) (lf 98966046916740)) (node (lf 11437260579116744491030) (lf 1135039055815114819) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 46734814781461) (lf 7896107289032050409536) (lf 46734814781461) (lf 46734814781461)) (node (lf 110016824881924623630630956) (lf 972886381565771846) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 352291) (lf 3539325) (lf 1062963874422947908) (lf 352291)) (node (lf 12953559213) (lf 6715398563727063498796) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 16175177937) (lf 882806691161735176) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 4630814725) (lf 16980517089) (lf 936838891976294414) (lf 4630814725)) (node (lf 33538124849165) (lf 107214463942708) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 9297978763947629002798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 14967038111) (lf 972862741193359374) (lf 14967038111) (lf 14967038111))) (node (node (lf 94567463469188) (lf 3408175) (lf 7969786155846221561878) (lf 94567463469188)) (node (lf 16174686383) (lf 1135017070347386952) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871693) (lf 1135006070466002996) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986864231) (lf 1130538757541249062) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615985488019) (lf 3490139) (lf 1062950678941237296) (lf 100615985488019)) (node (lf 135802505322663) (lf 7895990176750040891422) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 9298113881832055013440) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104127393965) (lf 138004682899566) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15369412773) (lf 864777994370547742) (lf 9076861042636729712710) (lf 15369412773)) (node (lf 516127) (lf 7896017206044386557996) (lf 516127) (lf 516127)) (node (lf 6510288969) (lf 101165472743432) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 1062963870396416008) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1071971070053826574) (lf 4764803079)) (node (lf 130303739076749) (lf 107214598160438) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 8265060175009817395246) (lf 114912455614661) (lf 114912455614661)) (node (lf 15101272273) (lf 1130512368053829652) (lf 15101272273) (lf 15101272273))) (node (node (lf 95667109314694) (lf 3473723) (lf 9076861016248450646038) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 116559171977294) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 8265006136212335362102) (lf 61028197556295) (lf 61028197556295)) (node (lf 9076870068535266164902) (lf 1130534360165761072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5972860937) (lf 3178857) (lf 1107999869354557488) (lf 5972860937)) (node (lf 516147) (lf 8855256897381701435422) (lf 516147) (lf 516147)) (node (lf 65426915254343) (lf 8855392028460266979400) (lf 65426915254343) (lf 65426915254343)) (node (lf 7449960495) (lf 1130538762238869612) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282290311) (lf 783720904101576748) (lf 9076843038133824847960) (lf 12282290311)) (node (lf 1581247) (lf 7822284272944942678060) (lf 1581247) (lf 1581247)) (node (lf 680011) (lf 1098963530357309448) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 7231790286609372577804) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 8707655917696434176020) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 105558351282211) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107668971721) (lf 9298239972726016966702) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 3211591) (lf 7969885242734605287460) (lf 10134659219)) (node (lf 134702591025317) (lf 1080980466318344259) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430984) (lf 963870381587415094) (lf 131956429430984) (lf 131956429430984)) (node (lf 15906726059) (lf 138005219573878) (lf 15906726059) (lf 15906726059))) (node (node (lf 1288081174635470870) (lf 3391859) (lf 134154378739828) (lf 1288081174635470870)) (node (lf 1400987) (lf 7896125284738862252062) (lf 1400987) (lf 1400987)) (node (lf 122610110881943) (lf 8855446073854818779212) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856913457) (lf 6493929528659879837704) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879620745) (lf 1008900885470511148) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 9224371956932425629850) (lf 138001058463756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805995245751) (lf 6494001588452941152268) (lf 135805995245751) (lf 135805995245751)))))) (node (node (node (node (node (lf 548871) (lf 1112522164304265398) (lf 7969786150348663422988) (lf 548871)) (node (lf 12416589961) (lf 1135001675037114412) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115941660810297348) (lf 1135001672419491884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794717) (lf 138002669076492) (lf 794717) (lf 794717))) (node (node (lf 73733) (lf 3391773) (lf 891813891221798932) (lf 73733)) (node (lf 96218744414351) (lf 954868679756505152) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 7896026217641687826484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 1130500274499485732) (lf 1876069) (lf 1876069))) (node (node (lf 14161436819) (lf 3162443) (lf 1071971071530221604) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 1008923970718318659) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151123) (lf 8855392018564662329398) (lf 5839151123) (lf 5839151123)) (node (lf 1941613) (lf 972885282054144068) (lf 1941613) (lf 1941613))) (node (node (lf 12819095695) (lf 3424633) (lf 1108004267937939544) (lf 12819095695)) (node (lf 4362575925) (lf 1008893184392675358) (lf 4362575925) (lf 4362575925)) (node (lf 118211661586583) (lf 1080980466318344270) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792527921200) (lf 8707538817509052563464) (lf 1657386792527921200) (lf 1657386792527921200)))) (node (node (node (lf 7158066364012550996100) (lf 16980549869) (lf 1098992667683880972) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1008901980485435427) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 7896017207143898185774) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338127) (lf 1130494775464869902) (lf 6510338127) (lf 6510338127))) (node (node (lf 106507) (lf 3326245) (lf 9076861015148939018260) (lf 106507)) (node (lf 4362477615) (lf 954873085252239432) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 9298059832039456702516) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3539285) (lf 972891879862108198) (lf 1237015)) (node (lf 101717107957911) (lf 7379472335485979164702) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 7822338327135587500096) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639757) (lf 1071965573368102982) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1466531) (lf 3473791) (lf 8707908145663846449220) (lf 1466531)) (node (lf 1135012671898681516) (lf 7822203208151649861676) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510288983) (lf 9298239994716249522262) (lf 6510288983) (lf 6510288983)) (node (lf 16174948529) (lf 1107986672530669576) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 10000375941) (lf 16913400000) (lf 7969786151448175050766) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 1008905283517022260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259987013) (lf 7896071250339426730030) (lf 57729259987013) (lf 57729259987013)) (node (lf 193520556818524) (lf 1071941932995690510) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112161729912964) (lf 3375413) (lf 1062950677196406806) (lf 112161729912964)) (node (lf 1080969475564880044) (lf 963882481382768716) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 891809493645049904) (lf 6912794663) (lf 6912794663))) (node (node (lf 118209782210711) (lf 3440993) (lf 7969876242132420296752) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 7527082316872943042590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 918844280381472840) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298226494919463764140) (lf 1062968269717995608) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8412526040113556504708) (lf 918841536971112478) (lf 1108004269548552280) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 7379517379178834346028) (lf 12819292319) (lf 12819292319)) (node (lf 123709622509769) (lf 1130512367248523272) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852679253) (lf 8707836055084459556872) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 828744804740546580) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 1080963973643788342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 1008901980485697582) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892581) (lf 1071941933398343700) (lf 1892581) (lf 1892581))) (node (node (lf 3288457229) (lf 3408193) (lf 7305703376888051138596) (lf 3288457229)) (node (lf 11363716799950764670996) (lf 123156241842254) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12322848423038629232654) (lf 7822320307239519846454) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132506789404873) (lf 107764488822852) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 153937533632520) (lf 3244397) (lf 9003074054247129382960) (lf 153937533632520)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151174) (lf 9298167929425630068808) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090799) (lf 828739306377019400) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879637157) (lf 864785697394393132) (lf 9076861061328427384936) (lf 11879637157)) (node (lf 1581241) (lf 900814488709169196) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 1130481581190922252) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980628) (lf 9076464693983683182604) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 1204357) (lf 7986913369) (lf 9076590794773249785868) (lf 1204357)) (node (lf 828759099600830600) (lf 878301994572759086) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342661) (lf 8265105209906579554348) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933))) (node (node (lf 109960357789828) (lf 3522845) (lf 1071957876316946452) (lf 109960357789828)) (node (lf 131403384938639) (lf 963877535526600768) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 7379562419573154644020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258149) (lf 1130512369127571492) (lf 7047258149) (lf 7047258149))) (node (node (lf 172037) (lf 3490125) (lf 9076770951952484466724) (lf 172037)) (node (lf 9002857884217955877012) (lf 1080987066810892384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9298122883533751631926) (lf 14295916691) (lf 14295916691)) (node (lf 68727060930637) (lf 1130533261996294212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1573022) (lf 3219847) (lf 1108016362565845102) (lf 1573022)) (node (lf 4094074925) (lf 8855392005370522796062) (lf 4094074925) (lf 4094074925)) (node (lf 135804116066455) (lf 1135024762163740750) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194345) (lf 8707601867903835865096) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2483101701) (lf 16980484285) (lf 8707908114877520871436) (lf 2483101701)) (node (lf 1417261) (lf 1080959579020197934) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 7084369475098456277038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778327) (lf 138001058480142) (lf 778327) (lf 778327))) (node (node (lf 106501) (lf 3260711) (lf 936838892513165334) (lf 106501)) (node (lf 7583703085) (lf 1008916278633300040) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285601153036) (lf 8265060178308352278580) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15369543845) (lf 138002669289510) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691241495) (lf 3473751) (lf 8707908129171172032550) (lf 3691241495)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 954868679756595264) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057823917) (lf 118761215713368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10773348923200854310916) (lf 774708756708950046) (lf 1062963874557165638) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 9297942734051098345516) (lf 4362592287) (lf 4362592287)) (node (lf 53332287332425) (lf 698139315229851656) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852679251) (lf 8560172030501967134728) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 13221666949) (lf 138554573062336) (lf 1107986672933322766) (lf 13221666949)) (node (lf 130303739125925) (lf 1080971125033140276) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 7896107279136445759534) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321425) (lf 747682760227078164) (lf 15101321425) (lf 15101321425))) (node (node (lf 5301854223) (lf 3522869) (lf 972891878788366358) (lf 5301854223)) (node (lf 7717953587) (lf 1008918473160097859) (lf 7717953587) (lf 7717953587)) (node (lf 130306960629901) (lf 9298167918430513791028) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257831) (lf 972874286937866288) (lf 15638257831) (lf 15638257831))) (node (node (lf 963870386419851410) (lf 3539297) (lf 8560181059691454447664) (lf 963870386419851410)) (node (lf 12416639157) (lf 8855247890182446678046) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 954873077803106376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856929839) (lf 1062977065811017832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10847144912193109418018) (lf 954849988058832926) (lf 1108013065641574504) (lf 10847144912193109418018)) (node (lf 1441187619047702576) (lf 7896026213243641315372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123159866687688) (lf 1130522262853320712) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389566517) (lf 9076861008551869251592) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 936838892378947604) (lf 11208302727)) (node (lf 26941189316623) (lf 1135014320695902262) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 8855392014166615818286) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876131) (lf 1130500273559961622) (lf 1876131) (lf 1876131))) (node (node (lf 149534520999944) (lf 3522881) (lf 8707655926492527198244) (lf 149534520999944)) (node (lf 99517816152213) (lf 138549404860494) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 9298059833138968330294) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145189) (lf 16846028984) (lf 16175145189) (lf 16175145189))) (node (node (lf 156134677839884) (lf 3285391) (lf 114362498351174) (lf 156134677839884)) (node (lf 1564851) (lf 900806792127774750) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215052822) (lf 1135019264605536332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1080995317913796782) (lf 936826796945555464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12416589991) (lf 94568939372588) (lf 12416589991) (lf 12416589991)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 2056415) (lf 738675560435449868) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 7969669056758351577100) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1204359) (lf 206716105719896) (lf 1098979473544347660) (lf 1204359)) (node (lf 1044936280432230536) (lf 900827139535339566) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377247941) (lf 9298167914032467279916) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037))) (node (node (lf 9597722763) (lf 3473695) (lf 9002893894868871446548) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1080969471201927232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302214667) (lf 7896071253637961613364) (lf 5302214667) (lf 5302214667)) (node (lf 7852564549) (lf 1130533259848810532) (lf 7852564549) (lf 7852564549))) (node (node (lf 5704687637) (lf 3440975) (lf 7305703377987562766374) (lf 5704687637)) (node (lf 65424633258007) (lf 1135030259721961539) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929188018558074372242) (lf 7527172407557188288576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68726792429613) (lf 1130538759554515012) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1835200) (lf 3441021) (lf 8560181070686570725444) (lf 1835200)) (node (lf 8389107757) (lf 8855446048566051340318) (lf 8389107757) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 8265105231896812109908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507191877809) (lf 828759097586614280) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4630618117) (lf 210014640521278) (lf 828744804337893390) (lf 4630618117)) (node (lf 26941055082509) (lf 1135014320159031342) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 7822239238048180518958) (lf 118210990497927) (lf 118210990497927)) (node (lf 778271) (lf 1130512367651176462) (lf 778271) (lf 778271))) (node (node (lf 5167751181) (lf 3391789) (lf 7969741119849947774998) (lf 5167751181)) (node (lf 106114751783085) (lf 1080973874818842696) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 963869282075787316) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986815079) (lf 1071947981182058534) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832446984211) (lf 3391835) (lf 114361558761520) (lf 47832446984211)) (node (lf 135801968418983) (lf 7379481342685233922078) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530389) (lf 7896161332227578953792) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127590605) (lf 129756331991148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11611185285) (lf 783713201077731358) (lf 8560262136579375169606) (lf 11611185285)) (node (lf 516151) (lf 7527082324569524437036) (lf 516151) (lf 516151)) (node (lf 5973385289) (lf 1130494775062216712) (lf 5973385289) (lf 5973385289)) (node (lf 16443662547) (lf 8560181037701221892104) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 972891878251495438) (lf 1006706695)) (node (lf 130304007577741) (lf 878307492667850806) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745161) (lf 918829986730311726) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101305041) (lf 138001058529300) (lf 15101305041) (lf 15101305041))) (node (node (lf 96217938911367) (lf 3506487) (lf 1107999867609726998) (lf 96217938911367)) (node (lf 12282388627) (lf 1135019264605519939) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 864791189248278582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 1062946279485440048) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675913) (lf 3260771) (lf 1062963873080770608) (lf 1543675913)) (node (lf 516157) (lf 7822239229252087496734) (lf 516157) (lf 516157)) (node (lf 9003002017000365523092) (lf 1135017065582280776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584210991) (lf 1099008061853302892) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282355879) (lf 1134996726899245086) (lf 8707908156658962727000) (lf 12282355879)) (node (lf 175926223011888) (lf 7379562415175108132908) (lf 175926223011888) (lf 175926223011888)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (node (lf 112434676543674628493180980) (lf 5534689831825006821388) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13355835527) (lf 3162391) (lf 936845489448812564) (lf 13355835527)) (node (lf 61026049777679) (lf 918839888039215168) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 9298122879135705120814) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892515) (lf 114359612391446) (lf 1892515) (lf 1892515))) (node (node (lf 1204243) (lf 3293509) (lf 1107986674409717796) (lf 1204243)) (node (lf 103916265447573) (lf 1008922871206674499) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 8855355989767643299894) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449976939) (lf 138004548485228) (lf 7449976939) (lf 7449976939))) (node (node (lf 1279072875734794252) (lf 3482023) (lf 127557308973160) (lf 1279072875734794252)) (node (lf 1466539) (lf 8855337962174994251806) (lf 1466539) (lf 1466539)) (node (lf 119311441748119) (lf 8265105227498765598796) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 936830095480487944) (lf 1974385) (lf 1974385))) (node (node (lf 15637880999) (lf 963864884028997667) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 7896125292435443646508) (lf 1630403) (lf 1630403)) (node (lf 1728667) (lf 792718755963994124) (lf 1728667) (lf 1728667)) (node (lf 974903) (lf 7969732107153134878732) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1335435) (lf 2072701) (lf 972891878117277708) (lf 1335435)) (node (lf 7181033515) (lf 107214061289518) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 7379508373079091216430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 698140415144149006) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624270987) (lf 3195173) (lf 1107999867475509268) (lf 13624270987)) (node (lf 1450033) (lf 109962102161480) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 7822320306140008218676) (lf 15772246155) (lf 15772246155)) (node (lf 16443580645) (lf 1130538757407031332) (lf 16443580645) (lf 16443580645))) (node (node (lf 116558232961156) (lf 3277139) (lf 1107986674543935526) (lf 116558232961156)) (node (lf 11437512784544503578662) (lf 1135039060579942512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327403610181) (lf 8265042170506912530496) (lf 64327403610181) (lf 64327403610181)) (node (lf 110016382146554406048989228) (lf 1130522267014070342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 417827) (lf 3359103) (lf 1071971073677705284) (lf 417827)) (node (lf 16980123837) (lf 7084333445201925619756) (lf 16980123837) (lf 16980123837)) (node (lf 48934106603593) (lf 9298167936022699835476) (lf 48934106603593) (lf 48934106603593)) (node (lf 16175177905) (lf 114361558433800) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 9463472261) (lf 16980517057) (lf 7969732108252646506510) (lf 9463472261)) (node (lf 59926403915789) (lf 954862087988478004) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 7379562416274619760686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843297) (lf 1130522263255973902) (lf 1843297) (lf 1843297))) (node (node (lf 112159649513604) (lf 3457327) (lf 8781442895090918227990) (lf 112159649513604)) (node (lf 132504104607919) (lf 112161125417036) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510062301381) (lf 7896161325630509187124) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927751) (lf 101166882185264) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532435) (lf 3539291) (lf 1071957878195994672) (lf 118208171532435)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007239381) (lf 8855401031261475225664) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368016167116) (lf 138005085552756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15369281669) (lf 878307491057238046) (lf 1044953874765250648) (lf 15369281669)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 794713) (lf 138001058430984) (lf 794713) (lf 794713)) (node (lf 16309182643) (lf 1071971069651173384) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1107999867072856078) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 954863187500105782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125765) (lf 8855355985369596788782) (lf 119310502125765) (lf 119310502125765)) (node (lf 1843417) (lf 114359612375060) (lf 1843417) (lf 1843417))) (node (node (lf 95668115988618) (lf 3506491) (lf 6494001601647080685604) (lf 95668115988618)) (node (lf 1482805) (lf 116553870327875) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 8855301946572114755638) (lf 43435743043599) (lf 43435743043599)) (node (lf 1908841) (lf 1098975076504469552) (lf 1908841) (lf 1908841))) (node (node (lf 153933104447496) (lf 3211625) (lf 8560262124484747264048) (lf 153933104447496)) (node (lf 516139) (lf 9297978755151535980574) (lf 516139) (lf 516139)) (node (lf 48934106488855) (lf 9298113886230101524552) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449927759) (lf 1130537662861443182) (lf 7449927759) (lf 7449927759))) (node (node (lf 15503646887) (lf 878297596391964716) (lf 8781713147352444665944) (lf 15503646887)) (node (lf 12953559225) (lf 7896071249239915102252) (lf 12953559225) (lf 12953559225)) (node (lf 1558297154291384394) (lf 1130537656016338952) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 139104664461525) (lf 936830095748923404) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 8781442893991406600212) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 105564055650368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013001) (lf 7379517383576880857140) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3293511) (lf 9076689887159191650340) (lf 12013707411)) (node (lf 134702591025301) (lf 1080980471888609364) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 1008906378532208694) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943819) (lf 891820488761327684) (lf 16040943819) (lf 16040943819))) (node (node (lf 1288081174635470862) (lf 3277173) (lf 135253890367606) (lf 1288081174635470862)) (node (lf 2056363) (lf 8855355976573503766558) (lf 2056363) (lf 2056363)) (node (lf 135804250415303) (lf 9298167931624653324364) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695729) (lf 828744803935240200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15637815461) (lf 1008900880973979692) (lf 15637815461) (lf 15637815461)) (node (lf 46734412161093) (lf 954857684640317484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 882790748511567884) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 828753600296828940) (lf 135805189939383) (lf 135805189939383)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 135805122822326) (lf 8560081960708442816524) (lf 77978150488493595035746308)) (node (lf 15637881009) (lf 1135014320024813612) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115943859833552900) (lf 8265096202707324796972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241820749) (lf 972862741059141644) (lf 6241820749) (lf 6241820749))) (node (node (lf 598025) (lf 3440925) (lf 114361558532116) (lf 598025)) (node (lf 131403384971431) (lf 963875879145439267) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 8264961099116549947444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726437) (lf 138001058660388) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 1098992669294493732) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1080981565829988419) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102158438002440724053245970) (lf 9298113876334496874550) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68726792478797) (lf 1130522266879852612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14966579343) (lf 3449251) (lf 1099005864776204392) (lf 14966579343)) (node (lf 4362575917) (lf 1134993975838097438) (lf 4362575917) (lf 4362575917)) (node (lf 135804116164759) (lf 1135023662652096590) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107241) (lf 6493992579054663139336) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1089541) (lf 16980549853) (lf 1107999866938638348) (lf 1089541)) (node (lf 15772016811) (lf 1008901984982138926) (lf 15772016811) (lf 15772016811)) (node (lf 56630687948871) (lf 8264952088618760306734) (lf 56630687948871) (lf 56630687948871)) (node (lf 794719) (lf 792718756098211854) (lf 794719) (lf 794719))) (node (node (lf 3020005387) (lf 3162407) (lf 9076897043945958047764) (lf 3020005387)) (node (lf 62126769446959) (lf 963880282359513160) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551661581) (lf 918833285265195060) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 891803996086911014) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080563219) (lf 3359063) (lf 1071971071664439334) (lf 2080563219)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 7896125303430559924288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127639725) (lf 1130534361642156102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1351717) (lf 3506559) (lf 9076861041537218084932) (lf 1351717)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 5973401673) (lf 9298240000213807661152) (lf 5973401673) (lf 5973401673)) (node (lf 8892402629997261095088) (lf 7305793433487435923464) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11074117765) (lf 16913268928) (lf 114361558482958) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 1008905279020490804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 8855301942174068244526) (lf 40136939708425) (lf 40136939708425)) (node (lf 193520556818520) (lf 1130534357884059662) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1171471) (lf 3391797) (lf 1107986673470193686) (lf 1171471)) (node (lf 1466419) (lf 963882476215304259) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 8855401024664405458996) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 1130512369932877872) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145159) (lf 3473761) (lf 8560172052492199690288) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 7822230222052832739358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 7822338331533634011208) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298240007367613317292) (lf 1130533263338471512) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1368103) (lf 89620801503262) (lf 1062977069367787624) (lf 1368103)) (node (lf 12819226783) (lf 7527091331768779194412) (lf 12819226783) (lf 12819226783)) (node (lf 123709622493385) (lf 114359612276744) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852679221) (lf 9076770936559321677832) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 936831195797438484) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 1080971125167358006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614601) (lf 1135002771931119662) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 1098963531162615828) (lf 1925349) (lf 1925349))) (node (node (lf 3288457225) (lf 3440961) (lf 936845490522554404) (lf 3288457225)) (node (lf 101716973740197) (lf 123151745400899) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879339945998) (lf 7896107283534492270646) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175145191) (lf 138001864130628) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302683) (lf 3309933) (lf 9076861030542101807152) (lf 1302683)) (node (lf 1548459) (lf 7896071241543333707806) (lf 1548459) (lf 1548459)) (node (lf 103366625961301253300994070) (lf 9298239987019668127816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192058031) (lf 936825697433911304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416508069) (lf 900814494413422636) (lf 9076870070726705397868) (lf 12416508069)) (node (lf 1581233) (lf 7822320301741961707564) (lf 1581233) (lf 1581233)) (node (lf 1810587) (lf 698139315498287116) (lf 1810587) (lf 1810587)) (node (lf 1135041812513980596) (lf 6493929530858903093260) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1335429) (lf 7986815065) (lf 114361558466572) (lf 1335429)) (node (lf 1044936280432230564) (lf 864786796906020910) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 8855401020266358947884) (lf 125908377215173) (lf 125908377215173)) (node (lf 761933) (lf 1062934733606715404) (lf 761933) (lf 761933))) (node (node (lf 1138699) (lf 3359007) (lf 1098979474081218580) (lf 1138699)) (node (lf 131404458745999) (lf 1008911880586788928) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 7527136372163099492404) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 114360216412196) (lf 7852630117) (lf 7852630117))) (node (node (lf 434197) (lf 3539277) (lf 8707908128071660404772) (lf 434197)) (node (lf 9002857885867424645268) (lf 1080987063388209219) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 8855446061760190873654) (lf 16309215443) (lf 16309215443)) (node (lf 68727060930605) (lf 1071964473856475204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1835166) (lf 3375485) (lf 1108019661100728436) (lf 1835166)) (node (lf 499765) (lf 9298113863140357341214) (lf 499765) (lf 499765)) (node (lf 9076798002144061571270) (lf 1080987063388209230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192074449) (lf 7305658325498614562824) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630585349) (lf 9335178535360133824700) (lf 9076861010750892507148) (lf 4630585349)) (node (lf 26941055131685) (lf 1080959575597277230) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 7379517380278345973806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376054815) (lf 882790748645785614) (lf 6376054815) (lf 6376054815))) (node (node (lf 368653) (lf 3309863) (lf 7969732112650693017622) (lf 368653)) (node (lf 7583834161) (lf 1008916274136809539) (lf 7583834161) (lf 7583834161)) (node (lf 100344827939107644646129676) (lf 8855355988668131672116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9003074085041038983332) (lf 1130522264866586662) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5838725143) (lf 3490135) (lf 9076861025044543668262) (lf 5838725143)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 963875879145553984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104396091597) (lf 138003206504536) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10773348927598900822020) (lf 774706001822973982) (lf 1071971073811923014) (lf 10773348927598900822020)) (node (lf 532543) (lf 6715425585324827770924) (lf 532543) (lf 532543)) (node (lf 6510288981) (lf 1130485978969063432) (lf 6510288981) (lf 6510288981)) (node (lf 7986896947) (lf 8707745983091911983112) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 936856484162600974) (lf 13221798021)) (node (lf 97318390243469) (lf 1135006073083625524) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745221) (lf 8265042160611307880494) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101321425) (lf 1130494775867523092) (lf 15101321425) (lf 15101321425))) (node (node (lf 5301985295) (lf 3359031) (lf 1044949472826425366) (lf 5301985295)) (node (lf 12282405043) (lf 1008918479804039244) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 9298239976024551850036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577847527) (lf 1130522265537675312) (lf 16577847527) (lf 16577847527))) (node (node (lf 963870385950048390) (lf 3162467) (lf 8707755012281399296048) (lf 963870385950048390)) (node (lf 12953526455) (lf 9297969747952281223198) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 963880277192065096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211047) (lf 1130533264412213352) (lf 7584211047) (lf 7584211047))) (node (node (lf 10847144907794593103878) (lf 963857187447791646) (lf 1071986467645800556) (lf 10847144907794593103878)) (node (lf 175926223028284) (lf 8264961094718503436332) (lf 175926223028284) (lf 175926223028284)) (node (lf 123159866671304) (lf 1044920334828765192) (lf 123159866671304) (lf 123159866671304)) (node (lf 7852564533) (lf 828740406157099020) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 9002749779680795328532) (lf 13355786375)) (node (lf 61026184060967) (lf 900825489529700416) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013061) (lf 9298113871936450363438) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925351) (lf 138001058545686) (lf 1925351) (lf 1925351))) (node (node (lf 149536802717708) (lf 3547567) (lf 9002803831672416895012) (lf 149536802717708)) (node (lf 134702322573477) (lf 138546787237955) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 918834384776822838) (lf 132505178579145) (lf 132505178579145)) (node (lf 15638241481) (lf 138003206307928) (lf 15638241481) (lf 15638241481))) (node (node (lf 156136825323532) (lf 3375473) (lf 972886383511928902) (lf 156136825323532)) (node (lf 1564843) (lf 7822320294045380313118) (lf 1564843) (lf 1564843)) (node (lf 103367511432038389123694614) (lf 8265096220299510841420) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 131957436268718) (lf 7969633025762309292040) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 11879637129) (lf 107213927071788) (lf 11879637129) (lf 11879637129)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 1826971) (lf 1130493675819008012) (lf 1826971) (lf 1826971)) (node (lf 1135041811574325428) (lf 6493992581253686394892) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1335431) (lf 2072827) (lf 1107986672799105036) (lf 1335431)) (node (lf 1044936280432214152) (lf 918829992434565166) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289221) (lf 9298239971626505338924) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980386013) (lf 1130537656284774412) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 3490079) (lf 972891878654148628) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1135012670153392192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 99740291179273090748661770) (lf 8855301945472603127860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852564517) (lf 1071946881670430756) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283283) (lf 3457359) (lf 936845490656772134) (lf 117110136283283)) (node (lf 34638307581975) (lf 1135030264486920288) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 900825483825446976) (lf 1744981) (lf 1744981)) (node (lf 68726792233005) (lf 114362498113606) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 303139) (lf 3473789) (lf 972891881875374148) (lf 303139)) (node (lf 1024061) (lf 9298239963929923944478) (lf 1024061) (lf 1024061)) (node (lf 9076798002144061472918) (lf 8855401042256591503444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175177961) (lf 936845488643506184) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 2483200005) (lf 210014103650366) (lf 936831195394785294) (lf 2483200005)) (node (lf 59926672416805) (lf 864790095440904244) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 7896026214343152943150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321431) (lf 114359612325902) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835723) (lf 3457325) (lf 828759098526138390) (lf 112711552835723)) (node (lf 132503030849709) (lf 1135017068199903304) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871749) (lf 1008905279020580916) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447049751) (lf 3440987) (lf 972878686393663536) (lf 47832447049751)) (node (lf 135801968418967) (lf 7527055295275178770462) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 8265096213702441074752) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127590573) (lf 138004548681836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15369347237) (lf 878297595452440606) (lf 8781623065464292442182) (lf 15369347237)) (node (lf 4228243487) (lf 810742496161595436) (lf 4228243487) (lf 4228243487)) (node (lf 729173) (lf 792718755695558664) (lf 729173) (lf 729173)) (node (lf 16443662515) (lf 972891877848842248) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 1044949472289554446) (lf 1543577607)) (node (lf 103915460010125) (lf 900827140072210486) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101460469257547055112) (lf 7822338317239982850094) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1843421) (lf 882790749048438804) (lf 1843421) (lf 1843421))) (node (node (lf 783713206178758790) (lf 3359035) (lf 9076770944255903072278) (lf 783713206178758790)) (node (lf 16308953267) (lf 1135019269370642508) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 7822284278442500816950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781927) (lf 1130533260654116912) (lf 16577781927) (lf 16577781927))) (node (node (lf 5972877333) (lf 3309923) (lf 1071971072335527984) (lf 5972877333)) (node (lf 499763) (lf 7896026205547059920926) (lf 499763) (lf 499763)) (node (lf 9003002018649834291348) (lf 7896161336625625464904) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856700463) (lf 1130537662727225452) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11745419399) (lf 1134993975838007326) (lf 8781695132953935151192) (lf 11745419399)) (node (lf 12953575609) (lf 7527136367765052981292) (lf 12953575609) (lf 12953575609)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 6493920523659648335884) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 7969786154746709934100) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 918839882200670272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502109321) (lf 8855446057362144362542) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990891) (lf 1130522263792844822) (lf 1990891) (lf 1990891))) (node (node (lf 1543675923) (lf 3342661) (lf 936856485638996004) (lf 1543675923)) (node (lf 134702859493557) (lf 1008922877850550356) (lf 134702859493557) (lf 134702859493557)) (node (lf 131955422757064) (lf 9298077847537477845046) (lf 131955422757064) (lf 131955422757064)) (node (lf 16040960235) (lf 138004682702958) (lf 16040960235) (lf 16040960235))) (node (node (lf 1302559) (lf 3506545) (lf 129756332228716) (lf 1302559)) (node (lf 1466523) (lf 9298059819944828796958) (lf 1466523) (lf 1466523)) (node (lf 122610110881991) (lf 8855401037858544992332) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946281) (lf 8707529810309797806088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15637733513) (lf 963864889196724268) (lf 15637733513) (lf 15637733513)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 2056395) (lf 1130500272888872972) (lf 2056395) (lf 2056395)) (node (lf 7986667575) (lf 9002749775282748817420) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1597579) (lf 1711436585662906428) (lf 1044949472155336716) (lf 1597579)) (node (lf 11745468587) (lf 954870335063883822) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 7527082325669036064814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135030266232471756) (lf 738675560569667598) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624500363) (lf 3227941) (lf 9002983966861419020308) (lf 13624500363)) (node (lf 35737416622125) (lf 109956397858883) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 7896107282434980642868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241477) (lf 792724804284579878) (lf 15638241477) (lf 15638241477))) (node (node (lf 116560313360530) (lf 3375445) (lf 936856485773213734) (lf 116560313360530)) (node (lf 11437512784544503578646) (lf 6420241643651337650206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 8855337980866691924032) (lf 48933972254741) (lf 48933972254741)) (node (lf 110016824868412175078228012) (lf 1044943975603830854) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1351843) (lf 3383707) (lf 1098992671441977412) (lf 1351843)) (node (lf 12685058221) (lf 7379481350381815316524) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 9298239993616737894484) (lf 5973401685) (lf 5973401685)) (node (lf 132507057660081) (lf 972878683709308936) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10000343173) (lf 16980385985) (lf 936839991487938574) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 954870335466537012) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 7527136368864564609070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457348696) (lf 1044920335231418382) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891447050372) (lf 3522863) (lf 891813891356016662) (lf 918828891447050372)) (node (lf 12953460909) (lf 112155421147203) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323589) (lf 8265096207105371308084) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927719) (lf 138001058758704) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782145171) (lf 3318163) (lf 1107986675215024176) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237781) (lf 9298122889031309770816) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368016167084) (lf 138005219770486) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99517413499013) (lf 900809546275553310) (lf 1062968273274765400) (lf 99517413499013)) (node (lf 12953575599) (lf 8855247897879028072492) (lf 12953575599) (lf 12953575599)) (node (lf 729161) (lf 882790748243132424) (lf 729161) (lf 729161)) (node (lf 9224480056519836713138) (lf 1098992667415445512) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 8707836058382994440206) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 963877534855512118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 9298077843139431333934) (lf 128106595147973) (lf 128106595147973)) (node (lf 1843409) (lf 972862741596012564) (lf 1843409) (lf 1843409))) (node (node (lf 95668115988614) (lf 3522875) (lf 936839992964333604) (lf 95668115988614)) (node (lf 64324987297813) (lf 116561319460942) (lf 64324987297813) (lf 64324987297813)) (node (lf 61029271330887) (lf 9298023804341949300790) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584161895) (lf 1130537658700693552) (lf 7584161895) (lf 7584161895))) (node (node (lf 1261056275651919880) (lf 3309929) (lf 8707836077074692112432) (lf 1261056275651919880)) (node (lf 417835) (lf 7379562407478526738462) (lf 417835) (lf 417835)) (node (lf 65426915254295) (lf 8265105225299742343240) (lf 65426915254295) (lf 65426915254295)) (node (lf 7449927727) (lf 1130538762373087342) (lf 7449927727) (lf 7449927727))) (node (node (lf 100617059360903) (lf 810742501865848876) (lf 9076861052532334362712) (lf 100617059360903)) (node (lf 1581245) (lf 8855301941074556616748) (lf 1581245) (lf 1581245)) (node (lf 1827037) (lf 1107970729612066824) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 7969660049559096819724) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1122313) (lf 3490073) (lf 9002803822876323872788) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 105558351306816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 7527091336166825705524) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990819) (lf 1130537656955863062) (lf 1990819) (lf 1990819))) (node (node (lf 14161191059) (lf 3342663) (lf 972891879727890468) (lf 14161191059)) (node (lf 103915996881045) (lf 1135023665269669972) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1080963973643878454) (lf 1728595) (lf 1728595)) (node (lf 16040943787) (lf 1130512371275055172) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546511) (lf 3252619) (lf 1044953873154637912) (lf 10671546511)) (node (lf 2056347) (lf 9298077834343338311710) (lf 2056347) (lf 2056347)) (node (lf 119311441649815) (lf 9298239989218691383372) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662171752) (lf 7305586267904576503816) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12416491657) (lf 1008913530458210348) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115943860034904130) (lf 963864884029276204) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321749) (lf 891797947766325260) (lf 6510321749) (lf 6510321749)) (node (lf 135805928259798) (lf 828759097855049740) (lf 135805928259798) (lf 135805928259798)))))))
set_option maxRecDepth 524288 in
private def p42183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e26186835283c70f141e381e2a70f0f0c19f53858cfe00929c1c0fb02954e0633286670ed54dde9bb9174a6ff24244c98912a6fb033c3ab905aa6f747049bcd1bd0eee46fa90bd21704f94db6178811a916b4db445a41ad832e00cc11e81aca6ef45cc408917aa6eb1ecc9345373812a035a9b8c095017d201e40b88469007200c3388806a6df45548ab877722a54db64c989a0a6d706849b4c6d703c5048e1df8122a6cf45648a9881122a14d9606d8221012a099246fc9a906c223bc46f5363863e4d864d188d3930e234a9afc25f04ce088405e535d90021ffc19e8590a6b7025405e535982d602f29abc50b0f7d4d5604a80d8a6874d0c8a9530b85d2046a89cd30b22714d4e0d1822100494d4600b8682a31f1b144bec3ed085922868c7881123091f561f68067085d1a5e34b81b10faa22844b6897ca69f0b3c1c0517f901a45fa9a6c04d02394d2e0d086d30d05230e4bf88c2a6931b8c0e7899d8ee2256a48fc99d133e247a980c01526014d1e4058f3ea68b087c1484923930e248a9a1d1591016456a9a0c3f308ee010c20f533f8d0620643dc85fa914f0fb40cc88a711f207443fb842ea67b11d4379533b832e4a3c0d8499187560f3242ec99110ba250c321533987120f3a99bc995130b204c42fc85f13094cd61f584029fb700cc01d8fdaa667262c47c5331832e06b2997c06b01194cb6107821703ae0232995c2910ed94ca636386f2a64f20643da85faa64b087c04d80d6818b03ec08e40c18182002c06253238c3210242685321876604b40bd531f876e03440be52f787564bda98ec7dd0fae1a0a98dc7f310614c661ca871710414c5e32283d1262b25244a588ea8247087c15a8296823f047c0068122a627013420d48558036005431d80d890a7001c42a8852887f01e421f53118c8a4c3e41b930da406250243ec98710f94bfe32d857f25fd10fe1fa858d0daa10fa985d137101e44fa984c69f08314c1e34681aca5a30fd496847958f2a1dba2a3c57d087914de29b85470bf54c1604d828501ad4c0e0bf814b2603006c06c52ff88c6173297ec2d707014bee30c84d4a5f30b3c1a052f382fe4bcc06b52f787160f4297ad17322ea203c8be52f38036052a978c65d03254bbe07d814ea5db0f9c975c65f03254ba61f9819f009e0092973c5090bf54b96081814ea5c7195425e84f49c8b391c72285faa5c322744ae52df8d5a013c20e48f5927e23d296ec17f0292006c06b489d931a227296dc17f01b94b663d98804a5af0b741a952d588ca4b4e36592caa5a315fc231843ca59f03f41c0521b81f6012c1818120914b05fc90d485b90b62292050c16b01414b361fa8438a5970fd421d52c9904a2132963c6d10db20a4a95dc3f525754b160da8024a56718443028c14911f4acc44752c38e920a5a960c8611129486e06c801b0291245e90d8916a57f1bdc3b452bd87ca42da95dc6d908754ae60d081e2a56f04040a452b581f60522959c99f12814ac610f8296a55f18642a752ad8daa4aae1fa843ea5534a4c32252a787ea1b6421f52a583421b640f152a38c2a13b426852a18a121552488c99f122125964bf8964a53f062c5be529d8f661f9294dd29b1b4e1ccc60a529b8e5e1cec60948cd8c2a1342432c86511994a664c688f2924f267c4935297910a250a430c861122d4a564c988b4a52748444a1492f929624ba948c85f12554a3e47a893f11454a3630e84d6a5170e6c92852899192261c443528791e626344ae528582ce05ac06c5283875e0ee461e51fb8cc647ec4b152818f9a0e4440f527f8dee1cfa4b7c96f0f0149f63678768a4f7087c14952798d921bca93bc21f0e7206dc12f52758d3a1f9c33886f2a4e7199440052718ce219dc3b4526f8cca199c3b4526d90c62662935c0a30e0a4942934c6cf1001499e3a9925d0f0625be4ce899f12dd49961dd8b50a4c7046420b8556a4c348ac38789970f0225ce4308972a4570e4c915525fa406263a92ec63124b71d4c4185245871e491292cc34924af0dd414d5255834606941c052538c620ebc3a9924fa49e0f3a928c21f04c5493e8fa8836a3f31d4c8fc524d914e262c478524b855e0aac5f65249893617ea923c81707461cec41752458c221f3440f5243a4460f3a920c8e5110b264c442523fa4460f3291ec1b324770e7c12e523987160e1c5f748c79326231a91bc3f707f217ea91ac4b50bf548ce2cf85010a5548c615783d08f0b20443c2522f82121f042a8522d80f210ea915c6110e1e2082914c2cf244f087c1cf8380a44b18440b85223a4222392433c867124e15a2910c611103d487e354841ea413226c3b8c98b114d1dbe3b7866f0ee1037e066920881bb037400980dea43b0f34476c86511d922fe43288be929f18c441b485190a2253c3315217a42e20da90dc9751349486613e9217934a22f64ba88bc9173267c45c52158a121542909c1b9042548464c98990a41f01a406c520d91c6482e4cf888ea41318cc3a983bb106e481e0be9205934e225e4a58896a407267c4ce52018146098a8ffc21f056647f61cf825ea3f7262c4a751f9875e18c441b91f787a247d64ce899f11c5218e431888aa3e702bc0b991f181de22144c9886e87ab189432243d387aa0d541e951ef8c520eb40bd46498932133a323c6490ba2191a8f6c3a907a547ae381837b0bf5) (q (ReplayFast.packedGroup 6 0x5076a30941ca8cb0fd403c858d08795186880897f0d960fd4a30807ca89b44044bf86cb07ea01f4220944d21bd518e30c8550887701bc21d546188821fbaa2fc97f00fa11049699100a89b01ec21d53118c4e4c424bfd10112fe51347c5543f879206329ebc78d0de5192e331878d0f2e192a4bfd0f900fa111c87b844b21fe50fc88093f520da43cc4bf90e702aa4f5c856543fa1f201f488090f3287e43fc225820b1f1550fea1f897f840e44024b5c97f12d550fe880820b287d517611c8691094e50baa1fcf8b21ce50fc880807d088e43dc9fa945ba0da05548565459888202329fac69f27e9515e1128290a88705fc0a55427a89e41b2a0bc04301194fd62a193f491af19742e74547933e235c1b0407da202151c03e90f300ea40ec0378f8b01ce510a9fdc6cb282d01f688090f3041601f29fbc4a101794f9ea13934121ed01f688085471f1643cc03e944327af01c4073903a8c97441437a910280fb3e2c856815921fe4fdc0aa906d27f601f487c90df0d8a0664879805300120054103943921ce442436480e91fe6192c9f3811b023a43dc1a6835127ae06549fe81cf0b82171c09982a51a3551563d987fea8a71a6c37b87870e814fe6a1393f8a8a31af4270897ca89f00fc04645478a8e3e2c880944d841643caa25c8250e7951261fa86cb08da10ea2abc5450b9d154e2a985e10aad511e1cd825ca88b0fcc20f54378be217ac2c7543386ce0a42a11c6690ffd4ffe01e808c90eb262c43a4547a20243cc2a38ff301d2510a2a3d43721e6151c9ff90ad274643fc0ad906d008a50cca119106a8671a3c34a9103286643da9ffd3ff286d50961f98049284950de87c90f3286e510e10390e6a84f150c2a2942721ed192e3428e911d1e192aa1bc0e91fe6039c81d943721fe056c0ac90f320da42b4022817f0fd251061a8818ca86f03a47f980e72076151c3428e911d1e43cc0fa90df286e4424325c64b21ee1a5488387b3288241b40aa90ad02fe1604198814ca8830bf42a287ea85d30bd41748380a87f03a47f980e7286a40eaa17c6f50e39151e2a38ff301d250ba2a3c5472076039ca1753a38d960fd49d146538ca614fc2e753a388d24e8a2a3d4350a8d50f60bf80d88a8f42b42a390f927ff1b2c1fa815927fe43faa1dc6730cea00922a3d3fb0a8e437aa1cc3ed06324ea49fe93cfa79e23f22a3c547221250bca1bc1990d82016c07380e920763fcca1b88fd127e22bc9fe81cf06220c6413492dd215950de1f693a9215a50d60bf9354a8670fd434d804908be5096265841c8a8f50942a35431899212e42fd54178d3e505a9dac5830bf5151e87380e720764ed487c854721fe43cc0ac90ad0b1a0cc42cb485590aa17ea9dad3fb276a50bea1290e6a76b437c02c807f053a039c074820d20763fcc9da90ff285e1b141f680590332507c13481cf1162238447f842f0aba2294856542f8d8a0fb4188833127fa42b4458855d11c223fc21753b581d23fcc073903b012a1b1402c81990d923a4474793f70c9643dc9da93d7039e50b613480daa7af03a47f983ed115222c44c688e111e623fc2018405085e12842ac942b25b24f5a9dac3ed00b20c4419893fd215a22a44c688f3276a0554022906c8c970fcc34f84750092107420f84c9097214c42fd85790c9617322a3c3f50d9211a42a3542b808a039c9ad903aa853011405e54278d2a441a19dc05b27d90cd619a833b0701509610390f2a8470bf43f454218a960bf43f5541f812a036a124c045012e092405d541d82b243faa0dc3e70325506637b8740a82f117c379541587d600bc20254138dee1db2a08c6c70ed9503e188814ea7eb0fcc9fa540da7821cf2a05c58125dd50264428890a80f089c1c05405805e4efaa01c1990d860c640e854018d960fd49ffc46908754fd602693f4a7fb066436281d0a7f707d487953f98a2e150c20290f6a7ef009c017802b20da43dc2a183f30d3e4fd623a841ea7e709a407053f191fa4f3c0e753ef808a03129f6c3ed0d82156c2175389878a4e229f5c00900321aa42a0841e909b0b0442653e98cba211a9f3c009002a4f962a1811ca7c719742e553e184a609241c053df8b024f7632e85cca7b7056c83653d9a53223ea9ebd1070a4a41b29eac009002a4f4e2a293d185fa04829e7c93f115d4f362f584cea79706640e893b1039e0c4488482690d9e49a433b876aa79319dc3b953c78af615d42fd53c584de073a9e1c73f278319dc3f253bf87d61a5428e84048b2f05fc0a645958b2a17a42cb52bb80f64aea9dec5090b254eee3d986a90d054ee628f8404a76f1aa42a09340a43f0fcc90f53b5805e100c25080e701d240ec9ad8ff2a76701149ad53b186324e929d7c3e103194eb640890f305fa441a9d5c02d00523fca9d4c6c10ac610ba985c0450036025c9858380868f1b54037843c868b0d141b68346a74f00f49b853a583324e7a9d1c57f08794e86006800902914e7e35c806303a14e761fa8436a73701d421d430f83720464185c30f06ca0c2a3f7c57d086d0546238869f0de505360a8801502991fa607d811a8e8f1fbc33487e88e871d1c3338742a73313b430a84d8a72f183405993190e2e090c4cb88b792ea22da9cac7cd0fa234ea9c9c21b04f94e4635681c48a7314e42fd538f812a02ea9c6c7b30fcd4e2e3d986a90fcd) (ReplayFast.packedGroup 6 0x43fc235941c80fb099c03e880f102243cc88491070b1a1b5419892d8887303ec9e84267887243ca130c26106ce099a21cc41f03e610e2264c461259510e6856841f00fa437c0cc8063080601bc879843921fe0814873899d273e22c44708961115a01f420186b9083e110423090f70d161b8c43b84c8933b018c201843921fe0c4418c91090daa4fe24c6c44f277122b6965887780fa1b549ea4439883e018c201806f00fa11ac21b910906324e94456896d10ee10e4a1380f7027205dc4bfc3e525e110e620f846b00de0fd42ac843891af01bc96548a780724ee2325c11b003602ea21dc6d1259510de23583f50afa0d1a201c41f00fa43e421b84030882112422290ff21ee4edc883880b12fd100e21b90f9083e01f4879840321fe203c4089109220e07cc19887b3131a437a201d0f30806439c102841e880710dc87993d320da4f9c03e90f90d6e0fb420f88d72212202c88393b721ee00e4a3490df0a36229c882898b11e2256c201843b0dc6128488187750c95257e37b873c91af43cc21b858127e110de03e90f9083e3a3c85688d720da055c87990ff086e110422290f700864edc883880b221219741f285cd0af202340c9806903120db41b19388886f43cc20f899d215a235c836815721fe4f9c879843728b6437a46bc8d721ce107c10290f291af43e403e895f0882112422288d721fd257e85690f900fa51a486f9439221210dc34286890d1648b488390f721fe152c3d993ad0fd510de87c807d2872442435b83ed0a364414367843711c222c49fe8133085e23f449f895f279551a6a2d90f2a8cf06040a454258d4a5092a30c3c32451222e445836112962372a2dc1f3083d502e0bf80d6a7cf107c03e86890d16441c9db90f691af43dc2a188d6a79701f435b851b0dc644143ba86cf279610dc9edc8e111614f4e20f803f00fa01ac07d93d3220e202c884833128154d2601f932ea607126c26a522d883e01f4342868b27cd263620f807d24d244144c6899d840a439a4c6c1990d6e0fb413781cf1162238447f842f0ab2200a495c3e5032523e6034808c91e7002c06d45238d9e1ffa21bc07d0d6e258421b451b833209bc3bd9348885b2674371440580720fb44ae895b131a262c47988f908061014217842d0a46146c31584910bba24ac2b44f8b80d64c0a21bc4c90dc5107e7c5807d07ba114c87b83f308aa43fc22690f908824f6c2a1804d083e19943549107086e15f491653db9f1601f41ee845521fe113487c844127b650762bf93dca7b7516c7c547ef8daa1fba490c99312410f76a3093db07ba43fca0e8f8aa7730fac34593b8a8c343cc9ed855907ba43fc7c5807d21f20fb435b805b085e23ec4c688f31022441c0ad906d00fa203c884910121ee1a2c01785b70809517e92083caa7b743cc1ee90ff1f1601f440788112212441c3d9945f21be1ae402c8159215a0cc496c92690daa441487c9369207601c497793daa78b0fb49e2545f8dae0cbc96c544da64e17ec08185148a930f9c0ca45398a9214e21eed0f307ba439ca25c3e30cba0652a15c3eb080907460cc81d0a8430e841c053f18662200a9b4c19928a209d49f84ff38d9e504a19ec07703420cf49b443dd9f163fcc1ee541d80fa0564856858d27a94fe603e8811220e4f8e3d988009fe701f40ac815b21e642b483680fb1022441c17e80e91fe64f7e022811aa7ab203c88453c58aba10ba9dac19927894eae2b285dd125724ac4c38936a74702642fd52c980ea4aaa953c68b0d661dec37143dd87ba43fa916c80b221144063d986a92841132603e87750efa1dec88192bf22090f7614e807d0dba085c26490ad04220f747c54e918812172a1eec32d00ee3a4474780e7207605fc96e92b7260a0a2c1c083dd031925fe9ef910889930a7403e86dd042e08447c5815520da132403d86d92596110422e90f70d1621542e2857d22121ad44bf86e310161dd43be910722060f94964497f805e01f434583eb12ba26344798403094203a4a158ff290ab01ec95344c99f1605548368057024a0a7403e86dd042225fc243854327c601341f981a11d223a3c07380e920763fcc03980952856009426484b901fe21524bfc07d21f2113435b83ed0ca64f742ac842f11fa24fc4af897f2202009c01793ab21ee0fcc2a19313083e132c342843b2205440603e90f90d6e0fb42268559085e23ec4c688f303423a4474793f90b9e039c074863720763fcc91b859900e602540228511004925fe9ee86531d223a3c2bc8573246e17ec4bf802f275643dc2a184b9262525fe03e86b707da11349ee8559085e23ec4c688f327f2235a325c6a30dee512a21dc77d0dc501f6880897f0d960fd403e84410c9610ec7c5464ba20225fc36583f500fa1104916864b289a0c64a0e91088b1316249da495180f24e8a325d10121e6081c873864b0d3e43dc1f5869b22061a7488386ed0d0a513402c819912fe517c03a903b04da072c454898d12a24f5488486c30f56198c37a926f220914d629a85faa7ab4404325869f21ee01f4228946121fd192e880897f0d960fd403e84410c9643fc0ac922da45a42b2325d44d03320164a3391090d860744454898d12a201f4220910112fe1b2c37990f328be01e4856815520da4f549fa910721ee1eac34a83eb0c95519e03e8441220225fc3659465215a))) (q (ReplayFast.packedGroup 6 0x24fc44d87712722418403481cf04d223ce479808ca8b740bc8c584d922ce07fc10581f322224794897868d0d7251dc44d877125a241848e8805d08fa516c97f91baa907196c2e6487590ea226aa40d335250e1b8aa3bc033046a4cc2a2dc06700d613648b3808d0016009c020803d222240bc11a933128b6226aa3ac65909f551ce33292caa8e30e7c928518f913a2574371443991ee216c0d7405da3be01748c791bb28ee10e4a3891e4a85b019c36293b4a3d3147ca154439a22247a421c918aa3d313648b38027008600fc01e91a7214a40bc28f8235285910e622486b700d613648b3808d03e644bc033881123d210e48d3847323a110e6a3985170a3e10e4852547380761a34a16942b11e24a643b8895d039e0a8c371546f92b64ccca078559085d51960fa918aa31f017403591df09b2459c8c780270086010401f803d234e4444852902f0a3e08d49108235285a4b4c8f2542d889e51f2910c44128f9463e02e9465265d017602e91bb00de51bc817803d28ca023202ed0db285a4184a37902f23be51cca3a855d00ba00f426c916704da1b148c791e524421574217844328f347448d3869f0805463e3628449231e10baa39d0db0aba418402e84d922ce1104a3c91e50d6e10bc47f93db28e64e44897547988fe4742a16d46f205e436c8ef948128ea1104a3c8063012a01a42ae86c5085e23fc9ed942ca90351bc817947b80d24ffa9ebc6c727ad51de0ff918aa8df436c8ef947720c251eca37547f80820232a37c06928dd51f634c9331251e50aaa3dd47720c2110403490db09b2459ca39912f231607fc105911123ca00cc11a893f113604d4a3cd465237551de26c80e522cd51d6897947383e6462aa38c20b231551be046803f02ae4292a24c06f289151b61f1918aa8d701bc96954698cbe13eaa32c46723a1507e141941e89b308148c544d389a6178c26c540f8ee2517487c801b281d04d6362806703320fb43b8933328ba43e4217808f026a001aa2ec6c500ce516e3b8942da85a073aa28c7330f4d513614690b18da64ae2857d0af0aba42c2a1cc3c50685509e28987bb020d14d629f8534a78b01949e253fd8c86236c4a153f9859e0c129f8c2270d054f9e337873ca1fb025c11550aba1fa42aa9ecc54d02414f5631e818ea70701ac9c153d38da24aaa9e8c2fd0a994f3e309854ea797184c2fd53c387ca06529ddc615099d4ee608b8106a75b1a54a1553a9826610ba9cfc54328894e6e874855f21e14e5e345851aa72309b40e7538986c60d229b6c04326d31a7c20e535d808601bc04650b18ac64432857d0af0ab642c29abc09901794cf628f92d8a63f1b24a2a531ba7b210ba989c6192617153c2f884d0a1fb15742af90fca613107420d86a90aa14c1e07b80310122214a982c54b243d4bce03792cca21301bc88452f18936028292cc3c324b14b7e1ba8348a5bb215c45752d9a4ee1a2c01c895d253250aa968c05f04da4a9635c81cea4ef1a2c3715263a79e43e2923c7b30a45437e8c790dea45b1a9420e522184da463a8f9d26f265147ae9388522a31f23fc8bfd3db039d10f636c843ca2131b2c21e5107a46e5132882c16b2615267e36b935c8d2f065c34b4993872647ca325c0450c95146e35c851a93171af49b44987872a4e5a4bdc07125b925d603892f2914b01c4452496d903647aa201c3f3080525663bc945c92af0fcc9dd495580ce50e24a9c3ed2751252e07e936c9293202c8bf493f832e4c1a49ec62d263524ee34f933c9273186493141ab832e06aa0d8c197036106a60cb81a8835f065c0d743ff87d60ffa200c3eb0801101e1f5840683a706640e941cb8332072a217c3ed085d073e0cc81ce839b06640e648ef856649da215c3ed085510c61f68430914f113c453489991de2262446c8ef11192206477888090e723bc43948dd92962372427c94b109d24364a5894891c3252c486487f929621fa42cc8e110b1215e49f885691fb24fc47e490b92ea242a481c975120521c64ba88709193261c46447b193261ec246dc99311b521a64c988689213264c4844905933e2412049c99f0125233e4cf88ce91b325b446c45079316141a24bc98b092d001e4c580068f6325ec3d8466392b2198a49bc9570cc524d64aa86629267254c33145dd927a177248ec9370bb9246e49c85dc920b24cc2ee48dd9276177246dc9350bb9141e48d850691b324742834497920a125a1b0c8dd06c121ae46d836090d323641b0409390d2024a427c86b0125001e427800690af215c003485990b2001a881c8250d464f0a87fc06128a143e603393fc868f0fd41a3433b88960cea87bc3f52735078e0d081e2a1e7067c9c850e790324d5a0d6c6930359437e033918e9fb700dc7ed50ad8c664c7a836c3f3262540ee1f993089f1701e49684e8f80e64c12083c169020d1efe40c87be8457068c115449f87ee127a0e2c19f0389106e1f9841a88430fcc210470390361c0a21ec3f508790b6e0d282da8a2b0fe428a418982ce0622417c817105d26761cb9220883b0fcc20e441987e610624b0c6d528c922c603d92a4915b0fcc96f441f8c3a491a201c4c10839099e1ba836f068101f603e90f90806019c86f80612076107c133806b115a22940a281d501b922b620f807d21f2100c030903b1f16099a43bc5090b1d01f620f826700fa) (q (ReplayFast.packedGroup 6 0x4744023823b002a01c486d945b02aa046c852423ba0c202540238f5b1eb250f406c90db07b2516c85282ff01fe046a119d06100ba069c119807304260844830807121b601747e681592896477a119c05d1f9a479411d91bb089a1adc02d9061246a40bc074941f225e08cc44d8771266643e421785590266503c86d541f80ba3f3407494a8a46b01740d39061246a029a11dc1a720c2029c02e8075047640bc91ac095283e084414680da90d750d4830423b80ba3f3407480a720c2526c02e8fcd22ce0a0c06e91d102fe48d2119d1e500ba3f34016893f046608ec116868d035e029c83091670506069c0638749038e1ae4109886b0ee2256c371877507c20b12435c6b900b24a940e882c9076209f445e886aa93701d421d415382fe054a9d6c52527595226430891aa8db1ab42378402a0c3474432f805d1f9a4184073916728da06529fbc02b08a247a296bd2d7035d4e7e32d819484931ab412452ed87024b8e3db82daa3cf11749cf51a78d1a51da8c5c6ad009e1082882c8e5079d1bfe37f822a8aef03fc28a44c38cee199c3f5443d8d1a1acc3bd918f28ed10063ba84f8826b15fc22e843c814f029c86d805d1f9a04d481780e301d24744830916702fe4bb2053c05d1f9a04d481780a7222203a4a4d4249809e5112053c40123ca479c261868d0d6601747e68135205e474412491bb014e1b8c3bd91670eea05648ef865b07ce212a053c3ed032e015c014895d12b62274999893f085e04ac0538852849301747e691050802479434684c300ba3f3409a902f0052479c35984630492469c32d84fb09ea1dd42509480898715dc26190da8aef10048f2805d1f9a474422691bb08aa462a261c4410802479402e8fcd23a211348dd845523be114c8d38f5b1eb2055485285430cb641b42e484b1097a10162bb85710bf5092602e8fcd1eb63d64071906100ea196c96692e309ea15dc2b884b10bf504d620091e500ba3f341248441089a115422991d12376477c8d3804909824b6420d86650a863e2c09a4249849201747e6805300ae015486d943520c1092620091e50492444434684052376479c02e8fcd0986459c073851b20c24744897809500ea1b64a1e92cb246b436c231910582b2477a261d1d10802479412491110d1a4fdc20291bb00ba3f3488290db09864b648d38439214a056c8c5d2ff23bd10e602293ef0fd2145c16e84392855441602e8fcd02b2477c8c5865b07c20652261c6650cda0fd402e8fcd1eb601e47c591df02b642948c5804501f60f8408d8025031a0bd40c09104849301747e6824920c2039ca4d42498492429420291bb00ea4d541ecc05d1f9a0554a444249880a46ec1249061008e0fd40cf8075012a009407f8f5b1eb247449aa82ff812a02f40c384c32469092617f824922cd0bfe02e80e71f9909267ad8f59049e092432582ff05da516c1c090db07b206040c654ab84ea4a929fbc405237601747e6802d005e44448d386ad23a24b6622d8402880b01747e6805b23ce10048f286b327ee009c0248047008a469c88890a50d1652ac37192d90a3e055420254ab8802479402e8fcd00b61a2c8e88775295623d40ad933523be128432d84f8a95710048f291e70ef6459c3ba88af114624fc8c5822d07c60b140f68269254a44ba9fbc05d1f9a016c8f393f720c2262c89780e72953459c0f6918aa9431a2ca5054a78a8641b29fbc09500ba3f349fb802f294d4fde04a93f7294f469c8e884c10179526e8b3946583f2462a9fbc09523ce10048f286b30d1651948ef93f725322574371877b23a2459c32d8548a7ef025420091e50d164fdaa32c40123ca1a2c8f386b300ba3f34a3293f7a7ee4cd2a32c05b11e24ccc2d5842e880301747e6948b22ce526c07491d1205e0254200847b23be056486d84d980e250f2200c05d1f9a522c8b391d101d240bca5191a7005e526ca3c91bb09b2100402380452222429434c946523d24cd48ef84a1294b196c27a546580120254478945d28ca44ba200c05d1f9a522c8b391d101d240bca5191a7005e526ca3c91bb09b2479c35e805b012a5194897826f039e22a4457929911fa10bc2ac80bd0942100428b85a123be196c2e454a38d3e11c42015305809a4c12201c04908055286a1593350c0e1404a4fc4ad293b242c48d53b58d7e4ed2a4dd48b22ce01747e680e720c1526634e86f2a92f01e496954958d324cd2a3cc6cb28f1524e24c8702a9230b3c1a1548f80e25172a46c51f28f9136602e8fcd09b2111c02491a6a917081c8c5540b80e2502aa44c17f21b5521e0bf948580e24d5209ac13521b551e623290f6a8b701747e6815523160be485244d980ba3f34220844728f104d60aa90a480bb017409a84d9237601bc23593fe89b3462c26c86b728b513668c584d928b7082c8f244d9826a00f402e918b09b2459ca2d801300da01a4897906125a222a444e91d108fa07fc8889485088a469c260841b017e150c11690a5006e24faa42c05d09b2459ca2d806d225e01a483092d123a211f445788fd00a610bc2ac9482a8b704d401e808d00ba11f48e84135a316017426c9167205e516c86d81ff041607cc88891e5225e08d401986b900c624fc44d8771272241840349485088211ac09a91baa90b462c0f9912f09b2459ca2d90db00c6082c8f286b903fe44448178033046a) (ReplayFast.packedGroup 6 0xdc40b58167052255ec4d8802513da26b4ac989e89363059c4f789eb1362564e0688e2f094e378aac8c36906f6098cac085f902d2179c0b583f325d20094ac8958f09aa27a40588e02ab2305ac0b483f3004a19b42fc85e7083a13540b5816907e6009433d867506e24a14ab493f38f221db24eed285052112961b4837b04c656042fc81690bce05ac7078eb1094a00940cf866d0cea3a4c11a93f31e1656347909591083a13544ee88a9113a469c7a6878f0de556460cf8e0f06d20dec13185f90bce02c44f484d52b1f11c42398210ab1b4b2cac4c46108be08429f9c36906f6098c0cf8e931c1e08d42fc85e707f6135c05889e893bb05ac0b386c500ce2772252c36906f6098cac08eb11c1e1d240b5816707e60fd47858f21006a1b1403384a51d2608d434c933127e6226a252c4a51e9a080cac1c0e91ba54fce3b889dda7224fca252ceb107ea3c8403386c507e63c2c01a837b06e21114345958311ea23f4a15933512fa10bc30384a50a0218ac46d891309ce031c1368291016a2772ac1c0670d8a05ac0b388af25a24fce0e793f31c8556062fc81690bce05ac0d0802507e6135cac18e0f2b023a4c0f38ef2ab0308d4ac055838bce17e41f984d707ea55fc11b869313d6560c6fe8dff00765624705877d0d6e1114ac5d18f127d56262f385f907e6135c11b89eb2b06561e0fa8df8ab070fcc2538f012b063c240fb958581d236faac1c2370efa1e44501557faafe08e4ac0c0b113d555feabb8decaaeb383c70995752afb384c707868706d20dec1318df502d20dc40b58df1052609bcabd82371bda067c97480251bfa0fd46ff8067088a146aabdc16902d627744ed8024aaeb1acc343877502d205ac0d0802507e60fd46fe8dff088a1b8c4ad93332ae955e611b8decaaef079c6fc557587ea37fc22290ff250a378aab9c0b502e555c6390872b0d0555be35286a30a9955b69218820aad7206c37e85faaad3068c0d08290aacf1814a54556589de10342465563827a050c01255618b2a166428485ceaabf14242e1854eaabb0774108429986060a62aadc225052d55661f983f7099d555e30084acaaab1f643ef8682aaa7189c8b39551a61a190aaa5c21b019e552aaa7c6710cca1faaaa6c48d090a1b2c955554b85420ee43b09216aa931814a9c5167876a459aaa3c6052a724a5c32155458c4a550e30295392a834a5c322553f8dca54f62198482aa7717c42f58592848f223c3214241848e0d641205535857654d2a9cc393015e05caa9bd1991f72111c8d554198f165062a9ac1d5052954ce0ed8344aa63199433787450f4d54be37c849e85331aac0e2429585320dbc14a552d8e5e133aa95c1d5068954a63f88340aa4f0754a92c2670525548e3f99504aa43268c41a551f8fea3342a8ec76104f90f361e6951ba3ea20d286dc547063a086486d55198f9a1f446ae55178c064a02a8ac511020d53f6a7e8994aa130eec31a8836917f09f445f84e6a9830424a605111872644443e9888d13365422a89c60d10411ee63dc8514845f08bc17055118fe64cde99b899caa1f204ca108834a587031c961550d8eaa20caa85c1d50525459e3139166aa131c5c3068822a633183498c550786b60b8a256c49109595416280859f0ad1540e318896eaa031d2441b54ff8bae14aaa7ec9230a5553ee0ef9386a9f3215c49b54f78e5a1c8c34154cd8c5a5332a7ac3af1069533e31894cea9e7266ca25439187221f4c40f54f1925e15a2a59c96f0f021764a598970a9df14042cf87f30a56247c41a54ed8c660eeca6754eb87f61532a74c1b30609539e36686f2a9cb1d5441b54e3859e0c22a70c5eb09a948fe3529444924b48fc40f486590ca2492a6fc1db067d537631a91baa167182440990b3103d536e1e69223104153662f884d4a9af238425454d58d521072a69c88d124953464768988a99f1d4c41b54cd8fe620d2a65c3970c221c1441054c983665314a63c82504bd53160d98306a98714242c85361a6c20c72a60c7c1061152fe3fa8ce6a97b124427354bb82120c2aa5cc073004952de3aa896ea96b1f2c3e68c9c92df25bc41b54b3921212b259ac3b907762cd2a58c3bb240e20d2a57c6d5273952b63b08836a953043c0b8548b906e245c273547586ea097aa32c36f04bd516e30487cb103d513631891baa8971f2c4ce543d8212153a92fd25f103d50d6409942190be268aa0fc4ff11b548d64918526a3cb0efc14b45338a6617ea8efc7f910694746099831ea3770ed48b3c7f5106944be83084aaa2230e3430380b5221304540ba50db838e0a4a45fc8bf123142ce42f8994a14b3e3c0ae506192162222497c92f134d40be36a88d691c323844cc4fcd893e17ea4cbc997121612b27c7c88510f53dfe026922c9ef304943f883429eb70754148423b80f24b32119c2330476019c0328f78847708cc7c780631efd08ce02b805900b642ca053c46d22110176053823b046601747e6902f21b605647ad502fa0c240bc8b35061a91608ca817d06100e201747e680e9286a40ba7add1df23a21e3ca3a486b8d8a073a1ecc7eb0fca0b3ca10423b846608eca4591668477418411d807107b108ee11d83d9a1b608cc02e8fcd02b2477c23d91d0847701747e680e910d640ba119c2330476444217fc073289908ee830805d1f9a51948b380e9205e)))) (q (q (ReplayFast.packedGroup 6 0x39843d48ec50d9a3a7c87c815506224e8473547a98d3e3a0c76a81ad11361a4c0cb8e511cc23b1449d83ed1daa17e42f785e70bea25b476c86830dea1af43d44e6192a2397e0aa8e6a935b010c6db804d1c9a39420d8c1351bea3b540688691094e06c411e8e830082012c6db8e51135a39360ad8ecc935b01046db8027135a4cd44788771009639440208db702d2059c0aa8e6b1d7a4e840a581e7062215fc74f90f91d8926b62208453088e398476841b18bce17e41fd84d7026a37d476a84a701a20da41bd82630362012c75e8e4d1ca20bec4d64e4d9ca20fec2f385f51dba155472641b18bce17e41fd84d7026a37d476a84a70d220344013836906f6098c74181b100a23af472f811905fa2fcc4178e671db939869698ec49cbf129c348811f0a2e101c47b885b035906c67418027007e394408781b1114623d408884069cb339947a24135826a383c07292851c8537f67328f349bcf038c7214a1988c610ea3c7c15b1e8904d6068836906f6098c2fc85e70bea04d47538de71bfa3984021803f09ae153c3c78e5914323c14780847f08ce3c247878efc9cb308e42538bf3022203949428e1a8f1f17d42f38043007e153c2fc84d71bce08e43c784a717e6044472f918f087639623c7c5f50bce010c01f854f04722864782878f2b2a2f8c2da8bf28f1f10ec77e8f0f1e121e3c27b4f0f8d261df435b84491e1d463e2fc85e707f6110c26b8be29e1f463c0d64e6181a204d47538e609bfb0da41bd826301a204d47538dfd1cc3379c94280e51b5537f66f38dfd1cc239960b38e0a9cc3010c7804dfd8bce17e402184d7007e010411c84a71bfa397425385e70bf2135c1b4837708fa10ec5f18e59088a3984363878f29320c341058e649c17196c0c74dfd807e01041b4837702ce043c5da94410609379e0138da90086010401f8dfd2af237b46f38f0f1c16082c6fc4f0f8d221df449f88a3113a23d44ae898d1c06381c23e843b1bfe111435b86e29dcb03a47014ea781d24a140738de292771e3c49d4e97894e114c99a40e19c6603847534e678f962fea732c5e70bf2135c1b485f5105e15547328bb517f62fcc3e981151ccd39962538ee49c9b14945f94df182d6059c070c28d01c1259e4b388f526691ea63d488509433286402780431b6128666df80411d1104d61bd8371026a4a1414b49b19ce23b9419693a0826b04d450c816b02ce03944d880d71b5526c607481348d7f059c97541359432034435f89b12af2009c6f68da90d264cc444d8771026a37c4709c059276904d63bc8ded0d26009c998889d12ba04d4ac38e0a826b1acc3718453089a11546fe8dff1c0e013409a8de702aa37aa50cc0d10d7e26c4abc8a191bda1a4c3bc802702ce4cc444f88c32b1a378c138943f056128662f385f901a2010c26b836906f6098c35f89b12af205ac0b38a19035a227c4b2895901ca035c7174a19808605ac0b38e89094e2e8413880d71c3d26c674b86931c2606b445188f51362010c0748dd69363384c0138f0f094e101c0748dd7007e044473246bf81a20da41bd82630bf205a42f3816b25d2012c26b86bf1e1e384c73284a7047206e44d6c10f17691afe2f385f902d605a497484d701a20da41bd8263009601040b5816925d2009c0dc86bf2b0a08e4253869112b22e845da896704de23d499a8407022a39346d681eb08a6398235fc7790dea012c020816b02d24ba46fe8da91bce1a4435f95771be11afe0b5816704de1afc02c81cf115222ac94c896b27ee1d8c70380e11bc613846ff81551c064bfc6f540d186d20dec13185f902d20dc42f3816b01a226b40cf81a725d2560401284d707ea26c450c82392afe384c6fe8dff1be255f4149877904de382c51882030de236a42238a149433179c2fc84d706f60dc47078f5127e60a4c758826f016a28629f9c1e92b0526c61b4837b04c626b40b581690bce17e497484d72b2e563c1b4837b04c6179c2fc816b02d226b497484d7033e0094ac081a701a20dc4abf8293136126b6068836906f6098c0b4837102d626b49f995792b2e55ec14981a1004a0fccac795950162384c3bc8a032aea1e84705558f8162383aabdd57902d6059cabd89b11ea209c406b8e42936355ec0b5816701c205a40b58eb5034200941f989b0aaf3563cabc8e0ea7e726b4068836906f6098c2fc816906e2179c0b584d707e600940d082932b1a3ad4abd958f27e6383aac7c23504723a4a75ad58f04e209b475a558f8bf217bc2f385f51c4609bc722558d82d6059c07049ad81a20da41bd82630bf205a41b885e702d6059c76a8df51db23a0cac7823d09ae0fcc01281a105263a7cabd8275094b038471340d186d20dec13185f902d2179c0b58167094a3b546fa95811d0608f4ac784d707e600940d08675135a3a7cac681ad1d8a226c36280670ee2073c13480e113da0344713558f9d0608f40b4816b2b2e129c7648ec107e600940d0866d2b1e1072ac0cdf51daa0da41bd82630bf205a42f3816b033e4ba401284d71d82129c05789eaa7e737c46f18ded04da08dcabd44a5894a0da41bd82632b0205a40b59591046e08e46f6819f004a380c94286790ce60dec1b8829127e556461b4837b04c6560425295910bce17e426b92852b2556661d683ceab2f05a40b589e913d60092acace03094e3c02ac9c37b02d2) (q (ReplayFast.packedGroup 6 0x2f9c75883e103223c2c05a80091e6a0dec1b4837106ee031c6268e7b00d601e46e98f21089a112c7a68f4529464fd49f58e631eaa37d47498265061a3bcc16f82071daa0a441369579173137d69fa94a306f60da41bb81fd0402098c18490f2989b0f8405a8f35189a01bc7328f211e8a11247a6820b1de531366e981911e1602d4004815502b2398c6fa8f4497cf0f840c88f0b016a01ec0368077131b3c846e98e7b089a112c7a68f411e891afe094885287c326346e980b517ce390c0388e7b02b21afc1f08f4497cf26346e981911e163cd4ac98e0a931b059c05a80531e6a17bc2fa806900da01bc0358e651c863ac47908e7b1e8a1644362855d278a2dc447f80cb22fd064605a819100da374c9d78ed500e656120c8d3af016a064435fcf351daa374c72c81591cf601c4ac241919d624ebc76a8191016a3cd41bd85ef06e217d4034806f00d6399472182911e4239ec7a2859104da157462643e19e6a059c32d941a832306446e98453088e3d34790958d016a01d4ac78e42832302d40378f210886263205acf3529ba3d341f08f0b016a113c72c40b58322383c9428e43016a038c6e940b58d7e0f8478585e70bf2064426b8e0f1e6a0dec1b485f51cca00fc0208f450a9e398c132851f1a8e02d45f346bfa50a390c0c88e0f01c602346e943e187c2374c35f808c9c17038c707498d9bfa3d1235fc0431ba60f866f38191a9ba3d3479a81672b263c2c3458e0b1e4210ec7a893e5004e00f40228dd31cc6114c1f09335131a12847a280c12b22196c27e82c303210f8679a95931e164a644ae92a71de63b541f086bea7cb53747a68f351c163c8421d8f510d660fd4ac98f0b0d1605a40b581b10176506401290f7045a3ac40cf8e431d26017c13a803b27c9482690493309c1753747a68f352b263c2c345816b2b0e5654a5284a11c1602ec116824f1d26565e01d949511ee216c9984e0b9e6a059c01e80451ba6398c0ad8e0b1e89529679a816b017a00f40228dd31cc6056ca528f44ab270124ac955959e6a11342228dd31e1600f4ac9c4c126b1561e76a958727fe374aac8c37b06d205ac05e80c1008e097aa6ed4dd1ba64a14721958d2b1f039c76a4de79c1e4a146f3558d840e3bcaac3d2852b0b039c72154dd86f60da40b582030412034412f803d017550660b4816b034201ec01253f3807a02f29d7c167275e3bca4bfc16712fd4f96a0c9330a5ff17e42f3816b018202ec02484ce9e834fd40aa8e629e3f056473d4f058c6a05f2772c6870dc53ad67648f39276a3aaa735c611072e208272fc45308aa3c126ffc611104137d60b493e49bd7059c0c64de3911a266c4104da98c6a53749029320935b0c6461b44318da2504a093c6d327e502460488127086203940738da88863049c04880d1086236a46f18ee500e237ac0b381591c16381a218c1270122059c07489ad1b8d049e04880d100d601bc03484311bea39940938dff01ca38ca6face3701ca380a218cdeb01ca3872093c09101a201a4093806b0bde17d4037859102ce063c0c6837106f601b414883770aba10c419f88410ede3ad459d812d186d10c60b39582824f4bfc703409181a2014c1bd85ef06e217d40b38df51cbe389c0718db71d9201ac036806f1cca39ac74f82911d8a3b342c881990d8a15740488b3b019e2e0a048c3ed0122033421888fb024e02b44294e5f80d201c46db8e6b1cbe05647664f1b836a0232068c0d102ce26b2784cf091e3e11142278f1a9e133bf478484491e093c7e7a08f1e8f531a9402184730f513d062218f40ab070f940c65581a51e4cd2abfc4612935510e1bd83712885034670180d101ca4a1471b557d904a376aabdc69b26531e1c9945577a50a3912abacf2d08a23c02aaec25d0e8551e60d886f2a8870a4cac6544182ce063aa1dc69b0e8219bc3794dbb83ea36eaa0cd209039d4fde9fb844b088e3c129fbcefd08a23c6a6f6c02d005237b214cc04b05314fce3c59412a7a3110421d93d108aa114c22692eaa7a3370c2228dbea70b371c2298f00a5ff039471d52eb9e0a286477e4f0f8d4a3c3a738d2851c3d399e72b8e6702aa39c28c7c6770e893e2e3c486cf257d3c3e25f94189dc30cc40a44edd80b610ba753c6f7269503460688ebc935b197c0c740d1935a0344768816902ce3a9c0a48331101e3b82753c9ad1cd63a9c76e859b1e1e05a42f385f5023a4f4408d4edd9cd6034476889ad101e3b840ab8e512202204476e4ea7935a39ac753803f1e1f055c7284ea79cd605646db4e6782d2059c2bf814a9cc31a2c3468ec1009e3a0a72fc1671c163b224d6cec91cca3b324b6c16902d619f49c2493b8d4a11bc3d4c4bf0839065e34d8196836305a40b5943a826b19bc3a240d19d9203440d88db71bea04d476681690bde17d40b380e31c4e0564a3c8ebd1cd6510c95a83310b1d04d60688ecd036236dc0ad8e5081a337d41bd837101a21b1c3668293026a06c46db40d181a23b24252c69b0f3211ec37941b184163af20cbc7970de504d60b5816701c61292068c0d1026a3b546fa81b11d8226b4027804d1ca2010c01387a91d923a0c0d688a3032e36dc49d896d1d8a0fb402d810b014a215a4b6cf8b1cbd24ee6db816902ce0554aae81491cd51ea60278e831daa37d40d6889b0ee2013472880431b6e003c00881671d92) (ReplayFast.packedGroup 6 0x137c01580b50122370c6e786b71b8e564c26284a51b7e03040239277045a36c44ae889d1899137e01584df090211ec6e3497f80761a64a4a942b0942145ca0644df816a1a6c26f94e7016a55ec048897f001205ac6fc822d017537e605a897f0012014c0c894251bdb02d40b580bb04b601f47808c4d11361dc475a4c4d80761a64998497f805602d4068897f007a31346e3497f816a137c34d947889bf1e5c05a44a582d602ec02ac733017900ae048802b088202d4a1280552aea25fc7754055816a12940c8402b894a00ac70f8090805700ac02a8f1687bb0dec1b8932a80ab024402a8dfd1c36137a02ac4df00ea386a015c02b07ba00a402a8ded040237e202ac0b5094a0f74016802f1c1e01547444e0f816a12943b6c16b01c10f7625280b5012206441ee809109be1db470d816700e64d523b6c37b06e2059c14980dd1c350f7604884df016a00ac34d86f70f0e389c39e873f098a096c1ee80b5098a1b1c3c386f70eda09a4707828d1c35383e05a84c50942016c7558e0f10d64934a4a43dd80fe0f72713c0b5012212940b580bd1c471cec05d4df180324d4226fc4df1d9117e60c8809089bf02d426f84c50121137e26f84a5805602d400480d1009217e47608df1088e11447628ec91d9a1b2c2524df18bf237c4762802b016a136c7644df1801217e405a802b00b63af40fa8e331d3e3b64a21898b1c4d17e601585f91be207d40738e2a9be300244d8cdfd01a117e62fc80b5005638cc004944301ce388a2fcc009005602d40e38e3f136237c4a21800901a2011407385f902b638ea6f8c7991c5d26c600480d1009226c471f80b500561a6c03f8df1090a4ca271fc0b5005631346f88e338f0e38be36392be9c171b1486f4df1838e0024a218e1a989b0024068847b0f32131427b49b18012034401580b509b650040228e5d02b63cb226dc6cb0d361e6423286f2805701fc05a809100561104a1284db089a114c9c28e5f1dfa387c00480451ccd179e0cf8047004900ae01584db81223b440b384db0012039c9aa8e3e89b702d40c88f308187012402ac4cb26b100ae048807f016a05ac02a83f50bce009c017802d0056506470784db0186387412d83dc8bcf015404885e71be226c46268df107ea108ca0c8049008a3c0472b815b25d526c604880550bce0fd47059419009201144d84e0b812201542f38df1016a05a40b58e2f25d2387403e8f391d923aac3468e0a9c5f4a1476080e71c5d387635292d89be302d4707800926b1179e02a8091016a179c0048075032238722f3cdf100aa179c626cc4d1c664a1470d4e33816a27761bd837113b9313605a837b06e23b244eec9dd1899179e6f8868b012201fc2f38ec91c3e011c1084e1f832202d22f3d28501ce388c2f38e0b80b2146a6f8c05507ea0244a0c80471be201ec03f837b06e2059c94282971162085c1a7818c9be30fd4a0c8047008a01ec6f885f91c1638767648e1b81ce38da705c0b5098a2864060822d1c16039c7264e0b9c3e523471d45f99ca2039c70d45e78bf217bc2f385f52aed26c60b38e5702aa26c26fec16726a9137e9ac809089b73a2472b86a704b6071417c821480ab024426d84df00aa009c0178e430169015603f80b502d6015405e8191017637f4116825b11ee39141ee4dfd894237f2070c25b0175015605a8009008a038406084a100aa4a646fecde71c1d03860238045001208b402a889d127e039c738405580aa05a40b388fb01ce038435b842f0ab24a140a58e1b02aa3872070d2851c6501560b5816700b6016402a80e089bf3b1402d80b502d6382c05a84df1bf9391642d893e89bf1adc0518049008e39847608e8309be0304116893f1136228c99988f512fa10bc99a84910c56528226fc0b5098a3b2226dc091016a137c7628ed900b637f401384da9bfb064476444db8d6e028c05a8049008e3b047418ec9098a0304116893f1136228c99988f509b5137e05a85f90bde179c2fa80e71cb2137c7228f391bfa064226fc6b7016a1dec26f8e0f26b203040138049008e08b4744868d2b15137e35b805b014600bc953895d12b64a6499984db92fa10bc26f84db2941396605a8f251e2e13140c895930182009c0238efd045a3a2c95392e1127d390e9ac8e0f898a132c7804e0b804e00bc0168ec11d06132c12d80c29bfb00249424df58ee24ccc9d490f89ba71b3c6e94de78d164cd26e9c6f70f121daa4c6c45b1319313637b86d10f161db25f3d2a91041263625f88ac8f1f20941f0c3e3108906462629358816b02d479a83e11ba6119c790847f1e9a1adc23e8f45088205a40b3819111e24ccc9e2880f1cf63d640358ee11de5064605a8f3507c2374c23e8f4503223c2c3c78e930d3200ec2208169285647a428b8e63087300fc08e43e182ce0f847a2818f0cb63cd21f0cf1f07c2390c038928487c3038c70781911e161e3c7498699007602d4220843907c11e3e3c780411ba600240238de68f1f1e3c7a682011de51e3e3c78dd303fe3bca3c7c19f016a3cd40b4816b0f1e3c841fa8463004a3d1403c8f1e8f1f02d403f86dd0322108c6fe848887c3056c73141918322398c0268f35016a11c47a6846f1e8a0f844088f5487c3064473181690a9604720c8cf35016a11cc6e9846f0f1d02d605a81911e160f845f38e4300ea01a4038898c97cf))) (q (ReplayFast.packedGroup 6 0x2c4434153ad89ae11bc26a53a985a200929cbc39f244e49541698682a72318642048f0b0a99378e1ca86111bc63baa9c2c7c106194db643e8162a6a3089401241d783ae035414a53418932126c1154e91890e3a44245533d844a0a6a995c04909194ca692a93f107014c1e023938ea5df0ea49218db2a5d749041e949878556261a954c88113114a960d98210a50b0b4c1c05265819605f2926c40f0fc61aba76cced9061948761c0925504461a0a5c2cb8518ca033459e4b858196033c5c251e9a46e4d4a8efd36523be01d424551e7a41a0f2a8efc06926c9460e0248420a2ff006c0a750f3891a120c03792aaa1bf10242674ff3813608aa7adc0cd0c6605f2173c2e707013d6615292f69eab02cc256450b8a1615327a8c22329253d361d492429e8b23b41e74f41933a04243e085529e6b0eb40be4f25910a27724c3c38b2632261c4cd835d24393c861e283809e3f0b040d98dcf06093c5e1cf81b30582373c1864f0b8be2133a784c70d2a253bf60dd82169de702ec9c782251bad3bae30895389dcb102c3574ee1a456184493695389db30dd41324241834e090276ac2cf28713b460d982169d9b0e7c15b81c11d93087c12f4ec58eca1d9c3414323888a0c8a3c7c79d0f1d3b0635c8ee49d7b0ee4a724e1b856e386a75ac6312a953ac631a94b09d570e3ca544e9f873e5312749c05929553a2e01d947c9d13017c9c8450787e2141a46cc3f111b1125e1f784969cbf0e4c72f4e4d8c6a393271dc3b51c7536c61cb8db09cf700eca4a486b80ce21aa1c8c609072139d622894049ce300e49d64953809a479a3f7c3f50fdd0196032895291432284405880f230526c635389b08f330bc43cc4e6787ea5062732c47926d9398e02790f29cc30eec90592030c6a39340bd87f1024a164a72fc60f2ae5397630783cf248255ca72cc6051caf0e3c2de8643252e559a728c1db00d20842726c3bb106939161cb8611110a48440b894c11339390e3048111072e05c271fc1d5270d38ee31691de9c6f18b41d787f32a360f4a719c38705560f2a717c60b2a71277630789dc9c57434c0ac91c09c4f45440ac90b89c3f189c3214e1d9c361a0c40c82d3244d386e0ec876724f5383e31186050c85381e7048e070bf5382e317812f02f537f63148645262225043a4920b0246031c0be4ded876a49926efc643261a20d26ebc3c31eb5181e24886070bb9373e1ba83650366097a6ddc293052e0254a5c4db7873e51d41834db38716516a6d8c61102e536b60588d149b5701cc9b549dd816205ca2b0c56111b526c6023825b0389262e25b84c70bf525fe3518ea686471adc017868b0b6e16ac98d942a86430c8c1ad83208f3303f4971476d80b24a922f3c06b25dd137e2df85bd0b56357a26dc16902d6179a252c57d100510b637b83718da21da20d8c6a32819064632c8842824f002496540c388121232029c42d039d00ae01580531b8e06c4061802b00a6372c04880b506f60dc426284a5024e0a4414b84db1b9e06446e183f5283238740138045008e36fc9e88dad1b62030428f822d28f90646015805309b6373c05a81b106f60dc409382970f16030c6e5809108920644024897e89b702d40d8837b06e2049c14b878b0dee0a44252802b00a6024426280c31b961a6c0f594a325aa514c39e8db11b7e370c116803b088651f428e957c824f00ac02984db1b76136c0d084a50056014c0d88dab0186372c6db8091016a373c0938dd704e21dec35984df1b860fd4a0c8e1d008a36fc6d685f9889e4cf226fc16902d6108c22484e1143a312c01280490911049e26d81270169136e252802b00a606c46d580c31b9636dc05a8db304da017c26d8dc310d622bc47e84df1b9e11244c593ed1bae377c3c58ff289bf00ac02980b50186372c25281b11b5636cc02f84db1b8602443cc94a31b7e110c4c58dd70d8e504a26dcdb3012236dc70e89dd1b7e375c26f84db1b9d137e345844f0a35129604880b5001206420d8c091016a26c400481910056014c6e340e19e2e3c042218f2c80a7014c2208e0b016a02442fc93590eda132c252807c80a7024470580c3016a05ac0c880bb0eda509411680e10362014c037806d00fa129478486c71bd912960b580bb045a4d6425083dd1e01038605a8e0b284a038404643dd8d32565a070ce0b26b202d40b580bb0e5208b4252819100a601b403483dd1bd9030e26f80c300de11ac07044df805639946e340c39cca030c0158dc68187030c0708e651e2e39940348e370186137c7328ec900da01ac0298e0b016a05ac7078091284a02ec05e876d1e0208b42508dfc9c1f0fb405a84451e023aac73a86a5268250940cc92d10a86380c45493071cb9137e73284df1e6103869ff80d08187137c061847708fa382c0708f309c17002401e80d081c3382c05a816b01c20242705c091088205ac05e84a1017608b47808dfd8d16565c03e4df980ce382a6edc0671315030e6fc84df016a02446ed80c3090d376e0158091088211bc4bfcdbf016a13140c880c1004e0114023822d1b5a36c4626947d1146149447a8ddb0d4620944bf4df98882137c01580b51bf237f40488db71b86373c6d980671c1e564c3c58dbf272e375a707cdfd09be024405a8487009212926fec0911bfa02d26fcc0b51bf201b40688dfd807a12926fcc7750882) (q (ReplayFast.packedGroup 6 0x263c5c2d20316b352b46004b3d819e300213cd629167a086c15087e10aae0ee441e8b59059e0ef45c295a1172a220c3aa9203117209e441981c72a512d661dc8b852b422e545ac88832c3b480ca864b85ac3a220c1db9584967b58a43f08c6b1c5e220c9058b3d07762e12b14c557165a2ea441e9628ac5b1b5c400562b90c6269ab14c3b71825589e15482a118255256a4a8eeaac4b523411f56238f82155cb104823911a208ab10cc79292a52aab0fc0af182958769059264ac3704940b056198b6e366ab0bc5d7124214aab0ac0cf01dd155e2ab8194ac2749041e75611843e0acc12f56018d8e083aa59c2a907721d54a594f8f9f1e05928f4c60b2c01060e0c18141027647a2b07c6e50f4d58362db887d02c9522e318948aac0f182c1c49601822205c2ae0c5b71b055326034806d052141361ba82ef04bd36de3fa88128aaf155c1cf82bf06a206cc6db83bf043e532491e825f05a61cdc39d882506164ecca1482970522007c7534db7873e155c15f8351036620f440b96071b6e0b3c74f830529921f843ec87df104e20941bd81a3044609849f795ed068607743418b0d0ffe28ac91b83b90c7657044e84db78aae0e7c15f83512c0e06cc41e8817288249546db87370e4e1cec4128e9f27da0c2c169923d008a4ecca148013003e1a0cb04960126d61b3410b808d209a30e468782a90eaa44e423e9156a09b583c63b87f5227e4634138904c9b6f155c40b839f2c0e0afc1a8944124aa06cc41e8dcf1b6e098418294c10fc21f643ef80a30212011408e8023002a1a0cb04960126d61b34b068c391a1e0aa43aa913cac1b085c03f960d2c1f1fd489f91890ef64632b06cd9b0b6e582e30581651f1e05bab04c20f041a1ba404656078782063aa86c3b12a1958166358c712c07044491955bb8ce619e43b441bf873e06fcadd56018da61daaaffc76f227957f6058816eabf70e5c4ee55f98fe63ac2afbc397244957d63f98d08abe743047ce8155210d57c62228fb0a1eb0eec87a55ef8f1a210aa6ec39729b957b6167833eabd70f9442355e9810e16fc0b145578aae211aad5c3972b55155e1f28556ab8f028cae355e7891213d2a70c3970c225382af2d4951b61208e4cd8822a9cb015412e484d931e480c71d45578aae21340d9839f072e539474f83050f8204244ce926d24495396308839706ea373c91e870529c9578e0358148abc31b9c34155df8f2e210a9b9d32526e6098a4bbc86312ed57763fa8eb0abb70dd412e55d98c76200aaebc6c9100153ce1cb9225111a53caaeac00b01ad574e28a85faaba3225c4d38e4c876f0edcae055cfa9a648caae6c3b92999572e3b08d8ea14b0e5c8529224ab9326644318e42ab8f218c6d855c580d6053a426c2bf109956fe4698320ab7700f412e52a981e235063c1887312f1155eadd8d4107ca155a87ac21f052249ec06387492b7e3c120e0c1c11b6d155e2ab818e9f4b40147cc80e320891c6e8b0915d0eee457a2abc8432b7635041e0871b03660e7c16783051d3e0afc7d282170de235942ab80870b7e3e7a7d2cb13162e059c16794df03660e7c18281091d3e1f0403f803f011a1bc410781dd1f4a4d4c09d8117068636743f885b710264aa40b24fa584be0e0440c94f68e37350415f83c1073e059c0d98b1716261c6c10f825f10863b343918e1c8e37344415f81b3045a0b7463c88430fea571438d82171f4a1bc40438d648e3744fc38d878d03ee4634137911c8e3743d43ba820f231242c4346918d03561d6c44f89650e3601743cd917cab8b06ccae295c3842e570c10755c583661b9c3cb88010f6636daae1c06d26d542c603690b0ab831d5493295bfa40a5422a6fc14129bd56f627c9134ab770f2442355b98c5a3af2adbc3c7244d3b363968eccab6b04940c455b3828a0d0aad8c0870b7e0592ad7c63526411e1e1e1821f073e06cc1a681d504be49ec3c3820eab5b0ea41e755aba44a26749c2c109270956a61ba830cab4f1fd461c55a593ba54e45fb55a38c623002ad0cb2d1c5e2e2aa86c7f52a1909ce1398832ab3f18c4632559d8c6220d2acdc1d90525565e7178d9cab2b1fc43a48838ab2706cc1608260a8bf517c4ee5409a8122772ac7d4091eb556360dc8304ab0f20941325585982638bc6cd474d843a1d3413e557d904a0c2aabdc38913b952b631894acaaf351346325577875a3d6aabac4350b293de67268f7902f555ce2f085f109ad529644282ab2949552e0d3830aaa2706949d452c3aa124b0c78254e7894e45a2a72c0a329c320849368db0a9bb484444286111b622084051870528e153162ef94e0a983206c1118380970b2e1478252658c6a4992a5cceeb182552c61698304a94b23941e8456fa94a10942ed856ea9573bac5d454a9889a45d2a52c42509c90d7e05192fa84e70d7c139831c82fb0edc0be54a382d20b4491354a18c220e5ca4a8170a7cb03549f250b38f9616dc85948e1a63223847aa5495a4da2672a46c8b7111151f62779450a8f31024aaf54758e2e02cc804545384ca1e7412e54438fca0c22a1cc61921bd506e20484d2a83348340be4f558c1a1c5c7aa54138dee097aa06c39f06ea0bb412e540582660582a00c40b21e54fc61ba836706f64ca29f6c37506ce0c1a9f2c0d300494f4616987bea75f27ec4ff8682962321fc4754b0d961a) (ReplayFast.packedGroup 6 0x3fe41ca8eeb11063ff47f48313062e151a7fcca611a06045c9f24ff1810a0efc1498ff91016378c808823703d63fc2994c3bf073255a414b82952ab60dd41be93ed0612012c0eb81d903764ca433e8a6110021fd480b5329804a4ca407d80ff031257643df4ff981220e649968084944b0e642ab8c15179e0ed43fa8a250e921e4441989a11c8a0b4c934917c944b155c1cc8085077e30545e787f5076a0e5c95988df06c2220c0b8810906120b1c1ba8c01052618c40e3936123750d861b08bce91bf08c43e08a252c0a237c3c8878926ea017411c902691bf1f0451280af010a1f04512818f2c0a08c40488ff902fe52c410c8285292a34446c883b5072618c47fe8fe9106a0c4c46f54b187324cb61df92850526076440090169ff302141df87c1144a5814ab48297052a089c0ec932d0cd21a8c0dd880100ba08dc7fc532da4462c5c34187b3202d488e3e09494944b155c60a8bcf133a263c1b0d2032b4646ea18ac6ef09f508c62ab80c101460e6404283bf244649349c780bb2ad2007c0b582252ab61d249428ee5144a0ab46d38d0f29720e541da8de31106218c118920306c220cc163831506120e04716810901ce4292512cc15179e304c6d883b514493b963c687891d8a06ec772932ca50b20649424b2d965a300406695a6a49b0114023830aa447028c1cc8085077e155c3e095b3055a5704b029621244652c401e938f01765104ab482970026006c00f87910f1a1e24046924d05a649a402e823700f949361df839907020c1440c811d249a3b12b10c375044a02ecac6c0452b1952c60608399077e488c10b820d0f2e1b9c376878d03420a5ca49938f00220114a588682a4470efc1cc819f05de1aac0dc938f01760a5c00f816b24463b12b02d4950fea3442ae0d4951b4d56ceaf28c14ab4f57745e75581ab0206ba973c61925cd567e05780b117ed1bfe04d86feab2f3e5c82180e3200536562db8d94a787031cada4085a78602128e8c7f723a155e628485550aa2170ca12554b925e1592a94c5110bf554760848164a9ff1f043f088130b6e301aa6fc38707a152ae43e8160a91b1f04084923295972b2c5678024a44b18b43fc8e3b0b42140409994f09ef318d41dd8f78a44720641c04f79a416480c7bc5219860a1aac1844fcf80f2053a45fc3b9019e1d843188491117d3c861e294de9ba70b3c7904c6baac606225c2c89310fa0572282c9a7107109ce107821700da4ae210ed3410701024e30e8092810b02140ca40938e5e20ba042c0850742024c2ab8b8518d6589c6e98393015e086c282821d04e5374e0428557170a31acb1383a1102e024c60983b7165a486441787051f9e2fdc39283e70e0a0f040b387550772374c5e782cf070208ac04d9623181a18b44b74dd38fea44fc6e9913c9f9f183c7e752198c3a03045fb80b107ce3ffa7e7c0b1296531ae042855717522e1463b8093074202bc1f38ba9055a31ac7e792191ffe131489a521997520ab40608ffea3f7269c44b8e0aa013480c7264fcf905e187406083e7201131ae3828711105e187462d4b85907a02125acd48d048527e60e3834091770f9c89b48b3875e0f42042c195010a210a0e4c3e720e5021604283990126155c0e48c152c3e0e4c150821b04e60b1c282962f182a086c1d885468a0b0e4c44188b302da141411f427387260c1c18481a7021222ea0e4c0850732024c1cb81c9015e0a8410d8eeb1106222445b823f034e0c1c10ec2c70772151a0e4c0850732024c0e482cf06120e5c08492251106480c2ab83b916b107262ab8775010a0e640498bcf0762155c4fc89fd0c220e5c3fa8b85244a57ec0848309058e09cc4c7899d10421f243e18b591342268c43488d3043a0c7438e81c923f509ce1d89203119e09cc2a34b8587622e144414a259106480ca678c00917758940b645058212552a042c3990126155c63c8ba929560e5405788831112221c4469203124e22dc4cd818f078258846f1945b0f921f0c384957918720b3c18381a7010a08fc1ae959f117502166358093059e0c2408b8307009604240b3887d1456289c2ab94df004a48646328085271e026c6fd8380810b18c40478a29144a588c63885ab0fe624f43ae86631f9e04940af8569010a020428288589f9f0b3c0b38189068657b42f68335012e3f3a90cc87d018e039cb118c71167b16ac0b248bba99a20d463887f12b651c2e024938e8bb718ec0c44093812606521ecceeb2b2d09f6911899c84f30ee4067951c812754a43f087c10aae024c1ec82790542086c41e827d2a7256142e885038eaa0ee490c8ebc84fb02bc15091f084f3301c1dc860b022216dc41e962718261d5413c91e906b209f445d88bd1242269429585d71d790f662ab80cf167a20f46c78d830eaa0ee4ae0860b022238bc13cc883110e480c49194ff106d024ea9482790782059c3ef87d90fc2205c3e0855705ba28945148ba918d6182c0888e2f0b6e220c443920310fa248cb02852b0c76175cb0d8189018e20f463b82ad012608641ae83d92b4e20d2075c619099d024e05783930c16044471785b71112221c43888b7124603ac121823f0a5600b4040870b035e176c281889b0126001ab17c2cf1a2158a608894f2ac4718ec0a28188aa53588ca9487c1292a3ad46c855a18daa2002a94c557182a0ee42ab87c1133a))))) (q (q (q (ReplayFast.packedGroup 6 0xf14b1156318f66553c400525983aa496296ec06725ba21aab17c8e31c65589e1e181d505720d3cb138897134e3934a8487f10e925492b13c34f05720eec31a8f0502f6031c092831bac4e375a0bcc3b3119e482c18d8179038e031c148562786ea38faa55d4ab110d0a0e14182c48dff0a2437f5625821e0f9cae056218572099aaecd5d92b65099e0ea82672a5605fc6eb415f810e057a9b1c3b50ff24d8c71d561fa4163c127bcd20b24063de41ba92c2a14b087c93589a111224b0a4c4c5ab02ca22044c4881484ff043c852427b84fe0d7413d56198d420982b02c70509a557d6277941aabb322344cd9244ab833ffc32590728d5f105435755b589f601f2ad9c6111d55569e1c7860b022a05c2ad2c8e52b5949ae1cb8611110a484493552c387764b0aad1c2c91342268c46388d310be0b8c18f81571025567e01f811aab0b57ec9368f08ab0319943f3526b9b6249ac410551b876a533aa7fc88711920b82a5dc69d0fcd52e605184d2a6eb4a2417153519332218c75548238c220e5c4118db0a49b119c2c85187803a003c05e501187f20fcc2a650098fea57d27fcd00911c53fa68078f9d01c6411a603c3af299d2fae8e2880b237927fe90194f4848b1a64ac04231a52a090a042c19507ca02120e4c009023902160428231048a07224c2c355106909161f382448aaf415480e80e31f6d0916167818f230e0e841df9441096a205c92a824506c238fc0ea935086c30e84008955506270c240258306848b0b3c0f095ed068205fc367829483930f9c1189441297602141df8557031e0724122837505a60b441b0882b062626141d0881724aa1cd439289ff030e25bc91b81b90d060c2c0ec8a25807e08324ffc291052e56ec9a5496f830e48dc9f2431387420304926873506250d861d0882f0c3a03044c24245839208c404283bf0742205c2ab8381060e0864b1081a720221c141228a2506c11dfe1da831686c308c41d083070612012c0848085077e205c1c092550aae27fc5e78c01076a1d4c31894cf12de26844d189a5110a21f44b9877f0dba1b845f59375180e0d847fc8fe8a6eb182c2db816f116b03a40b242459826343c6c783b50fea02bc1c98631106a22d41225011874220bc30e8985ab3e13e480741c9846202141df83a1102e49542ab87c10fc22094ac2837505e20bbc4c294ff055a40440e480c12a36568c9ba94b9227d568e149949303b25552ac2c2310fc21f041d08817010a155c1c09621130a53fc512c2ad144953fe5e78c01076a1fd4a67942129fd261668795852c321fd44c28886aad3004c00480be86270ae4382802b077e0c4cb10951b271e4a147538290aa37007c00880baaa0718d41dd817aa9f70e843f0861b105d3c161dd8f04a97720f411854b98fea044468154b1882e0464957543d8c32135c2f8855492632234498520d879e4834ad75351868205fc0a2813b26a219fc33a87fea6a3501c3ff867d26a24a12a03c6730d9e4cf401242318462211a9b0d5b502b94cde219848aa65b1f04a5d423187ce08c2257c3fb095d4ca63518744846308c442351ed875247b43fa86312a354bfe1d78631079e47d48dd423187ca08c2959c293052a089490752238b861424903c409255d461e0a094faa2771a8c39f41c383860c2a80ac1a303420a4a808d13b21c208f47ff4ff9850e022410a4ff1aa120eec31a92069dcb1a9c39f4b2d83b20a52118c23103292c4e3a4883090731fe441c44b59036501a118c8431fe208c21ecc285270d08c61188842862f1d4ca814313a49a3fe2118c18f02ce0c4c1188557062e3444b0f87f5076a3afc7ff913f0182200c31d8d910c6220d44d0888507b2142430c85fb096a44d218bc399010a0efc0c78167062608c42ab8ee50f1a40445898b2d015e0c5ca4a4b2d873258849268b2ca0231f049ba9605227d3b96189818f046240440428557015e3b94512924d271d3b961cc83bf02ce3b949945011a4460c4a7fec5090b861864204854c9ff30efc1cc938f1dcb588414b4b2d877e0e643c4879101824e3c05d92ff2ad2007c9428ee4944b02bc7ff43138626210a46fc14102760092189c0850732155c60a8313059e39144d08ff886c30c3c0b383bf03ae28947f443138aae2f3c60a8397256627ec4ff8085077e0e6411887f5165a059c18990b3227e1f046038803162614241b0888302e25694084861906160c242aa837505a2013c46f4b2d8aae2cb2118c195108608c47f8c399010a0efc1679441031e3ff4184830700963fc43b38f2103aa38fc1a0817f028a03146eb87ff06fa19f47f44ff1859e3fc27fec1d51c7e3fc41a08145248d3fe60c78e3f1fe205143a4893d18190c4e9598c152b660c4cacf4ff19c7e05fca9a42318462210a7f4c3bf073249541848381022e4d42635c8a1230d28961ba82d111bf4f9414b4313872e42cc6038619133a4cdc4cc859b0b5616fc4318c0d17d605c42848409287908c61188091073202141df88df144a02bc189878d031e405418b8b13900649a431d867d05a64a141848307044a012c33f828918d50c5e80b880b20210c4e51288df073202141188091031e4054994817f062636445898b171a2218c41c983b50fea20d44d0888507b205b4187810927ca0b441844313810a024499483991fe208641ba81a327da0a1418481b90f96) (q (ReplayFast.packedGroup 6 0x129c01a896712b15d76309854c8bc717c42f1854caeb7302438b8d70aeb318dca6157578c32153299dd33b080d072600a81c8a51f4a3c20352158c26170490a4ed9873e06cc76c57558c2218fc949899cac0b250c44292111b6239ac0519604aea70b249b1561fac3e0f4a7a2c38b1c3e25367a2894caea32434ba7c5bd0c8d5d361e496ceae971b2c9ce56f7adee5912ba4c72529251f7639a87dd105d5d1e1dd94ccae8b0e141e754fd8c46168c32147d387221f4ca7e5743871e05c2ba0c3b91bbd58861a79620abfb183cafe4787856e1e1a191c05b06455c5e1c49716acbb189cb2e54ad877252b2ab3c38f2acd5cfe1bd802b0e0a0da41315735805a01f26fec3bb1bf9503e038940e9b7740546dd54ef8c5a53ba5f3c60317cd5b1e1da8c2cacd30e24b9a530f82d259a20e0c69d038144a6313930f0c85446689496c722315cf600d811cae770e4c0b9573986c60d0ab8bc3932e2d5cde72f8bc2ae6b584c0b9570f8d3e5c3ab99c8851c855cc63548420ae5f49b498c572d910a36c4051839f04c60dd472252019c8a36c41ba9200a6730eb499c417d819605f2b95d59701ce03947b357298026002405d57258db21a0a7e9d6c922a13e961dd93109edf3e94b928f6f01d23f4a8c1c4cb23055b26b649054ae4f468cb83cfab2e0e3f0ab92c0e501ce3da2b91c5f10bc61542b90c3a1105d4c5e31383af262d4c5698a83d2ae3f006c00680beae3b03fc08e570b833e5c2ab8dd18b090d5c661d79310ae2f0e5c5f05715916208529dcc50d27715c4e0438162adcb0b4cb72571188a6465a6e9c1671ba539761c98e5cae1f0124a22570d8c4e1912b82c0a3236b0e240b951a3ae0a468c22391b4ae17068c12f5709ae0a3eacb83c4451f655c162268453232522ce1c588b2ae071c140155287a4ee4a1c6f351d9914225248ec57019c1203a46e656ff8dce4ae29e0c6a327821d12b7ec69d0d420c1ab7dc69f28895be61a88846adef47d4a7a56f58fee435a826c39f20995bce1d09555105d377e3138ddeade3187426755d385a2574a8c7c669231d574e1bc82d32ba55bbe19e858eadbb067cb6e56ed85560a944ed53b985a24ee2b75c66d0cf61d1209ac66502695b8e45696e2add3563405e56e78fc60c1ab72c7db21cd5b8e2a783030a9955beab787448a6714f429956e18d4a1e9a90ec39f2439539ea739176adbf22140b956dd83420832b6dc8851cbd5b668d491bd089a3edab6bc6a50831460e3529182adab0db41b1830ca83300fc18642478c52091c0bd42f3875a5062173c2f305cd5b4e35487e4ada30dd41b3830cad9f18f40ca56cd80e201ccaf656cb870e0e2c50253a9a4aa4ea41c056c981ce3eda894c27104da44a2b63c27522c15b1633886650fc924961c58924ad8736cc1c59242ad83401411e90e89ae7180c30085ff1ae5510e18487b324334864a2156bfa1763e640aa90769c4f389c7cb56bda26e3e540ad9072ad7716ecb5cc08708ad45fe009917ead67397c92094deacf3059cb5981889bff0e5c44292111b6237fc0519678a6eb1f449ba56b78c1e3aaab5ac5091cc149fe3e0927ead4b077410a4e8f8d561f9a6cece8f1b3a3332747c7cd2d491d46747833481af1d4406b8682abab01a4aea808cad670e04b56c3372d595ac67b3901d02b63f72b57c03d26b558d600596348f6f1edc3f54df18016002406c40d79be2007c06b56ad82025a4e3dd82daa84318c40679692a2130e3c305910892e3508440a4231846225c20bcc12d02f120e61da8838a4cb0ee493252c1a58252f2b55c7fd0b295aa616382e2ad4f18ec9de4f7987863de2b52c7cb197d2e165c2817aad470e1417156a18792064ab4fc38b10415a7628785faa67f1b5499f569ba5be0a4ab4cc7f110255a5e020932eac9f1994b27569588fa513ab49c76129795a4633893c8a4ff042417151fb877647eca6649f9a4fe1bdcb2442779122225443488bd058e27e413b568fa4de257ab46d2eb1d5559d60da9674a81350247ad568b8e9259b2b44c3a307015a1e04e967cad0b06dc130567d8c32135cb3e84d4abc31bb4af0568384ba1bdc353873ca6eb0e3c9ba95a68ea3007400b80d68dbf1d4436f8782ad03027424f567f8036005406d4969a7b625a2b3ec40909f548ce3e89232acf7199c3f34d9d8fa23672b3cc70504c150162d59404acef1edc3f35289a5123aaaa7fc381034e0b1c1c7810f29fe3aaaac2c3972b0959d605c825cace71ef428882daa14b0ad41df839b214948361dd920cace30acc0ea83c321e959be23e8214acdb0acc0ea83c324f5493e1d7924eacd702c46ba566990320b641c056678cea19ec3b456658036003405e5663803602f2961d20b24064b0ab30d62b02d9597e006935aacbb18b43188d88acb70e14b225659836e1faa41cc62d1071595e152945f8712517ab2ad5a724da0e42b29d6131d5559460cf81a1041d593e3338772a27b0f9489e5375822a4dd2b26c1b501720982affc2a92bfd572eae58c770ea63192ae5c7552b95592e06d8188ac9319943b5536382664d8ab23c2d50685587eb0f88e2ac8b0ebc1e7564391c6480ca6652dd87da4b72b17d20b2c5d5906920816cac4b0f94b12563f8c1e12b2b1ed28902d91f1e3e387cf0cc558ee08a87d105c558e63658682ac6f140429456358012036ab19c0c72c47) (ReplayFast.packedGroup 6 0x1e547608ef504a21e7c7724795889a01644ad87712666073c21782690ab21e5477b8ddb281e38b250ac7751c623bd43bb8ef71dda1b3c77d881703225e0a404cea3000236f412788091dd21b142238a15042a3bc46fc8ef71bb638b4bc88071088e1b1402c946e9bf31a2c0008dbd088e01646fc805304d21e547764df9800236f41918eef102e1dd4776865910920ae43b74a15800236f44048ee9088e3a8c1be8373033e07f43508ebf142a1b9c37486c705263bdc1378df91cb71d4c6284a159d7e3a8c40d837d10320dcc3418e5b05263bdc1378df9142a1d4c3788a309cb71e34add4809903620640cf83f510123bc4350963890133a8c12780011b7a0a6477d86c306f20dcc1a083f50dba114c10a88090da23bdc72d9791a4ee5e263ba87771c623bd272dc05914af256c3b881cf1d2609a472d4809903620640cf868303765e2214cc8190b1a1b543ff424f800220641b98379067e295c0fe8dbd1d463bc473786b9049e3becbc982991dce5e446fa8ee90daa0564404857d1ddd5e4640c92770eea38c493497911de937d635c80591be90a660008dbd03fa3bc4bc986b900b2206c2fb837f0bda17940cf83f30d5a4cfc77482991beb37d44ad4299aeea1b3c77b804f000236f40fe8ef12f26206440b97951df20a640d98e8eaf2b1ae434488110dc63bbc776877712763bd214cce6306d6205c1bc829902b23bbc2a09442af27114c2268ee71dd21b54bba424f800236f47378a5703fa3bc4127880b1df20a640aa8e54af13206440b880b1d1e3be2127ca5703fa3bc47518e6f276222a494c80011b7a0b04128824f1dea37ec74b8ee72f125dce220845504923bbc2a09772af131a1c7518e6f27621dc44ad87f10d72486c37197892f231ddc77b4e9780521a1c74b578f894e4cd2bc5c5410fc938c640d88171c615e2640d8370af033c747838f490da25dd2718c2511dc9295e1bc8373067e00042f685f3042a1ea452b86c70d96166477d837d06e60a4c1bc833f1d7e3a8c7378ee91dee0c642b1978094af067c1bc8373067e000410a86a10f52206c40c97750d06085471885ed0be60fd42cc837906e60cfcbc48a572f165e3c6f08f2b088e3c52bc7ca5f2f1b0c64737578b9b6a3aa42238ea4af131bc4aeb4a5f8fe6297aaebc8170cba210a90dcea31cde3ba44aa8efa9c6336f473781591ddd295e2f685f307ea16641bc8373067e295c55587f91df525d64ba8dcd1e3a111c783497592ea37042258efe92eb110c2288dc48f532064aeb400183d207ec0ff8001088225d4718921b205e1ea2bc2d7851e5d1ea63d4837906e60cfc2f685f3277f164440147a9888201041b58379086e5e2c3568249276e150c18481c5086e5e2c220837d06d61ea47768705277d5e1e7518ef72f124ed29ecc5450fc9486e7188975000211040ff81e924364f64bc3978b9dd2111477357878bda17cc2cc8249276e150c77d836b06f20c241b9833f1d4639bc7748e550632158c0878c84a7b34f64bbb8f1caf0b113c781578184de30dabbfc81710895dc62788806ad2f3c642228f02a7b3112477753bf8806098a90dc00100de1104a3f4eb390365e12718c00108825a5a000c00112eb080c0ff8ef080035e043b881ff03f6206c75f80011c621ae473780632762073c9da8ef71df609a4bbf400183d207ec0ff8ebf2ee2257494c80010d621ae44ba977a800307ec0ff97811d7e1dc40008e3125a2073c0e88269062207fc72dc97b1c5938c60f481ff1d4525d61bc837303d207fc4ba834107ea010440d88190bca17cc0cf97750d063a9435581bb1d7239c472785e701f615fc9ec497592c2119c756400183d207ec0ff97811d7e5dc44ae92990ee2206c2fb881906fe17b42f2819f00025e1c72d83f50daa10dc2c6933f2eea2024355831112ea3abc75293bf1d7125d696881cd04d225d471e8e31277e392272dd787000207a40fd81ff2f023afcbb8895d25321dc440d8eb300ce5e2c72d921b04de5dfc793521b839a0c444bd4e5b86fa20641b982690526073436783112eea202477f85810d1650ac78e8517114e4efc72d921b1e513ace0f481ff2f0e00040fd8ebf2ee2257494c837d06e65e3414986cf2eea3a946f386cf2eea3a9475480611c4a01ac40d8819033e05fc9aa80d90ed237cc00f8ec5094e1a9c759578d9d52018496d8e24af174b440338e34af133ba40338ea2af0f5e1c1bc837303d207fc1a088a4af0f07a40fd81ff2f023afc3b88ea325a238b2bc2c6d10ee55e0e4078eeeaf0307fc0fd8ebf12b607fc0f482032ee23bc2bbfc6cf0ee55dd640d8819033e0fcc3568682aee3206c2fb837f0bda17940cf977107ea5dfc356933f2ee95dfe40d8ea31dce1ae495392771dee1dd41b857799ea64a9c7865771aee25de4bbd88171dce49dc3ba8eed2efb197c421577b8d6e1ae47545779903620640cf83f30d5a1a0c3679775aeea5dde4078efaaeeb3bbc77d93b72ee7202c77c57719dd23bdc35b877b254e1b8c3438ee70f533bd43d48eec9bf309bc6fc576f8d161a24789576d80ce014abb5c23726615da6009849e9feb08dc7fa57678d524852bb2c6c70da60842029c6b900a5141631a83b9215a1d8444b8504aec70444a5591e89e8b0ebc3018f44aec31d54988575f872a1c3c5f3533b873649aa4b3c69926751f5636287d492b3))) (q (ReplayFast.packedGroup 6 0x7e40548db91ba2165c6ee880b102237846e680f506220cc49d28dae81eb206425292691b8a50b46ec40c98002093c0fc80a91ba2205c0648dc10b2e37744088dcd1b921964b7c80f48193000412781f9015236e46e886b9019237744088dcd1032202c6f083b1088a3714216c6d50afa1ffa1d8c819102e49dc95387751bb221141a792688193165c12740a9849e165c6e880a90ee2256c064844d049e07e41d8842d1c6203a435c881b102e5dbc37187750926202c70b84bf1ead124e6e880a90ee2256c064844d0d721b8c3ba8059049e07e41d8842d0a3638c445780e911fa1f542ac84930f8a200c367834d2ef226c470a47c59036205c02e8e19097f096c772449390361da46fc8f5e885b113435c859708590ec66e880c9089a02a43b8895b0d72093c0fc8597076210b671a8ede8763093c6e880a9115e1dc44ad80c9089a165c47e87d50ab203a471883b11022385c706842c8763093c0fc85f70bda17942f9849307623d1c4d88e0689275dd42118dd1049e08041a681b31c1a200c40586db00ba3c3c79f43b181ea0ec2216c9b11ead0ec679b89b11c090326054877112b622a494c8dd1049e07e440c88170192124c21684bf0d5a0fcc0cf83b08927124c216c597085a3b0c7678e751dbd10b6bb786b90f8a00bc229942b24ee4a9c71885b70eea3d2478e842d1e8d1f1678988111e0d1afe34584532829124e40c8817097e1f1424986bf08b63b1a3e2c98d1e52204478e46bf8926110422d8e311e45124e356837d06d617942f9824908061544131939e8193374412781f9033e165c06483f30d5a0ec407a846f06a2124a1d8c81b0bee0dfc2f685e51e323cf499f93468193093c2cb80a90ee2256c6e881f92ede03241d886a788a63c0a1d8c6b90dc61dd402c8ecb1e32146c7188f3b085a3cda064c24f0b2e02a43b8895b11524a646e881f91036205c064844108c63b1c77f80e91c6200bc6f38e011e461284353825b0e890326bb780c908a6505428b826b8cb6173a064c8171dfe3c4c4058f150cb212941a78846815301646e8824f03f202a4220845508a6113406483b106a21afc7618eff276a09aa35fc05909263b2c96893b502a5124e45697712efd0ec61d88ec301ea3b2a1d8d2d1276a054c07a8eff04d73d0c78840f581ea398a0a9cf3b1e32526c71c40f5809e0df41b58ef481933b3c9da97808153093c40c8817097e016412781f91ba2054c05493b525a21ae40e883110eda09a407a80c91eba39247598f2912f637d473f40c9849e07e46e881530152016407a80e912ba4a644ad976f0eda09ac9da92d10d72074418883b10332202c40880c907d600bc6f394151ce21f1442884930d7e269c41946bf90fe213c35f816081eb5dbc35c86e305521db2064c8191e2a49a478840a98d7201643b681991d86165c76f8e350d1600bc1f5895d2532379ca0a8e710942145c729804b05f2048407a8853019202a471493b31bed165e40c8817097d054e6e8824f03f2054c2cb86b91c6a24ec76f4e35902e1a2440886e31d9e1dd442186591d9524ee3568819102e0bec3f6854b0a82394c0ad8ece8b2f5dd435c805903a20c444ad933312763b6c36886cf1d8e3b8c9d8833b1cda3b3c2cb8e2901c63b2ca368df692773a4c714895b26661ab41f986b900b20744188876d04d2206c2fb837f0bda17940cf897b1cda4ec40998ee31dba4cfc763415380b24ed40a98f3b02a63744bba824f1032205c36780e91e7e24ec718880b1c1a38d44d88e8f1c2d38d640c88171d1e3d5a706c6ad1036205c17d81b31eae385c26587449277374412786b900b207440a997750d9e24ec79f895b26661fdc3ea493baeea1b3c3688819102e3cac4058f29097f0bec747415380b24ed46e892d12eea1db413486b9097e256c074893b0da21b3c0a98e351e5638049d88095281639ca0a9d7751ba21ae49688059276a12fc4ad80e912761b3c99981d1062200043ea81531c1a51b43fb8e189c1b4b447a597011c7a4ec404a948f1ced054e3ea85590d724f140ad833b1d0239a40a98e4a92774ccc3568e471c2a51b496c80951e923c9ca2e93c500e239f225fc059276a5dd4356804f1ba2093c10081f90002206c40c88171c6238343678f53127612fc7a4874510224a947478f5c9c1b38c402c93b52eea39043688e0c9c835dd436d898d1ea538c63be8ec09c1b5dd43b682690db61e443b74dd1849e08040008dd103f23b4c70680e71c8138361278201000237440fc8ed31c6203a4a438e0c9c63093c100940f000237441f28e311cf1503e12782011e654e7e17c8e62a4c70f944034f4390360df41b986d129360a443b94ef5a8da24ec1314e3182b24e7c7a14597a6661f542ac859682a701c407d81529bf320643ff88010ab20c443ca4a57902e575c42188098cbe3cba3cad2630fa90a6640d881907ea58e2128c15b1c9d093e127800106e60de46de8ea310123b9cbba82511dd20a6436586d106823bec10a8ef11dee5e24bba86d11dee1b2c77886b100b2295c3ca4ddb902e202cbc18ef90a825b123cad7750d963bc4bb9879484a320247739775000236f421182511de207f437386c90d8e3afc77d9787115e23f419d8a15abae3bba128c8091dce5dd435880011b7a3a8c12786dd042a28541288eec8f2b3b0477a879d1c610946226881b102e) (q (ReplayFast.packedGroup 6 0x1844a6b8e6a800f001c05589ab1be51476b2a8df48157197432b8011003e2a6c70c80bd01562b0c6fc851d1122193457e88091c0648dc31c8ac1138a38a60668f049c07197c7964afd8156129c564d5c91cd52b0e008801f1536386405e89ab15862b2405884f31c06381432892368c9b0fdc1fc8e070c9a4072564d58515f92a961fa83f309e61bc424149ab953626ac2e38aa49557046c2a949ab800e14feaec8df489270e641f4c2cf06963912003d74f07d2001c0558a9b07e6250c44292111bf257dc6d8899d1cd6042405187c10e0a50f426984ef15fa3b843e0853e87d302acba78943007322149088db1094e39aa003d74f01562a6c1f98943128a22149088df910fa57dc6d88e6b158600e42498aab11e2166c2e18ac92bee042c6d889ab07d2029400380810262058a56fc0b1225d14f6b998942815739047188e4b014614f454d881d0cd60fdc33e83f3016202ac56093230fca38a456f40ab9c8238c429e80a301620fd41f9919115360e5c30883e90c4a19144a18885242257dc4ce8e6b28b64a0408480310f821a3c3e1870509a626ac5618a391556170c564810b084e10a476c89eb01561c24a7c4e4f87ca5cb229ec53d1c8238c4725cdb11c932214723c9432e9d14f60518e411c8e02c4057853c9c8f20743cd88428a7b3904718881d0cd619f4723853d0c321f9429fc6110a7e191c32285af0c4a2b7a29fc3970c22250c44292112bee516c940810913e63b6451f453d9c8238c47238a9b103a0fcc30f89eb2e9e250c55585c30a7e2b24311853d1cb23b6451c4e4787ee0fcc26b8e47021253ccafb8ac3110a22344a1899b0c8e26742cd87c12021391e1f983f91c8e266448686470b3616bc2a78ac29c8f0e5c1f983f9133a516c3e085551585390632f83f31e063c045584e319c6238f6308881d0cd619f41f98df5010a595494087e715ee26642a988631c6b0424afb4e31903a19ac33e865d1bea02143e687e7004600441f9810f02364252714c7cb233d38662768e189c4b18449408df48a53221c49185289be758a457b4acf95ee2b3c30c8df29c3318546f94df5810a2922558c6510cae48da555c88524223d04afb4a9b95362ac4ba78aab072e0fcc4a18885242257dc4ce81090f82154c6fa4e0da4da39aa6fcc885242257dc292899c954b0fcc1fc86131bf237ec2a74a9b954a2a6c30a865f1be537ee3e0810929412a96555839713ba22344cd899d0f8237e4a2d8aa49bf30fcc1fc975c95570e5c2cd8df915362aac4ee88851286383c32e8ab09557166c6fc8a9b1bf60e5c3088aab1c1a2ac43218f25128537ee70c8aab1c1a37ea70cc62b154138362e09629154937e66fc8e0d0cb637ea706cdf30c2a37ee5588625154137e66fc861107e637cc30a8ab12c0a190a6fccdf90cb22ac26fcc39707e6191cbaa89430f82221490895f71b6239ac08480a30e0a50f46fad1e9154937ce1fb83f32ab213446f3c7050a3f028ca70451d8a3a147ca504de187ea0fcc22591909bbb14942034ddb807a4caa6e8d1630ac642ea6e6c6f70df60a5a6e0c68d0dc50e561ca870f0c0620826dcc2b5267536d63518825271936be021921e89271a442494a578a9e53542a84a198dee592439e4a15807650aa4d8c6d512ad26363d2977c92fb10cc2c7493baf065ddc7a548fd872e490c73548af9e4e3d7c2ad8f4891033b1c771855b1d9d213e32e9262909318f442144a5902e12923e2c81710851ab62de8f448c0f202c02e45979e7a0dfe40588111e7e0dfc797451b90360df41b987690ede1b4c14844bf8da61dca252c3e71089124e01a978e885b156c75d440390321b5c19788008763205c1f2865f1091094678a805d094e38620e9c7610eaa354a0dec8170cb61e8442141999b92112c79741919b92113478c40a983324b7203dcf031e5e110c78c406583321eac18c866327b6074a000c0a90002110495d84028003019405481e71dd202a40f381e51d7e067c0548323037a06dc35583b10002079c776807b015207ac0c8407b80f63be412892a710223bdc50c8eee87630ec405481e71dcd0ec603280a903ce067c1d8440380ca02a40f38ee887631ab47748323903620641fa9724800302a40f380011b79019605481e7000236f405481eb00ca06460f38ef080cb02a403297750dae079c6ed8efa80cb113435b80a903ce07940328ebf1dce3be41918191037206cc12892770eea295a128c02f12ba4a646f384a101d2039c6fd93711c5907e62c0824e8323206440b8e8e80cb02a40f38ee70152079c0c8844d005e0c8c35f8de71ce214640fc895b089a1adc02d933312fa3b743158559049e3bec303806511020582127c81901e907e635b92770eea28520c8c44d0d6e206447893331dba202c2ac8efb01eb1b5c3ff40a98002093c6e880a91b6a03d4752845303f25dec75483231d5e06444ae929904a1064640b92771d5a1dd40c84251815237440008db501ea3a94229824f0b2e3ae435f851704a107e60fc8eaf0b2e3ae41bf880b1d750dfe40c842c83f30fd440d85f706fe17b42f2819f101e3aec99f86ab03f109467388e4f05f2047a07ac0a901ea3ab20fcc8111d7103d6054824f03f23a840008db501ea3abc07480e71be6389426093b304a103d63568ead08de100c0748df281932064ad040a98192256c3b88001049e) (ReplayFast.packedGroup 6 0x27843028a0313de27cca678e0d06aa3a3e08481709ca702ac29f86450c8e166c7294ad7815614fc3138ad69d030d54a674a03a3d20d541c98a03299e27ba73fc34b2921382e1dd8e0a9cfb0f9c1f282169c0702ac302853e962f54e45014b0d8b46551a56bc605000e550458b4aa5a2ce299a546c6272a8d2a061dc8761019e522a53cc001042d217642e882094c3000403e82371d9526f61be8e028ac33cec2708e3887ef0dac1be800104b90fce1d79668807300e4070c53f015719740554039807203841f98601151a29e21f9c0e100721d243139719262219144de8a790ac225041fb96231222031ca5e8a808073189c73e80e12b761d243c687930f1220f41f28a61262219141dc8941240620c43f88a350c7a004400f80bd25164bd42cd803907e52a363a48627075e20dcba889a6937b5c647d289bc94ab4f641824a07a2ea45a4222916c8ac30ebc1da8a5487ef1d244a089432406244441b8831075e29e45468a810922158427143f394c22b5c503862716190386add83f30f2203821f9c74907ee0fcc3138e7d0c0a4c443228355128622140b981710146134430c8aa49cfb1e44add4e79846e0f7273bc68b00765202739c83723ea22ca320c6250c812c36586863e9ce302ec26b4e6dadbe250a52fc7f514bd380e000825e8a670fdc1f983f90a6a14cc7014e69822257f2729c0ab0c4e14fa725c00106fa0dac15a825e9c8347148d4912512aa433251fc2b5147d38f61d68389246138c61c295ac946b001c51a4e25889a3ea2711d1e902223e3a6fac5a5025e091a58bd549140d2c36b6d894295ef16c4320929723d12bc60038af09417559c5054a618c06180456b4a498c4a18a44e54a2b8c824a5cab349eb8c3215524e8c1332ec51e5608781608d03182c91940e18c3a038233cd5a729a614aa335c16510fa239c1e7453f832a19f433586730cf22744586853f0d0228ac6fa8a49071e27ac3ca8af7069e298416482e32c3a231257bc3f307f21f043e687d1162e380c57b453f8a7e2c5c41e867d0cd619cc33c8b0d0d0228ac6fa89eb004600443b587551bf3046c84649d18a7e20f458b496f8e623b223cac0230022046a340cdf513d61a0433983f50046004433e83f907ca001c58b88171bf20c440ea962713a2059cb10811b0ffe42142ac96230c760514838896f0b221e5430d84410b9d37e64f586730046004433e8a6110021fd408d90909beb0b746fa49eb821227aa558c3af1bf127ae558810f149238344f54dcb8732372a70cc3a1061138361f983f90fc2380e30d85549bf30e146f0d6432c8937766e78e9e9ba349040b84dcb859e0d2c1844dbf859e0d2c1de833e960706cc1854ab5a52e191a558c11115ed2a96003811116052a86a5e8911110502ae5508aa5015503861fb83f32a5902ae32f80ab0c2e00441fb83f3003e2ac40708e2309a12ac633980ab102e2ad433583f507e61bcc242820915620064008935901a12c761c491f8957745bc2af90be835b0ad494540ab957606b432f86790ce61da40558af10ea636fa55dc1ad01562c7221ec0011d2a3d3c7a98e11087a3b5a55ac3f307ea2a8432f84829543197c0d68aa1156a02ac41d8aba9b8718dc2c74aa1835a1dd455086790ce61d4c3b48dbf9e723cec5584acf9ba2452a565c6370b212b268a790e5047a400251fc3bf268928e6250840693d7001c58b49758d265daa4b3d14d089e45020d6ca3f035916e622291448a3b08d481441ad87e60fd42dc864f035a1e841f983f50b721474327d1a30896115422891948b7306b42dc87a10c9e0fd41f989eb10b7110c2248fac835b06b442d48f78076259a327c3f507e65c1a2dcc3f307ea1104339866b0b725c243798fc28b7319ac339844107ea16e4221844f0de63ed22dcc44107e63eac0d684fb07e60fd44ba864f035a23dc221844b1b7e16e24f5cfa71357113c7da48f78c9e06b41f983f512ea23dc6e185b891ef193c0d683f307ea25d49fb85b88c9f0fcc1fa89750c9e216c2dcc3f707f216e242dcfb707ea0fcc8cb8655888e46a2327c3f507e64fdc6e540e18c2a5562003c007007219741fa83f30c9e2ac432f80e08c9f0fd41f9865f00f516e632a864f0bf500e601c80070b3616e471e451d888219cc33586f2835b37841fa83f31bf100e64d5851d007206b40518db1111a266c712469588a657c20d6c51d000e008c00c801107e6007c0d683fd1596134c3828ac8835b147400383970cf219cc33583f50cfa2b3c0d6888d133639ac98c8f090e0a129c9d78b0d20360b04223844504c23d9c101901e835b1474afd8ace80730fcc3238943110a484401c95f71b622674735803101461a5438284d31bba23dc42d81ad00fa56cc51c81b31dd627aa4d5c51d000e1104339866b07ea0fcc8c889ab1f5211348cc86f30f46450c7018647128622140748db09c072074335867d07e637d404287cd0fce467a6fccfa908863ec26f0c4511bc1147628e853e9be70e7c0d995a924792bf670695f695830b3c1cf94e8947f11044d549c5ae5e397a28ec51d07e627145608943110a4844afb8db1133a39ac08480a30f821c14a1e8eeb13e63b64ab38a3e95870abc1e94ac1800e2a6e2dc8646938b001c22084f493570064008808c8b5b250c323419b83360674434451d800e14742d6853d0c8d202615b94708c9b)))) (q (q (ReplayFast.packedGroup 6 0x201a0a9c00102a610b40cc868d0d0e1a24742878f1d29066611a815303a6066421683e11d5a0c44000859706fe25744ad889d26660f9435886a71d391ac600080c9100615643ea8e8d0d4f00b496b437f8d72205c1bf86e287c70f8c10845978fea0f8611a842d0332054c0e986b10002205c1f08edb1d323adc1f186b900b207443b8884512b61dd46e043e1846a10b40cc81530002165c02c83e100f9165e0e98eac87c31acc0e8877112b6205c6e0837f8eea0f8476542359b92054c11a405384ea017c0294235840a3b2a0ccc19902a608d4769884f06fd08d60a98597046a3b2a2cbcecb040a165c3b586a71b91165e2cb81908ed7206440b86a92f151ac6765881707c61e4c422468980021a343448e9a86ff3ccc11ac2051b92115479741d382a607b476541cdad2e3cca0a9c1991036205c14e815306fe074c35887050d4a509439f87750f1207cc702829d06fa0dcc14980011e7601f479988171d5a469c44f88c311361dc4359823504de2eb40e682b1075223f23a2c6112cd11ac60a981d3053a0dfc1be85ed06e61ac4036806b00d23ab40c482911c7209b43b58ba3019a2c7a358c153282e074a348c5e50be64c220e9c1530332000434889f903a601f479981910d62257444e893f005a3722358cf371e321df435b8dc083a727e414e837f1036205c35294250e7e1d143c48f33000e074c3ba829d000220640c889e717ca55c410886b103b237045cf895d0ec222748d38e1493f300044fc942500fa08d470249f9853a1daa457c81b0edb1b4c14687728d230664348476b94c23cda348c29d00024aec10843b180021a441d88e948d2308dc11a8e1086ff00041be836b04ba50944de415383323ccc0a9829d0002206c40b807d1e0600ec34c86911e761acc3bd876b06fe4a9c73b895d09424a6444e8745142a06bc35185172a323cf21bfc29d000201f43488f3b0ed63c0cb4b84531b9201bc1bf91a727fe38121bfc00100fa1a6401d881b1032205c45188f506fe3cf435187e50e8a145c51c476b800201f4781803b053a0df41b5822d04ba24fc44e895d254e5a5c22989e11b911a46781800100fa206c40b87890ed6372422988af045a1d0c4fc913b094209a479e8e7b11e21dc43b68690915f114c3c4800100fa00ec40d881707ba24fc250889b14321cf43b882690d461db479e869190161a423b5c76b00020df42fb836b0bca205c268955c8ed74ffc034851a82a73c0c79b842d02a61ad435c86919e7e100c756442d83323cca0a9c6910bca17dc267800106fa0a741b5825f0efa10b4222845300fa29846e4803b127e226c44f877112ca054c2538e05274e38e474481f31d59054e14e8a61285e07cc0a98e891d5910b6000807d0efa1a4401d82372b1506660fa8198876308e46f741d3800201f20ccc81b06fa0dcc40b8199085a074c1d8442d8d96526c3c6876b108a0ae414843b180020df41b58373102e081c50f829304be10b479d800100fa3ab479b823704de1de45d589db076110b61038eca87631bb414c4199909e205c0cc878d1439074e3d083b083332834515820b040e205c2f6837d143e22bc1b982930be6163c0cc884503a622041a78351085922be000837d06d6097c2f985ed0b1e3b6c6ec8f49115e28c42258be8910322043b0875318e5220663187551b1510b64408425146a09bc2168eae946b30ccba98c2083a7074c72d8c4a8333001c2f985ed0b1e206c40c87a10dce1bb40cc8683154e2a745098761115d28c60008e99046e3d4a515ca0d1d523cac36180011d1a206c40b820b040e3714763802d00b2287c7918693046e4cc444d8771039e4ed41348f270f1a504250fc797143b0f944224a0d8bda17cc3d48a0b0662213c2c84a0b90321b243ff49f38fea2f124f0c06f27fd272e021932e936f000440c836b102e0de434e8a552975209e28485c10a9919ce088816e8a7f001c131825f012a4b12299c37506ce0c1226dc00709b603421fcd1bf203a129c8cb43f5a95a481485640e1871256b2003c00701c1060e31e884a800f18f4003819481570e24b22402385520ee4a5b40078156063c0b38006803f16f4ba04007815614fc4db800713c2007c40b8183004616f44f986052e82554c518946114cd060e055853f0c4e27842de860514565d04aa98a3b143a518452d4023815614fc313974f261a496a00fc0ab136e210a003c007015614fc52486050b7a007c3214011877a39fa003c0ab0a7e008c00889b70fe20f040b383f507f216f4505801914be001c31d858f102e48dc29985fd1396191c4a0920314062a9200cc34b25f100463f883c102ce26dc4f0839b015619cc00c801125720d3c421881714160b3c6e98e7f1d3e209c0c14a0b815614fc4f9974f1282250c90188851416280e3138ebc93e702ac29f89b7149a00e63138e58804727cc0b389e1043e00e409182b5077e0e6c055853f2cda001c0118817070127ce055818e8cfb0ee4bb040238046004433e82db247a373c39d935a93df0efc15a927a9397283450f85af2aa526de055853f13c200e441e8e03000e16f431386431282480c57894ad2cda28d200fc9412416480c4f080390032007c06c8123136e272c9328a1c936f38a4a5689b6800f18142de9553000e29b24f0cad7107a02ac29f86051ca6250c442894124062b5c58b95392ace) (q (ReplayFast.packedGroup 6 0xc1c40c85ed102e256408b80fb031e1f940c486850d525bf4351820f051a10f24acc3bf06fa25640c78ce11b830a5c80a885c92b30e641bc8001060a0c1c3f1811c887b1e9c21e8efd08fa25646ddc5bd010925667678e091e0e25647a44ce18002206c40c84a50f1a083a5f4c00106fa26f412e87890fa52f8e009800901792d66a5595f6962f184c20492a30b8e17c42a74af18c1e02c4b34417d875a0a948f3817c95432a844ee4ad78c5610942744aad844e5d22552c49110e2242c43080ed0956139403f83fb08461222447c69d25390f56714888f07a929e6288813d0b2529b62d28e0e94cf109422b4a61875e297ea668a5ba3ea02aa52ad5c5001a4cba526c0af16b25522524c38b29b528ee1c480af294a5cea51cc5b72ec528d61c48dd1015528c61d78a2b870a1844b294a23910a4844afb922f103d287e1c4961323d119e630581150cf1287601680592412074250cc24d04b20e02509c6c90f7607e2506c7e12af253ea505c2ab25d654e24fcc10f25d605b24f9c075259926fe37b86d103f11fb699385370fd926de188813325ca43524d6c5ff0c85267e1c592ee90ef18dc43b498d8092460c21086a9105d25fe37c8099093d001e003921c92bb001cb79493f800e544a49dc0072751237e00388de90bb001c9f2484f800e4e5a403c00727e11f4e0038dba8f53001c70e478f800e3a9a3b5c00712fd1ac600394f68d4f001c7624691800e558a341c0072ae113260039554897f001c9a944a5800e4d2a128c007263907e60038682804b001c01241cda59619bc24f419180de13220a9ca2d141e288c1578e3680db180c313885c80a701149c7401f82a6007c02986dd000207341074053839a007c36e81530002085c03681cd032209440a9801f00a617b41b981f90cba02340c7800b2c9507e625f81f900da4aec25284d782fe5752252c4a51d7e3bdc000877b0d22257426b889d1d1a469c9ff8e008d2300046e08e8689af00044ae895b113a4ccc87f8e21234e4ffc6f241cd8d22014a0c8c01f2576205c0e681ef131a06420e6c01f00a617dc2f286a700da575c0e686590f364ffc046804309ae13d225fc81b097d1a9e0a9801f0dba29e2128c153003e014c36e80010d22085c00f805325761a4435381cd00da19749ff85cf000e0df41b5800104ba01b40d0881b0bee20642f285f3289e02340ec81d500861a0c40084d10aaa1a8c03d89f304a22f8a353d5d706fa20642f683730be619643c882970b9a07640ea8801031e05fc2cc41cd80da4aec36e941703991a4632e83e7100d1a2630487d28a37010c20d44a58d6a1acc7af43e1a40652b2029c053003e054c1f088190bda17cc4cf893a87c34aec02941bd8cbe3cf2029c01f0dba054c0008213000212941f087a500fa12941f0805302a6007c28d8069289e51ec75186b90eea1a346e0895d113a17942fb87a50f3a1354000837906d60c141608689004e06bc1bf81bc8d1317942f9800106f20dac1828373102e1a44997854f1fb60cfc34481af2f1a06f40e98efa80a7054c00f84a507c2146c3c9879d0eea3a8c00086a71d323a54710868700a51a9e716868d00a63bda28dc7a52f0a010c997837306f21a9a1f0c15300020f8400f44a5803e054c252851a8d4f0cfc49d85ed0be603249df451b80020f8636e820e86ff20642f288170be61f9c3a386a90a9d074e3a3938b0a9d007e0e9801f0f46129200fc1d302a6206c40c801f06fe575c1d8c0072dba57821bfc8171032054c1d894bb00020df42fb836b0bca17cc1bf869f0d36153412f86ed1086197c267811f018206f403d8bc12c522ee21bfc0070002206c40c837e8763001c000881b10320dac1bc96fd06ff5b7434182358d9a08320dec0011d0e3be416f8e54814f1a6c216407b80020ec47428df7047a3b5a00fc1d303ee054c05381bd06fa0dac000823504ba206c2fb881906e6179440b83790be60dfc1a087f112c2282c0a2801f0cbe1a9c3c693d70a3619b434f96fd07c2031c03d8eb116ee2d0cb2a8b6e8d4f007c32f80a702a606f41bf837906e60d04505813f028a2584364806b06fa0dac000823504ba206c2fb85e5102e0a4c96d86a70cda10b426a8e6500f626fc50983f515391a9e003837d0bee02841b5800104ba054c40d8819102e0de4012868300861a6cb7e807b1d960ec45d995d917dd007e00380a702a606f41bf837906e60d044b086c90fe208d440d837d0bee20642f2881710861e343cb87a105261354732807b003e1bb4341401f902e2ab455b8a130c06007a1bfc06b0bda17cc3d494970b1e053c006808c837b08d400085f706d617941bc85f3037a1974aeb89b70b9e1e5c18384d51cca155401f87e8814f054c2f6837306f217cc05393dd03ee0cfc3d4946b0b31029e0a985ed06e60de42f980a70f52282c19f92bb0b21029e0fb85f30bda164c0538153102e0dfc034808d00861a9c3d0977c8d4f01ec90d468998fa2f146708ce5222233b21bfc5ed0be6164c0a9837e8b2f1354216c7970e7d0f8600394bb0a9a1a7c73286830dce1cfc421865f09a908d62f6837306f217cc01e81f7011a01bc0358069067e08d42c887a906ff0dcc1bc833f1cde0df41b982911df638b47778ebf1d46157c13689ac846b17b49ee865d0f5255820e9c1531de106665ad870f16b9054e0a983e50cbe) (ReplayFast.packedGroup 6 0xfec4fb808714cd1cfe39f89e3140a267c4f8473f85564bac4ed40bf9046277c05f8dbb136e1cfc15583d311ca221441d89db9c5e294239fc9df017e26dc0de80d1104636ec0d2819f14020f4c47288850e7e205c1d0830d24aa197c412867b0cea1da40de8a01142a003c00e80bb031a06141e385451c02082c9b7473f837a280433d866d001e19fc0cf801d0fca1cfc05d89db1c821484528ceeb15fd26de2db89f08b2f19d433681a1001e005c0cf808d0de6084205fc9df1b76166c41189df001e06940cf801d0c2602fc18697230aa648541d08a89136e02ec155859708125baca3a85ab1589165e33d86750cda06840078017033e023420e82110de613c42cb40bf8c26166c0a980d10cea19b40d0800f002e008433f819f017e023410886f314a218dc284854f083a13c400f8801286237142a2817f029129462d585bf154d26de2d58b08817f277c50a82f70c26166c411815301a206f4007801d14a22a2415580bf0be649541d380bb162e5acc4db40bf90460aac0a9802113be005c0a786750cfe201422087e1037a0684007819f003a153c9039589017e5bac56489b701663fec7f3895520192a262d589f694a3184c33a81a10cfe067c6dc955e904728544ef8153037a2794b678a8f14a2166c2db85ab0b7e2a0c5448a6f0a1238e490a92070f821f8453a8a9701661c5c4114e398a12184c33a81a10cfe067c17e854d1b735624400887694a306f4b678a8f13ca003c00e80bb015e294433a867f10021fd4815865b204d277e0a98a15037a0d4a0a9ca15069a054c0de8a3713ca034400781a30042069400e81950176063408d80af021e36e41e28fd70702280441d83a493b738e48b241539cee28541a689db1caa277c1e28e6f01a206f400781a3004206940cf801d1096211432e865f0cae205c05d811b070220a44168e41147a4854b91815309aa0eac57889b69c8341a47eb823d20f528f6088810f1479277e72a83c51cde03440de866d001e008433f801d032a20ec32e86570176046c3f383a524aa17cc7208edf0aa238724edc9df070a39541e28e6f13b60eac1e588e3240606840d28e3713ee05141a487f129ea17446e64e77942a0d3472a83c50342068c0d28dd7052605fc3a483490fe239bc73b46418b7a180c3204e77875e0f4c8fa88329cdf06840d196ed05560a4c4ef874913da0e14736c631249d39560de818c942b3954b6e9651037a06840078017033e0234378848108f211b450091312266438488991370d321b1403385b70b564c6c50a4e55adba003c00b94589c5b0f3ca6888149403280454982ad13c906f61ed81bc885b13bc86f41bd9c5a10b40de801f0cda19fc40b87e70bee19ec007801d017601ec057873f2dd6385c27793231c41390640b8a4f1b7302bc0878de8837b10b4336867f1c5a205c3f38db9037a10b47168817140a007c4ef89fb1086180c31386f1250259444c7834f240646ec4f1442d9caa38b41b588170cf619b40d2819f06a20c1c182842d0f820424720807b2942281272dc7f514d139561a896509ca711cc23e85529c5b0f7c7164e399c7208f411c90ee9c83003c00e80ba9c733fdc11b900a9c5b068c0d280d10701388670e8a4f0fa22bfa70ec7cd0f9628f270ac61126a239aa068c00f002e007405d80d09c23068c0d2839b2e165c0c1c04e0d8e760e8cb854e09884a4212702c3c1073a4952701c39b001e068c0cf801d05865394b854a0185560abc5004e0194022ba475a8a2c9bef37fcad24def82ee06326f2c08d042127462d089d09b930ebc6e483909bb358bc7ad4dd1a15e42ac87d4dcd871e594a6e4c99b11da5d124b7c2b712dd371633a8017259616526dcc9df0f9a28124dbcac51c6e29d2179c2f307a5256636592c88cab465c72086551f6d17be0ea92f88a8b565cb958f6d01d23f420dfc1bf07320ddc2a294e8887b17bc2fa858f0cba51020dfc43d077e489c0df8dce8fa70d5473641bf9b720efc21e839924aa151412d830b0d4606fc39187a8837f15146dc825b0616209442481be8f1f0a5c3c78290837f36e42a281bf0fa6096cabe47d3877e10f46e79226837f0efc21e92271b9e36e41df821f073210f42a294a304b60c2c35181bf016e02e4394893b0fa6213ca649764837f15146dc825b06161a8c3e087051b8a028c1df843d28c2087c1cc928529461cf433786f71b9a1f4c4ac80c7037e012476894990fca02140c586570cba197caaf854f1002208c6e48b5d17261fd44db4dc9abba47ec6864dc5908202126dcc21f247933866dc8942937f1cec4214959824601cc4f74545843e10f41cc83bf0a8a5034b9f83808a8b087c2a281b323f9152e42d8fa68a8b15141df821f008a10f4a5187d30f1249ba2a2c3bf087a1c14015821f07324a1402294a30fa6096c37b884f094a580221ec39906f2205c40c8001060e10f44de86a30fca0e641bc8001060a0efc1be843d04ba563418389bd0d4604243e0801f1036206440b85450a96045c3e98be9094a210c0c5865f0ed6528487a89d48ed707e44df86c7090510f621e865f1dd910f61cc837900020c14183881b06fa17dc40c85e5102e0efc21e805301820a5c14884a50ed61aa42678791108510f640b884307320de40008305060e206440b843d007e04643f296fd042d10f61df839906f20004182801f0882))) (q (ReplayFast.packedGroup 6 0xe0253ac79b036320940d84a6f85aa5452534c60d09221772533c2b724a1298e27680ea8a6312f425885310bf5297e0068009029d196632c847b0b9929761c488e311ca482c44291ef02ae05c252cd08902aa3e7a216c619085928660008a18941b186c50646738c1619ca340c1150d0129460b395b690b7112c42d4a13834a284a43bc5c110ed28b631d8a7880330ef400c48278c26209a4ffc0450fd11f7630e87dc93f71a749c6480786de201a4bfc4bb12fd26f61b589bc8647068419149f18e523d424b7c0011d091ea676687a88c571b5ca03456f8c5615ba1bbc3772ba50d86007836083831a6c0e042e780020b9a403c37d100d1efe16b87be929b14342a746ad929a190a180c9f10346069414e86ad06020e6cb858705005625bc1ed8a1692df25bc5198e0305522c624b7c29d0346067c1cd825d01465c2c38294e086031ab44f881a3033e0a744b7970b04c247f41d180a3060227fc4fd8a9693ff0c0405182a5146627ee3088db1111a266c940496f8d5a27c44b789ff054a27ec5164a17902e5a224ffc7050e621ccc4ff82a5142d291605894e093ff0ebc1528a3307161834ab6496f8e0a25bc051829b29c22a5a4b7c70513e2068c0cf829d04ba0e8c1cf8a971c2a28da356c96f13e2068c0cf829d0d5a27fc54b8a45111a266c735870523fa293eaec8a36948b18440d1819f1b623aac051923b146d27fe0d089ef1c06599a356c81713fe1ab24b7c96f13e11ab60cf86ac92df0f240cf8a450d5b0e8c4b786ac948b0f2417a8194948337fc8824a27875e23f2500c6311541271e70881bc9367271c06780cd1365271e50d80cb138d27fe1df82b51c2127ee15782a9141d27de4fd8ae51d6a289a4f8c29d017d0a6e14d89f086d3182c08a8a3485370a6c1b4818e93e30a6c0ca49e9875e2bc24f3c2fd06a527561d08dd28d5b003c00e829d0d5a280470680bc8537197c41f883b102e003c0d181a5003a06340b39667053602ec05e83a31c1a0e0414e83a7078e0f140c289d515d229f450d8a5907120f448fa950c93ab27541c483d111c6480c52049d595264df4507429b9076599c32e865f107e1ab44ea829b152629f453a875313ce470453785b7150627a4991429b90761ab441f8389075e0f4447192032cce06340d081a3034a27c43188c07148220d41e3829b0fe21fd40bf834914c527c641d86ad107e0e241d783d111c6480ca6688e5110a197c4ea818d02ce19743288617102e2af4570960715b614242fd89e913ce2a724f4c00f00422c5c204811b0fc2178a4eac0b1135a599c53e8a930ea6408a4d6d2eb2af51e7e1c489f88f171e2c3cf82948d5b068c0cf829d0d5a28041d1825c8d5b068c0cf839d04ba06f21b4c167102e3812180ca3705ea29143568a4e85eb197417a830106d2067c4fb4369860227a4336800f004219fc52e430185ea27a40d2819f075e0da41808305021226b41c481a3033e0f3c472888514a205b4051826504ba1ccc14e8aed23f22c624d6c3af071228144d683ce860327a417a8369075e0e240d081a506c60e7c5028301079e29a447195ed0682480c0a287f11c9a27521b4c66d001e008433f87e70236293c90a810f1c42423a180c36b06d227a41d782f50c6e0e2433a80172b5a397450f88e715a62bfc43e86150a1217ec18092cb156e530c2c785bf024a1fc47168163089a45ba17ac9e90cda003c010867f14be50fc4f48a67075e02ac50f88e5110a0bd43f88e5b15fe0bde0a296a685eb27fc775839f05ea0bdc90a89f094cf27a453383af07120f3c13e88e50f822214afb8109242a390c1c483cf11c6480c56d8a8f8c6253d2533ca6713d219b400780210cfe0ebc50f8a8f15fe1f9c08d9214951f18dc1c483cf143e238c57f85090b262a3c0a28e6113a9208e3e08822951f29a45788ad3151e47b45764a8f833e0abc15582a516322814519873323fd29763f3811b242a2972544c3c91089299e33a867f10020d344f4866d001e008433f8a5f8fce046c90a8a5d147a2bfc3058a3494bb387451e94a094a355ec56945ef869a17ba520cc07295a28b250ac3071bf60c124fbc3af071218444fb49ff875e0e240d2819f0c2209f49c28a3493ef09f49968a3493db04cc86349e9875e27a452f8b0893d30ebc1c481a5033e1844530827d146a1f043e6810914820c341cf8a0b13ed0c0600780210812481c2f183010235279e0078017088216fc043808d1f6d278e1c58f4d103d277eb5a88e284fb09f41e749db8b7a554a3fbc5ab0fee204a411c10924291cfe2e88e8e84e309d4138911682a7189c41b40bf82a6208c05f81090e7e0e1c15583d3135b02bcb20499f815e05b239fc9e307520e243fa83cf146a238c2e889fe81a316c44d640bf81a21cfc40b89df074249541d381a5033e0c343f0882302a602fc4f18a5d100b38cc47288852c0d02fe068873f102e277c1d09255034a067c18687c1017e208c0de899f0fea20124cfd6ed14020f1c41d8192900b204ca6883d28e7f02fc4118153037a19d4007867f003a1cfc4cf8a0514d20aac0ca80bb015e40142e0880516121fdc806499f9046054c4cf89e3136f0aac1e988e5110a3baa4cfc82302a61cfc411838b2b5a23a448188e5242222141d480bf037a0654775800f003a02ec47e8af1133a1c144f487c1162e50f490a89e713da) (q (ReplayFast.packedGroup 6 0x274c57946798fa219e24e9c3eb07e2182c08885292c0d27361f883ed0c5a1fccaa594cc93932bec15791f915b9270ea67891714c921764e982af23f2272228fc40910ba1f049c885e30e0a147c9914991854a26424dcc8db136b2684a6649af935e12a41d7838b1bc126be25483af135e2bc4b6188fd0c220fcc5638af30e0a028ca0d49af895226bc308962907e20fbc05588e3120a18c456e49af8c2212a448dc3af071628d4411827c920f534c8f4464d910a57ea254c4a90c5e246c483864d0316275a326c18b0c5e0fac52589cd0b8e0f941f3884113a657643268ee11372270c4d78409037e21744da87c10552209c8a285ab139d292e317861107e20fbc7218883120a18c44e4490792362a6453f863107d60fc41f78611120a241c5558a4b14ed2aae30883f107de241444184a1072e18446d88171014604240888ab494cb18c41f683ef0ea6138a326c3eb07de193248dc83f123629fa525c0b1095526c63f09214923718bc41f89bb0c720fc41f683ef0c6220ec54a875309c621844d2925d2a361fc452987f312362a2c30585c5028a2aaa254c62f09da13cc254883f07da0fbc53b8a7f152a18c43a984e31226183c4d844a987d60fb41f78a4b153229dc53f84a91529292e1f883ed07de292c5328ad515a218c43a984e30c225222532c18b07d60fb41f789d713a612a6306870d0ea618c4254937f09c5292e1f583ef15de2afc3268aea945f0fac1f7957b0c1e2b7a317c62f107620fc1dd83ef159203345698a9507ea3d6c7588a2f24161fc43fa88e314ca596c1e185ef14952b4e3a9948a959318bc41d8aeb107e29fc32e86510c6a0eec1f883ef1c7a238c9059203120a05ec72694cd0c1604943f88ae3277a2b7248ed49d095518be3178ac9123a2c2a564c62f15de18bc5648a991082037c58d4ac98c6e18bc32e83bb143e02ac4ef8b008c5f18d4317491d87da16ac2b3c91d0acd2a5e4718a96956b2a1458b8a7695574ef45424a9787165662317c65d07e20fbc3088397120a236c44188e3131e2244afb91e9103e04243e0862f2a0604bcacc8a85242a2a2a317d50302ae05541f283eb07da45bc8b584611f3d159e1f883ef0c5e16ac46d89290acd25763868e6a8c9b1c34326491d92ba24bcba346098c120fac1f883ef0f9648d448e456787e20fb40978566952718eca61452f87324d3a296c52d0ba614ba50ec6d503210c6618c8a1c94fb0b040db86ed042d299eb1187fe949f09440c44a3d869a538a51bc21f06ca0b5412f8a67008e009250dc2cf1c3127de34185d51501279633d92972d6d271e16081b32b8526ce306970c93630fbc1f888da93334ddc92392f492bb174c2e889578fe61592486c385021e23aeb09816c91bf0e5c5f3485d8c3252844ce81091332571c98546898e4a01521c8c5b107221a244cc85d7121a03423d4c617105d1e96364833127c51dae022966302391ac61598dd68d4f0f0c15c834f2a4d1a461de82b91c7e54ac0ea83750fe22c4c149468387721d84988467f9c8616c455a467b8c025c3233ac085194119b618c8563224518ae1b692568b2f23ac48686270c06191229fd203180d017e136805f0395132635186f900a9003e007876a87bb003c29f43d7801e26c214cc00f05310c06007895c85eb003c46f429b801e18aa128c00f10b907e600787a8837b003c35841a5801e1a9a0d1c00f0d2106860078682833f003c26440d7801e255a05fc00f04a1015600781f8804b003c012402180c6500a00ec157216d005e0ab815b1ef5003e0078017017e06840d181a5033e00741cd970b0e0a00ac1ed83e5142e577c107401d832a003e14d8017017e035c701866d0cfe00743f3830105ea2a5c51b89e5002e003c010811b021e41fa00ec0d7002e02fc00781a3033e00748fe80552479035e00b80bf045a19d433681a1001e008433f819f037a035c10682110de611041ee87e707ad0f760d0819f002e035c10682f50b2d035e17a80d707ba165e1a887a487bb19b433f87e7002e06f42cb844101ae02fc116800f00420f5e00e80bd05ea046c25086150f4a0e6c1eb970b138e132c2f98555143506f600b80bf034606f206bc017017e19d433681a10346067c10786f3090211e406b81bd837a48f44fb40d78cea19b400b81a1033e083c379844101ae461c336867f0fce005c05f822d001e00842508aab1435035e33a866d002e06840cf820f0de6110418080bf045a19ec0d1867f23fa1cf425082f50f4a062c0df80d7136640e41ee904094670ee490b49e58f9a28da3d2c29b0f4a0a6c54b80170346067c4f2923d1bce47f250dc66d0cfe1f9c00780210236067c51e8e2120de0f7484a41bd802e068c0cf94470379005e00b82bb07ce0a6c4224a0f819a18cc17949e585ea27945498ee1152d005e1f3829b002e2112502c65f26f927de17a87a5949e2a5a00bc2c1002e0f9c4f28a0f1d6a29f200bc01705360bd44fb401787ce0b143d2879d05360a7400b819f003a036c5648a1b1466281457680cf1fa2416411e807c94370a745698a1b25ee5d444754ad3853a4c543204ac9ad96028c1d783d111d221c45648603262d2b26519961515d92b1692f9746957b14242e08592956f0f1c50b4aa7836e584254ec9dd2a922fea541c61d105d29e63f994cd0b5625c219cc2150082083a199c3390666) (ReplayFast.packedGroup 6 0x16f4ba795d92aa6250c5dd84931799115e77595fb17e90b9e1e0816705ce115c1cd926b1c8d115e28395452bb22eea173c39908ae087c0df82e704be379c12e44578c06141c31295450c8216f44a195532eaa22145e687c108ae57da545c3fb08b3021c3708458950b57646634a7f88121734b9149059b163b845ff44979452125c421468387d2342a283c62714fd125e31386030c8a250c44284972ace30943418cb4892f180c3138645128648444428a85092e57dc4ce85bd2aa604243e08dcb186d125e11686030c4e19144a19211110a2504901877507721a0c98888350eb657ec6d88e432bee267473580a502161a3c3d5871d12c6125c2838904950b189c5429543174d2a1630186270d0629feaa18bfe94ef189c3228943110a29fc33e8a7694ff559c6634a77aace3092538c6272a8529965d3867d181d28a65328da514e231d43138a29056a18143228943110a559c6648351037d29c61dc86052ec1299653286270c0a29c472b8cc894e3181415e86270b7a554caa38d0d122a3042532cc750c0a1a0c6c64a53a41a59c46864a47819a3632514d543182128569358942925b0d2c4964a11972631d41fa8d8c93fb2e4c63a83b71b4909de1dd92650196086c75887f104ed273e6d48d0c93934a0461249c38fea2d5a4e0c1bd146d26ee1cf81b3059e2852153c3af054e47dc75e4101820226ea14fc3af070e52b414f91f6937701dc0a7492d87320b3c722856490270e2c8dd91f52b59165e2cb88b28b6705dc0c7456591222684726950307e31fc4092801087df1034aa643ed8d521062002c0050c4e18141f883ef0b7a4ff2002c00507da26ec57a43ed800a159454883f107de0fb458a86111462291c49688128acf089417a43ed800a159454880ab000a0fb4566856515220ebc47188e7240621f42d98a47021e24340518567161e1cbcafa95b1155d159e00285650ace2a422d9c00507da2b342b28a9129f61cbc2d943ed8c1e0fb248ac34b037d159600289c115ea0fb4308860f162a2b3441e8b0f010a291c1c7810f15ce29944e1875312262454430835b118e21f44d282e32b6224f43e08aaf1ffa2c121f6c3ef07e215944828883000a0fb22b2c0050ac9270600289bb87e20fbc3058085148e569c441892d8aca241248ec31305e9240628793d090430b249ba4813872e1844002888311c6263c8da83cf07a6208405183ab053a08e43828813145122ae1d59656902751c44fe43ed9d560fb239fc3ad1bb1198631d81a3031118be11182211f9918262f184d08b672c3c2b3cc0715cd15963188ae689d7245c275452d869a5242254c7f310250fb6523800501090fae089852c800b18bc25483f107da001431687f307d629c42d985a70c22159454c9291134620ec54a925d14fd0fae00284a9031616ac3f9862d07e20fb42b2892d12060fac4e489c087d70fb42b34005800a18bc54583eb0316273a22bc1091b950fae002862f151612a455486350b7e021c1f5883f16150fae1f583f107da0fbc30888db1202115a2d9c0050c5e12a45388a8b0b4e0fc41f683ef0c5a1fcc9d540058cba2a7c317800514ee18bc2d9863114fd16ce307891c800b18bc54f8a7f0c6218dc39f8a9510762a642548a7107de2a042d98a850a1216fc3178a1109522a5400f84f107d6001433083ed1e5a465c8d4943113164aec80e91bf224a073c15d88ab22a2230c11c82b08b6716cc304473f8c5e2a7c53f8a9f0c5e18c453287530e7e270c06f891310c2294c1aa89bb110a26940a288310fe247a4b538a84939316fc4e4491d87d60fc41f780b112392a8e24c805487c70f8c1094a9f953e21042548ab30cbe16fc5514a9f83162ae425489c101be2a7a55cc5bf15a12a8e0438abe8e7f0ed44e1452d8fa214b2317c62f15aa12a439f8a9e9047484444295f710462672317c4a915aa2acc56a84a9075e18bc554883b15725b0c48d8aa295a312a40438ad095ab12a42df80870cba2b4632f8abe957b18dc55e4ac98fc2107a55fc3eb07da2afa563c01f0bf5246e308891a957f3edc8d4935d232d2ad69ce92cd0cca002420e4aab883a209a547c60f1b9928be36a90f693af02c41f949d3883610640049472939b021c7db49c987d60fb4b5c49b187a62c44af449af821226c242ec2af28bd18be2d589cc895318bc279885d095213b45178ad090bb18bc27684a910ba28bc55f485d89521cfe1d789c28c5f26bc317873f13ae12a41c4862f10b91cfe4e984a90e7e185c41d89c9151e0e245178ad124a62afa547c389151e16ac0558aab160d2a3e1578a8e955723944428a4a951f0e241d791f907a223944428a4b0b562b8a525c40928f23ff40848825297205b24e4c4a9071216dc4e4473f8952274c52589af13d21cfc56a4a6b840e0814246473f8c2a12a41c48a8f14d602ac53085b70fea238c4728b0b1602480c44294790e7e53d2547c4a9015629842db88e316162c0490181452d4e1fc45478aee939b0ebc4e6485d907621724e9c4a9075e26bc4e680ab11c6480c4e98b0b10762c1c6038ae293a712a405588e324060ebc57889af1496274c1e483eb031a2aac56a8409232d2aae0b385090c6e184c2548817107617ec5558ad1180e2afa555c3eb07da10247fe8499232610cc05f49d38952274c1c48b0110762722525c4a90b3617142e383af139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc1d783c70a3236346648631121a493c051874904c251440f5927a861b115c186464188ae369415288411a7d115e15782a91a7e31d40c58457172503c603286831a7e1eb403282e70c821a0c69f8389078e18e41d783d111d221c43e480f11ac11f2603286831a7e0b9c32088571b4a0ebc3b1838907a213c46c691ed1a1a287c6cc863111c6480c41b874911d221c42e384092a6a0354aa6807f01e6028c05787c909a5215e03286831a7e2c746c646418c82019463a8d8d019e1d843188a3306b2493a320c0650c8234fa3e4c7331821190603282e70c8221044fe47ad97260194523961e8ec701943418d3f13d235e2341c0650c822e4c5088457ac4e273a186c8411b490906120830c80cb115c0328003136e1a0a078c0f1278626c2341c4a113ea0ebc05588e311ca480c9088e6b133a2ffc3478631299e20dca7a87590eba50bc3d5864c88af019422b8002892f1d8c4b5885688af0ebc3088a3b0d062fd2032c2e70006019422b83c90f5a06341e1838b02ce59b43a487c9055e22cc5188e6d092d22ce1c588b28f9318440b3968d0f92146465a83af0c6239ca3e4c3af0c225a341c583d1124a23943e088852c0e57dc08487c9198e0e7ca3082cf15211f261c583ab159a007ca3091f919691eb600183c9031a1f243a4800300ca115c1d7838b0f5a0abc45985190c2237347368cb48f5b019422b87c90e92000c1d7838b07a2238c90187ad0a3218446e6894f196922ce7368d8a8f93000c1e4818d00060b9c0328457075e0e2c1e387c9053a0abc93d88b309e251440f58a4091670e2c6858df70c2237340d98cc68f930b9c0328457078e000c1d7838b0f5a0f4427882b711ca514493d81eb1bfd1eb654480028a7f206497e44578006115c032853f056e087c3e487ad152d1f261c58b830c62204c927968b16ad1eb690587ad07864b0a29fc38b0a7e0abc5c8920d0d8359c4685453f8c221b04b4683ad056614fa306cd8b1eb62e4222bc0650006115c1e38167075e18446e684970c621a0c65587870c191a0e30889d68a7f0e2ca2f83d11956537447244578006115c1d788b328be238c6bb853f1ad1115e15780cb93d235da032c00300ca032c4db8ba681973d6447188e524062214775868280cb019400180cb0eea08b4250838b08ae288463183af0c62493c13e88fd0eb21d743e487c30e3b1c74326c96510ad115e3998f5911c6239490188850c2246d405194ad2b26245a078c08701e1032e032800301960b9a1e5d5b11a9d032e1c580cb18e6494c63143aba3f23602065c611054a0eac7ac8a49124a239438287c1110a46d4afb80a30212032c5668ed90c99032e7ac88e5110a57dc0848611236a028cb0382a5075624943e08a490e0a185432f84d501961974b9140cb922a365c6ab80cf0eae2afa032c00301960f2c22b8889110a242c47280651156318c7aa8ba680cb3d6462c4005800a01923e3c0050f8d2166002885890af00144994853800a24da331c0050cc5214600288508e0f001442b44ad800a214a1e5c38b095a31641e58d68895b18441c5957b01622224446890b133622ac63184ad28b61c144ce89c918d21f0456d460d902633c2065c00301961c1c3068ee117e91836157860d0e1a261c52483ab174d1c1e6bb8987181d032e0658611055e1c1cac28f592d1a0eac4728cab124a292444287c10e0a59a4afb80a3126b042476c40cb9aee22ac639400385ce000c42080ca920b5ca49ff4683a95a2ffa065c2e70d06032a46cc5bf0dc22052341c18b11b22e4454283991b52342c341856491b3062c77088d9120a2caa46cd0a507360ad493589a1170624d4a2688d8926b57645a44915ac523602482c0df120919363088eab1c8632f2065c64d05ce062c06e876f110224d456680cb122924d6440876f126a032e06583e5209524d659d8b9116e22e0c15480cf157d2456b148b888c9b0b9c420864c91b324545ab47adab5e38a467d464d85ce19340c586c1214a0eec22b958f12091c4e31980cd1541193617387070c9a062c360464da4ca0edc448864d1aed1c1e639958518b11b065c8958516f5090e10d82a1048519060c582e680070b9c001884482bf0f1c0c44003831a18e4001861509e21904b148d351a5e057c622851917ba3bac0578de3110622249018871289a33643608ab91a351b061e3808701e603b414e8237018e01f40c48dd70372159a28cc3c702ce1ccc1cf821f056e3b344049285137a02e40d294a31b81057ea568eb513422f7444287331b62028c26a80f9891e2a02001cd271a5e0014afd888d133626743e080b129c21c1c389888710fa222448588831222480c3088a870c62124453486c1095613fc3d6893510a20fec28c88f11a6a2364309854d0006042c07c859b02be50aa56dc39f05823c5c0d9811926bd2b56405878295a3021c0794acd89da2ae255fc0870dc24aa255cc5c70a3d2ace8f88db08197032c0668c62955f2d9c06f8d2e8a4f0fec2934aa98de21e9a54fc38b07970eac15283cb07c2238a54cc7332be92a5616a82509523000418646c18eba20c436084e285cf0b9c0ca4a29a94651840a7491798c632d41d58dcc8c83576464a4497856e32d41cf81f903661c8cb0842e785ce125c6d14507a842245ca564497810a576466242e7892e28a40c78507056a0b9a283ca710c06) (q (ReplayFast.packedGroup 6 0x11542278fa895d7181457b453d8f3654fc0de40d18a7a0342574c11d2be52b9e241804309152b962f08f0a95c74a1402a4ae1873e3c7a56fc7890f2610ec5f1826295bb045c903496b8fc625aa56dd16719f12b468b38d06959b0abc98b4abfa2ce341255cc61d06012ade7fe8dfb24452abe20b80b909a52a5e35086f29523087c55b4a8986ea514a543c04726b52a166a596b719491046208848894ef010c9164a6982d254a24a7c94f016e00924ebd63513ae1212532c26304c2012c25f4a5380e24ad2527d0271f82038c82e4a479f723ef43bb8fba85b30b64a8a4a418dfa5a02514c147027e0092510c1b3058247f2508d39519321f2c64947298e721ca402a494f929e00924fec21f056609724fcc7fd0db527d625f80750b29275e210918b0d3e1a948ef49c988661ba424149b3897e285a34ad5370d2a38948c849ad875e0ee4b634993878e293a1c8c113072125fe0e685fa92ef55ac4f8496b882a5d5a4a7c4bf25e122fe95d949b24f5218e31d80d310c60942440c2d5067d218e2888fcc90a70b5450b47c9843e0adc12e46c1891e028c050460d897e0e021e5c075004903f60658065107e20f41e58da101fa303415680af010a589466245238fe258821e5c0cb00ca20f407e83cb107e18145388a652e9e189c4a0920303aa0f9c1f2818f0d2258840bf87f116260a521e5c60514e2276c5e6416f9c9254e207ec0cb07ce0f940b781bf043e0f6c032883f073a205c0c7944107020f2c2918cc5021e200c68487f521221e6407e841f023635d402280b1202d0f2e10f83cb0a4714fc13385232cd90f2e1e5873b24a2028c302970d1282250c90188850ec626ca1e5d74f12821b04901916719e105be06583e507ce0f6c032883d107e0e74a2083cb02de18346d08c710eaa57fa1e5c0cb00ca20fc1f283e7107a0f2c3068da118e20aa4ade460d8c0a29da0b7c41f0e76205c04294fb209a09041c083ab0146092c30681090c0a05bc44289431c3d1b064a0894324062214b5b89b287970194065883f107a0f2c1f283e7073a1b043dbc1b30c191b060658065107e0214302810912d605ba306c533298e0c2a1e5d66b0c0a02c46bb867d18b10eae0d9923d04c220949f64121802a00240904359a03a45440729054848316f46ca40f1a04a40642928fdc819701940ca883b01e209040658b91075a362c30686332416238c1c4835910a60f421accb91129e038436040cb848203c406580651b160ebc318835910a6303c1c380af23da537c14f8d0b11c631cc1e2920329ea27e43f885ef198d0d666c5863102ce205c1d1841f0e761f041c483590fc2331cb2d924f11ca220446383c7043e0e04163810f2d450d660b38d97117e1f241e3821f154e58441c081b30f6d090607882af0196065403283ab07120d6443180af07120abc1d791f907a228ec47188e50ba2480c442929529ea05b43fa810919f627e41208cb486b30e24157841f0e761f841d791f907a232d4473887d0712043c4fc83cb01460d621d5c2af07120eac45fd2eb2c0d218e8fc8bfe8f0b13b420485c7090909061d094fb059e1c14412824081e3032c0ca80651a7a2abc69e8d2f01e20a743e488530746107c39d96110f8249440d381b3014632541c7810f2c7a0b92078c7530c72059c0788c45078e1e145ee80af0726218c69a88bf1a3610242e38977192a043c0b688831112221c90189731192533c92e878306b6202c17149778fc253ec2a9870502121e044bb816c917f1b846a08ad090c702bc088860b0ce616dc4c98887018e21f4b0d81888f0b205c1d1841f0e76272410f83810f8251841638c95071e043c1719375119634d4431887f02da56c40518d1b06b310249cc40f18ea618c40678a81295a008c55f8a33091e26843828d1b06b2221427691e901e1032e3c280cb0f0a0abc45f8b1d1ad122fe15789ac85e7033417947859a7a349c3c28b671a5e03343198e290ea64b023c2cd3d1a4e34bc3a9878510a62f743888e5f12ee1e023c2cd3d00ca065469388bf078e34bc31887530c72059c30b88170746087c1c087851a5e124430780b102ce0a744bf8c95071e5adc0878aa1110e031c073887d26c125fe91e8dcf12fe1c142fd89cf89fe527a3c2c19500ca349c1e386310ea618e40b388171392518464a838f1542031c3c281889393336440187f50cbe273a080c10105211e1603281951a4e02c432f865d139203045ee901d0e22397c8108889104a25cc3c29024939304946938065032a0f1c31c8167102e0e8c10f8381058e272464a9679071e5adc087888710fa23240b082e3101a273e159915a9393349c0588065102e51845148cd910062f8c3fa9026917f31143e48d271a7a1d546978631019e22fc1ac8aa09367459c64249b18146564a4b5c88512865c323abc7572725253e6398707172124de39b872700a9196632c966e92671d5ca5e49179ff2038248ac7f519b1215e1e1950a90a7215c429464d8d1e1932459d5fb252e26ca42bc2ab055a34f2429cbdd055e303a3e4c7c9188a0abc63947c9854a0aa469e47adab7e268a3b1c38f02e51c1e1c4817c8d07376c9ad464d8c9a50ba320c70710a5115e301864525264c62186c885240103c6a1c8d3480cb0b9c032876301e20a7422b8da509e2190463a830d1a7e0aac60883890d06294c5c946838712) (ReplayFast.packedGroup 6 0x51041ed839b031e2c5409e82210fd2341c5c14d3d8366271c10788b10b1d341e1bf92ec97071bc428485510aa617942308cd9138e163a57bc3db057e332428481b5007a063c130879715ed299611a80f116665b3c31e884914ca32542e194410c36205c28482bf0bf62e0c664d32f16352e0e0058043007e2e0c24f85550cde5262532d6cf109218f4078823514ca325631d818e990b08840504affa45a4c144174a658a12186c63f8b93011a29942c994c30daa11849f1854c94cb510430d8509102e17ec5c98c7f07b60e6c53280990cc22bfc24f4a658a12186c63f808d057e0e6c53284611991299630d85092abe153407d882514c931fe021803f0a9d2e4e035806f298508d631e8cbd046a5b3c31e8b17046a18f4b678b3301e22e4c15f87330722341a5c9c50907b60afc1cd8b170a8a024427d85c31ffa102490387992982210c584c0bf08661ba424442358c7a32f411a4ae18c7a32f221ec61b126e20bc38180be867b186c3fd87fd126e2a5c4178335044602fa11ac0f10a125b3c1ed8b33057e0e6c31e82350b8634fc584883d14fa1bc473e82151da20004458833d2986165458785df271a004c2a8942915c10cf64588509067a01dc21e858f257232542ef8671256a1f9c2a84b099a7e0f6c15f839b09f215149ac8843102e186c3b78b0928522f8c63f801b044206cc12d838125c620ba584c61b0b8614242a8854f104a2c2424586e9017e4f8c11194370e052c2645893fb042908d631e84f52d9e18f458d96cf057e1514599823507224d6453e841d107a007c07883db073602f4110838116123b443cb8a209613049405189ff2cee154c2cd86471286251443e971315090e4615f8009036a39f4b7f820c846b03c4b6783db16660afc31e8235288213f400f85091086186c0c7863b172617ea11ac2bf001206d464282351cf903c631e8cbd072203c4b67863d1a7a2c2423e846701162c5c6644b099a7a0e4407896cf166618f415f8b170b9e13ec39987a12c9a2c246644d3f857e00240da8c7e9a7b0e440788d3d09de5b3c31e8b171a7e11bc23d8e7d036a210c39d928d09362c5269fc63d2d9e0e4458b82bf15c134f61c896cf057e5b3c31e8b170b9e2b862de8f6e872318f465e83908f7f0dd411183430ff601522bdc50f0f7d0e46078863d1a7e0e4423e85ce87235b3c15f8b3301e234f43d08d3f16121e6c4de883d0c7a51041ed839b09ea02240458b1b0722564c9f78ae0872335cc3a38c950b7a15ec8ec8390992b18ec64a4b0988ce01bc4588b089a7f5b3c69e883d01e21e8459982bf0c7a39f410a8ed1231622c4af387638b361d8a69ec63d09f203c264ac13d097e336263fce7d041a1ba495c40f1ad9e18f464a8c7f01e1343615f8843083e187439d921f099e19242f885eb183216643fd87fd00aa52640db8e7c98eb22c463a4c7f857e173c58b854508ee134c39982bf0a8a11dc4df84d295a311a45684a8598fe22145424c81868a0d0c36681eb06ea0b5c49b825e98ff22146d84c19a57631d2078c63d197a03c2544c345068607a454440f18c7a5b3c0788b1a95a311acb8a457b9ae61fc44e3839081e3325431e85cf01e21bc4b67883d0b362ccc1cd857b0aea15fc55f808b15a24fbc622837900020c143b14ad1992a18f42e796cf01e21bc42bf8abf011620f42cd82bf162a088491e87638c8e25044a19203110a484460c95172b4e2b42078c63d197a18f4b678b1b01e2028c64a96cf057e575c31e94410b360f6c1cd857b0aea063c5f1813d18fe00f49f98c45097e02641c085fb1056373c3b14c7f8c7a5b3c5998c9501e22f8c2bf80a3057e173c2cd8abf0dd24ae410681b30ec7191c4a188850c0a1d8c60cc6052aa631fc640850718312afeb8d8e7c81e318f465e863d2d9e2c6c64a863d0b9e5b3c15f8545011611dc240859b16660e6c2c08b15018a0884131923d0362191c4a0920326862afc07880e5208d341e1cd826304422c5267dc77923813366b3c8afb0b1d33261ed82bf07362c540c78221014218ec91e85f72cf250da65ed623031d32d609f8a6e992b2ccc2de9172990b4ae454b4c75952e1b2c10a47bf8ff61efa54bc215152e0832639c215041a1a849eb4c71897e0f720e9c1d30aa1315e2288e8a957f2afc1548c5713ca308a634c5950a1e49a2622c61f017a4d649d14391ae820e42543c1ad150e097a61bc01b001a59fc3304c359f6e407407491509823206439489bc97ff120c5ff848a981f14847ba4bff80865cc25f3d4970b1d2f36039806904292e4e31d81890286023433080990a892e0e00581b5093e19bc1394b71800239f25b3c8ef043e085410b828d03b206d46e089f1261e01525abc66527cd2d262fa8afa967705fc0c74b3387ca5b3a58ecb1d26dd2cae1ba82212dd12c7658e91c70ef6473a58ec7790efa472258dc18f07b6176a58cc169259d2c5e05c80b7162b063c1ed8660962706cc9f6923c9623063c0bf96a6961f22c49b5859496172f8c9ff4af78c7606240a18af7042a2c2678d820e95ef18ec19e92bb0b1d23ce03488f28723191c4a0920b15ee18a49908c19186a0e4461d4af795ee2ce2583c15b20ea039c8194b05a12e3edc0aa90cc960314fc3944affa56e530257dc5f32ce60e0257bcb3f07222cca57ac50f2ce62bcea60805495df0b2408782e295db))) (q (ReplayFast.packedGroup 6 0x5b3c03882b5043e18f44df83bf0736097c0d680b907ca510458b81bf031e03540bf863b15f6392c1288b19261e0c8c4f788ef03490c8e421841f0c3a1aac3f589772446015445f808d2ac249e40ec8214824718f4b67807102460ad4544821f07360efc29f818f07ca588c0a28a1704e606f454b427383c209ca091c63d0246063a12dcded299d048eb67839b00e20ad4544821f077e0f940df8afb0c7a18ec2d6812313de034c0bf832306f2285c41588430e5a1c8c3cb8a8527e6096c73e4a85877e087c1cd87c9036a09449878e1b00a9285e15a821f07362a1a415c82b0e4e3f32191c3bf043e0e6c50b838110862064725872d2c5a0c8c2cc45adad9e18ec1cd8071056a2a2410f83bf07ca06fc57d863d0b5a290454283790bf62afc3c48a86957f210c938882b157d2a161df821f142e2b443b388428b5b5b3c31d839b00e20ad4544821f077e0f940df8afb0c7a28fc0c486d3027a2b441bc82db25c619a4938883d0f121e443c681ad04be011c62285ad0b864dda2d6d6cf00e228fc15a839b043e1e2412f81e9035a011c051883d0f1a1e4431d8a89077e2b7c20e8cd90d2a166c54285ac95a30efc10f839b096a0e043b487891c952afe16d965f035926fe39989be951300ac0488a6f8e0a56424e0c2d703c22702532c1df147d27d63e88b8e864f0c9c57949c78d3658624bdc4330d92165222fc5df27990e4682380e5201d0cf6287898a86670274a9742ff8cd249ca11ad55318650706823913501ce3e72078c5c3161101c607880dd0c7a5104078807100d25b3c1ed8b33057e0e6c0bf8235038223cc045967f01b612fc63880950a7e06f43fe8a88846b03c40bf96cf0c7a5104038806907b62ccc15f839b038208d4b3f80db097e31c404a825d0a7e210c0f4893704e71ff41a24235836a00f412e826106ea0cfc42181dd0e6e1efa0e0c0f102fe18ec31e944100e201a4b6783db16660afc1cd88f3011659fc06d84bf18e2025412e923d15f62864b49859315a21662038c0f101ba18f4b678b3301e201c40e09441057e0e6c0bf82350b861bc45888bcd1cfa0854b3f9635097e000419a8b0e846b03c40bf96cf166618f403881c1057e0e6c11a87332c9a59fc6388073179a08343d081b304e508d6078817f2d9e2ccc31e8071038229f4a2083db057e0e6c11a967f2c6a4d6c1994235ad9e18f459980f100e2070441e817f0c7629f415f839126b613d4b3f82352ac2271c5898273823657ca11ac07511624b4c10a41c1846a0374a208509057e0e6c31d817f0382170c7fe8b110b221ecc36a967f2c6a01d43948c70838307041398c192ac108d606e94410a120f6c15f839b0c7605fc17f85c30b222c4403a967f2c6a31c425f935b04ba48f450c811b1b6a5a4c2a9845f04690bfe0bf863b28820f6c15f839b038208d41398c81108509ce00f833d108508d60bf83db057e0e6c73e8215036a06dc0ee935b157d070663a82352ac101c607896cf166618f40e082bf073651041398733137a593417f8071031e25ec3788bcd1da231c408f8a6e92f70e6c15f82730e6626f4a2082ff00e2593453e967f18e201cc5e68f2118e60d144f88a1285ff09cc15f897b0b9e1bc4a3e82ff042925ee4bd82bf04e61cccb26839b01ba18ecb3f8c7100ea2f344ebc5950b221b9c3b1c50f1001187e08f942684e7037430f8273057e0e6c0a2967f2c6a210c3b7873b13e231c40398bcd1e420d143778a128c3f09cc0c782bf028a210c39d964d09f63432139c0dd057e09cc69f897b28820f6c1cd863b2cfe047430f8ad11086107c3db92e32a9e4f8c50b8599097e2bd43778bcc8c3f210c20f87b72c6227d468342738b9e09ca0e0c1c101e25b3c1ed8b33057e0e6c31e94410c3e29f43788bcd1cfa0854000876300e207743df853f070206f416a83dc8ec75b3c0e0861f0de22ccc15f8ed1042a03c45e6883d12f61d8c587461f8c7a070407896cf1666299406e944107b60afc1cd863b028a13e4b1a935b13ae575c30f86e90dde2afe3df853f152e098a30fd6352cfe0f6c15f839b179a2afc06d84bf0ae210cc04e83dd0a7e17ec49b861e93af58d4b3f84f913ae01d421984bf07ba14fc54bc93710852996b678b33038234fc078897b0c7a13e453241c1803e03c459996cf0c7a51040e08a9714fa0e6c15f80712c6a0f6c9ad967f06670ccc5e68215097e07741ee853f03790cce3cb86e70f7e098a038c07102fe4c949b983330f2e085254bd6cf038218f40788b3312f60e4427a8a65acfe2ba227ec1b30a6648f20e0c63d0b9e03c459996cf057e0e6c27e827325b607040c7935b0c76210c1d58c190b2a16443fd87fd0bc224dc417965926bd070615f81b51cfa083436686f30382047caf9427398ea25ec2ca82359b5608543648a9681e35b3c31e823514ca03c4044808b129e006c58a40f1ad9e0afc53280f10e66593411a863d199103c631e8cbd14ca08d40788b332d9e18f400f86190a120afc1cd9441162e13ec57085fb09362c6c58a9349036a2abcb3a84170aaa1cec39c853324ea1f9c338827295ef142463f8b9301192b864df94c493f310cc4fc4a6595c25b3c31e8a651635271e9f1938d0dce271a532c0f10c7a5b3c599823514ca2bdc2cd807f024a3256323936d12892e0e36a93e295ef325458d82bf0a122bdc3788d3d0116) (q (ReplayFast.packedGroup 6 0x30fc5eb82cf28c20e7c0008c4489275d3469443e9816618041f8806529fa25049018e3b1286484444283e919ee33d46d8922b1cd6280c0518bc70e0a06b461843e98c020fc4059824700ca53f44a188851282480c1f48d7f1d5629445018cb1162a317a1f4c3c10c0253f44a192111282480c1f48a03072a53f44a1849329fa250c4428941240616943138b131cb2307c15a863e87d322145748eab07360fa465743ad875e165cb4f87792251091e30283f10c02091c35694fd16fa2dfc4a08943240622149088e3b140619ec9158b53166e2c9c58a8af2848f1814313860101662dec1d682471a4d2fa61f392bc968b38ec0998be887e35d3430283f0953b341c4414a51aa722fea1f8c60127aa0fc46868a9d102e53f44a089432406221441e8b452b9a0b3c61f8a512a722f5a54ecd0d29fa25044a19203110a484454e8d2b2b9a36c47358c3f01461c144048eeb17ad2a76a7e89431282480c2d29211110a38eca6695cd06aa05c40b98109014634f467b8c5f162a2a7269ec06d133a1c143e08dcb186220247758bc69a1b3434a7e8943110a20f45d14d0da9fa25044a19203110a48447558cb12b9a0e5c6478eab02e632c460f80a31cd61c140d68eeb16250fc630080b31a4e02cc30086270b7a554c72c864319e232ac4a182cf06960e64722883d1af1091e1dd85bd2aa639646ef824719e20fc46554d07924e5412677c10f2955336609987f92a0933263e08aee997b0bd44c94ca7869a57b2640c39f1ba531fe1a593f898eb0d544ee4c45a4222214ad54c33859e0d340d98305291a3a7a60cc37506ce0c222b3c5671ba52fe60d989fc97d31fe4a7843ab857e0eaa50dc1090fc2286a31fc21f299a24f41aa874900da0a5c3828a168c032f4c31385a50c0218fc4a18941240622145e889dc97a702cc07e4bd186aa533252ec13321ad1ab61dd8df48c531fccba040b381665b3a1d6c3890c0a18a41d68a5d0d592e8e7558c8e968b276c6694af3ae9a2d82574d53917f12796aa18bf8921300e4653467b9d562d12059c6050c4e4f5403880b30cf62424aa189db178d242631386050c8a25049018bd28cf75d345388af315d218f40ca8071102e02cc9ea86010cf6250c4848ba3016227945e8955717922d9c5db4bd3828a1a425e8c67b128e21c44a188851282480c0388601016227741aa9311299e1de407780c72c462f264ed8bc8974700e44ed8bbf17a22d9e0b39623028a2cbe29782851b7d2bce4248ae995d201c4597883d15e52ba659780710c4e18043228943110a397c2de8ae89637290458d849e965f4f5431e81950166051430086270c8a25049018691869e1a42579c5bd15e52cb615d876716591c5e5978717172d2cce602870d18052c6e1138292962f075496f8dd6824700040914a5d87122974acc4b15869606fa445c6272aa220c233ec88b2a7102ce05980710cfa2e84aa28c548cfb181433e4b139d562ed2581c145031d2bee0a2801082df05bc5f8467d816616f41dc862700e244a43b0954717e1115e1a88b0284e3276c67740b395f609c433e8b130166115c63d87112e9e250c484955718cd115e3008456962719f4138807115f62eacac28bac8cfb2bec13880710c02189c33e95431166305a138cafb04e201c4313954311662eb2574c601116627beaa98bd284e309c49ea807101822becb6785bd00e2191c4f780c715d22c524f7c6470c760f0403896230bb62c6c5898b170a1227ba58dcae90c8d2c5e58a80b1203a0f9c3c8911884e3166c32393d500e22becb6782710b862ba45899633162b251c4388943110a02c407782a12bf63012589c943110a25049018e6915b509c6060863d09ea02c41f2900e84df0f941a2426d84da09c4821826f207d2bd657a849e83871f8c08c81c296231c343888b309613045c08c802495ff067c9e84afb8c7a5b3c41e84f90ede01c406085bd0c4e01c43238943110a2bfc5888afb0ea62c22588d54717552c26058902295ff250c442894124061804a56867d1cbe300a57dce5f17452bd6380838084db455c893826d20b50e1e1c3838b17f52b7e0268afe8cdb157c3364a5d8c0a2972002c06300092afe55f8ade95df0e3c57743eb8b6e0faa001c81d000514be1de852e94c710245314a4d80e203f24cbc46126b91ac610f86b08bdf0f0c2f741bf856a06fa3f6c3510e8d1bde35487ec86e70dcc5f4427d871209f2007c6f7001d0016361800483f30aec0fc45d98726293222bc45726321c5c2ec899695e7181432389411286480c4428af32aa6334a579d1672e6d0c361cf830c95d30f844a0452d878a05142964ae18222324a56fcadf188e0ab45ce4adf85520a845ef4ad18eaa34c255fc2af054a0aac5d54a97841e51fc10a4123843e048a54ac5c3277929be0158a6f2e7d07ae0f58772861b48441864a878d96163a542c04308410c36a65830c8c1b5a4c30649ef91625bba18cc6c3063127069c5955e864f1fec3fe83268ec71d8c2ca48ef8c0a276a45fc4bf04b920ae37680548b5b424c0aa90c889b749a436793c88647170c2c741eb8446504a0efc3bd0a7d048e0ef89c109b60e02038d6cf00e218f409189bf035a392c0f580b9077e087c1cd9441162e063c54a838083d7048cb6780710c7a26fc0d682b5043e0e6c12f83bf07ca2c5c0c7832303d207ac5b343238246) (ReplayFast.packedGroup 6 0xf1c25185db2d9e205c30e81670c7a4f1c24d8499096613ec330830108f611f41f281d92425128eb67881709460e6416e807316ce0f941f382dd00e6034c26c863b05ba01cc06a863d09f616bc06983c702ce17fc233867d842a085c14281b9127517fe31d85910b2a143c288962d067209422d7c97b25aa15ce3b1859089470b74039863d09f611f423d861d07ca0f9c10a828d155a128c0ec83008a5f250c442894124062b6c2ff8e2f1791128e556863d09f611ec231861d102e18ec0b38735096617ec287857300aa076436d42ed844a4bc2173c509296104de09b96f484e320f4032419d833a27ba11ad22305e23ff210ed49300a906762d78c0a8307128c46d4153891e0dda039d3d50063054c039803118525d3c4a092030b7a189caa38b99149a24f43a98c2080e7060c018815302de16f403985bd0c8e293431e819d1592210a0cec943110a250490187f3299a0d548f48c6d24ba3182039c0730732191c4a08943240622140ce86052a9221445d382cf069653347228355175a286c0b8419d9282250c90188852a922e945d38bd123d101ce0b38399043a205c038863b078208d467792e7022e046424d819d004a19841f283e705da01a4039820c846b16f403886270c0a551c3218851174a250457d8aeb24061fc44c2421d80e216f429786471286251c44292111206552433f8db12bee39ac4ce8bab174a028c08487050f822adca1e8a8b173d060e0c1803182a618f4b67821d141205bc313883d1856180c1cb80d1184608d461285a529fa01b44a08943128e1c1490188852422240c6d895f7133a19f40518031014a042408587c10d1e1f0c49e84ef287a1bd46108c1d07f609c4b5d423582a601c46548b98843b05bc31e883d046a0b9c31187570b4a18145369547043a250c5d68355110a1ccc4d881728eaf180c31e883d046a0b9ca7e89430eae1ccc1618e4e8eaf180ca7e8943242222142d286232bee267408487c11b96551c4284235907a059c31d8071046a14be5388bac846b180c0388757156e16f400f92e7268214bc4289545046921464ed8b9a8eaf1d5c312954501a22e923abc67f18c10a8e15187568f7b19c4ac047af891e18ec973475f8c462c345df42db8f7a0b6a3adc4252d751c66aa38bc08dd71baca00467d8c32221490895f71b622674735810901461f0438284d50aab17c42aa464d953a47a2314c351061117660dd96e68aab186453f85548b471d8456845278fe6245211fc7c10a4d08762d18c5e833b17dc10e415393ee05bc302974d151a189c0a9883d0b7a551cba08bd90fe629320a9c4a10c7a18a42d28a4d05ce193410d83930772189c3ba86052a9202bc150867d110622242ec819d240622dc41a8153047e1aec3d7875b0d2621444b18719101a5252326cc050b6216ec67b8bfc8c530ee43ba860522525d043ad875f0c52293431386050c86250c90888852a8e31641cb881f0f561932314c6050c51193631386050c86250c9089129072e01b440f819b0c992a362de83b90c4e18148948643151a32c267bcab717c932c63aa89411806480cae68a4c8e3b1a3c38e46018c0232c2049c3a1012533c69dc81170206518a677c61d0fc253ec284898b2541336609d93b8995708849784ca9aa8a3082049c7e10126212a62fc7f31bbd317601e938e98b35524602435f8e0a0d7a551c4d325f610545514c4595da3eda618c36527110e961d2838095db2bb433d4c1f9f725b642248fb097f3013420e4bc7a30242340ad8fa2925f03ec9a6483990d224bc41c4017ad7e005c83181591ee12e8e004811a848316ac12043b180aa0ec4b52459f8222182cae745278c5a167c28094cd1212268424789210a4e5bc2434c62d19b1124e37e84a4871b124c965422f871a231c117886896270eec90592031e0a540c06381252a6a565458943ab821e0eac0b04b7bab4620d2579c5ab15e50eae1d683ab10f12d4e3b7913c966f04b451c4ae9893202fa480c7e11ff92196113927c8d031a044328ae88fb31f644804b2b8e6a0c0258bc73515712c4e1e18b1695e71fcca1a95cc95d30e3cb1d4a51a212534c34046798a02167c33c4a33855228ca511d18b2b11280e2488ad2923f533448f88ee93cb184c2a849b9872e288a48bcdf111f118fe31f939c921314044dc48ef8b3e58da433c0230ba252ca429c1dd033d1cde3fa89168da30e8c39b869d105d19ee8cc91bd08a23ee2320c3a30e6e2a9a31fc9f30925165e10f83c310a5152eb93864f0a95124e36892bb052910a624686cb0909109e1aa8aa087e3049455e43e9873e2fe21d6ccef1d550eae2e98866872b043c0888ca884e3109c2148640848f169431383b50ff22d142e98dde82df05bc1f8818282df02cc30083f102de091c1ca86050c0253f44a092030fe64974138439591de33d2123c8ef19e105be1ca93d5048e0fc43028601075a0e7440b94fd1282480c1f48dd307561fcc92e816e87570d2c1ce8b2b07550fa6a7e894124061fcc92e8908875b18145368943110a3aac6578a6d1282480c31389e5162a573462e439581660fc43008d770c0a189c2de8e590c8632ac4a092031406316458a954717e9091e30280b30c020fc4123806529fa25049018e3b128648442d283e909260e5466983ad19e9124eba68d2a872b484444281670926280c1ca83ad1746)))) (q (q (ReplayFast.packedGroup 6 0x8d616e8073078e014c038814f01aa05fc31e819507320f942ac88030c4616f41e485cb0eea059c13484ef0f361e843c8863f152e0a1c567828503d2076404692852926374401380550d0a06bc44f88c32a8e0ac2119c1a5052e2cb4403414f8c7a01c416e8073029e075e15e8194829f014c0a785590c7a06542de83e50b9645ca0a7c2dd00e60f1c0a781890bd6177c31e819507ca01c41cc851909de1e6c3d087912ab647941ba81d7046606e41248e708467085ca278304829f014c2ac80710c7a065416e80730a32053c0ce8a5f22fe02ec2de863d0b960d620a7c0530ab216f4038863d032a172c16e80730a320f1c27787912ab6067452f80bb265e3dba080c6e90dde0152038c16f0c7a01c442540b38e3602cc3bc877b23a902ce8ee877d23ad01c61f38071020218f416e807306a202cc9dc8251061e1f8442140b380a615642de863d0b9601c416e8073030e0d440df81670f8a040459780c70732188c1e388431006187432389410a5e2444059928507020ddc247849909ce1d2414981d916560152059c61d01aa031c0b38375044e0a140a78251271e02ccb9083092e3a17ec24784b309ca449486691c5084a2552059c61d22061f7c0cf80b3020e0c0cb0440b38be255cc26a944508e602ca0a7c1b9144a14ca080c17f00e30b7403983c700e2014c1a882b90732053c1ba8101052d053e16e8073078e06242f685df0bd2014c2ac831b100618f44218167096a0e040a781d906022bfc39a8806829f0b74039829502031d242de86471282480c49e407186a20b7403982b90732014c2ac83c70c7a067403881010bb20f1c0b388431006205c3f083810612439c08b85e7100e053c05981d918e6075a0cec2b906a20e64167962103aa375c14a8225248e2472080c0530ab20b74039812506a20ae41cc83c714be031403882dd00e618f4421810103b20a54363821500fe16f464a4101878e059c25a819f061102ce0ec86e9042901c61ba810080a75b3c119827100a602cc31d96cf05ba01cc11982bd078e059c03880d301aa091400f92e709320d440bf93b904a204640dc830f0a661f8c3ed81a52b360152038c0b300a61864b67823305ba01cc1cc863b078e059c11a801f25ce126c24c86610232105c95087e30fb62cb402a405384660b7403980b32d9e01c431d82bd0c7a0d44234819d01aa05fc029829b0b9e11ac96989d688d70354240429b85ba01ccb678071046602cc2de86050c7a11a40ce8053053618943218941122205fc06a80d3018e0d44250863b057a1dd422086f1050e022c49f8251271e1444a8a810908d617fc2118997237a407427491970d6600d4943446b8c0a190c4a1888508d616643f88ddf06aa05c2143c35107322dc42d7419dad9e08cc16e807301660e640389623053618941e385db02862cb431e846906a216f4302863b057a059c0ce85cf259641548d484dd09c24ff48e084ff0f1a163c54b8801050e4a120cec83d0c4a588c03882bd08ee41548a8862501ca067223bc6f1078e176c41e863b02ce15fc2ba84a308ee103473e8661000250c417644a38de2588c03883c7090e022c33082ed0146067630286431286221430295491b620672234c3510c760af41cc83c709de1e843c885cf003e075c5b38a97257607642b9817f027a556c8f2802506ea06e4182944f1cf90a6e2de86050a5e387a029c83d07320b3c1a58afb028a2d9c13987fb288617942fb81a100a61352119cbd3046603f2122c5c324460b9c23442358a120f1c2ed813d028618ec0b385c3046a3ff4173896b096a1f6c02a829b12f908ce42496cf048a16f411983e522e512062ff8475a5762a5a119c1670c760b7403996cf149a091425180d301aa11d431e82330b9d11d640b8b0919dd11a608b80248467166c16e80732d9e293412284a3102e2d9c30e8399078e059c13484411202191c4a089450a5e244443e86250b020f941f3867d08d211d424086ef0dd208cc1468285155a2b8a119c0c7041a08cc98384d1091e139427386bd085e23fc9ed81cf223519f62cd80d501a616bc03f808b127e0094a8e95148b5f035406983c702ce19f22c0ca4d2d9e09140bf84a382ce18ec40b82dd00e60f1c2ed814316ce18f41f283e7094616bc33f85bd20aa191c2978581292e46a427091f32381160654b92bb0b0119fe40b850925ce1f84a7d84b72ead16062de90550c8e46a429784e1238249c42c045af8bb6187440b863b02ce4f1c2e7849b19de046433044a387ce0f9416e8073078e176c40b8b6707322404251867f0b5e1a3c0fb808b04060a4406285328d1f16f41e385db090a24bcb6496bc8cff18ec1f383e5078e176c30e881702ce161421985fb093612643308769033e06e49f691e48b5f0b7403983c702ce2b9c33082252ab64a142c0d26925e9128e1e385db0c3a205c0b3857f278e16042ba849b09321984206808b090e1bbc3748aff00a9091631e84fb09465b3c1f383e50b5e0b7403983c70732128422085bd0db611c423f867f0dd209143b187570d1d1d8e412872527da1da414b475785ba01cc1e384a30bb604940738c94848b3e648a290e9005e091236dd6cf07320b7403984a30b7a0f1c2ed81250cfe39f403f8c948d1f417c8288e79207919fe30e8817078e059c0dc8661044a4bc41c084c505de5c822d7c2dd00e6) (q (ReplayFast.packedGroup 6 0x6d4045852284b3011cb3682b304ae14741cd818c836f011cb3682b304ae06dc36389c70de506de02382572cda0acc28e85af0d6207540db82591ca237920dbc2b3008e098445681b704ae59b428e85af07365cfc10f923d0d620dac52081d5031a06540c380d304a20bd4618938d0b46047c07f85352eb916beb3680470566095c0da968f04c116962d08e228a47148c13045a38d9e509c65a87fe84af59b43c482b3008e09840da83c32e7e087cb368257034a14fc1cd8e1b08b21ac45208847031a094431c85130a67195c2fd42578e5a5a12023c04707362114b36804704ae1ac404a82b303aa4fcc3c6821083c30ebc3a240478d620254159821f0a66078412f804701790786382872d00560782299c2b32cda1ac40ea821f012a2f8cb32935b27e60f740da852392be1a6c108451d843e5a0c92844a9a35208ec86644599032206c02a43d5aba2540a18dc31b168e1f2c5a7431b8f9a27d20ccc19916450a8e63587c1129222848c4427b988a1874b88867a848f345c61e85071a290746426881e810b000c042416faeb61c3c3868bf281a3000c804406d854624cc3c0827b0f061d3427486df0d0e1c7c033896903a1014e3aa87611b2500e62d18778806312a44c089832406231ca8388348007014c31395430a3a5b3c1e484590006189c068816f072e1814123803900622ee455b8bb30b762a6c03689432eaa1c1444287c102e236c45db810901460f544ed943d16422ebc20b831a88b3189c28e80d102de0e5c302824708b200e42d28a6d2a8e01b44a1894717721c14442921112062edc0b88db1133a042405187c1287a57d41fd875b17650c6e18d96228a3b189c12396cf08b200e441e85bd0e31091eb67852300725b3c22c8031107a181452686010d5a091c3998b4f1916128e72587de88b300e4313853308b2550c5df44598a66128c45986270c06147401c8ee10c8a237c5da8943128e1c144429211120657dc6d8899d0212028c3e0943d07f610242d785bb08b114ce25196cf0a4729342d287f8894700e401886052d9e189c2998ccf2a862f045268dfd0b4a091c5a78c8b1976148c25145338b7a5b3c29985b10c4e181401c80310c7a551c32188491282276c9018baf16061f6a2d8c6270c0a00e43af95430b7a1fcc2518bb68a675b3c1ce86270c0a00c452682b502de1cec2d287f324a2190c6ef80a30fa5147601c80310c4e1c6c40e86030fce16c4299851d100e2ee23f3c71b0c4e00e43f387f92a8e03445dc47e78e36189c01c80d10a651c6e31380390e3616c4aa18bb90b4a2932299cc930a66330238dc6050c4e00e4018863d0c8625044a19203110a24840b796cf10b61c6c52682470fcd1c6e30286270c86250c4428941240600e4aa3871b177221445db485b9986333c65d88519d0247a23f3c41f0fce1f043128c829093551c5dd480799c219123fcc031149a0ad41cd8a151c1d1f9e40b873b031e1f7e0b383c3043e0e6c0d68381017202dc16a825114ca00923edc691175d1efe06f8cba8f6f2e346038b808f5b488c93f8ffc863732d412842b985720d3c18d41e1843e0f0c29f81a502470adc10f83c30a7e1a3c0f08123037a097a3bccc470ea63102018d3d5007200c23b1d2d30f4d17fe2ff80952d0d1d5e15782ab18111c6e0298cb92a8a2efa191c4230645196615c834f03aa44d432c91368e07087c15a839b035a5cfc58046db87ca423a2e4c5430b911ace0d084ef09a91abe0588bd6829701ac0a5468f856e49ea340c3652e7119fe0878ae08cfb04cc1d645518c36154456f854c88d31fe4234464f87865492323c62d16890dce15b83728c4b182cb0146238c5a548a30ec59b15d9165e0b4859685b7059c548407380e6309a082c10505b517fe05b8caa8bdb186c525432b82ce218a193c32b064d10f61d1843c8bd70dbc3df45e9873e1eda2f2c2b7146d0dce1b583728a3b330cbaf8cc084731474b6082391fe91476885851d22bd178615d8b128bbf1a8c3f345d9a12e0b7c8e145afaa922eca2c0c6190aa2154c2868417132515d699184d3104a178a2a5c0af200514ce3028389159914be36a92c889cb42e48a8855d2291134686a91c50aba46ca25ad177046e44d2259c7551465128e3a9888a89030b2434044779a3e345ca8d8cd088d7201c38144698f5a38ea13bc2a104ed0c3e1da8a02860f0b3c71f429b816202bc593414f829e34e214bc50d15b90a1e3328667162d08d6324876880a718f4029818e844f40c40739072843b5c9c2a5864f10b626aa0fcc21f14421c8c0fc41d786ea0d9c0ce41c39f8e3e0c2b18fb283771784a6c419d808250620a7c7531a59014e029816e8233089c14b4093a19a158c8d4407183d20c1a029c63d029e01c416e807300a60af4049405382320b3c029855905ba01cc31e819507ca38fc0bf819c8127024c4234119829e01c416e807300a6156431e8195078e0f9440196e5037605fc9dc82510232070c0dc81a50a660a4c0ec81a1043906ee1cc8b2d03ae068411a8291052e1d9425287e303761aba11ac3750bb2201a0ebc3990f1a479414a8375044e1b34b7e8054829f01c416e80730c7a075c0a7817f05ba01cc029855902ce18f40ca83e5046a0b3c5979387049e3b5211ac14f0c7a06541f2817f00a608d42ac88030b7a18f42e590cd238a158c8d4895925e9) (ReplayFast.packedGroup 6 0xd961e28085026e0d94087804b2c4630dcb1a876f000637e2125c3f50c79012e3ef8365010a04dc087824b0096089c2138159032a021c2918085026e043c1c787df07b22684442816d1d5603a42ea86590c7a2a043014427810a04dc087838f032a2fa41ec80e92cc1089e04287e9032a0f9c0c7817f044d012e0c7824b0fbe0d942138195010e148c03f8085026e043c1f3817f044e0f9c02580451cfa151423d85ab1edd109e12581950012002c0438523010a04dc087838f0fbe0d941ec89a1110a05b407485ab0cb21a621ecc62d2b9a1a44301424b8fbe021409b838f0b4a16ec087819507ce063c12583d9084e21ec442816d2d6e02bc4b18645137e17fa213cb3d0fbd0f66042813706ca043c1c785a507b20bd4213801505aa38fc34cc6030c7a036c06780030ede412a213c11b004a0224037863d1c12148a1eec2f511020092125c365010a04dc08787df071e16940ca83e707b2063c1ef83db1f2a36f47b987e90236006c00a82d51632256419f8e3f0dae180c4a083dd042e092c7b280b128aa210c20f896287bb1fc436e898887b3009c1ee8f951ee6013402580451f363e241ec8f6487bb009c01e803f0082010c7ec907320d6420c1ecc0b10d324a3ca3b436587ca212a133c37507b1013e1f383c3069e0754526836506ea0b54149818f1676099c36780d504a23e2c19c83dd2bde1e34937876924f21bf4045820d009e4c1c025928d084e251a526cb3b069e38fa525c2b7256112ae24884aa89270894aad80a1052249bc938849294874b1c9654a378f7a5152519c7cd0fa2367a432c29110ca0a520e2c6cf2bde083c19c81c51452508a512d4ad0c85286e50d815b02ae3d8a50dcfd502b23d8250ac6cb2a61280e5018aaa803b44dc00e9072941340147eb81571fcd1abe05786ae9407209c026921493ef043c09b49f586a20c124f7c211042e0cbc6d545b9a2ba16e48a5482b8dce20aa4efd1b3239a11148d049dba2d245b42238f9c93af170443b96ad2985273610783352b8526c63fa88a08db71d1c36d49af8a1e18ec0d18025284e16624d5c1110e351cd62e896f68d131cd4344423184620c5a4d3c34d158126568608f9d02b245ca39cc73908164e624c2cc1f2db2115422591aa8c5f18bc2de4981a24644ac2b190b48da3185c368497d8d521ea2317c7550ea631521bdc37b0c5d25a691f841b243e2a0a2dec91b1a5216f494f89691b5233d24b4c5bd123634a40c58b7d12d235fc496896292d316f448d883f1a51258e48d8d29026e16f441f95d91afd246e48d8d7f0b7a25a431b83af0156287c4718d71240617044b18b7d12fa53d42e88dcd146a26bc09b497d8b7a1fc43fa8abd028a33d248dc9690b7a58a448d8d7092d329846bb496394c202ac4ef8d768f97516c3e58995124618924afc39f18650eb63f996f687570eac2e883ac92bb16ac1d5495985ea591c01248dda99a34ba3c0cd2112ba3452360c9a1110a269c30588dd0d8205d21aec7f105ef170417b4307869a0c1a0b7c16f181508c63c0835d04612556aec808500e5252622c85fa928f431484581551f411c467be90c302b6419211ad2bf0469109e3a481ad084e20fc3a48427018e062c3888ff10e2f2c445938ee116fd1c467f8854b8e2e2df2213c4270b7a1914063863d07262802213c4270cf60ab427c854a884f1c4406386ad0c62109c5014945825e04cc5ad494386f20004182494185520a8432247ff8f9a2bca387c3652bb51c0623c8043288906de40b83a11ba60f1431c81670c2e0b3c33b866f0df61c043ff972129f6441c1a68342826f1c3c09b8b4d12821c3c09b8b4d071206dc66786170c72197c32e83af0156298450f88e5198e2bc46608885195e17b46518af70b7e27324a0c18b192d06de40e8137169a1c3c0c58844826f04dc0db40038006572a49fc0031b3919d600186749277000c94d493380063422490c003175124760018c78922b000c6d34911800635f2481c0031ad5237e0018c389187000c64348b3800633ca450c00319d122560018cda9117000c68848638006356242dc0031add21460018b8a909b000c6814849800634da403c00318191fe60018d888fcf000c6af47df800636823edc0031b451f4e0018b728ef3000c5a5475f80062e523adc0031a391d360018a428e8b000c5de471f800632b238dc003197d1c660018cc48e1f000c665470d80063332383c003179d1b7e0018c148d5b000c600467b80062fda322c0031825190e0018d908c7b000c6c746278006360a30ec00319f918160018c5a8c07000c63b4601800631922dec0031af516ee0018d9a8b63000c68745af800632da2b7c0031ac9148e0018d628a3b000c6a84505800635221f8c003194109660018c4e826f04dc12c8003107e332a09bc003077632e47ad8891110a0fc40888cc111264a4444a8861019a05dc6658cc7025e16ac3f985050ade30a465196270b8e3224401814d026d0fc60018ccb2bee20fc66742f38726267a12cc003199e332c12b96291981095e1dd8635104626844488e4d02f61fc41f841b784ae18d464b8707036e30a41559671177d095e6d48c88836f18d464b82f3197103fe2e38552808f0754b3682b3008e095c0db85230a3a0e6c1b5973f043e48f43588a4104b2034c12882f51862168c08f80ff0a6b061c9e581948a47))) (q (ReplayFast.packedGroup 6 0x4943f88abd01950c86070801f043e3204a1f431f875e0e24abd91b50a0a0cb441d831f06420f42196d57b0156239447689a91a960cb47218d46865b352c28283af0792208ca6680ca8647141490183c90ba2182c6a394f50fe21fcc3fa80cb01c218dc28485c1157a39840a28b6a86432394442957b236a20ec48d831f071247e46a2431f855e02c448d42e3816202bc5f9423394363f7a0f6c10f1355078e86790c9088a432a0b8c23312ce16e2082c1050749046631683ac81c3038466888a1023220fc676411982322d4430880e119a237b46718f5b07ea22446178885214a54e45e2411981c233440c588a081c30ebc0708ced07160f3c47288850c2228ac505827d2cd223f40b88c7d178a1f04051870512690386450883b19d60abc1d783d311c6480ca678ce280ef07cc17181f5065a01dc26e92b903da038424681190bee0df422c86a50816104c4de81e302924c0418f41e3827a068c12880c101410466ac18321065a07d40f980e109160c8c17185850b1612341ea81191bb602f404c853282330b8c07081f303ea1234245858b0b0a0cb4191832107aa01dc26e92b903c607b4201800b02fe04642994403865a01dc26e81ed05c607cc95c813d04a215121eac40d0c2a50c44c5930303450c8e0b393a11ccd0c8619680628233127c37e8118863f5c7c2a240e183e607d418f80e0838f1074bb3841a81c34aec196806305c60c8c31d81ed065a07cc070858f10ee13fc0bf818b08d21d2424a8cd11a2e34641da85450c62028c41b962b0ce50386196807709ba4ae419181e3038e04943f883d50642234446988851346239c3f881670316100c070835310020bfc33b884f076a2f5441a85d12a710f5619181ed065a1fc40f9817f0316151466880a307121cd41f94323865a01dc17181c7024a0c8c3f884e307aa2d42271c32111aa234c44b88e72a060f940708b5e89bb07cc17181f5065a01dc0e393370db21b5c3698985064618ec2c784ff0a120f94234c46902fe12546688d191a2e0ed430584dd1a3e20ecb148d2089bb18c43a994cf134246bc82d84dd11b512561d78389143e339497f8d4c88d314743ad88630cea37241c29253045d0c8e09281490206163c31086370fa62284990889311a626c4190431fa576261218ec3e5065a0d4a171c85503ea0cb40e38125063a07cc24582e310060c7c19191c4863f0c7c3f3432383ea07cc245831d065a071c092814d0b560b8c673832111a6239c055818b1a350c7e23488a0863b07d40f9898485c71fcca5f42c9a43e1aa406b853709321072119c4230b72110c224914682530f1c1194063831e021403188c32bb2043c117888b102e04a41ad9375109a186c16489a110f6244cad882e301a2497430e42e382ce18ec284861d0bf618c43a9848f24ba138c3f8832313610b2604288c3071e221446396b702da0b8c45980af0f82107c3834129810a230caec888b045e043c1c781290c3a533c4d089a3110a231c43e96b72b4e3aac0b695b1116621342ea80af11421eb45408707058e0b6c46f4129810a230c0878129071e24cc40180d10b5653341f283e71342268c89f888510fa22d40b64129810a230c42588950eea0ebc515822e80c706540c782c900c503e631d85c3152a3ff45c18a9280c7059c0428063009608bc1cb96290e3603c431d85090b5e51344d08885242227747758db11cd61c7c3a280a30e0a186416181ad137a17ec07c895481e30214b14871b072e18441da8719299a04cc2d581d11342268c5ac86470f822214908887d021213fc4ee8db11cd657a438f80a30e0a19d430c94630aaa4eb2031c7f5076a0f0404287751086018c38c8803026629e42d583e507ce11a436e86e1230a071c10a867508fa45f2031c06306ae1dd43e287f5076a059c042863b0b5e546c4d089a3110a217c8f489dd11b21c6c38f867525ce488c2048ffd091e126c24c8ad301e2031c01f866080c71dd43e280850e9a1fd41da816726c61c6431d85af0c621d4ca8d89a11346269444288d310be218418e831f11b2018c09281290bb6031c1878ad309d21c7c24784950faa4b9c47d871b095a02b433942c9831e0b24ba980fc85932084164838f0fea0ed41e0810f2bb208bc31e86270c82543441988350c020f9c3a485d102e2220c46790da8c83043c1c789a113462214463887d2d6e56c448187ad0a3918f608782c9071e1fd41da951b0c621d4c4d089a3134a221446988611d5605b418e831f0baa02b40528129150202a42714603873231fa2ddc04f2c4516c61e09623186e1dbcb1a83e51bf1169610f839f03660acc320878f2c21151e03a93d28a4728cc09b44278a3a1d6c97f88a087b318c4b7b43b3878e1982117c22f03290d9604f8380849702c4057867a845f012c41e888b0fea0ed4042870d021e0e3c16497530fb6190c31888351342268cad18885118e21f411795fd122108be386893f2b621eb42b74193a5122bba0bcc3b30a8e08640bc404b8326012c2d8863d0c620ed4425838f021e08bc3f888351342221446395b32d6e05b457789150b7a02bc3e0839d12762a0a117c84b0326012c2d883e70c7a18c41da838f021e0b243fa8843106a0f944d095a3227e221411787c12d6e191420f85bc8327021409b404b8096064c025875f0496589c301404b86ca012cb11804f0329) (q (ReplayFast.packedGroup 6 0x4543f0875b04b6197c8e1417982f602440a98d2116be1d6c41d817882a705f40a9817b01221d6c08a8613003e26744c781831a3618dc284949529420cb45ea810916be100c90a854f02ce105c29b897709360f5c0d194c2830702444ce898f2406007c308839702f6074456295cd01c22d7c61e8167292a57641538bd482fb0454048817b0eb6166c2e095111a35054e0bd80911b5a579208ac09102f6069c048817b022a346c68c818301c2054c5ea839313a1054e048817b02fa2d7c0d68c3d05b61d6c0c180e1076a185c08a8d1b0c5a18e468c860b090232340a98908835b02440bd875b1076347c08a8d1b0306038468c87551071060e40b809102f6346408a8d1b0a0218b40be8b5f02ce182c3ad81110cf232340d68bd51076518468f8c3d250608ac75e891f1a2a36b44d0818310cd08ae20f873b0cbe08fa0d6c09102f605f45af8d190eb6045468d8679191a205c1d08dd3059e0f1431c860b045a54e444189270c4604940c4834d1c7e026c0db822a822b05ec048875b0cba06b4048817b02fa2d7c40b875b1076347c08a83a11a3209cc07096231ba6197c2db8d170ea64704144876e84e706b4048817b0eb620ec68f8115074234641da865f022216dc1d687c10f521c14139873b17aa0ab43bf8d1684e702440bd8d19022236b480e876b212d0456048817b1a32323412d81150eb6047c32f85b7212d096e0bd80910cba1d6a12cc3b5075906b6048817b034f3484048817b2c5234620bec0911bdd05e60be8d1e812309640c58259107e0e94139825b04b2109c1c795b31d56569c087860f1aba05b46a580a305e62fbc1cd83d518a60efc15a821f035a024412e81a714320b1c17088c5119605e443f80e107921c0c31b92c713ad0f5612d84272b6609cc1ea8258884f096c1d28ca51b6209cc12c80af1766210465183b7214a30721eac841076e359a1d2c273074a24b412c883f10820f546b343a5874a09ce12c827310822dd2139c49516ee096c6d880a32bee0424ad98b431dc22c941a882bf09f9096e12c883f084e22344cd88832406096426e84e309d209cc4208b4316ea48ac5928b6d04b6533c58a8b3484e7109c441920b110a0964705825704e6327a274c4dd084e2214271962916de09cc64e44e389ba109c4428ca504e62dda26ec18b04b1125641f8258879309646b085ab0f2a04bc1e44427884e22344cd88832406096441f92451ace062c5bb94ed1aa9109e42082588793062c5bb4323816258fa190d66527bd096612c883d0ade576433a42739b5209ca12cc675021e018c2d987d3069e0c8412c9621009e16ec3f882b909be1f9c09283aa86430214025826905521d542d885cd09be22ea153d461191909ce2b280e082fb037c68b417b82f605f41398be482fb05f4153817b24720f620bec7f102fa05ec1398be50c622a7c5cf8813146203842f78bb284e726dc0bec2a702f648e41d7827307922fbc15583d111c623949059203110a53340658d550c6255dc8f694f516ee03843f88145157a38bc6ae417b86460a9c2138ca502f62ddc31a838902fa314c39b832082f70a9c21384951a96059c1918ca502f6359c4558c53078e07e224ac323054e109c652817b1ace14641c48c531322238c90194ad1aa9109e21380e10c220e2c1d782730792204c13e8a352d864bfc31687c10212032c90a8d4c884f0e1405583af04e60f2447188e524064844a66899d0196208ca5a4385869a26ea191c3c9031a28c41d7974511c60a9c0bd8d6704e60e141e48dcd121a2a3c50f85fd0ba20c8c0518d5d2dee13c439987f126062abc08c80cb03462af21aec3c9063f046406542a7871205ec18f82a716ea18d46d4817d01c231446a9817b0e7e59c45f6431f863e09cc0bd83af10762bc448d431f82f60ebc139831f1076354c1ae8a1f1ab50d763188273079220ec0bd8ac919462ac497f96f701960d74070431f84e60c7c41d842688d32984065442782f60ebc13983c917da492c6a9863123da38cc07088e32406533441a835d01950c7e0bd83af054e2fb44028d5a854f20ec139417b875e0c7c0bd80ab11c623949018885299e0a9c1c4801f075e09cc1e48b6d17ca38bca9c80af1a9a17440b6883502121fc420184138fe6032a201c63902ce4b9c28485c1157a126c95783f1882e068a153c2a7075e02ac4719203299e239490888851aaa36c4afb8e6b133a028c08487050f823b645188c9a854f0ebc05588e32406533c47288c7110a05ec1e483a30e76533406582a7001202e40da89fd26ca2db462596232a1a0382153c2730cbe1cec1d1801f16da0a9c6a689690c165c1426942a782ce18dc20f87c107464b9c3ee8ac90fae126c24c8c9b00aa068c5778abd0ffa03820bdc389054e18d41d7933911c6482c9018f3502f63934a8480c7024a1fc43a492590e6e0382153c635054e0abc8fc8c4a87ab037c6aa431f855e0f4c47188e5110a0ebca2f8323063d09ce1d783c90cea0e14ba288e324065a8455883d50fce18ec28e8427295a18c40a2962304b220d413990f70fe255821eac3c9010a0fc41a9838510962ac4b2d87e711c6480c1ea87d3078a051428e86311cda52b4b7b874904b21fc40ea82bb2d350f56905863524ca178412c43ad8fea36dca8789830ba2585a1d2cda901c10cb631a83bb2416480ca8188352e8e) (ReplayFast.packedGroup 6 0x754b3686b1008e0354069817f0e6659342f283490b46264a0b8c10f02222ee2094c43b0ec5034609492cc805b1dd40d3802d0c720742016c17101a2132c399802d012213bc1e381932e52061caa68c5d0311064e0d380d10e5e4fa20b8c1a701a2132c25d84cd0e5e00b404884ef02ce18ec07c953f0b8a211a07cc72b03260682068c02d012213bc06880f910aa05c415e812900ea28fcb94417181a203e442a802d012213bc1e3821d0c7205c40c480d50a8e1a3c9c7865d18ba0fba0b8c3c7030e01e445293d3149503e6068802d012213bc37881a7086610d40ca86150b8a376c0b88997099e126c01280bb034628b428c80f90c3e20020b8c02d0122171430a84ef02ce05c424680c9097216220b8c4330c76059c30a85c5145a376c2468993081612e42c2894882534f4cb0792aa81a300b404884ef05761bc43d3876701a204a40b8819d07ca08aa0cec63b0b8a05fc2b941298c7600b404886f1057613bc0b380630c2a1714241840b097204a40c9c4592d3905c631d80d3051a0ce40d1825101f215cc28885c50b32021430f926881a30aec016809109de1bc43d380d1032605c431c87670de20aec27783c702ce062432e819d21e61bac0be8c11286204a428995c482e300b404884ef01a2064c3ba82bb0de21e9c07e880304d20a340b881a90ab6158c32e817f218506a60bf865d157505c602e9189223a1a1cbb6917081a305c415d802d012213bc37887a70ece1d9406883530a322ae4b7c8639033b0f1c0c38189051a31749838210830f45fc52f80ba81a3200c0c5883d06a21fb4068811f127e07b48534171805a024427786f10eea102424185c7045e2074af540f1867a0682016c0630cba018c0c384f103160f1c1a9883b0c720aec07880d5088205fc016817125a64aec87b8a430daa0dd41b38abd145a5b1412881b9033a08420b8c3c70b2a15cca6185910ece1b240ec96c50a220a4c4c281d704a100b6078806302fe13c40c3818b078e0d4c41d82dd02ce07e415d80d5088209a49668065100605c410581f504021e5c3c68dd10b52070c4c081e3159e00b438582390352226c3b88e1310d646da0f1c8030ca905c640180650882261403f8c5d011a513c0f98043262605c44ef81e30a4e19b42af97171c460aac5e5423f9d56043c7c7422b810a0d4a0c3c18704560aec07880d5088202349ff804309a608fc3cb8a06830f08ac078817f030e19744ca423fa5a611d2118c0e9201d061e11581870327200c068917c830f03c406a82bb0456061c1188441010a1dd4117881d047e064c34f817f01a6059c12386cd08b215cc9fa85cf0a12105ca18898b135e2a8a123c69f010a0f1c373820d0ae6398c97493f524f60b640d2423f81aa0f1c0b3949b25a618fc87b8a430f4e1b543de837d096e131c20282a2846311044ed92d325760852115c4f100c5064e7ce94a922d903c60c984410eea08ac0c5883d057a08bc032863f01a2200c118861d2ea603c2118c4410b9a109426f91b88457064c22082bb078e059c115835303f2021431c84f1031245fc52f80bb265e1512115c19308820aec1e3821d0c7213c40c48a55038108763ba81d1845e2074423419385760f1c2ed806309e2064c0a1844103824ffc0d6c3912269064e0c98353034f062c0314193878e176c0a18441071a02140c981a703ea1e3414a41a789e219744c24193878e176c0a18441010a13c404693ff03e6010c14a878909a505f62458985012105ee0b385fb013a06220bcc4870d2a02420b9c21d0121054e1fe8090822b15b42eb856a81d702741e540e18c3218441cb8885242226e40b98e6b0be20d7a048c17b0122345c048817b01c205f4646811502a62f540758247159221120a9c09102f6038468f875302fa323408a8393015e0ab49308d2129f61c1411840eb812205ec0708d1f01be2d7c0b38631003e096c0be8c8d02a61f0408a839f28c211dc4d0921101d634543c085510c1e1244a0f40eba42222140bd809102fa323412d875b022a184c5648d210c2239ac38289b91b62197c05181ba81c302440bd875b0cbe05ec048875b1076348412d80e102f2345a070c19302f602443ad801f022a20ec690825b02a61f0430980e1014636c44419203124e0cb45af81670c72069c97385fb01d614e468d84ff0c5a1fcc2d594cd0ad24a0c0928580834f12e42f140e182f602440be8c8d04b6054c3e08115127233c40c9875b107634843088613298a4c0c0dd8d17137218c44d091bb031a52b40708cbd1879064e048817b0eb620ec69087051bc629145ea87331a2905f60bd80910eb619740a987c1022a02440bd875b02fa34840878d170c62069c68f8753035a2f541d1841f0f52154468a8dad0e0a064a0d6c2ad05e6220c444920312e62b5441841a782f6024441d875a8327183c24889ce82fb1f340a941798c6218440a987c102f602443ad81150c2634546d695fb0922222444685dd121613fca7584aa82a702440bd81531a42205c3ad81150c2605e40b3863902fa170428485fb0306069ca8f81931919069e28485c10fc20e84a7d8827096e15420c9c11502f205f40bd80910eb617040c180e1071e064c2e883b516f5060e0a29623152628bcb5340318b561fcc316803082fb02440bd8d1b0b561fcc316817d191a0e3c087803082fb02440bd81531a42))))) (q (q (q (ReplayFast.packedGroup 6 0x16f415783d311c610bc1c385bd2406301c5f8442f97e610ae1d78a1e870f19ec41d838717f619ec1d78119079e2fd441188e487a30e24475430d8c9657d408f4309adca0c24b8e93d0837f21441e88b65085e10ec5c783d116ca10ac59482bf2bb22d1c1a8830d070a06fc4d08b552a1a2ce221dc3d116ca20fc428442b87a22d94428842b07a22d944288ee1085d0f461e88b8d055e10ec1e94441869a4fb21e8c4410576214441d8b8f07160f441e988e3240638dc5c48b811cda47b4318874916aa53d41e181d52a6a215c3f88df106ea089451483488883214441d844087a30aac1e88b2888832e3c59c8a9f170110ee47192030f6d10be4208b8c885720fc5c743d1871221441e8883b171a494c5c043d187a227a45bc43d187a20a7421583af0876296c217443b8e662e3c05182a51b622ce4446821f1336288418d899c885f2144278873309a609845c082490c6220dc3a48aa887a310ac5c7861107160ebc51d892507a2292459488e311ca1c1490188851b622e0405194ad1672202418d442b971a2e3c157838b23f22e02213c921295a1ab2212c65f0cba12a220bc0b116c1100e37a800487ff02c406680ed10da21bc905888518ea3d6a1fed01b203a15747f543ef8c26295a137c63704de530a1a3c55d27360d1c87243e188821b8a1eec44107fd0f5622093348797110421743c9888210aa048c45101210f062298090877f113c04843b18b7e0242041c08301210eb62d38090874b1674048438d889a02421bdc44b01210d7e2248090866b111c048432d888a0242180c44301210b2622a8090858f1b8404842c3878a0f7215ec37d06f506de0db8084856f0f144ac42b5873227d20ebc61b03ad06a60d48300854f20ec042428986d6250a13fc69f0e0109ee0d4972084f3027458d400788b2001a139c015174509be3098637157a142490a86d50a9e4b2c00482c884cf4ef42848be684b716d4048424d95ea17ea123c65f02f9021e043809084631c5c2a5422f815e02c45d0422ba54a0d4a0f2c57b0ff64c9ca9d849b1451064695d845b03ce1b640c881e5045608bca4381c0845f4aec22d845d03ce1b640c8899484574aec22d81e70db206440f28223844644d2113d6bd044708c47ce421da062055c81a41b5808606d210dc76f0072149c8f041e3aa9e4b2a0efc97b2a79076e3888a5902ae05647b941d78fae142a0e8c15918ae43220e2cb05038a055c0ad8f80838b425c83381591ee9070e13d848d012106e64128826836b48b44be841c8353185c04241a78be214446428024830f1094048415d87860a4c14a822509b2099a067c0cf02ba063a068d5d91239033e0c7883d00da043c04280cf023e24fc36d40cf819e20f403695d9123a1ccc16183bd071e043c0428643030e024427784092bea5934572845f014602dc0b682f5110e03440c4887d02ca59fc2cd811b255d061e036810f2b620f8443c40d182ba1ccc0b382c307360ef403f8087012259340c381a70cd214fc16b834f030e13bc39982c30bd61bc479080d11d21069e1618733137a059c1cd83bd069e1bc453e821500aa076c1118263066a02dc4ac4187858619c4332866f0dca51f425286cf04dd05760b382c3073601b408781a72e86221c43e815d0e461cc439681a9030e077c0de95b1012206d40b2807f069e0ec20dac59b0b56019421996aa83530574398806d021e069cba1888710fa04940a28065033b16ac3ca418782ba09340c3807f010e02443788e7c830f08840ae873100da043c0d39743110e21f406783bd02ca166c036810f010a16ac2db81a900c90576036810f034e5d0c443887d019e059c161839b077a02140ce815d024a061c11081650b3616ac2db8271035318ec61b96232c6a036c05e811b00ea01a47b094c30162216a0d3c6110c1e069a0aec06d021e09fc0ae887b110a5adc0d3c83d1221067604380910de201fc161834f042a077473e81b5107a29f4067816700da043c113839b077a01b4aec8911123a183cb5b8187110617ac90195cd01f9061e4de94ff04bd033e161821f024501b60c380cf00da06541dc808500e6087c1f38122830f01b40428186819f01b404280cf030f0ed44614123809e375a067c0850e8a048c3868eeb1106480c06785af00da06541dd863107721de403983e7069e1a44b1081d5009e54d40c38dd68247033c41e8194819f02142d7874500da065402582ad07760ee4031877900e616ec38c85ab0fe6499c3708659012101b6042819502461c3441e80850246012c03183110b5e18c4a678753134a22f44308973033a0aa4067806c833b02140ca80630b661de41e0807307ce064eb1081d5009e2192091c085024601cc0c980850096561438f8755055216bca6780cf062e2acca4589a10e0a028c24788852cfa07b4afb4193810a064c3a2812300e60e5c2d9877902ce065416185af0c62033c3b08aa10e3e1ccc4de819d1342269444288611b6257dc05181ed2bea024456b84e70f5e1c620ced4ad00e5064e042812300e63bac150821b110622e413c85ae824702140ca83e703260e6c091926b1342012ca6785ae8247064c0ca80850b661de42d78631043e0e6c1f3816724d6268441b874923ca034c0918062832702143a28eeb1106480c0ca85af0c6220dc41a87490fe21a9c0314187844a071206ac3c7056e) (q (ReplayFast.packedGroup 6 0x3ec47c8815310d609a49c0416f8dde194c4a886a104161a7c22d807d00ae07d437686ef0cca05bc250974b25961fbc1cd86850096173c28b82ad2662228c47a84071f52447c864831923410e6e55e81c882df1bbc00f816f040e2a220b7c6ef0cce19940b740578d3e081c10586ef073e015c8a891430d3a456423e895121721a14376869b03ea455433287ef21ee456c8f9839a873f1bbc3769468862b1bb418a439ba22e09b4201915681cf1624a57405b894207d4103820b0d421a6c37686ef09ee01f4073822d137a29bc4e38c4d11361dc4368805b088610140a99381154e011c1cd839f06a5101633386652e964b2ca4b8013093e1014a1481c488871a7c333866500ae45447cb8335229205beba592cb2ed2101202dc6ef0dda082c10381f501ce1b444e384a109ee19943098be3259611f437786ed094213dc34e869f0416199410389c717c64b2c22e86a100fa08b4626889b0ee207d434d815327022a9c1cf8443142e016a0a9c1531f623e44a168fbc82a70cd42328e132241039e35084a109ee01f434f869b0d3a199407384a702a620fc3d480c106c60d9c937900305262afa0a9c4a109ee054c23d816f046e11f67cb8335229105be25084f7166605bc41380fd030e021c7d8447ba1ee4b2cab4854481cf45547dd847721ee039c82c4477a35a0cd47dd4475870e2f5a238cbf90a721056332841500264b2a053c1c3014e134a237c5b71a59029e46686f9014d119619a91ae88c719740e1445f9b6246d43058c6e88bb46c47df8335233d0d961b285fa88b701f4b9a803b1f5105d60888869126205d21e6c7f507991156a73900e88a72f6c3e58bdc882b199c20a849e88a3043c0888cc2889f043c0364193907a0ef40c942598b6e0962226c74703da047c49f908e88970b1c3c1444981be06fa223c99d1cd63bac38e4445859e17bc0ea85670626022c98f921288870d8ca19442f8c3218220aec4f3032a10bc1a783e70886057427984ef0182092c7ff444389e6110c067842e888713cc0ca415d885e1e4427784f3032a0a740ae80cf086f092c036810f071e02140b688832406576441e8a2500e505761a781d502b910be279806288035a5492641038206578a1eec9dd20c20c8a1eac65f03850f2e30989c124290f061e0905481271344049855f0ab6432a06cc09501b600b406c431d89960c721e0d0530aba40da1c6d01d1ece0b2480f433b81ca0a9218ec79703850a9680c901f077e4072150d1a123660cd47e0426b809213049ad4197807a01043874151844a087c05d40eb81d60aac1528ba481d72f6c1508c4281a3184c28494c301d617ea039c0d100e5019e0258941055a248202dc523055e284202cc6cb032d015e7cb8091228500d67cb837b229100be01790e900ce3e1c01a82c906f60244875807d21ca438c36587a102a100d60338f87005e43a40ad906921c20164872803521e2203c406833b21d643bc47f81f507ca4f6c86e89e7062243e201ac05900ce3e1c01790e921c2056c834803521d61224408826a806b019c7c3802f21d243840ac90a9006a1e94877403580ae01648728035005e43a40338f8721c207d486e86c5079623ec94c8e7521c611c403e4059805e43a40338f8702b242a40ad906901f6438402c90f10b1a0cc47e74059805e43a440790eb08ca01f202bc0671f0e00bc874805700b2016c85490dd21ca43840fa90eb101e0c72194c0fb008a27fc012809705d20ca4a33431d887e43c2135d10121dd019e03e90e10cbe0c740f990dd080209ac23390e500ce11fc875847321c61a2c35b802f21d20f842fc895b20d21dc499990f907960c4409985590bce42a218ec26b094211fc875847321c6119c87281f321ba00d401790e90d16203c87880670d6e0f2c47d88ff25324f6c1ee88a721f2204428b9069062243bc17e963084d700bc874831d21ca0d7c875807d0f4256d401790e9063a43941af90eb0602438c732827f00fa12c44b78e83068e09ac07e43478c6e4b9a135c02f21d20c74872830121c6010c1358448863b235c037802f21d21b2c87583bf282e438a135c559005e0d1c8744035805e16ac874402f806a01f423e8445005e43c432e80850422085c73e832f06a500be32e803500fa11f47c3846f21c600bc22290eb0d16118c872805b0d6e021413584a107aa23c499983cb0ac60c72135c65d006a01f423e8f87010a1114135903901c63fbc190906902aa0c7687090a9063a0842135c03500fa11f47c3844521d611bc871846321ca016c35b826b2152158c22183cb1fde23ec94c86bf1d2e145c876880b14ea43ba135d0e10cba05fc4954035888a43ac01a8f87071a43942238035088a43ac7c3807d0782438c1c690e512de3a0c13584b1097a10140aa90690cb61722135c44521d600d47c383c121c6529c2174035a1c200d40f990dc806b1114875844b006a42a42bf90e5065a113201ac07d04d600d487193b721de01f4225896f1d06170421b90f10af214c427a4437888a202c875403588961114875807d065a439421b806f21e24ffc7f7826b0a2e170401a868b058e012c010879b115243b494c84a7080d11364e590e28897520c03e4449a65e42a2223d41d21511116870844504163e1a222c07d08f6021a221d3b3085d10ee0049444885f0554834432986520ba21c3c42f070e) (ReplayFast.packedGroup 6 0xa232c8cd0005118e9dd800288bb279400141c7838e000a22dca030005113e39c800281ff03fc001425784ae000a226c8230005112e3d4800288932af4001444394c6000a21bc877000510b64138002884f48540014407a732000a202d2a30005100e31b800287af170400143d58b8e000a1cfc5c500050e763098002873720ec00143918c72000a1b2c84100050ce641f80028317062c001433589e2000a18cc4ed00050c5632b800286231944001430f8c2e000a186c61500050c0e0018a2902b908d600186150d8e08d2178cdc300050bbe332944485bf0d4442242db9036205c9944085810a000a15cc2b900050afe32d80028573197c23142b78cba000a0b9c48902e50a8632f800284eb0a4c2a38290849b0f54001403b80764882125c0030cba091e123800284871e140014241800a1bca11bc11f196900d67cb9151059200d4ba59152831f0844458817c80c700249b4404b80964542001c18f0006018a0f6c07f038906ae03f8b071fa5067604e8095254506563528a84829f212441d8d391a5a11240a781951a49053e424883b029e0e8c20f873b035606743b782db05de58420cec8491076053c20f81ab0e76059c0f6819d0cbe19748e085ab02b6055c69a8fbd21a645e40358181027a0814175964d136507b6424883b1a7234b40a7841f03561cec1d181c905e20c0c16d8c4326ca28120d5c11f0cfe130caa78769033b197c84d4195909218e469686311076053c69c85070c1e310c1e3819519263aac1c788831542480c063951b127a062466b81451a69065669688490a0e310c1e382db043e20ec69c83a3102e374c1698cd7061e031c2d24193810e0ab43ba814f015e03cc43989790895058e4248639024a04cc0c483c519ad05762888aca82833efc2ab82c9239504ee0b581690049048e8e5919f077e470a077c23907f211d2067c00524f102fe7968f310592371a042c65b02f1020e0e4944e80e713540dd84d32a7612641eb8aca80db05547f64067825a0ec40b1404f8d1a06aa025d143077e454a011c0d32679000e0ca834f00060f9c011804f03aa048c41e9535057208940a0813b004a57bc19c40238096065400184370096065400183e7069e008c04281ed107a01cc033806d02ba1bc42168409061a020c2f8849913d61ef43b9406d889e137c043816510f2480c12640678c320f1428481452c4630dcb1a811b244623cc03383791032206c0008343105627ba033d623028a18ec1e281670bf605ec24c8237004a1fec4158bcc809706540678003832a019c15f804b108606541a7819309f2000c3b7917880970654421839d00ce0afc0f6861b004620bc025834f094659342ff876f05ea08dc4f880bf03ba1b241618215163a022427d4067832a210c2a4819300ce000c5a94023832a0d3c036838f01de02c401180cf057e012c42189bf09f2064c89a82a90c09008e121806d071e03bc12580230eea576449d40238e0a1ab4421804b032a18c401183e703262482077c243032a01b4227816d1106221c446920310fa266c07792450dbe20f40ca806d033a201c2dd8426833b012c0ce95b90c5a0494348892081df0654227816d1112242c438888324061c14067804b137e03bcb1186b101fa090419188670c0103be0258195018e013c07782a90c0a0c8c3004243832a0e4c38280af04ea222445b824307ce113c042822d069e0a84156804b056e065416f883d00e50b7e1a7804f03aa1e2c1c842b7869e030432584c5210d0a86057822d2b8109d6227899e849b0ee4b2e94ad106a1fcc3fc4241ab72181211bd533056d07b60f68237109507b611b8085023e07b412682410b960f94844424d8b76000c3b783e5211908de0ca883d032a02141a7844c841b3994b708a8483a300149eb41cf8a7615da0e5c3650499054e30a930281071e9c58e804a80bf33ec8a84057a2d245cc0488f9c800b0e7c34f86ef000a4aec0fb805700bd00161cf80570d3645dc376926f01060e7c02b869f0d3a1bbc332868502a6235c87b949722d245ec88d8f9d22f2411c86080910dea09d400291730fde45f20a9c0570d3e1bbc89a820900bd020e350839f00fa015c34f869b0dda1bbc332829d041a235c041889b0ee2073c0e5829d0106226c3b88152839f199446b938104d2054e0a9911a839709a4479826c82a721ac8b64083a2d212d4626405fa2d245b419a8f9c80b70d8ca32405780ae197c18a805780ae07d410586a10d3e1a6c37686ef00fa116c02d81cb12ea226c3b8808280b7017c0a9820b0d3e254402d85ad1f51016e02d86ef010d016e02f81530d42082c03e80570d361a747dd8fbf1eea08dc16f852511ee016c036405f8d42082c34f845b00fa015c0fa869b0dde19a402f83b11f6d017e0e7816f012244948df897511361dc470991c12936415402f8e8906221b0c93491c4839f05bc8cb919b1f52447c4ba823711361dc4709919d2936413c74486c304b646844b081d082df05bc8cb8fa906f646420b7c16f01220cd48d4416f9f620c047db415382de1a8403e805704161a7c22d86ef0d36072c4ba889b0ee2054a0e5c4772335054e02b81f504161a7c37686ef0107054c37786ed04161a7c02b81f50106100c7098319270209a40e781cb0d860c441cd82a08807447c19a9120873719a47099269063311948ce41539f52))) (q (ReplayFast.packedGroup 6 0x298407e424d819609348fd8b62849b47ec08c838b170d07861b2818d049a0f4415b81e1049a0c441cd8365075e059c284801f030611241d8827d010e2bc41c4866b1f3e35b4084835302d609bc17381a284fb0ebc1c583cf089a23920f0c24d07360ebc0558a1f11ca361c442827d2bb218440f08a27147657dc3e08cb301461c1449a8bfc849b0e6c1b2848706ca0e6c6998311056e142425281672bb21134648887b049a2adc17383b1003e021c0b581a32a3a09ba126c365062a0e6c69983111a4627145228bd90e0a0932252c36516c60d941cd82571a650f461cd84a5075e0f4450f8d8687a30e6c25283af056e142405588e5110a2bc46b6920702120f4417980a315323012252c38b075e0f3c472844d07160ebc1e788e5110a5b0c77595d92bee09f447e8bfd196604243e087051e2d121e69696291a6511c605780b117f5116e53086ae834b143c0d2444987ae1292031c1c300c605f221dc50901231244048441d811205f220cc4e1208d0ff6b8b8e2287db030417180eb14110f06174811e81cb15141f6846107fa03941e043ed8a8a1184272406d943608cc0368f6887c30e3452785570592157c0718f8086f7407480d837b1ecd0cb618684d486270ebcb61430988b205aa14cc1af25c20f82126c2bd144107ae06588dd1c7657341d38cd5245231020f1c7e10212109a0e6c17702ab0ce40c6412d87220622093c501022219cc3058528824304440df40e7928a342c0968b90816b0c4c184409187ae093202ec39d022e2532019c6c703d500a61a987fb1055008601082a100520dec15b91be8043008415091ac80530a847dd402180420a8415b8fbb012246fa010c1cd0066078c0938299065a4aec89680b501ce50743f790d900ba0084454889d07da100c2b883d702aa50c412490a1205a443c4a980290d0a19940d792cb05ba04821f6c0e7283a43641f7854302aa4282073c30d016a47548e384b101ce01741f6823b01fa157c86c43ed816a100c2fd858521b2055440690a1260a478a196c299039a00cc0f180b50d965d2c96990f700125bec1a384b109724fec3d18544853300cc8d286cb039a0cb48cd41cd8066078c05a81c7234a466c3d084f6838f2ad4201843b038e002c00492cb039a199420c853708b5078e7a78f0d0d3e0a62093c0331f5e3f2434f86cb03c6049c20e41e38d3e375405a974b25a60024a22834709623eea019c0b5010e3ebc6ea80331f8a3eec0f18fcb260a3ddc1f6830d0962039c02e8449080617ec2c281571f090fb635483ed083a002c0048ab5039a121a073c30d0962039a224c0fd0476157c7c241e3806620447e2403388920f5c4e9844907ae09247c6868d0afe3e142be805d0ae2100c6ea80b528623dac95d80331f260084454889d035e0b744058fcb27d6078a224c3ef0a823f2c3f78606887711c4836441585de43da1f7d2cd273a199421d43bf856e425a19ac2a123890cb619a824084730e24927420f8a125c720daca2f0891065e84983bf213101beb6a835280b30adc02c82390d360fbc03782a1086e40ec235406f80b203f41d6832c80b3065c02c82a1056e1054037882500b20c5415b8a772576235c5ab879d2d8a1ef428482172dc60bf4107419780b20a8415b92f3082901be02c82a1056e01bc33286a511ae070a037c05905420adc20a806f257651fc15b82a100b206d41b2839b0f121e7420a92f3082a063446b806f152e513c9ff86d5142a065c6f9962306a5065e0cb93ff0951065e26b95d5011a4ffc0cb8185289e2a5c1a48df306a512a63e483630d1d06d602c82a1056e06d420ac063038506d6817805905420adc0da43f98a4a465a0dac4150e7a1d041d181b507f2048a20ac66f11ad0fe61d88bea865b0a8415b82390d361e5ca1d83ef048208b48e28b57103a20948e187ab065a05bc7db88ad2dae3dfcb9a807d0a2e176434b432d9cca0cb211cc2a1056e067453b824a80bf0a8415b805f07f212a41258043083a1aa41fc80430829017e25384b50412074415082b7237e017c2de8365040608e225ac4a705420adc0ce8043083a1aa420ac41511f20d6220ac2a1056e08149bb423984721052254ce65094f0a8415b841b810e3eda20ac26108e90fbe3cb9278817f265c031c0bf00c64b4a05fc41b156a007c2848403073a02fc2fd8415083a2fe400483ee883740ec20c851b08361994093817c88d711ac0ce44a588060e7457b4301875a061c8d4419d86020672235c16f065b082c196437198d211ea0d2c055034a11aa1afc4030be21bf41b8859081df0984077430186be0c048cc44a3815e2f7a180c30123550d7e0ce835f077e464224fc4030b0e223c185918b02d64ba2133d3e304cd0fbe1ce83ef017e002c4bf4495858206420b5c30d02d64922248c4030482033c543448d8d464a7210bc50908ed085623e8a1d0891064610a8191042d0cf60be81c3102e100c245840d086a1a244b6833c8593415c1648f6c891725ec99b44898182025c8fe4487880614da196d17322d20c048b6419da32e46a419691bc80070674001415d82ba000a17bc2f7000501ce039800282a7054c00144818da2000a053c0a7000511f6bac8002884b1094001447b9596000a1f7c3ef000511de9e78002868f0d1c00140d181a2000a1e5c3cb000506e60dc800284df09bc00141b5836a) (q (ReplayFast.packedGroup 6 0x1dd4041806b265e4ffc02180410042012c0ce896120ae40cc82e8359209e1ad42fc4021a7fe0adc00a83b1004d00561f3818d06220aec1f382a1002a032c15b87a30042130412588f300864cbc0c48093078a200a010c7a3056e005416092f3259a08eca5789f32e520f9c06582a107c10056160801501825ca4482831107ce37ac15b87a3003e091c15c94312596012428482ee802b0c441f38deb05760b04150801500420e741eb850908920e6c563879d0f4600ac05385f702d601cc06881410aae0e3416480e310223ee2010c0210582002415082b70f3a1e8c15284d305c5008600a80e105760b0400482a1132e092401a82b70f3a1e8c1968021091e01f41c6823d15022e9201ac2a1056e02fa015c2a107ae1e8c03140158f460adc15d82a102fa081447987930831004e18882a108c61c1401540098026002415082b708d5004e00a8012804f0a841b2879701dd004e00986e70a2e0a8496988d7292e43dc0e48be3006a57ca00ac00900261b9c15092d311ae0054269972905820d9415b818d09d2016c1008056802b1e5c00940098026145cb7d800925a6009c0928015097a09c41d28424802b009c28b80132e1e0d940c6817f04fe0a8400a8035840e151200ac3110a2e004c81d96fb004e0d940c68145002a0a9c37386ed08b237ac078804d00120034150849f056e12d200ac36506a60052013c3650a2e004c81d970f004e00a615084990e420cb2013c311031a145c00996fb009a5c3c13f82490dce0a84415802905a6009c182830b06c6035c3da81890b3258d415b84bd04e20aec01a40278a2e004cb7d800900165c3c13f82a1040e07d401380db0a89009e28b80132df60134013970f04fe09a404382a11f023d9c7ba8fb11f2203dc05280a88053004c415818d0a2e5c3c13f82a1002a081c0fa8353078a0b5c1a48029056e12f4138803586f600d41d280e91f65005628b80132df65c3c13f82a104463fa415d963480270c4428b80130106048c1248daf132e010c9979445011a23e4332866706ca00540c68993025a1dcc1e296d506a61062091c5170026020c0cb839b0246004c28b82a12d8a235c0ce412384b60a8415b83f90245065e1508197077d01be23883130d5d004e12592bb0a2e0ae412483e30426063400f8deb07de084415d80130cca5114b1a962306a60b74024804d004e071c25082a10eea0e6c3c9879d056e0084b62807d071a1a4c0d7823d113e2594270942f20b5004e0c6851704924b2c87b801300120724b11921f00de1982222d5fb088d0d361cb8452861b0d3422240ef89a603ba082c5f30209074e1ce81d280e70c3403941758c1605d21e6c39d2add0ed61da83cc816b0b4c05a451f873e14f2262c3190a3d05ae284816a836b06d4283421587ae0852093c5a1024d0836150820c863b131418e4129854204a22a0c30d0d651066150841889170e7c245430380360c0a0c1c3d70305077e1cf81de8a7f0e7c99b441187aa104229dc39f139114e6187898c8a671bc4a3e4531873e54fa294c6f12ac9008e1e38022852f0f5414b4525861a192228ec2a10f4d146e0708d848a330384601451381c233fa285c0e11b25073e3da81ce842f0f5c10b450787ae11f2282c733080d086e401821a820b17d408244fb863217b227cceb501c113de150846a843b087482444f583de36fa268c7f309a113ce9798fb689e31cec22144ef85422652220c3a1102e11046e942cd8e961d3c3e38663059a1ec2266c2a12379115e26690068333153407f850d2b3d053615b82a11f6d04ce3ce8190825f0e6431440e781fa053419c8133025e16ac5ae95d91682066408495110f82115c1b280e688af3b8422b8b2283332d74aec8b4115fa528438287c107ce0d446ee836503310536401814d05424352276c471072e42cc17144e9a92e4b4c03a812c882b08ec4f9812c834b17c40d243f1a42222144ce87c3088d0e46150851f2bea1ccc5f040d1ac6a59fc068841482d70e440b583f089cf0154ab590d321a21ddc86744e5a2c241f40ab90bc89c742648de8157219d0cee088960a80970cec02544e182820e342ab80e3181d137e27b806289bb055c85c44038bb60db41b7951525e20c260458089004909160609729073e100c022864b0a12090c122896b08660c2226cc50907ae021c1d882c7089212447e140c387aa030a26bc20f08f513562298be089a316ac8e2402b805603e220cc0e122da10648bc44a58712129214cc68d0531133e0708d30899b4014408900a832b462c0ca8260808b0114b9e80ba898f241c31244c38a1a11da260c2a1033b0adc0ce405f80b2017a25ec271030e038225cc40303c912d621b82f12e1e06ea254c2b722e509c613880ca894b0e5c6a14497854205ba243c31113151216186805509321aca1e8c31102d50f3e15b81c285cf1164205801e84fb0adc09b8451023e330c3a385b7213e1efc0c5831a82df12140b7426f86a2047a126c2a1226907ae365824083c3092412f407980f205f208ac6772cf5001e5ab80070e8503861cd836505421dd415b831103c209340b380fd04de29ec69984870fe616acaec8c9104fa038428f89a11252007c49e95cd1c7607ac6208cd517b233646f194950e121c543e087c3092e24e435e8993024a045213ecd232bf62714797888317b2480c0f5426f83c2) (ReplayFast.packedGroup 6 0x3f62000c311005e003404e801b00ae002c08e92db00f6025405081dd017a0d946f582b7062a0e6c2fd859306f20dac40c800107ee0cbc18283ed015201bc7ec4057862200bc006807b013a002c04a80a103ba02f41b28deb062a0024378850900ae17ec025842d115e0b6c28e40bd86220d946f582b7062a00240f28540814300bc00680dd005e003404e809b012a006c005807b06ca37ac15b83150736002437882a102fe0614653811b014217cc284850f0e8e02f405480370b120d1461880d1038607fc12e83ed00de3f947f0880b1fc503465118008806f0adc00486f10542120c01b817c817f0adc00486f10542120c106817c817b002437882a102a615043c489f881530d9433f802f013a006c005811b012a0adc1cd800905420e5422881c5130e00dc0b8851f04c207fc22a40a1862200bc006809d0036002c0c2817f194e046c04a807b06ca37ac15b8315073600242fd85910b2620641bf83f708661fc41e5854109da0fb47038de90a42385a04ec04101b501ee020809d01b50036017804103aa01ec04e800d01420092006c31100f617c424781d5078600bc06382b700121bc40068303027e108c219859301c209e43f887fb034214743a480a78c6213ac418407b862207541e1802f018e0adc18a836500121bc4053800d060629a4219837d00020384149958904221d243c4801300965abc031807b140211d2053c1d5005e01041b280a104a20632050c2b700121bc4150800b0116070c9748210811b0c441b28deb062a06944a4405786220d946f583150012103c284894880830adc00486f1054210d420e402f86220d946f582b700121bc4150818d2c4601046ed80e1005e05f40e1819106a6015c0c789ad00020bec17c81b3011a50c47fe80bb063a13fc2c280970a3a1d240538016805f0c440048365031a0adc15086f10082376c6f583150736028401780c1017a599404c80a9078e00ac02b837303f217ec37b8587054502a61888041056e0a8400486f11bb600bc05e8099014211841b2818d01c2588c6f58315006e142421b85fb09b6158478c40378842593c106402f80120224050846106ca063415b82a10de201046ed80e12c460e6c0168409099626b428e837109b65a448588181027a068c9f782f12da6253c04b84ff020a0b7415180090de214743a481ff014e002437882a1005e02a401b915300121dd414c86b70d724452054c2b700121bc48409077101e41e2053c06306ca03ac318883702221b02050c00906ca063415086f10082588c18a8531014200b400984bb09321dcc28e40a18622002437882b7054201046ed83651bd60c5406080bd0442026402585fb0a1e147c51080090de20adc15084830082376c05e809906ca37ac18a80c1009616240c6962307360c841a9821701271d1c151404b8012206428f89bc80830c441b2818d2c460c5400482a10096022c0448041034e024c28282bd247a0d4c0d64093862200241b2818d009602240458041034e0adc1cd84610b1e164409e894f097e065491e811b03a5012eb1182b706ca002437882a102fa070c0c883530096023410880770056063a046c2fb05f2109c8c54057856e0a841e3802b0cc201dca2b404b86220a8400486f1056e070c29f83651bd614a401482e7081603c402a851d02a60eccb48404186220d940c696231bd60adc18a839b0012022c020804b00ae1184204808d0f1212dc07c96c508320d4c0ff8093018a135a049d6d52da20284330408d856e002437882a10a3a0cb426d943680af012c014800906ca0634b118041011603840448063054214c420384050ee64ae438285f1093619840d1802506da041c084826d00ad016e1cd83651d6a2f8202bc39b06ca2bf461d92ff1891012e020800906ca063404480632c460adc1cd86f10096147409a918f25722004516830900ae02842f8953b093a13241e6812500b5018e1cd83652e2d016e150826d00121bc41b282b7045e115c51c80ea80af0c441b28deb056e0c5400486f105420dd41b7836706fa08a409681cb00aa1614352848280970c44004808b2c460d946f582b7062a0a8426d8a2d0612012c050837506ce08a41b7837d03961dcc2848665084214c2025c2b700121274a1b84330ee50106004808b06ca063415083c70cc2089414881f3035900d640b89d480570c440af4021878a04b2004c36500110056034806b0259002604382b7054200240108449019600544f0830101c1005622480cb075a0adc00a82a106b2112406583ad056e0054150806911f2513c0218041262601640774021831a0adc00a82a1004215140bf81b501960eb47db40218622063415b8315003e37ac00a82a100423f4c1d680cb2c4614242fd8099004e10b415c86e704cd009e1888049286202f2010c2b7031a05fc0c281b5097a032c1d684151f650026004818d004206140bf82b7054207140e48027057213a40b74027802a013491f96fb0252092a010c18d02fe0adc00a82a100d223e49ff8043008200840ce949b0a3a016423289f3205e54ea004c311031a0adc00a80090542009c0c4836306de0f1c0158083006a012ca2980eb20ea42e40ab8358809700541508203049207fc025821c806b00544828b0b13c21ccc0f084f680570adc00a82a10055009e15b80150542009c015c3b11fa5009e15b80150542)))) (q (q (ReplayFast.packedGroup 6 0x6be0008492834f000429141a5800227da0d0c0010c5d067600082308073000401c419780021d5a0cac3110ae5014e000805283230c4454a418f800210c20c4c001157d05c61888b9282d70c44534415f8622264a0abc001050505061889430826f0c4429b413586220dda099c00123d504a6188932682470c442c9411d800249ba083c00115f10416000876881f300043a140f78002344a078c00119b903be0008d3881db000460440eb80023412074c0011b3d03860008c6c81bb00046cb40d980022e5a06bc00116b503560008b6881a3000462340cf800204da064c3110bf502fe0008bde817b000460b40a980020b12050c0010edd027600085bc8137000463d40958002350a049c001108902461509002811b00042de82a9187d0026000800880f7000437e876880df0c4428483d7152a56842c8406d9c563ef2031c2452445016e00085090892024202bc001019d013e332869d21e5012e05c80b7004a068caba4047804a253c04a81528083102418c88171ffa14ec5748346806f278c47e966911ca1f0438280a3110a38d476c402f85420c02016c2a1056e46f2009c39f028e55d2006c3d5098900269389268800300241c4800106b9002600080fd07360d940068013005a57341dc89a113462214469802f1932002469589dd2bfa0d5c08491d1134e337a004c02d06ca0e6c0178c99000203f4004800d2b9a26844428013056e1bc415087332b26028c05b86731a76102414b8309038500be1b2802d0736000407e8009001a57344d08885002608b415b838f2d6e043c57993951a5605b40518390805b004c1608009005a14cc3a4800d04d200041b2802f03660e146ff89ad0a4e2684419402f805a0adc1cd836500121314508867f294100b600982c1001a000407e836507721ffc017802d191d00be00080fd001a57344d08013058206cc6ff402d800203f431680090de20e5c4ee8a4511061c1490195010a39004e006800101fa0adc1cd83650012004c5f095cd1342221403184d51b62131422d401389f2003600080fd07360d940068013173a312416095d9183606cc1c28dff135a26d2009c00d000203f415b839b06ca002415085ab00262f841a684c50182116c80e40138576000415b836500121bc43ba80131006149c8b191db0562230444e802d05ba06cc027910c805b000440182b706ca0d4c8c240138622087c15d8001056e0e6c1b280090de20a841e181d5008e1e1c13a8483031a102408f80d4801b0384116800101fa0adc1cd8365001200340318013189223843e58c3f098a310a009c2bb045a000407e82b700121bc415080af0b56004c0148ddb1de600b2014c2b705424072009c2b70542030480e4001806e00bc070802900020aec1608365173a2384b148c3f0026310a01bc02f01c200a400082c1295a26844429211089a512c025402f81c200a400082bb05820e6c1b2805b189100a60708001053a0f4c472888511c6480c01482c1005e018c15d839b07b252b48f687f1175a30ec17b80af08bd00be014800105760b0414e839b01c2283c59f829f166100a600080e1053a0f4c47292110716184440f888511c6480c15d82c10eea18c411c83d9295a1aec3ac87ab088a282c4ec40138f3a0b0415b80090de20a8422195f50936376c05d400d86ca0632005c49b06110006188800b0a12000401783651bd600240c6817f0a0e2a5421980c927c6200429a8ffd0cee5a02005c001005e010415b831500120384452800b01b20034014807f006e10cc23080130006101ca9d83090e0a06843f887bb2a2a042402b8afd07360d9469d85b707f9015e03183d8806f0c4400480290116003401780410002229415b839b06e205742b98595004a5b1436b87f1006e0adc00486f105424dda01bc0e1018e00dc0318365135a18c4ace96f7134222148f4804b87360d945ed8eeb1a7500de0ff836506a601fc070802325660e9cb6a81091d6256740df960d134500a6188800d005e0104000800b01b222941b28deb056e002437882a10a7e05f40e181910a520b9c205835301e2121428e815303765a44169828f0dfe00941748106801b002c01780410002036401488a5056e0d9400486f10a6614143b683712afe08ac24a400b800200bc45280c700820d946f582b7062a0e6c00486f10542002c006809d2cfe58d45878095013600dc068811d038601fc02b804b247a16241a9809280af0d9415b83ed00de015c43780ec80af018c44291e8801b0c44017800b0002229415b831506ca002437882a1001a1e243b38765051a0dc404680d105fe070c2c9808b0be60cac0c6400d800200bc45283651bd60adc00486f10542147405f8433001a070c09980d10d4a0d4c142828b08b20ba40e2400d801202fc21986f10a3a00bc005800107361184006918f2782200402b806d00121bc415091cb056e0a8440791c280db0a848e94057856e00243788057101a202c2664057856e002437882a1239a20448e2400d86220d946f58315037a012cb4e400b80121bc452083330a39000602b802f001a01ec04e800b012a02840ee80bd0036010496d8037023a0004287858300da01bc0de8c7104c2079c340406f856e0e6c1b2806f07d901b6006802f013a002c02b807b012a02840ee80bd006e00042c1850f0036037408e92db056e01b40f98ed50152) (q (ReplayFast.packedGroup 6 0x4a4400b80670196003c0b0812500b502060d9816707460f141678145194e1104a60885280cf21a44af80f080b70034009800101de04442db860b0746016c3e0844b083e1c1404e80b10456133a02dc39f10be248c29584ff2d32048a00bc00b12462324000801301de04442db800d045a033c0b28161071e4dd433c88210fa20fac04082cb05ca04e443a8c4c802700340008013019e0da400581a5019e0c3c0df816714c202ac1d78a3501ba238c4738af1121a1744901887d013a028ca7a800f083e1cec22787f5073e101c3f580eb081a12e2009c00d000210ac1d180ab075e238c5789203013a1cec0d9961101c252b428d400d801600040098389001a033c21581bf01da065c50585d114c25bdc1da80dd0fe214b4075400d801a0da40764013800203bc0f280bf0b6e044433983931106221c901887d1c4628e4007807f024a004c07e839f002e016c150811f03d9005e0548189002e0114802405b860e133ca2680f08027000407786731106480c52881752b9a033c078830701a1003e1d8824080030004049400d815e0aac3cf40018026033c087800f00020e2428b800d00b6027430780b12af62bc45058889110e0d6c48588c905c2146401d84aa80b700bc05183af121900be204831907aa15d2006c013031a00341e2800f07aa00bc04e831908121cec55784f115ca126c23b82f5023604b42cb967e805f004c067810f0002183c51a4013801a06340078001012600d41508013003f1f8413d86fb07aa10245648939085e054487e400d8002004c00780010712102400695ad11ca239c442887d10be007c07e84fb0125007ea0287f702121f0407f400d801e003400f800101ee2404234401f9bd6003c1ea8001019e576400f8319081200bc07b8a61008203f2017c3a91c62243447280a3118e3324217401f8002004e4f4809c801f0ec40438013013a0a8405882b7001d004e00083890762021c0c68deb063e007c22483d70a12060c0098f9f090e0d4ca7d81d280270f5c02d400fa03a2c2c7db4001856e003c1d88087000200bc26740018016007c06a8167073a11241eb8509019200040fc84b11f6d00061eb85090001003e00583d501aa059c0098319001a102404a81d7099e010407e8067159253ec3f08287017e003c344842f12723ad405d80d103b2008a033c40906320f54067838f021e00c43e0841f085e192c07f401380160f5406a809d0c1e02c400980fd0b5618b43f98067019e5adc33e895d1112221c078812510be008440a80c70dba2a94267406780ce025400980fd013a53ec3f083a10e0a026c08495fd1112242c19184ce813716ac1ea845d09fe191c51e80f080cf004c07e809d0162183c1ea95fb11122234485899b133a1f0403381090aa60fec25584ce80cf57ec443887d2bb2033c4e280bf280a0e1411440138126002c04e821101aa059c1ce85090192123c0098887119222244858883240602c4307806729f6033c1c7810f099e12aca5683fb01a210b41e387c110525aa40dd40678e0a12bc0dc4013abf65adcafe809503c6033a005c177031a002c00980538762129a009c33901be019c0668013013a08c40c8805301365774b1380f68323019c06f8013013a0e5c1dd94088027037c03380cd09420eec7148ff10eba1d644488013072e066c1f8401380ce0334afc80fd07ce0f9475887f12bba0c64005833901be05dc07b8013020f088c9aa81c080170ce406f8067019a041c0058e291fe20fd475895dd0e0a22443a487f1242239ac07b86a70135041e03380cd02ee0ec448b822e8017037c033807f0672033431983bb1c5257e4758889101fa1fc4442800b019e043caec95a7170a03a409281908017019c06f807f07fe027419c8239020e0a5c00584428473019c7148891110a0334aee83f50672037cb148e2f01ee026c58a80bc820f019c7148891019a3fc43ac875d01be041c1f880e88463019c06686330e2652f41aa891911323d6a06fc0df00cd08be15b82a120a9064e0a78192839b0adc84f402d858e00b2033c1cd00ce37bc28582391b5208ea033c2311bde08bcaec82450a32033c77589c5110e027443e800d010e019c4968512848b08bc0e682311dc256145f8800d040247ec0324241810e0592118cdef045e07341208245072638bc441888d1336512c59b8d01077a0d3c1f382771ef208c2122d6291809090628d8bfd1dc2361a11ec3b10051040618c81010e521492117cdef067208f428591fb2c5208bc07e423d867208e419c8da9214a08eeb138d0084730edc118423583660ad2118cc6723f658a4631825718c108be12b851a84570f741918389121e053c446867283272f6c0c980ee845356140784225857e0c6401741e1873e10cc10e853a80030784000421f8b0a0f440d1421d925e013426b421b893a0322109c14f17b500be06582a1005d03ce15780f310e223a4561402f875a021c2ac84f3005d038e2ab815b2d62038c8194211902e024a03cc31900f2070c0be853f081a161417383d1004901e60358078841b0c4427340018002137a100c00109b107e6000843a83eb000413e40078002001a0f5c0010949079e00081ea83cb000425141e1800212420eec00106bd06c600081b083a7000416f41cb800209020e3c001046906f6188840082f70c440bd41bb8622072a0dac0010435) (ReplayFast.packedGroup 6 0x1392011c07f00020abc154808b02be023462180b10b6e0cea002c18d00060024544839f0126205c00080050096008c044808b00820074026847d0b2a05740af8189074612fc4e6839f23160a84241404d873e205c187843308ce118410b92f509c64ddc2c4877b0efa06c403d91ce80830e7c020846709ad008e011804b831a00240bf804d031a04f40a2814302fe0604002800300122a241cf8093102e0c3c000808b0612018415782a90096030404c809707460324284971d0bd22d22025ca89102e018c1d184bf247a098c0d7804b00b6063c01c8c2d0fea4632031c1af031101865448817061e44e42c380c90132027c02580370121012e40b83a3247a1832002c18d0012012c0c0817f0286051409e8005009b0a840e040058dd20014001800915120e7c049881708fe11b4101808b009a0e8c4d984bf04be1c9c02d893714261f6202dc4bf16921834178404d8012000c06081ac80971ba40c68009073e000c011846d03ee080c045815d032a135c0af8021078a0cfc00e96af0e1e0622011c39f09dd00261cf80090046082410384ee8047008c004800301260a840c68deb040a01041cf92f526ee20a4412804b0866077c10a8bfe80971ecc9f18a67196a0f14b5781ef03f60cfc1ba82650152022c0af4041861e0e7c40b803f041e135c091843326ee20a44a593e3078a06ea011c009073e000c0498817061e00040118deb054207140e1853f009a083c06481dd2d020ccc33b8667148e4dec0ac820c80470024150800d80060e7c049800102aa588c01580a1135a004c0364009873e024c00682a102aa05140bf8041001205f421f8a4f0aae4bd4406880f06a63ee48e582fd01c500260aa839f027a051410281fb03de0c24011800925e9008e1cf802301524ddc1d182212b0d010604982a1001a05540bf8209040e3fa201bc0b1015e0e1c357400d85420032012c32513650036049800301820954129844b2cca0e7c40b830f000205540b3814503024f84971879905d61f8400682b3014226b45e38013807221740d0400d873e4fcc04c8209019216145ff40038126205c0068013073e0c640aa8025000602a41048205011600dc0d183d10b0e4bd201bc3c7011602240f78205073e00ac0af8c5d0502034c0ae8a2d058610cc2308801080e20b498740038126004c012839f001a000401b805b0082031c001831902aa0e7c40b830f0116057c0b5815d145a123c211846128921fc4203882526ce012c3a980a6800701a404983190312036c001815308f220949b3404180b600dc04980131bd60094020831902aa0e7c006802b025a0624050836f08065d2408f803f03c2135c0cf944926cd016e01b8093002637ac0128041063205541cf800d102e0004022803d18ba02ec01583d103120284287801d00b6082c58e40378126004c6f5802500820c640aa839f102e00040c0817f027a0c2424d83d10a1e161c01b809700b6118c23c92f5163a01dc14880a080b70c6434491830a7500de012801301260c640aa813d02fe051418480011bd6010401b800d05da054c0c489ad0e0a0c5a01bc09300260c640aa8145027a05fc0128439006e06b41a9830903fe4bc40a988252da100de049801302aa04f4012843900020034025814502fe0e7c2ac8817014600f401b81a3043e41148a59077011e01841e48111021a042c47d8ad90959012e15782ad17b1011e022870b14d6076a01bc5b708de33e41c483f30ba20ed2012c093001a004c01b8deb063205541cf8817000200942db805100b602a40258047008a04f403c82071f3a056c843405b9f2e389c0ad817f20ea01142a24051855e0ab45ed404b812600340098037063205546f5839f102e02a4023817f027a0bb403c81a3040e07f40f886e9081a014420381c7023e1c943158360808f0f1c0e28995025a0a041e0403780c600ba012c01301260c640aa839f001a205c000802501520f1c8b98a6b040e10340be821f067a04b40ab937a804b30d47e9804502fe0712009c3b1010e05340008201001a024c041801303a2082c01282af055a064c5ec81110ea64232012c013002f0824105824c80270ec40168000801b024c000841f001a0ec4043802d040205340e5820b0412020c2f4954e801b024c39d841f102e0e7c18c81551bd601040068013080e2b942928463016e02e40d1953b08f6077c3d984350352200411b8046802737ac18c839f081a005c05b81410a220c22006c3a300820c640aa839f0e76107c40b800d081a005c0a0971d0025005e03981530345004e205840d06320e7c05b814103461444287848b03b6012c1938800801b0c640aa839f0e76107c40b84070a4a05bc21481c3016e02e421a821f03521204012811f05b21faa000c001001a005c009803701d226dc07640378c16581c446899b1b66282c05e4017801a000407796290129004e009800d0002005c0678747023e069c0d295d9001e03a42db8679213e0e7c0654017801a000421581eb01d218441c280eb075200dcad64013801a07ac000887b10fa221447391e9015603ba006c00b0002003400980d501de182c088801710f622147348eab23d202740678355083e1f04a7782590196020407840178026003400080ef0c16005c4d188870ce63aac05180cf07d2133ca5680d0802f004c00080ef022216dc006860b1246))) (q (ReplayFast.packedGroup 6 0xc3c40b80030012004c1d08005031a059c06585ab002e008400f8001005100860498003019616ac00280090026063400b8001083e053c3e0859f0ce5007e01e80450176006c24d83d1012e04d43dc8515070204a405a81ff2da9005e18c83d50812007c56487e1005e00d462e80ff0bce00ac0da40018126001400980a3005e02bc05180930742001400180cb102e00040c6801717b618b40119225024a2f0c0108035018e0864259802d1739005e00980030196024c20f8025029d005600980050006032c2d580930002005c6498015014602bc5d8841f004b1f0402484c6802f0c6406583d519221fcc3a991c50266470200ac00900fe000c06585ab192619fcb0540138006032c2d580370006032c53080130126002403f8003019616ac0a78111002a3e3c73440158016000c06580930026053c33c881700022d8464781670c5a008c912812519a6008401a9461018e086461f808d0a05004e04983a30012001400180cb0b560f5400a800d002611fc23c81d7005200e45f196652d5e4fcc01e86b1097e02643748203041200cc21e4013812600141ea818d002a002400180cb0b560a8400980290086059c40b8be32cca5abc9f98099026e00e49bb83c5004a0082009c003019616ac00283d5045a145c1508017007600040498003019616ac002800907aa0634009937900fa47040ff899880270f541878825033203fc02e803f002600e200bc2a1232d005600580ad014a02c4004807f0006032c2d58001001a29cc20b862d0fe60054647810f12ba08fc0b281310256174c43c887b10b2480c49e838f00621f3c16640158006032c3f98093001a00141ea80090b56005401f81170026200c2f38a5d19a5004e0b38012802b024c3f08167001a00141ea80090006032c2d5845d01fe13fc28680430c8e334c009c3c5059e00544d9400d800611a2004c0030196004c08c8013001a001400180cb0126005c004841f00821f04263814e8013005c009818d02ce001400180cb0126205c00480b1008e000c0658009001a0a84051817d0b56155c29784d08013024c0c68167001a001400180cb0b5600a415b82a10d060022023c3d5029e19e48f49225191e220c66994612406573461f40178006032c2d58017006f030401b8028802f004c00680050006032c2d58319002e182c088850123d2220c4438927124623bc1fd8179084618b44ab4017800a00340208319031a000c06585ab00022f6c02880170fe602bc08f8c930cfe0eac0928163056e08cc023907680830c64061401781260e840028319031a000c40b8017000a0c6400180cb0b5600e2009c389001a001400983190082012405183cf000a000c065809307f61024093814e8093024c20f87c1000a0e241aa8003019600bc0a7860b022253ba020c00500260c641c98389071e0e0c1ab8355031a000c0658093102e2ec4a6689a311a647445e18017806a00b40db90fd01523fcc2a2401387260e241c7838306ae0d540c681670006032c0498817061e004c23a8c8f299a06cc4d188d323a2334c1e282cf134e11040e781ba8027000c06585ab031a059c0068005012602c401480c117c6599400983d508260cd440192ad078a05cc208817d04d626cc19b812c8027000c06585ab016200a41c48383001a024c00b87f30025005e5f18539255a02140b940138006032c2d58093002603043b5814f02220a8484e4013856e40aa006c2a1000a000c049800d00260f54121802f08121b2c95581d702025ca2009c18d0dba000c06580930002298400b80128073200c29382b7238900b61868306802f000c06586790dba024c000862d244a005c6488cd5006a086401181250042031c25983071881008e3f9862d2a0a193494883552a41005e3f985ab12e24972009c14f1a5a01443f99266801b06340028003019616ac0498167001a002640b82b71fa6155c0048be304aa0e8caa6844b009214e49ab8136801b000c065817f056e16ac0e289952766081c61a4009818200dc80e40058006032c2d58087029a000400180cb0b5600b400b80030002032c2d58005031a07dc105820900ae07440f382af05520ab40048c410072061c11291ae8013032c1e382950c9e49ec0bf8bc30a4e27b2002cb0b005a08241018059047a098401b4003800200141d8802d000a00240018b0b0762079c02f400980a600160048003012600040c68005001a06040bf8143028a04f41a982a1004607fc1848041035e26b4050801322ae408c15780b1011901061d08a89102e03041948a0d0a72025c244853b250a24da011c003073e0024002818d001a05fc0a1814506a6024c1508a89102e00042a28fd3014603041948a0d0b6e06ac079814e801b008c00682a1073e0712006c023031a00241cf800301260004020843505420034713818527660abc61a85b70096053c028404b9512205c1878509019205ecb4080db0cee09e40ea806e808311f410e849680470014105800500060024544839f0126205c1878001004600fc0ff81f309ae083cac4843308ce032403d8b1d2a5e06e400d843880470634004839f00060104219846708c2085c0258023145a0b6465a88008097454426e90748083000c0c68005073e11f40ae80230012024c0ff80890116057c0208a09006e0e8c45f404180120e7c00180012d5e588c05089ad0026) (q (ReplayFast.packedGroup 5 0x4bc51e8351061630641b682d3256e06cc0fd820303d2007415182ad055249a41498b1e8023002c0028013037e16dc00080070672004400a831b039a002c0028013024100561cc8a3d001d004600080050026001c9c18015023e0e64008800e802b004c13780008027001c001800107aa004c07f8e5308f20f949bb401380060224003800500264e0c07d92b5085a15ec2078461003210da009c00307aa0e74044808b02760004003800505420f6c1f383e507be004c008811b0332006c16a840928520d0c19f821501fa039412787508027003c10a842c80230b3c0388dbe8013002c0008005037e16dc00383390636044484f40078016004c001800700221ecc002800106a2002400a87e30032006c08b82d1052e4fcc11a80f9002d0066284839d0112022c09d83090032015422c821a803310cc3fe81490a0d0056005801100124a743558001002600140018007091a223c17f86030cce5b1408281bf0b6e022c1cf800d018a13d4059401380020ce4005800700060e7c000801100261ef43d9850902e2022c00a847710020d3c1de89fb022a04142ef80050fd2252c0de833f03de2c7406c95d9019d001e0088007001228da00ac3392715001e0058003002a0f54000801110060ef43d9800506720b3c3f1834b01ea36fc0a59383003605a428684c3052e08d41448007004e005e14d819d20250056000801110061ecc009801501ea36fa00ac0010022004c1cc88030f66001419b938306620ce490c4011800a000400a800f077a005c008814b27060b541a7834103d2180c0094011802e00040028015001e00440094017854200040028015001e005c008800307aa0ef41f28339068659dc207804e802f000c1ea8001000a003c0a5938309860d3c23c847325e900560018001073e005421b846708da0f9497a4015800a05540058015000a06fc2db8003073e00043a380170b2a048c23687b50fca0f9c08e86a30166003200bc00b000200140df85b700060e7c9d095e300d6040c95b92b500360bc415a8235241e02ec23381fb06b1005600080090e8e004400c813f087207a4301401386721d1a001c00107ce000a004c3390001000e00280010012112400783b100020d3c001400f81ce002c3f989c28013000419c80090106002c00281bf076201fc00081111c46003c1cb839310f607d4598888506a219cc05184fc801b002c002962901b100260058083000a06fc00082dd02261f443a3908f04160d3c85182c71042035a002c18b0001000e15084a880030034009800900fe001400180cb0b56024c0008015071e043c33c816510f622140b682f3014600bc10940018126) (ReplayFast.packedGroup 3 0x20f941508005000600041f382b703b6089c0e0818b2909001600281c90011001600083e705420f940028003000e003c00481c114a601d4283400980020f9c15083e5000a0022003c00107ce0a841f280050672003400385ab00ca00240a384350a0d001e00083db07ce0a841f282b7001600140018fd32d9a001a006c2a1056e000c1d8841a8017001400083e505420f9c13980098006041a003c0031fa64d5461a400380060024009811e800700041a88009000600441cf8013011602240038439018a5c740ae81bd08da4dda004c00b000600441cf8005002606fc0448001000e0ce4004800d0732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42183 : (runProg 6 (evenMask 217) (s42183,get4 s42183 0) p42183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h14 h28 h40 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s42183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3047 u124 124) u127 127),Z6973,(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),Z4354,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1734,(R Z5483 u103 103),Z1734,Z1734⟩,⟨(R u45 Z2331 45),Z6068,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z3439,Z7236,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1177,(R Z4524 u103 103),Z1177,Z1177⟩,⟨Z1864,(R Z5590 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2520 113),Z6288,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3653,(R Z7540 u40 40),(R u65 Z446 65)⟩,⟨Z1352,Z4667,Z1352,Z1352⟩,⟨(R u45 Z2084 45),(R Z5685 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2726 113),(R Z6538 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z756 80),Z3858,(R Z7714 u28 28),(R u80 Z756 80)⟩,⟨(R u93 Z1499 93),(R Z5285 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2225,(R Z5817 u103 103),Z2225,Z2225⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6771 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3182 u61 61) u64 64),(R Z7011 u40 40),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4397,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5513 u103 103),Z1763,Z1763⟩,⟨Z2382,Z6116,Z2382,Z2382⟩⟩,⟨⟨Z244,Z3493,Z7278,Z244⟩,⟨(R u8 Z1204 8),(R Z4560 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨(R u113 Z2552 113),Z6404,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3708,(R Z7597 u40 40),(R Z509 u76 76)⟩,⟨(R Z1384 u28 28),Z5209,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2152,Z5715,Z2152,Z2152⟩,⟨Z2763,Z6582,Z2763,Z2763⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3882,(R Z7746 u40 40),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5422,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u12 Z2246 12),Z5853,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u128 Z2883 128),(R Z6834 u28 28),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3310 128),Z7108,(R u65 Z64 65)⟩,⟨Z1118,Z4446,Z1118,Z1118⟩,⟨Z1818,(R Z5534 u103 103),Z1818,Z1818⟩,⟨(R (R Z2457 u16 16) u40 40),Z6148,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3546,(R (R Z7345 u28 28) u40 40),(R (R Z297 u72 72) u78 78)⟩,⟨(R u84 Z1240 84),(R Z4592 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1963,Z5634,Z1963,Z1963⟩,⟨(R u49 Z2589 49),Z6454,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z555,Z3758,Z7643,Z555⟩,⟨Z1408,Z5235,Z1408,Z1408⟩,⟨Z2176,Z5745,Z2176,Z2176⟩,⟨Z2783,Z6630,Z2783,Z2783⟩⟩,⟨⟨Z927,Z4215,(R Z7799 u40 40),Z927⟩,⟨(R u93 Z1582 93),Z5441,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2269,Z5992,Z2269,Z2269⟩,⟨Z2946,(R Z6861 u40 40),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,Z7165,(R u1 Z101 1)⟩,⟨Z1144,Z4496,Z1144,Z1144⟩,⟨Z1848,(R Z5559 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2497 49),Z6210,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3613,(R Z7501 u28 28),(R Z352 u103 103)⟩,⟨(R Z1328 u28 28),(R Z4626 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1996,Z5663,Z1996,Z1996⟩,⟨(R u60 Z2645 60),Z6486,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3800,Z7669,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5259,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2203,Z5777,Z2203,Z2203⟩,⟨(R u63 Z2807 63),Z6714,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z980,Z4320,Z7828,Z980⟩,⟨(R u80 Z1649 80),Z5462,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2314 109),Z6024,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,Z6911,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3051 u127 127),Z6977,(R u65 Z19 65)⟩,⟨(R u84 Z1034 84),Z4369,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1749,Z5490,Z1749,Z1749⟩,⟨(R u45 Z2335 45),Z6076,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3455,(R Z7241 u28 28),(R u84 Z177 84)⟩,⟨Z1190,Z4530,Z1190,Z1190⟩,⟨Z1868,Z5594,Z1868,Z1868⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3672,(R Z7544 u40 40),Z459⟩,⟨Z1356,Z4686,Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z5693,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2743,Z6546,Z2743,Z2743⟩⟩,⟨⟨Z776,Z3864,(R Z7721 u28 28),Z776⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5292,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2232,(R Z5823 u103 103),Z2232,Z2232⟩,⟨(R u128 Z2868 128),(R Z6795 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3197 128),Z7017,(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),Z4403,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1783,Z5517,Z1783,Z1783⟩,⟨(R u45 Z2386 45),Z6124,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z251 8),Z3500,Z7308,(R u8 Z251 8)⟩,⟨(R u8 Z1211 8),Z4567,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1945 u40 40),Z5618,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3718,Z7614,(R u12 Z515 12)⟩,⟨Z1392,Z5215,Z1392,Z1392⟩,⟨Z2158,Z5721,Z2158,Z2158⟩,⟨Z2770,Z6592,Z2770,Z2770⟩⟩,⟨⟨(R Z904 u20 20),Z3886,(R Z7769 u40 40),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u12 Z2251 12),Z5954,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2893,(R Z6840 u40 40),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R Z3314 u127 127) 128),(R Z7121 u28 28),(R u65 Z68 65)⟩,⟨Z1124,Z4452,Z1124,Z1124⟩,⟨Z1826,Z5540,Z1826,Z1826⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6160,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z303 8),Z3566,(R Z7354 u40 40),(R u8 Z303 8)⟩,⟨(R u29 Z1255 29),Z4600,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z5641,Z1968,Z1968⟩,⟨(R u113 Z2603 113),(R Z6462 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3762,(R Z7652 u40 40),(R Z559 u76 76)⟩,⟨Z1412,Z5241,Z1412,Z1412⟩,⟨Z2180,Z5756,Z2180,Z2180⟩,⟨Z2787,Z6640,Z2787,Z2787⟩⟩,⟨⟨Z954,(R Z4223 u103 103),(R Z7804 u40 40),Z954⟩,⟨Z1606,(R Z5446 u103 103),Z1606,Z1606⟩,⟨(R Z2290 u76 76),(R Z6000 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z2957 60),Z6869,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3361,Z7203,(R u65 Z115 65)⟩,⟨Z1148,Z4506,Z1148,Z1148⟩,⟨Z1852,Z5566,Z1852,Z1852⟩,⟨(R u113 Z2508 113),Z6228,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3617,Z7505,(R u8 Z365 8)⟩,⟨Z1336,(R Z4634 u103 103),Z1336,Z1336⟩,⟨(R Z2002 u40 40),Z5667,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u84 Z2664 84),(R Z6500 u28 28),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3817,(R (R Z7689 u28 28) u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5264,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2212,(R Z5790 u103 103),Z2212,Z2212⟩,⟨(R (R Z2834 u103 103) u127 127),Z6724,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z1018 84),Z4334,Z7846,(R u84 Z1018 84)⟩,⟨Z1659,Z5467,Z1659,Z1659⟩,⟨(R u109 Z2318 109),Z6036,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2995 u124 124),(R Z6921 u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3066 60),(R Z6986 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z1038 84),Z4379,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1753,Z5497,Z1753,Z1753⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6084,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R Z7246 u28 28),(R u1 Z195 1)⟩,⟨Z1195,Z4535,Z1195,Z1195⟩,⟨(R u45 Z1873 45),(R Z5600 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2528 49),(R Z6372 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3680,Z7559,(R u14 (R u12 Z472 12) 14)⟩,⟨Z1360,Z4696,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5700,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2750,Z6556,Z2750,Z2750⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z3874,(R Z7733 u40 40),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1507 29),Z5299,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2237,(R Z5830 u103 103),Z2237,Z2237⟩,⟨(R u128 Z2874 128),(R Z6810 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7042 u28 28),(R u1 Z40 1)⟩,⟨Z1099,Z4408,Z1099,Z1099⟩,⟨Z1791,Z5523,Z1791,Z1791⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6132,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3506,Z7318,(R u14 (R u8 Z262 8) 14)⟩,⟨(R Z1223 u20 20),Z4572,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1951,Z5623,Z1951,Z1951⟩,⟨Z2575,Z6430,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z521 12),Z3724,(R Z7633 u28 28),(R u12 Z521 12)⟩,⟨Z1396,Z5220,Z1396,Z1396⟩,⟨Z2164,(R Z5728 u103 103),Z2164,Z2164⟩,⟨Z2775,(R Z6606 u40 40),Z2775,Z2775⟩⟩,⟨⟨Z908,Z4196,(R Z7773 u40 40),Z908⟩,⟨(R u29 Z1564 29),Z5432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u12 Z2255 12),Z5974,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2916 u61 61),(R Z6848 u40 40),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨Z87,Z3318,Z7130,Z87⟩,⟨Z1134,Z4470,Z1134,Z1134⟩,⟨Z1833,Z5547,Z1833,Z1833⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6186,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z320,Z3574,(R Z7372 u40 40),Z320⟩,⟨(R u93 Z1286 93),Z4607,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z5653,Z1972,Z1972⟩,⟨(R u113 Z2613 113),Z6470,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3767,(R Z7660 u40 40),(R Z563 u76 76)⟩,⟨(R u84 Z1450 84),Z5248,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2185,(R Z5763 u103 103),Z2185,Z2185⟩,⟨Z2794,Z6674,Z2794,Z2794⟩⟩,⟨⟨(R Z960 u20 20),Z4236,(R Z7810 u40 40),(R Z960 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5450,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z2962 60),(R Z6893 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,(R Z7216 u28 28),(R u65 Z125 65)⟩,⟨Z1158,Z4515,Z1158,Z1158⟩,⟨Z1856,Z5572,Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z6254,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3632,Z7510,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1343,(R Z4644 u103 103),Z1343,Z1343⟩,⟨Z2070,Z5674,Z2070,Z2070⟩,⟨(R u84 Z2673 84),(R Z6512 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3827,(R Z7703 u28 28),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1491 93),Z5271,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2217,Z5798,Z2217,Z2217⟩,⟨(R (R Z2838 u103 103) u127 127),Z6752,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z1022 84),Z4342,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2322 109),Z6050,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z6948 u28 28),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3150 93) 109),(R Z6993 u40 40),(R u65 Z27 65)⟩,⟨Z1042,Z4388,Z1042,Z1042⟩,⟨Z1759,Z5509,Z1759,Z1759⟩,⟨(R u109 Z2360 109),Z6096,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3467,(R Z7266 u40 40),(R u65 Z227 65)⟩,⟨Z1199,Z4547,Z1199,Z1199⟩,⟨(R u109 Z1905 109),Z5606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2532 49),Z6388,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z505,Z3688,Z7571,Z505⟩,⟨Z1380,Z4714,Z1380,Z1380⟩,⟨Z2144,Z5710,Z2144,Z2144⟩,⟨Z2755,(R Z6572 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3878,(R Z7742 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨Z2878,Z6822,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 (R Z3237 u61 61) 63),Z7083,(R u1 Z44 1)⟩,⟨Z1111,Z4436,Z1111,Z1111⟩,⟨(R Z1813 u103 103),Z5527,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2412 109),(R Z6140 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z292,Z3536,(R Z7335 u40 40),Z292⟩,⟨(R u84 Z1232 84),Z4583,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1957,(R Z5628 u103 103),Z1957,Z1957⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z538,Z3738,(R Z7637 u28 28),Z538⟩,⟨Z1403,Z5228,Z1403,Z1403⟩,⟨Z2171,Z5734,Z2171,Z2171⟩,⟨Z2779,(R Z6614 u40 40),Z2779,Z2779⟩⟩,⟨⟨(R u84 Z923 84),Z4203,Z7780,(R u84 Z923 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5436,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u60 Z2259 60),Z5984,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u113 Z2933 113),(R Z6857 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R Z7147 u40 40),(R u1 Z91 1)⟩,⟨Z1139,(R Z4482 u103 103),Z1139,Z1139⟩,⟨(R Z1844 u40 40),Z5553,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u128 Z2478 128),Z6198,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3591,Z7383,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R Z4621 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R u113 Z2617 113),Z6478,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z574 12),Z3774,(R Z7664 u40 40),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,Z5769,Z2189,Z2189⟩,⟨(R u63 Z2801 63),Z6682,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u84 Z969 84),Z4313,Z7820,(R u84 Z969 84)⟩,⟨(R u80 Z1640 80),(R Z5456 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2303 45),Z6016,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,(R Z6906 u28 28),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3432,Z7232,(R u65 Z129 65)⟩,⟨Z1170,Z4520,Z1170,Z1170⟩,⟨Z1860,Z5579,Z1860,Z1860⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3642,(R Z7531 u40 40),(R u1 Z421 1)⟩,⟨Z1347,Z4657,Z1347,Z1347⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5680 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2713 113),(R Z6524 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3832,(R (R Z7708 u28 28) u40 40),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1495 93),Z5278,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2221,Z5805,Z2221,Z2221⟩,⟨Z2844,Z6766,Z2844,Z2844⟩⟩,⟨⟨(R u84 Z1026 84),Z4349,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5477,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2326 109),(R Z6058 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 Z3018 63),Z6957,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3048 u124 124) u127 127),(R Z6974 u40 40),(R u1 Z5 1)⟩,⟨(R u84 Z1031 84),Z4356,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1735,(R Z5484 u103 103),Z1735,Z1735⟩,⟨(R u45 Z2332 45),(R Z6070 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u12 Z150 12),Z3451,(R Z7238 u28 28),(R u12 Z150 12)⟩,⟨Z1184,Z4526,Z1184,Z1184⟩,⟨Z1865,Z5591,Z1865,Z1865⟩,⟨(R u113 Z2521 113),Z6354,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3656,(R Z7541 u40 40),(R u65 Z447 65)⟩,⟨Z1353,Z4668,Z1353,Z1353⟩,⟨(R u45 Z2090 45),Z5688,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2731,(R Z6540 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z757 80),Z3859,(R Z7715 u28 28),(R u80 Z757 80)⟩,⟨Z1500,(R Z5286 u103 103),Z1500,Z1500⟩,⟨Z2229,(R Z5818 u103 103),Z2229,Z2229⟩,⟨(R (R Z2865 u40 40) u64 64),Z6772,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3183 u61 61),(R Z7012 u40 40),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4398,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5514,Z1765,Z1765⟩,⟨(R u45 Z2383 45),Z6118,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z247,Z3495,Z7280,Z247⟩,⟨Z1205,Z4563,Z1205,Z1205⟩,⟨Z1930,Z5613,Z1930,Z1930⟩,⟨(R u113 Z2553 113),(R Z6408 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3710,Z7598,(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1385 u28 28),Z5210,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2154,(R Z5717 u103 103),Z2154,Z2154⟩,⟨Z2764,Z6584,Z2764,Z2764⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3883,Z7748,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5423 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2248 60),Z5855,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u128 Z2884 128),(R Z6835 u28 28),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7110 u40 40),(R u65 Z65 65)⟩,⟨Z1119,Z4449,Z1119,Z1119⟩,⟨Z1820,Z5535,Z1820,Z1820⟩,⟨(R (R Z2458 u16 16) u64 64),Z6150,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3547,(R Z7346 u28 28),(R Z298 u78 78)⟩,⟨Z1242,Z4596,Z1242,Z1242⟩,⟨Z1965,Z5636,Z1965,Z1965⟩,⟨(R u49 Z2590 49),Z6456,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z556,Z3759,(R Z7644 u40 40),Z556⟩,⟨Z1409,Z5237,Z1409,Z1409⟩,⟨Z2177,Z5748,Z2177,Z2177⟩,⟨Z2784,Z6632,Z2784,Z2784⟩⟩,⟨⟨Z929,Z4219,(R Z7800 u40 40),Z929⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2270,Z5994,Z2270,Z2270⟩,⟨(R u60 Z2947 60),Z6863,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3337,Z7176,(R u1 Z102 1)⟩,⟨Z1145,Z4498,Z1145,Z1145⟩,⟨Z1849,(R Z5560 u103 103),Z1849,Z1849⟩,⟨(R u49 Z2505 49),Z6214,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3614,Z7502,(R u8 Z354 8)⟩,⟨(R Z1330 u28 28),(R Z4627 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z1998 u40 40),(R Z5664 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2651 u20 20),Z6488,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3810,Z7671,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1484 93),(R Z5260 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2209,Z5779,Z2209,Z2209⟩,⟨Z2810,Z6715,Z2810,Z2810⟩⟩,⟨⟨Z988,Z4322,Z7834,Z988⟩,⟨(R u128 Z1650 128),Z5464,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2315 109),Z6030,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z6914,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3054 60),Z6979,(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),Z4372,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1750,Z5492,Z1750,Z1750⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6078,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3456,(R Z7243 u28 28),(R u84 Z183 84)⟩,⟨Z1191,Z4531,Z1191,Z1191⟩,⟨Z1869,Z5596,Z1869,Z1869⟩,⟨(R u49 Z2525 49),Z6366,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3675,Z7547,(R u14 (R u12 Z460 12) 14)⟩,⟨Z1357,Z4687,Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z5694,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2747,Z6550,Z2747,Z2747⟩⟩,⟨⟨(R u80 Z813 80),Z3866,(R Z7725 u28 28),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),Z5293,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2233,(R Z5824 u103 103),Z2233,Z2233⟩,⟨Z2869,(R Z6798 u40 40),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3198 128),Z7020,(R u1 Z37 1)⟩,⟨Z1091,Z4404,Z1091,Z1091⟩,⟨Z1787,Z5519,Z1787,Z1787⟩,⟨(R u45 Z2393 45),(R Z6126 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3501,Z7311,(R u14 Z255 14)⟩,⟨(R u8 Z1215 8),Z4568,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1946 u40 40),Z5619,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2557 113),(R Z6418 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3719,Z7616,(R u12 Z516 12)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨Z2159,Z5723,Z2159,Z2159⟩,⟨Z2772,Z6596,Z2772,Z2772⟩⟩,⟨⟨(R Z905 u20 20),Z3938,(R Z7770 u40 40),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),Z5427,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5958,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u49 Z2895 49),Z6841,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R Z7124 u28 28),(R u65 Z69 65)⟩,⟨Z1127,Z4455,Z1127,Z1127⟩,⟨Z1827,(R Z5543 u103 103),Z1827,Z1827⟩,⟨(R u80 Z2468 80),Z6164,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u8 Z308 8),Z3569,(R Z7362 u40 40),(R u8 Z308 8)⟩,⟨(R u29 Z1260 29),Z4602,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z5643,Z1969,Z1969⟩,⟨(R u113 Z2604 113),(R Z6464 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3763,Z7653,(R Z560 u76 76)⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨Z2182,Z5759,Z2182,Z2182⟩,⟨(R u63 Z2789 63),Z6648,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4224 u103 103),(R Z7805 u40 40),(R Z957 u20 20)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5447,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6002,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z2958 60),Z6875,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3368,(R Z7204 u28 28),(R u65 Z116 65)⟩,⟨Z1149,Z4507,Z1149,Z1149⟩,⟨Z1853,Z5567,Z1853,Z1853⟩,⟨(R u113 Z2509 113),Z6246,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3618,Z7506,(R (R u8 Z374 8) u16 16)⟩,⟨Z1337,(R Z4635 u103 103),Z1337,Z1337⟩,⟨Z2003,Z5668,Z2003,Z2003⟩,⟨Z2666,(R (R Z6502 u28 28) u40 40),Z2666,Z2666⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3821,(R Z7690 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5268,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2213,(R Z5791 u103 103),Z2213,Z2213⟩,⟨(R Z2835 u127 127),Z6726,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u84 Z1019 84),Z4336,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5468,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2319 109),Z6038,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2996 u124 124),(R Z6924 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z6987 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),Z4382,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1754,Z5499,Z1754,Z1754⟩,⟨(R u109 Z2356 109),Z6086,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3463,(R Z7249 u40 40),(R Z218 u13 13)⟩,⟨Z1196,Z4538,Z1196,Z1196⟩,⟨(R u45 Z1879 45),Z5601,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3682,(R Z7567 u28 28),(R u12 Z475 12)⟩,⟨Z1374,Z4702,Z1374,Z1374⟩,⟨(R u109 Z2128 109),Z5703,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2751,Z6560,Z2751,Z2751⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3875,Z7734,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5301,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2238,(R Z5833 u103 103),Z2238,Z2238⟩,⟨(R u128 Z2875 128),Z6813,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7045 u40 40),(R u1 Z41 1)⟩,⟨Z1101,Z4414,Z1101,Z1101⟩,⟨Z1799,(R Z5524 u103 103),Z1799,Z1799⟩,⟨(R u45 Z2397 45),Z6134,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3527,Z7323,(R u8 Z263 8)⟩,⟨(R u84 Z1228 84),Z4575,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1953,(R Z5625 u103 103),Z1953,Z1953⟩,⟨(R u49 Z2576 49),Z6432,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3733,(R Z7634 u28 28),(R u12 Z522 12)⟩,⟨Z1400,Z5222,Z1400,Z1400⟩,⟨Z2165,(R Z5730 u103 103),Z2165,Z2165⟩,⟨Z2776,(R Z6608 u40 40),Z2776,Z2776⟩⟩,⟨⟨(R u84 Z920 84),Z4198,(R Z7774 u40 40),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5433,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2256 60),Z5978,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u113 Z2921 113),Z6849,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R Z7137 u40 40),Z88⟩,⟨Z1135,Z4471,Z1135,Z1135⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u80 Z2474 80),Z6188,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z340,Z3575,(R Z7373 u40 40),Z340⟩,⟨(R u93 Z1287 93),Z4614,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z5654,Z1973,Z1973⟩,⟨(R u113 Z2614 113),Z6472,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z564,Z3769,(R Z7661 u40 40),Z564⟩,⟨(R (R Z1462 u76 76) u124 124),Z5249,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2186,(R Z5764 u103 103),Z2186,Z2186⟩,⟨(R u63 Z2795 63),Z6676,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z962,Z4239,(R Z7815 u40 40),Z962⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5452,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2298 45),Z6010,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2965,Z6894,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R Z7227 u28 28),(R u65 Z126 65)⟩,⟨Z1161,Z4517,Z1161,Z1161⟩,⟨Z1857,Z5573,Z1857,Z1857⟩,⟨(R u113 Z2513 113),Z6260,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3633,(R (R Z7514 u28 28) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1344,Z4651,Z1344,Z1344⟩,⟨Z2073,Z5675,Z2073,Z2073⟩,⟨(R Z2675 u124 124),(R Z6514 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3829,(R (R Z7705 u28 28) u40 40),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),Z5272,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2218,Z5800,Z2218,Z2218⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6753 u28 28),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z1023 84),Z4344,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2323 109),Z6052,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6951 u40 40),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3151 93) 109),(R Z7001 u40 40),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z4390 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5510,Z1760,Z1760⟩,⟨(R u109 Z2361 109),Z6102,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3488,(R Z7268 u40 40),(R u65 Z232 65)⟩,⟨Z1200,Z4556,Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R Z5609 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2549 113),Z6392,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3697,(R (R Z7580 u28 28) u40 40),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1381 u28 28),Z4715,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2145,Z5711,Z2145,Z2145⟩,⟨Z2756,Z6574,Z2756,Z2756⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3879,(R Z7743 u40 40),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5419,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨(R u128 Z2880 128),(R Z6829 u28 28),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3304 128),(R Z7087 u40 40),(R u1 Z45 1)⟩,⟨Z1112,(R Z4440 u103 103),Z1112,Z1112⟩,⟨(R Z1814 u103 103),Z5530,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2421 109),Z6142,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3538,Z7336,(R (R Z294 u72 72) u78 78)⟩,⟨(R u84 Z1234 84),Z4584,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1960,(R Z5630 u103 103),Z1960,Z1960⟩,⟨(R u49 Z2586 49),Z6444,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z550,Z3739,(R Z7638 u28 28),Z550⟩,⟨Z1404,Z5229,Z1404,Z1404⟩,⟨Z2172,Z5736,Z2172,Z2172⟩,⟨Z2780,(R Z6616 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u84 Z924 84),Z4211,Z7789,(R u84 Z924 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5437,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u12 Z2260 12),(R Z5986 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2934 113),(R Z6858 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R Z7148 u40 40),(R u1 Z92 1)⟩,⟨Z1140,(R Z4484 u103 103),Z1140,Z1140⟩,⟨Z1845,Z5554,Z1845,Z1845⟩,⟨(R u80 Z2479 80),Z6200,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3594,Z7390,(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R Z4622 u103 103),Z1304,Z1304⟩,⟨Z1989,Z5658,Z1989,Z1989⟩,⟨Z2626,Z6480,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z580 12),Z3793,(R Z7665 u40 40),(R u12 Z580 12)⟩,⟨(R u29 Z1473 29),Z5254,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2197,Z5770,Z2197,Z2197⟩,⟨(R u63 Z2802 63),Z6684,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u84 Z970 84),Z4314,Z7821,(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5457,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2306 45),Z6018,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,Z6907,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,Z7233,(R u65 Z130 65)⟩,⟨Z1171,(R Z4521 u103 103),Z1171,Z1171⟩,⟨Z1861,Z5582,Z1861,Z1861⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3644,Z7532,(R u65 Z434 65)⟩,⟨Z1348,Z4659,Z1348,Z1348⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5681 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2714 113),(R Z6528 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3835,(R (R Z7709 u28 28) u40 40),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),Z5279,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2222,Z5807,Z2222,Z2222⟩,⟨Z2847,Z6767,Z2847,Z2847⟩⟩,⟨⟨(R u84 Z1027 84),Z4350,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u109 Z2328 109),(R Z6060 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3041,Z6959,Z3041,Z3041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3049 u124 124),Z6975,(R u1 Z11 1)⟩,⟨(R u84 Z1032 84),Z4362,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1736,(R Z5486 u103 103),Z1736,Z1736⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6072 u40 40),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z3452,(R Z7239 u28 28),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1186,Z4527,Z1186,Z1186⟩,⟨Z1866,Z5592,Z1866,Z1866⟩,⟨Z2522,Z6356,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z452 65),Z3661,(R Z7542 u40 40),(R u65 Z452 65)⟩,⟨Z1354,Z4675,Z1354,Z1354⟩,⟨(R u45 Z2096 45),Z5689,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2734,Z6542,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z758 80),Z3860,(R Z7716 u28 28),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),(R Z5287 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2230,(R Z5819 u103 103),Z2230,Z2230⟩,⟨(R (R Z2866 u40 40) u64 64),Z6774,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3195 128),(R Z7013 u40 40),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z4401,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5515,Z1770,Z1770⟩,⟨(R u45 Z2384 45),Z6120,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3496,Z7285,(R u14 (R u8 Z249 8) 14)⟩,⟨(R u8 Z1209 8),Z4564,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3715,(R Z7605 u40 40),Z512⟩,⟨Z1389,Z5212,Z1389,Z1389⟩,⟨Z2156,Z5718,Z2156,Z2156⟩,⟨Z2768,Z6586,Z2768,Z2768⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3884,Z7754,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u78 78),Z5424,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u12 Z2249 12),Z5858,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u128 Z2886 128),(R Z6837 u28 28),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 (R (R Z3312 u124 124) u127 127) 128),Z7111,(R u65 Z66 65)⟩,⟨Z1120,Z4450,Z1120,Z1120⟩,⟨Z1821,Z5536,Z1821,Z1821⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6154,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3563,(R Z7348 u28 28),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1251 u72 72),Z4598,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1966,Z5638,Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z6458,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z557,Z3760,Z7645,Z557⟩,⟨Z1410,Z5238,Z1410,Z1410⟩,⟨Z2178,(R Z5753 u103 103),Z2178,Z2178⟩,⟨Z2785,Z6634,Z2785,Z2785⟩⟩,⟨⟨Z934,Z4220,(R Z7801 u40 40),Z934⟩,⟨(R u93 Z1591 93),Z5444,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2273,Z5996,Z2273,Z2273⟩,⟨(R u60 Z2949 60),Z6864,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R Z7177 u28 28),(R u1 Z103 1)⟩,⟨Z1146,Z4499,Z1146,Z1146⟩,⟨Z1850,(R Z5561 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2506 113),Z6218,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3615,Z7503,(R u8 Z356 8)⟩,⟨(R Z1333 u28 28),(R Z4630 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z1999 u40 40),Z5665,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2660,(R Z6494 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3813,Z7679,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2210,Z5781,Z2210,Z2210⟩,⟨Z2817,(R Z6720 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u84 Z1016 84),Z4326,Z7835,(R u84 Z1016 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5465 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2316 109),Z6032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2993 u124 124),Z6915,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3055 60),Z6980,(R u65 Z21 65)⟩,⟨(R u84 Z1036 84),Z4376,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1751,Z5494,Z1751,Z1751⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3458,(R Z7244 u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨Z1193,Z4532,Z1193,Z1193⟩,⟨Z1870,Z5598,Z1870,Z1870⟩,⟨(R u49 Z2526 49),Z6368,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3677,Z7550,(R u14 (R u12 Z470 12) 14)⟩,⟨Z1358,Z4694,Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z5696,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2748,Z6552,Z2748,Z2748⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z3868,(R Z7728 u28 28),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1505 29),Z5294,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2235,(R Z5826 u103 103),Z2235,Z2235⟩,⟨(R u128 Z2871 128),Z6801,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3199 128),Z7022,(R u1 Z38 1)⟩,⟨Z1095,Z4406,Z1095,Z1095⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6128 u28 28),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3503,(R Z7312 u40 40),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u8 Z1217 8),Z4570,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1948 u40 40),Z5620,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2558 113),(R Z6420 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3721,Z7618,(R u12 Z518 12)⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2160,(R Z5725 u103 103),Z2160,Z2160⟩,⟨Z2773,(R Z6602 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R Z906 u20 20),Z4194,(R Z7771 u40 40),(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),Z5429,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2253,Z5962,Z2253,Z2253⟩,⟨(R u49 Z2901 49),Z6842,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R Z3316 u124 124) 128),(R Z7126 u28 28),(R u65 Z70 65)⟩,⟨Z1128,Z4456,Z1128,Z1128⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨(R u128 Z2469 128),Z6182,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u8 Z309 8),Z3570,(R Z7370 u40 40),(R u8 Z309 8)⟩,⟨(R u29 Z1261 29),Z4603,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1970,Z5645,Z1970,Z1970⟩,⟨(R u113 Z2605 113),Z6466,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3764,Z7654,(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),Z5243,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2183,(R Z5761 u103 103),Z2183,Z2183⟩,⟨Z2791,Z6654,Z2791,Z2791⟩⟩,⟨⟨(R Z958 u20 20),Z4227,(R Z7806 u40 40),(R Z958 u20 20)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5448,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6004,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z2959 60),Z6876,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R Z7207 u40 40),(R u65 Z117 65)⟩,⟨Z1154,Z4508,Z1154,Z1154⟩,⟨Z1854,Z5568,Z1854,Z1854⟩,⟨(R u113 Z2510 113),Z6248,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3619,Z7507,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1341,(R Z4642 u103 103),Z1341,Z1341⟩,⟨Z2067,Z5670,Z2067,Z2067⟩,⟨(R u84 Z2667 84),(R (R Z6504 u28 28) u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3823,(R (R Z7697 u28 28) u40 40),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5269 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2214,(R Z5794 u103 103),Z2214,Z2214⟩,⟨(R Z2836 u103 103),(R Z6740 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4338 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2320 109),Z6046,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,Z6925,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z6989 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z1040 84),Z4384,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1755,Z5501,Z1755,Z1755⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3464,Z7254,(R u65 Z221 65)⟩,⟨Z1197,Z4539,Z1197,Z1197⟩,⟨(R u45 Z1886 45),Z5602,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3683,Z7569,(R u14 Z478 14)⟩,⟨Z1376,Z4703,Z1376,Z1376⟩,⟨Z2133,Z5708,Z2133,Z2133⟩,⟨Z2752,Z6564,Z2752,Z2752⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3876,Z7735,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1509 29),Z5303,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2239,Z5838,Z2239,Z2239⟩,⟨Z2876,(R Z6818 u28 28),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7057 u28 28),(R u1 Z42 1)⟩,⟨Z1107,Z4416,Z1107,Z1107⟩,⟨Z1800,Z5525,Z1800,Z1800⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6136,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u14 Z267 14),Z3528,Z7325,(R u14 Z267 14)⟩,⟨Z1229,Z4576,Z1229,Z1229⟩,⟨Z1954,(R Z5626 u103 103),Z1954,Z1954⟩,⟨(R u49 Z2577 49),Z6434,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z528,Z3735,(R (R Z7635 u28 28) u40 40),Z528⟩,⟨Z1401,Z5225,Z1401,Z1401⟩,⟨Z2166,Z5732,Z2166,Z2166⟩,⟨Z2777,(R Z6610 u40 40),Z2777,Z2777⟩⟩,⟨⟨(R u84 Z921 84),Z4199,Z7776,(R u84 Z921 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5434,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u12 Z2257 12),Z5980,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2927 113),Z6850,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R Z7145 u40 40),(R u1 Z89 1)⟩,⟨Z1137,Z4472,Z1137,Z1137⟩,⟨Z1838,(R Z5551 u103 103),Z1838,Z1838⟩,⟨(R u80 Z2476 80),(R Z6192 u28 28),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z343,Z3578,(R Z7375 u40 40),Z343⟩,⟨(R u93 Z1292 93),Z4615,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R Z5655 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2615 113),Z6474,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3771,(R Z7662 u40 40),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),Z5251,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2187,(R Z5766 u103 103),Z2187,Z2187⟩,⟨(R u63 Z2796 63),Z6678,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u84 Z967 84),Z4246,Z7818,(R u84 Z967 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5454,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2971,Z6901,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,(R Z7230 u40 40),(R u65 Z127 65)⟩,⟨Z1167,Z4518,Z1167,Z1167⟩,⟨Z1858,Z5575,Z1858,Z1858⟩,⟨(R u113 Z2514 113),(R Z6262 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z406,Z3639,(R Z7520 u28 28),Z406⟩,⟨Z1345,Z4655,Z1345,Z1345⟩,⟨(R (R Z2078 u72 72) u103 103),Z5676,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2682 49),(R Z6516 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3830,(R (R Z7706 u28 28) u40 40),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1493 93),Z5273,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2219,Z5802,Z2219,Z2219⟩,⟨Z2840,(R Z6756 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z1024 84),Z4345,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5475,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2324 109),Z6054,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6952,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3158,(R Z7009 u40 40),(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),(R Z4392 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z5511,Z1761,Z1761⟩,⟨(R u109 Z2363 109),Z6106,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3489,(R Z7270 u40 40),(R u65 Z233 65)⟩,⟨Z1201,(R Z4558 u103 103),Z1201,Z1201⟩,⟨(R u109 Z1917 109),Z5610,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2550 113),Z6396,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3703,(R Z7586 u28 28),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1382 u28 28),Z4716,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2150,Z5712,Z2150,Z2150⟩,⟨Z2757,Z6576,Z2757,Z2757⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3880,(R Z7744 u40 40),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z5420,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2244,Z5845,Z2244,Z2244⟩,⟨(R u128 Z2881 128),(R (R Z6831 u28 28) u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3305 128),Z7088,(R u65 Z62 65)⟩,⟨Z1114,Z4442,Z1114,Z1114⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨Z2435,Z6144,Z2435,Z2435⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3540,Z7339,(R (R Z295 u72 72) u78 78)⟩,⟨Z1236,(R Z4590 u103 103),Z1236,Z1236⟩,⟨Z1961,Z5632,Z1961,Z1961⟩,⟨(R u49 Z2587 49),(R Z6450 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z551,Z3741,(R Z7639 u28 28),Z551⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨Z2174,Z5739,Z2174,Z2174⟩,⟨Z2781,(R Z6620 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u84 Z925 84),Z4212,(R Z7797 u40 40),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5988 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u113 Z2939 113),(R Z6859 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3331,(R Z7150 u40 40),(R u1 Z99 1)⟩,⟨Z1142,Z4486,Z1142,Z1142⟩,⟨Z1846,Z5555,Z1846,Z1846⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6202 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3595,Z7489,(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R Z4623 u103 103),Z1307,Z1307⟩,⟨Z1990,Z5659,Z1990,Z1990⟩,⟨Z2628,Z6482,Z2628,Z2628⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3794,Z7667,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1474 29),Z5256,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2198,Z5772,Z2198,Z2198⟩,⟨(R u63 Z2804 63),Z6692,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u84 Z971 84),Z4316,Z7823,(R u84 Z971 84)⟩,⟨(R u80 Z1644 80),Z5458,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6020,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2989,(R Z6909 u40 40),Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z139,Z3434,Z7234,Z139⟩,⟨Z1172,(R Z4522 u103 103),Z1172,Z1172⟩,⟨Z1862,Z5588,Z1862,Z1862⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3649,Z7537,(R u65 Z440 65)⟩,⟨Z1349,Z4660,Z1349,Z1349⟩,⟨(R Z2082 u72 72),(R Z5682 u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2719 113),Z6534,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3847,(R (R Z7710 u28 28) u40 40),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1497 93),Z5281,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨Z2853,(R Z6768 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u84 Z1028 84),Z4351,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1723,(R Z5481 u103 103),Z1723,Z1723⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨Z3045,(R Z6960 u28 28),Z3045,Z3045⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3050 u124 124) u127 127),Z6976,(R u1 Z18 1)⟩,⟨(R u84 Z1033 84),Z4364,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1737,Z5489,Z1737,Z1737⟩,⟨(R u45 Z2334 45),Z6074,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3454,(R (R Z7240 u28 28) u40 40),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1187,Z4529,Z1187,Z1187⟩,⟨Z1867,Z5593,Z1867,Z1867⟩,⟨(R u49 Z2523 49),(R Z6360 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3671,(R Z7543 u40 40),Z455⟩,⟨Z1355,Z4679,Z1355,Z1355⟩,⟨Z2107,Z5691,Z2107,Z2107⟩,⟨Z2742,Z6544,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z759 80),Z3861,(R Z7720 u28 28),(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),(R Z5290 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2231,(R Z5821 u103 103),Z2231,Z2231⟩,⟨Z2867,Z6794,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3196 128),(R Z7014 u40 40),Z35⟩,⟨(R u93 Z1083 93),Z4402,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1782,Z5516,Z1782,Z1782⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6122,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u8 Z250 8),Z3498,Z7290,(R u8 Z250 8)⟩,⟨Z1210,Z4566,Z1210,Z1210⟩,⟨Z1943,(R Z5617 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3716,(R Z7608 u40 40),(R u12 Z513 12)⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨Z2157,Z5719,Z2157,Z2157⟩,⟨Z2769,Z6588,Z2769,Z2769⟩⟩,⟨⟨Z883,Z3885,Z7761,Z883⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u60 Z2250 60),Z5864,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2889,Z6839,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7120 u28 28) u40 40),(R u65 Z67 65)⟩,⟨Z1121,Z4451,Z1121,Z1121⟩,⟨Z1822,Z5538,Z1822,Z1822⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6156,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z300,Z3564,(R Z7351 u28 28),Z300⟩,⟨Z1254,Z4599,Z1254,Z1254⟩,⟨Z1967,Z5639,Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z6460,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z558,Z3761,Z7646,Z558⟩,⟨Z1411,Z5240,Z1411,Z1411⟩,⟨Z2179,Z5754,Z2179,Z2179⟩,⟨Z2786,Z6636,Z2786,Z2786⟩⟩,⟨⟨Z936,(R Z4222 u103 103),(R Z7803 u40 40),Z936⟩,⟨(R u93 Z1593 93),Z5445,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2279,(R Z5998 u40 40),Z2279,Z2279⟩,⟨(R u60 Z2950 60),Z6867,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,(R Z7180 u40 40),(R u1 Z104 1)⟩,⟨Z1147,Z4500,Z1147,Z1147⟩,⟨Z1851,(R Z5564 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2507 113),Z6222,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3616,(R Z7504 u40 40),(R u8 Z359 8)⟩,⟨Z1335,(R Z4631 u103 103),Z1335,Z1335⟩,⟨(R Z2001 u40 40),Z5666,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u84 Z2661 84),(R Z6496 u28 28),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3816,Z7680,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2211,Z5784,Z2211,Z2211⟩,⟨Z2820,(R Z6723 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R u84 Z1017 84),Z4330,Z7844,(R u84 Z1017 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5466,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2994 u124 124),Z6920,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3060 60),(R (R Z6984 u28 28) u40 40),(R u65 Z22 65)⟩,⟨(R u84 Z1037 84),Z4378,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1752,Z5495,Z1752,Z1752⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6082,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z194,Z3460,(R Z7245 u28 28),Z194⟩,⟨Z1194,Z4534,Z1194,Z1194⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨(R u49 Z2527 49),(R Z6370 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3679,Z7552,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1359,Z4695,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5698,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2749,Z6554,Z2749,Z2749⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z3873,(R Z7730 u28 28),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5296,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2236,(R Z5828 u103 103),Z2236,Z2236⟩,⟨Z2872,Z6809,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3209,Z7029,(R u1 Z39 1)⟩,⟨Z1096,Z4407,Z1096,Z1096⟩,⟨Z1789,Z5522,Z1789,Z1789⟩,⟨(R u45 Z2395 45),Z6130,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3505,Z7313,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u8 Z1221 8),Z4571,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1949,Z5621,Z1949,Z1949⟩,⟨Z2574,Z6424,Z2574,Z2574⟩⟩,⟨⟨(R u12 Z519 12),Z3722,Z7625,(R u12 Z519 12)⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨Z2162,(R Z5726 u103 103),Z2162,Z2162⟩,⟨Z2774,(R Z6604 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R Z907 u20 20),Z4195,(R Z7772 u40 40),(R Z907 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5431,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u60 Z2254 60),Z5968,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u49 Z2908 49),Z6843,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R Z7129 u40 40),(R u65 Z71 65)⟩,⟨Z1133,Z4462,Z1133,Z1133⟩,⟨Z1832,Z5546,Z1832,Z1832⟩,⟨(R u80 Z2470 80),Z6184,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u8 Z310 8),Z3572,(R Z7371 u40 40),(R u8 Z310 8)⟩,⟨(R u93 Z1281 93),Z4604,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z5648,Z1971,Z1971⟩,⟨(R u113 Z2612 113),Z6468,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3765,Z7655,(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z5245,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2184,(R Z5762 u103 103),Z2184,Z2184⟩,⟨(R u63 Z2792 63),Z6656,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z959 u20 20),Z4231,(R Z7808 u40 40),(R Z959 u20 20)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5449,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6006,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z2961 60),(R Z6890 u28 28),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,Z7212,(R u65 Z118 65)⟩,⟨Z1155,Z4514,Z1155,Z1155⟩,⟨Z1855,Z5570,Z1855,Z1855⟩,⟨(R u113 Z2511 113),(R Z6252 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3620,Z7509,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1342,(R Z4643 u103 103),Z1342,Z1342⟩,⟨Z2068,(R Z5672 u103 103),Z2068,Z2068⟩,⟨(R u84 Z2670 84),(R Z6508 u28 28),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3826,(R Z7698 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z5270,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2215,Z5797,Z2215,Z2215⟩,⟨(R (R Z2837 u103 103) u127 127),Z6741,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4340 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2321 109),Z6048,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2998 u124 124),Z6947,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3141 93) 109),(R Z6990 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z1041 84),Z4386,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1756,Z5504,Z1756,Z1756⟩,⟨(R u109 Z2358 109),Z6092,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,(R Z7265 u40 40),(R u65 Z226 65)⟩,⟨Z1198,Z4546,Z1198,Z1198⟩,⟨Z1894,Z5604,Z1894,Z1894⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z495,Z3684,(R Z7570 u40 40),Z495⟩,⟨Z1377,Z4704,Z1377,Z1377⟩,⟨Z2136,(R Z5709 u103 103),Z2136,Z2136⟩,⟨Z2754,(R Z6570 u40 40),Z2754,Z2754⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3877,(R Z7741 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5308,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2240,Z5839,Z2240,Z2240⟩,⟨(R u128 Z2877 128),(R Z6821 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7060 u40 40),(R u1 Z43 1)⟩,⟨Z1108,Z4426,Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5526,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2409 109),(R Z6138 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z283,Z3531,(R Z7332 u28 28),Z283⟩,⟨Z1231,Z4582,Z1231,Z1231⟩,⟨Z1956,(R Z5627 u103 103),Z1956,Z1956⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z531,Z3737,(R Z7636 u28 28),Z531⟩,⟨Z1402,Z5226,Z1402,Z1402⟩,⟨Z2170,Z5733,Z2170,Z2170⟩,⟨Z2778,(R Z6612 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u84 Z922 84),Z4200,Z7778,(R u84 Z922 84)⟩,⟨(R u29 Z1567 29),(R Z5435 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5982,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u113 Z2928 113),(R Z6856 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,(R Z7146 u40 40),(R u1 Z90 1)⟩,⟨Z1138,Z4476,Z1138,Z1138⟩,⟨(R Z1840 u40 40),Z5552,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6194,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R Z347 u72 72),Z3589,Z7381,(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),Z4616,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R u113 Z2616 113),Z6476,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z569 12),Z3773,(R Z7663 u40 40),(R u12 Z569 12)⟩,⟨(R u29 Z1469 29),Z5252,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2188,Z5768,Z2188,Z2188⟩,⟨Z2797,Z6680,Z2797,Z2797⟩⟩,⟨⟨(R u84 Z968 84),Z4247,Z7819,(R u84 Z968 84)⟩,⟨(R u80 Z1638 80),Z5455,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,Z6905,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,Z7231,(R u65 Z128 65)⟩,⟨Z1169,Z4519,Z1169,Z1169⟩,⟨Z1859,Z5577,Z1859,Z1859⟩,⟨(R u113 Z2515 113),Z6268,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3641,(R Z7523 u40 40),(R u1 Z408 1)⟩,⟨Z1346,Z4656,Z1346,Z1346⟩,⟨(R (R Z2079 u72 72) u103 103),Z5678,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2708 113),(R Z6520 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z724,Z3831,(R (R Z7707 u28 28) u40 40),Z724⟩,⟨(R u93 Z1494 93),Z5275,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2220,Z5803,Z2220,Z2220⟩,⟨Z2841,Z6759,Z2841,Z2841⟩⟩,⟨⟨(R u84 Z1025 84),Z4346,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2325 109),Z6056,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3009 60),Z6956,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3181 u61 61) u64 64),(R Z7010 u40 40),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4396,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5512,Z1762,Z1762⟩,⟨(R Z2381 u78 78),Z6114,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z239 65),Z3491,Z7275,(R u65 Z239 65)⟩,⟨Z1203,(R Z4559 u103 103),Z1203,Z1203⟩,⟨(R Z1920 u103 103),Z5611,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2551 113),Z6402,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3707,(R Z7589 u40 40),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1383 u28 28),Z5208,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2151,Z5713,Z2151,Z2151⟩,⟨Z2759,Z6578,Z2759,Z2759⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3881,(R Z7745 u40 40),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5421,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2245 60),Z5848,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2882,(R Z6832 u28 28),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3306 128),(R Z7099 u40 40),(R u65 Z63 65)⟩,⟨Z1116,Z4444,Z1116,Z1116⟩,⟨(R Z1817 u103 103),Z5533,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6146,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3543,(R Z7344 u28 28),(R Z296 u72 72)⟩,⟨(R u84 Z1238 84),(R Z4591 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1962,Z5633,Z1962,Z1962⟩,⟨(R u49 Z2588 49),(R Z6452 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z554,Z3756,(R Z7641 u28 28),Z554⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨Z2175,Z5741,Z2175,Z2175⟩,⟨Z2782,(R Z6624 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z926,Z4214,(R Z7798 u40 40),Z926⟩,⟨(R u93 Z1581 93),Z5439,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5990,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2942,(R Z6860 u40 40),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,Z7153,(R u1 Z100 1)⟩,⟨Z1143,Z4492,Z1143,Z1143⟩,⟨Z1847,Z5557,Z1847,Z1847⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6206,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3596,(R Z7493 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,(R Z4624 u103 103),Z1327,Z1327⟩,⟨Z1994,Z5661,Z1994,Z1994⟩,⟨(R u60 Z2633 60),Z6484,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3799,Z7668,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1477 29),Z5258,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2199,Z5774,Z2199,Z2199⟩,⟨(R u63 Z2805 63),Z6696,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z979,Z4318,Z7825,Z979⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5460,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2313 109),Z6022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,Z6910,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z7235,Z141⟩,⟨Z1173,(R Z4523 u103 103),Z1173,Z1173⟩,⟨Z1863,Z5589,Z1863,Z1863⟩,⟨(R u113 Z2519 113),Z6284,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3651,(R Z7539 u40 40),(R u65 Z441 65)⟩,⟨Z1350,Z4666,Z1350,Z1350⟩,⟨Z2083,(R Z5683 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2720 113),Z6536,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z755 80),Z3854,(R Z7712 u28 28),(R u80 Z755 80)⟩,⟨(R u93 Z1498 93),Z5283,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2224,Z5812,Z2224,Z2224⟩,⟨(R (R Z2861 u40 40) u64 64),Z6770,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u84 Z1029 84),Z4352,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1733,(R Z5482 u103 103),Z1733,Z1733⟩,⟨(R u45 Z2330 45),Z6066,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6971 u28 28),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42183 ok42183)
