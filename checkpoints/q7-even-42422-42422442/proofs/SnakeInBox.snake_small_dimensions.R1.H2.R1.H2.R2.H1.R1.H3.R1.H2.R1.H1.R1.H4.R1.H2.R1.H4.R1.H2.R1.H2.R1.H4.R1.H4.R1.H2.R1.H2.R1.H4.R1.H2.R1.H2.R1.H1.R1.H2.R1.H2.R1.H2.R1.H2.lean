import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s27112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900812295390167080) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 1144030862041055262) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951382) (lf 1130517865075179532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147497) (lf 15570108472) (lf 8121147497) (lf 8121147497))) (node (node (lf 1122313) (lf 954873077803057219) (lf 1122313) (lf 1122313)) (node (lf 134152566751396) (lf 6715398563727063498796) (lf 134152566751396) (lf 134152566751396)) (node (lf 1925351) (lf 747687708499165220) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 3556941843) (lf 139646432690192) (lf 3556941843) (lf 3556941843)) (node (lf 1630403) (lf 954858786031042606) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 13288562758) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)) (node (node (lf 125906229469349) (lf 136347495694352) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925323) (lf 1135017065582559304) (lf 1925323) (lf 1925323)) (node (lf 66528305913909) (lf 91268860657676) (lf 66528305913909) (lf 66528305913909)) (lf 3441023))) (node (node (node (lf 1204363) (lf 878297596391964716) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 6641602578033813061672) (lf 1433647) (lf 1433647)) (node (lf 1549304248285167688) (lf 137998239203342) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1007731) (lf 130857453863016) (lf 1007731) (lf 1007731))) (node (node (lf 9597722763) (lf 1135023662652096579) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 819749696624312364) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 1130517866820010022) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 30238650327047) (lf 954857684640038928) (lf 30238650327047) (lf 30238650327047)) (node (lf 12027664485213765386246) (lf 9298276001523035996206) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68727060930661) (lf 1130538761970434152) (lf 68727060930661) (lf 68727060930661)) (lf 3490139)) (node (node (lf 88859811120685952419553314) (lf 92366493253662) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16040648847) (lf 117655261151318) (lf 16040648847) (lf 16040648847)) (node (lf 136905641205941) (lf 108861181181966) (lf 136905641205941) (lf 136905641205941)) (lf 109962102112272))) (node (node (node (lf 10000343173) (lf 900815593925050414) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 810740298346299432) (lf 96218744414351) (lf 96218744414351)) (node (lf 1826971) (lf 1130494775867523092) (lf 1826971) (lf 1826971)) (lf 14093884496544902529086)) (node (node (lf 94567463469188) (lf 136347495694403) (lf 94567463469188) (lf 94567463469188)) (node (lf 516157) (lf 9150548925446248644652) (lf 516157) (lf 516157)) (node (lf 7449944167) (lf 127553751547960) (lf 7449944167) (lf 7449944167)) (lf 3244331)) (node (node (lf 1269907) (lf 1144009971319816208) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 1116991671688364084) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 16846340214) (lf 69826572574823) (lf 69826572574823)) (lf 3309929)) (node (node (lf 22542605918217) (lf 819750793317302302) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 129752774959212) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528440148023) (lf 107762206408726) (lf 66528440148023) (lf 66528440148023)) (lf 138551552344080))) (node (node (node (lf 2617368583) (lf 900818892459933748) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 9298113868637915480104) (lf 1482805) (lf 1482805)) (node (lf 17114587351) (lf 738675561106538518) (lf 17114587351) (lf 17114587351)) (lf 3293443)) (node (node (lf 9346855575561) (lf 1135043458626453624) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 810743597954924590) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 1130533261996294212) (lf 16577781959) (lf 16577781959)) (lf 3211577)) (node (node (lf 1368227) (lf 109958679560208) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 1135007169977778230) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657386792662171728) (lf 936823494652919816) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3277175)) (node (node (lf 11342749833) (lf 900819985864507422) (lf 11342749833) (lf 11342749833)) (node (lf 1098999269653364932) (lf 1062934733338279944) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 1098969576328593446) (lf 140204310421687) (lf 140204310421687)) (lf 10939531294)))) (node (node (node (node (lf 548871) (lf 963877533915988008) (lf 548871) (lf 548871)) (node (lf 11068532865973856059428) (lf 1135024762163740702) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510272597) (lf 1130533258238197772) (lf 6510272597) (lf 6510272597)) (node (lf 66528306077753) (lf 16509747256) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9740061023700435124228) (lf 1117002666804314179) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772796967) (lf 783720899605282860) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 1130512369127571492) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 5704687637) (lf 900812289282998288) (lf 5704687637) (lf 5704687637)) (node (lf 6778691653) (lf 963865984212058158) (lf 6778691653) (lf 6778691653)) (node (lf 1049465172316979368) (lf 1130533262801600592) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293511)) (node (node (lf 125906229436549) (lf 138546787516432) (lf 125906229436549) (lf 125906229436549)) (node (lf 7315529741) (lf 963886876006727764) (lf 7315529741) (lf 7315529741)) (node (lf 112434528969722038816768052) (lf 9395699724) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10938990608))) (node (node (node (lf 7158066364012550996100) (lf 94568939520044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 9150359772062875484200) (lf 61026049777679) (lf 61026049777679)) (node (lf 778315) (lf 1130531059349127182) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 135255903092846) (lf 2056427) (lf 2056427))) (node (node (lf 1155085) (lf 117658683703382) (lf 1155085) (lf 1155085)) (node (lf 135252212596902) (lf 7822320301741961707564) (lf 135252212596902) (lf 135252212596902)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 12282159251) (lf 1116987273641295888) (lf 12282159251) (lf 12282159251)) (node (lf 14430052551) (lf 819754094670823476) (lf 14430052551) (lf 14430052551)) (node (lf 8389500973) (lf 1130534364192292972) (lf 8389500973) (lf 8389500973)) (lf 3408225)) (node (node (lf 100616656707719) (lf 783720896249823262) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978771065159822) (lf 1117010363386036310) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104664330421) (lf 738671706507608084) (lf 139104664330421) (lf 139104664330421)) (lf 117653516083216))) (node (node (node (lf 11074117765) (lf 963877534318641198) (lf 11074117765) (lf 11074117765)) (node (lf 1433773) (lf 819747497601056808) (lf 1433773) (lf 1433773)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (lf 140204310388959)) (node (node (lf 1171471) (lf 138546787385411) (lf 1171471) (lf 1171471)) (node (lf 1007679) (lf 1116987273641721900) (lf 1007679) (lf 1007679)) (node (lf 7449927751) (lf 130852286480440) (lf 7449927751) (lf 7449927751)) (lf 3457325)) (node (node (lf 19059408908) (lf 98962489376784) (lf 19059408908) (lf 19059408908)) (node (lf 4899528713) (lf 7896107283534492270646) (lf 4899528713) (lf 4899528713)) (node (lf 140203773485231) (lf 8559928836122088685576) (lf 140203773485231) (lf 140203773485231)) (lf 3285391)) (node (node (lf 57727112241161) (lf 95665028186142) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150867) (lf 1130485978969063432) (lf 14430150867) (lf 14430150867)) (node (lf 69826975031351) (lf 1044925280483213348) (lf 69826975031351) (lf 69826975031351)) (lf 92369915805726))) (node (node (node (lf 4765048839) (lf 1116991674574110772) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 9150548923247225389096) (lf 64325255864357) (lf 64325255864357)) (node (lf 942181) (lf 137998776074262) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 1224988445433233416) (lf 1144052856904466556) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4228309039) (lf 7822239238048180518958) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 1107993268728021060) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 29140078370853) (lf 963886874261880848) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 1144014369366868022) (lf 114912455614601) (lf 114912455614601)) (node (lf 111830139851395719213236274) (lf 108860778528776) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3187075)) (node (node (lf 1044928033423917192) (lf 1116992771199516702) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9003002017000365523092) (lf 1130538755527983112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310192311) (lf 114360350015526) (lf 140204310192311) (lf 140204310192311)) (lf 13087146014)))) (node (node (node (node (lf 1138821) (lf 107213658783784) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 138546787385374) (lf 11611234469) (lf 11611234469)) (node (lf 8120967255) (lf 1130538755796418572) (lf 8120967255) (lf 8120967255)) (node (lf 136905775554793) (lf 9003074065242245660740) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9740205152083120300038) (lf 963886879429279828) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 65424767508503) (lf 7822230229749414133804) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990819) (lf 11007123492) (lf 1990819) (lf 1990819)) (lf 3293463)) (node (node (lf 12147925125) (lf 92366493253648) (lf 12147925125) (lf 12147925125)) (node (lf 117111478853765) (lf 9371909855430677545006) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 13959913552) (lf 16040960235) (lf 16040960235)) (lf 3490125)) (node (node (lf 8412526037914533249156) (lf 1144052852273938448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1495254455284219916) (lf 116555749523540) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 136905641320629) (lf 129751768203276) (lf 136905641320629) (lf 136905641320629)) (lf 107213658325008))) (node (node (node (lf 2483101701) (lf 107213927350316) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 7822203205952626606120) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827037) (lf 1130534357884059662) (lf 1827037) (lf 1827037)) (lf 1711436586065690684)) (node (node (lf 3020038157) (lf 1135024762163740739) (lf 3020038157) (lf 3020038157)) (node (lf 31339772813353) (lf 7896161321232462676012) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638241445) (lf 11141341222) (lf 15638241445) (lf 15638241445)) (lf 3309861)) (node (node (lf 14429905047) (lf 819750793317302288) (lf 14429905047) (lf 14429905047)) (node (lf 15503909063) (lf 9150539922645040398388) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 16846258284) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539297)) (node (node (lf 127005875298439) (lf 954857684640038942) (lf 127005875298439) (lf 127005875298439)) (node (lf 6510223433) (lf 136347495825504) (lf 6510223433) (lf 6510223433)) (node (lf 9298276040563618382004) (lf 9932570644) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 6442999824))) (node (node (node (lf 13221798021) (lf 107214061436974) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1062934734143586324) (lf 1826911) (lf 1826911)) (lf 1148555360443678942)) (node (node (lf 25840603750411) (lf 136352529055856) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466523) (lf 1135001672419770412) (lf 1466523) (lf 1466523)) (node (lf 6912794663) (lf 138005219033144) (lf 6912794663) (lf 6912794663)) (lf 3457327)) (node (node (lf 1288081174635470870) (lf 954863182198259728) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 44535120437257) (lf 954863183003811894) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 82472499068936) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 57728185999369) (lf 819754091852234782) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433477) (lf 85221278416904) (lf 7852433477) (lf 7852433477)) (node (lf 136905775538359) (lf 108862657576996) (lf 136905775538359) (lf 136905775538359)) (lf 107214061027358))) (node (node (node (lf 13355786375) (lf 900819991971561526) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 1134999473396383784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 843843) (lf 1044920335768289302) (lf 843843) (lf 843843)) (lf 3211529)) (node (node (lf 1543675923) (lf 98959536406544) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 9150404811357684154414) (lf 8523341871) (lf 8523341871)) (node (lf 108807751488355205487820872) (lf 1044943975603830854) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522875)) (node (node (lf 55528894341157) (lf 1135023662652096528) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595131529) (lf 954873079682203720) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 3154468875) (lf 1117002666804314142) (lf 3154468875) (lf 3154468875)) (node (lf 5839052823) (lf 1130484879725854732) (lf 5839052823) (lf 5839052823)) (node (lf 9372063017957968232630) (lf 135251071254566) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 138546787147806)))) (node (node (node (node (lf 1138823) (lf 107213658914856) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 139646433361950) (lf 15906218149) (lf 15906218149)) (node (lf 8120868937) (lf 1130485979371716622) (lf 8120868937) (lf 8120868937)) (node (lf 16712122600) (lf 127556637229126) (lf 16712122600) (lf 16712122600))) (node (node (lf 13490266249) (lf 116555749425219) (lf 13490266249) (lf 13490266249)) (node (lf 93696104730989123407855654) (lf 9150395803058917769260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852597349) (lf 882796796832153638) (lf 7852597349) (lf 7852597349)) (lf 3473693)) (node (node (lf 954862087049461892) (lf 783720896249823248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670170696942895236) (lf 1144009971320225838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277145)) (node (node (lf 30239321546759) (lf 819747494782369822) (lf 30239321546759) (lf 30239321546759)) (node (lf 16040730823) (lf 1144030862041284692) (lf 16040730823) (lf 16040730823)) (node (lf 139104933028069) (lf 747675607227482126) (lf 139104933028069) (lf 139104933028069)) (lf 107214061027344))) (node (node (node (lf 2483200005) (lf 1144021519279570988) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 9297942731852075089960) (lf 16040452267) (lf 16040452267)) (node (lf 1810587) (lf 16845488142) (lf 1810587) (lf 1810587)) (lf 139105000063196)) (node (node (lf 106501) (lf 10939662432) (lf 106501) (lf 106501)) (node (lf 1405154423445291048) (lf 9298113870836938735660) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16443547845) (lf 108862053597240) (lf 16443547845) (lf 16443547845)) (lf 3260711)) (node (node (lf 10134659209) (lf 95663954444304) (lf 10134659209) (lf 10134659209)) (node (lf 1646665) (lf 98963563479092) (lf 1646665) (lf 1646665)) (node (lf 138554371768492) (lf 16846274670) (lf 138554371768492) (lf 138554371768492)) (lf 3342691)) (node (node (lf 8486322021408760414342) (lf 1116987273641295902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965201) (lf 1144050653250650208) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 134150351650836) (lf 2023543) (lf 2023543)) (lf 13087146000))) (node (node (node (lf 1543577607) (lf 1116999921649516590) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 9298059825442386935848) (lf 16308936883) (lf 16308936883)) (node (lf 8523604055) (lf 1130537656821645332) (lf 8523604055) (lf 8523604055)) (lf 3219847)) (node (node (lf 9961448981879698046982) (lf 139648916504688) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056347) (lf 6715425586424339398702) (lf 2056347) (lf 2056347)) (node (lf 15638257831) (lf 1130517868833275972) (lf 15638257831) (lf 15638257831)) (lf 3408183)) (node (node (lf 319523) (lf 1135007169977434128) (lf 319523) (lf 319523)) (node (lf 7047094345) (lf 963870383332311094) (lf 7047094345) (lf 7047094345)) (node (lf 62129856946257) (lf 7674593206973476683784) (lf 62129856946257) (lf 62129856946257)) (lf 3195253)) (node (node (lf 128104447402149) (lf 98963563118622) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308434414017740820) (lf 1130512367248523272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775440087) (lf 134151425392676) (lf 136905775440087) (lf 136905775440087)) (lf 116553870237726))) (node (node (node (lf 11208417415) (lf 107214598307894) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573477) (lf 9298275998224501112872) (lf 134702322573477) (lf 134702322573477)) (node (lf 1925349) (lf 1130534358420930582) (lf 1925349) (lf 1925349)) (lf 3244303)) (node (node (lf 14161191059) (lf 6442696720) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 9150485876150976970798) (lf 581699) (lf 581699)) (node (lf 108807751488355205487591464) (lf 1071965573368102982) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 1117010363385823248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044945627757707400) (lf 9150548940839411433544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727329415253) (lf 82472767504396) (lf 68727329415253) (lf 68727329415253)) (lf 3539325)) (node (node (lf 11611234443) (lf 116554675683358) (lf 11611234443) (lf 11611234443)) (node (lf 135804653068487) (lf 85221546852364) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 13288128568) (lf 2039929) (lf 2039929)) (lf 774711505823563816))))) (node (node (node (node (node (lf 90117) (lf 900827139132686376) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 117654187327518) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108003719927611542) (lf 1044920335097200652) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440295481) (lf 15838576696) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 22541129293831) (lf 954873085252239432) (lf 22541129293831) (lf 22541129293831)) (node (lf 134152566751380) (lf 7379481350381815316524) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990887) (lf 90170355810340) (lf 1990887) (lf 1990887)) (lf 3358995)) (node (node (lf 5704425491) (lf 783718697226534928) (lf 5704425491) (lf 5704425491)) (node (lf 1663171) (lf 9150539919346505515054) (lf 1663171) (lf 1663171)) (node (lf 136904835670185) (lf 16845946950) (lf 136904835670185) (lf 136904835670185)) (lf 3211591)) (node (node (lf 99517413499013) (lf 138546787385360) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663115) (lf 1144024264971518024) (lf 1663115) (lf 1663115)) (node (lf 68727329300533) (lf 882782497342423052) (lf 68727329300533) (lf 68727329300533)) (lf 3473791))) (node (node (node (lf 1335435) (lf 954857684640038947) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 6715389554328785485864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549304248956272712) (lf 1130511268139532302) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2072827) (lf 135255500439656) (lf 2072827) (lf 2072827))) (node (node (lf 11476787339) (lf 1135023667417153620) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 819749697698054188) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 47832447049751) (lf 963864884028997648) (lf 47832447049751) (lf 47832447049751)) (node (lf 12027736542807803314182) (lf 9372062977818008420398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8389533805) (lf 15570526312) (lf 8389533805) (lf 8389533805)) (lf 3539291)) (node (node (lf 88859811084653856798556166) (lf 1116985074618007582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978771065159878) (lf 1117010363385905238) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136905641074869) (lf 114358739402766) (lf 136905641074869) (lf 136905641074869)) (lf 109964249595920))) (node (node (node (lf 11074084997) (lf 900827139535339566) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 7379517376979811090472) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728715) (lf 85222083723284) (lf 1728715) (lf 1728715)) (lf 14093884496544902398014)) (node (node (lf 11543879818) (lf 136352529055840) (lf 11543879818) (lf 11543879818)) (node (lf 499755) (lf 9298122878036193493036) (lf 499755) (lf 499755)) (node (lf 7986815079) (lf 138004279394360) (lf 7986815079) (lf 7986815079)) (lf 3309867)) (node (node (lf 1269899) (lf 900818886352863248) (lf 1269899) (lf 1269899)) (node (lf 5436416071) (lf 1135006070466281524) (lf 5436416071) (lf 5436416071)) (node (lf 69826572574767) (lf 76974940848136) (lf 69826572574767) (lf 69826572574767)) (lf 3342697)) (node (node (lf 57727112241189) (lf 954858784151683102) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712328) (lf 1130480481410842632) (lf 1712328) (lf 1712328)) (node (lf 69826975260759) (lf 108861718052886) (lf 69826975260759) (lf 69826975260759)) (lf 139648916504592))) (node (node (node (lf 4764852231) (lf 954870335466537012) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579237) (lf 9371900844932887904296) (lf 31339638579237) (lf 31339638579237)) (node (lf 2089183) (lf 747682760361295894) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 44531361898509) (lf 1144050653250650179) (lf 44531361898509) (lf 44531361898509)) (node (lf 499757) (lf 9150395804158429397038) (lf 499757) (lf 499757)) (node (lf 16577781927) (lf 1071964473856475204) (lf 16577781927) (lf 16577781927)) (lf 3277113)) (node (node (lf 1400995) (lf 1117002666804314128) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 1144014369366736950) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657386792662138960) (lf 1044909887320424456) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3342711)) (node (node (lf 15637749925) (lf 963870381587218462) (lf 15637749925) (lf 15637749925)) (node (lf 990909030104334484) (lf 1130533257969762312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805995245751) (lf 11140530214) (lf 135805995245751) (lf 135805995245751)) (lf 13087014942)))) (node (node (node (node (lf 548883) (lf 92365419511843) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 1144031961552699422) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167561) (lf 1071941932861472780) (lf 5839167561) (lf 5839167561)) (node (lf 8121131065) (lf 108864805060676) (lf 8121131065) (lf 8121131065))) (node (node (lf 9740205138888510980100) (lf 1135017065582231619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772796951) (lf 9150368781461153497132) (lf 31339772796951) (lf 31339772796951)) (node (lf 1925315) (lf 1044925283906158628) (lf 1925315) (lf 1925315)) (lf 3162391)) (node (node (lf 10182981059645083369476) (lf 954855485616750608) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 5704818693) (lf 963865985285799982) (lf 5704818693) (lf 5704818693)) (node (lf 1117020816129196200) (lf 1130534362313244752) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342663)) (node (node (lf 6641602578041397330052) (lf 139646433361936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7315431437) (lf 9150548947436481200212) (lf 7315431437) (lf 7315431437)) (node (lf 112434676557187076642734132) (lf 9002902897670079692812) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 4496539664))) (node (node (node (lf 1089541) (lf 94564442988588) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 9371720700947792756776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1007711) (lf 1062934733740933134) (lf 1007711) (lf 1007711)) (lf 2072701)) (node (node (lf 1140957195) (lf 117660831187030) (lf 1140957195) (lf 1140957195)) (node (lf 135252212596886) (lf 900814489917128748) (lf 135252212596886) (lf 135252212596886)) (node (lf 15906709733) (lf 1130534359494672422) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 14429642899) (lf 1135001672419213328) (lf 14429642899) (lf 14429642899)) (node (lf 15503794375) (lf 900818889037381684) (lf 15503794375) (lf 15503794375)) (node (lf 139104127639725) (lf 1099008061853302892) (lf 139104127639725) (lf 139104127639725)) (lf 3473761)) (node (node (lf 127004935774343) (lf 810742494416699422) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071978771065127054) (lf 1135024762163953750) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 134705544077493) (lf 747678905762365460) (lf 134705544077493) (lf 134705544077493)) (lf 117660831105040))) (node (node (node (lf 13221601413) (lf 95663954444323) (lf 13221601413) (lf 13221601413)) (node (lf 1433769) (lf 819747498674798632) (lf 1433769) (lf 1433769)) (node (lf 1663131) (lf 1130517865612050452) (lf 1663131) (lf 1663131)) (lf 140204511772910)) (node (node (lf 17043571204107) (lf 138551552344160) (lf 17043571204107) (lf 17043571204107)) (node (lf 417835) (lf 1135001672419639340) (lf 417835) (lf 417835)) (node (lf 7449927719) (lf 138004682096696) (lf 7449927719) (lf 7449927719)) (lf 3506477)) (node (node (lf 156134677839884) (lf 98963563118608) (lf 156134677839884) (lf 156134677839884)) (node (lf 57729259986953) (lf 900819988549009462) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 78074452492296) (lf 16040943791) (lf 16040943791)) (lf 3375473)) (node (node (lf 31338833158153) (lf 1116988373152940062) (lf 31338833158153) (lf 31338833158153)) (node (lf 16309215443) (lf 738675560167014408) (lf 16309215443) (lf 16309215443)) (node (lf 113038991888536552793096246) (lf 11006312484) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 107213658325022))) (node (node (node (lf 9597689991) (lf 1135006070465912884) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 9298122875837170237480) (lf 64325255864341) (lf 64325255864341)) (node (lf 827459) (lf 1130511268676403222) (lf 827459) (lf 827459)) (lf 3514795)) (node (node (lf 1225023080250851340) (lf 92361661333520) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642313) (lf 1130538759554515012) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 29139809902597) (lf 116554675683344) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147913) (lf 9298276005921082507318) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 114358336749576) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 1400875) (lf 963880277192015902) (lf 1400875) (lf 1400875)) (node (lf 1098999269653250196) (lf 10402988040) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805189939383) (lf 127554489745446) (lf 135805189939383) (lf 135805189939383)) (lf 136347495456798)))) (node (node (node (node (lf 1204357) (lf 92366493253667) (lf 1204357) (lf 1204357)) (node (lf 11611234445) (lf 139646433230878) (lf 11611234445) (lf 11611234445)) (node (lf 8120885321) (lf 10403020812) (lf 8120885321) (lf 8120885321)) (node (lf 136905708437736) (lf 129755526299716) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 9740205152083120300036) (lf 963886874261880899) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 30239992635415) (lf 7896017206044386557996) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 16845668388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375389)) (node (node (lf 14295408773) (lf 1116985074618007568) (lf 14295408773) (lf 14295408773)) (node (lf 125907571875973) (lf 95665028595758) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 13959651408) (lf 15906726091) (lf 15906726091)) (lf 3424597)) (node (node (lf 8412526040113556504708) (lf 774711497837576222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495254455284170764) (lf 1144030862041153620) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213)) (lf 94568939094032))) (node (node (node (lf 4630585349) (lf 1116999921515298860) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 783718700582027304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810643) (lf 1130537656418992142) (lf 1810643) (lf 1810643)) (lf 139104664527069)) (node (node (lf 139277) (lf 1135024766928781398) (lf 139277) (lf 139277)) (node (lf 66524279136309) (lf 954857685445673004) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443613413) (lf 16845684774) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 118209782145171) (lf 900815587817930768) (lf 118209782145171) (lf 118209782145171)) (node (lf 14430036103) (lf 963869282746941492) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233580) (lf 1130537662861443182) (lf 130307833233580) (lf 130307833233580)) (lf 3162467)) (node (node (lf 6715398561535624495238) (lf 963864884028997662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965257) (lf 138546787516512) (lf 7583965257) (lf 7583965257)) (node (lf 9150688575524852891828) (lf 107762072190996) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 13087014928))) (node (node (node (lf 7231862348606289805445) (lf 95668451278894) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 7896107275837910876200) (lf 3691421747) (lf 3691421747)) (node (lf 6510338135) (lf 1130533258775068692) (lf 6510338135) (lf 6510338135)) (lf 3162371)) (node (node (lf 25840603750407) (lf 138549404860528) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056371) (lf 1144008871808729132) (lf 2056371) (lf 2056371)) (node (lf 16040927463) (lf 1269816) (lf 16040927463) (lf 16040927463)) (lf 3506479)) (node (node (lf 1288081174635470862) (lf 963870381587218448) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 7047028805) (lf 954863184077553718) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 90169080578056) (lf 17114718383) (lf 17114718383)) (lf 3539313)) (node (node (lf 10920940888539839889416) (lf 900818886352863262) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5704818709) (lf 137997836550152) (lf 5704818709) (lf 5704818709)) (node (lf 140204444672231) (lf 114360215797796) (lf 140204444672231) (lf 140204444672231)) (lf 107214463729694))) (node (node (node (lf 10134610055) (lf 963870386754863158) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 1144006672785342504) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 843811) (lf 1130531059885998102) (lf 843811) (lf 843811)) (lf 3293449)) (node (node (lf 10109185075051545919507) (lf 109955994861584) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 8523341855) (lf 9297978763947629002798) (lf 8523341855) (lf 8523341855)) (node (lf 108807751488355205487820840) (lf 1130531063107223622) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 1144030862041055248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035209) (lf 9150539933640156676168) (lf 128107132035209) (lf 128107132035209)) (node (lf 16309182643) (lf 8559928838321111941132) (lf 16309182643) (lf 16309182643)) (lf 3441021)) (node (node (lf 7181033515) (lf 1135017065582231582) (lf 7181033515) (lf 7181033515)) (node (lf 7986667543) (lf 738675560435449868) (lf 7986667543) (lf 7986667543)) (node (lf 9150697582724241866934) (lf 891820483057057848) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 138551552344094)))) (node (node (node (node (lf 1204359) (lf 1135014319756378152) (lf 1204359) (lf 1204359)) (node (lf 15906218125) (lf 1135043453861691422) (lf 15906218125) (lf 15906218125)) (node (lf 8120967241) (lf 747682759824424974) (lf 8120967241) (lf 8120967241)) (node (lf 16712106216) (lf 127557308317776) (lf 16712106216) (lf 16712106216))) (node (node (lf 900812293645844612) (lf 116561319690324) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407855638) (lf 9297969755648862617644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 1130511269750145062) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 1237015) (lf 810742494416699408) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 1116988373153480750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613)) (lf 3342681)) (node (node (lf 30239724199943) (lf 900812289282998302) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027382927) (lf 9298276022413756923988) (lf 14027382927) (lf 14027382927)) (node (lf 139104933028053) (lf 91268994875406) (lf 139104933028053) (lf 139104933028053)) (lf 98966985670672))) (node (node (node (lf 4630683653) (lf 878300895061114926) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 9371729708147047514152) (lf 11745419407) (lf 11745419407)) (node (lf 1827027) (lf 1130485979774369812) (lf 1827027) (lf 1827027)) (lf 1139548161054703836)) (node (node (lf 368653) (lf 7516979267) (lf 368653) (lf 368653)) (node (lf 11511308765289750364200) (lf 9371900847131911159852) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16443547813) (lf 138001997414456) (lf 16443547813) (lf 16443547813)) (lf 3309863)) (node (node (lf 1237129) (lf 95665028186128) (lf 1237129) (lf 1237129)) (node (lf 44535120453701) (lf 1116991671688233012) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999)) (lf 3178857)) (node (node (lf 8486322024707295297670) (lf 1135001672419213342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 1144052852273938528) (lf 62128917192777) (lf 62128917192777)) (node (lf 69827109511283) (lf 7305658333195195957270) (lf 69827109511283) (lf 69827109511283)) (lf 136347495456784))) (node (node (node (lf 2617319431) (lf 1135002774548742190) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 7896161319033439420456) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 1130538756333289492) (lf 6376054815) (lf 6376054815)) (lf 3227907)) (node (node (lf 11745222795) (lf 139646433361987) (lf 11745222795) (lf 11745222795)) (node (lf 137450900242586) (lf 7822230230848925761582) (lf 137450900242586) (lf 137450900242586)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 352291) (lf 1144014369366392848) (lf 352291) (lf 352291)) (node (lf 5436416009) (lf 9298122883533751631926) (lf 5436416009) (lf 5436416009)) (node (lf 62129856913489) (lf 91268592222216) (lf 62129856913489) (lf 62129856913489)) (lf 3277173)) (node (node (lf 11342766217) (lf 1116991671687872542) (lf 11342766217) (lf 11342766217)) (node (lf 134704470319301) (lf 1130517864806744072) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440055) (lf 882796790993584166) (lf 136905775440055) (lf 136905775440055)) (lf 116561319460894))) (node (node (node (lf 13355901063) (lf 100063074869302) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 9372062974519473537064) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990885) (lf 1130537656955863062) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 12013723795) (lf 7516438544) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 9298059828740921819182) (lf 614467) (lf 614467)) (node (lf 108807751488355205353373736) (lf 1130534361642156102) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260741)) (node (node (lf 99517413531813) (lf 1135024762163740688) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747592) (lf 9298122893429356281928) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727329415221) (lf 738667308461096972) (lf 68727329415221) (lf 68727329415221)) (lf 3359103)) (node (node (lf 15772000427) (lf 116555749425182) (lf 15772000427) (lf 15772000427)) (node (lf 135804116066455) (lf 137998104985612) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 13959299128) (lf 66528440393833) (lf 66528440393833)) (lf 878296496611885096))))) (node (node (node (node (node (lf 155653) (lf 954855485616750627) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 117655261069342) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553853078) (lf 1130531059214909452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147449) (lf 15972810808) (lf 8121147449) (lf 8121147449))) (node (node (lf 22541129293829) (lf 963880284506996808) (lf 22541129293829) (lf 22541129293829)) (node (lf 134152566636692) (lf 7822203208151649861676) (lf 134152566636692) (lf 134152566636692)) (node (lf 1892547) (lf 882795697320525860) (lf 1892547) (lf 1892547)) (lf 3195157)) (node (node (lf 3556941829) (lf 810740295393411088) (lf 3556941829) (lf 3556941829)) (node (lf 1728707) (lf 9298113871936450363438) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 1130531063778312272) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227975)) (node (node (lf 125906229502117) (lf 139646433230864) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315529797) (lf 9298276015816687157320) (lf 7315529797) (lf 7315529797)) (node (lf 68727329169461) (lf 1044912086343680012) (lf 68727329169461) (lf 68727329169461)) (lf 3506559))) (node (node (node (lf 1597579) (lf 954870334929666092) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 7822194198753371848744) (lf 61026049810447) (lf 61026049810447)) (node (lf 1549304248956256328) (lf 1130512367651176462) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2089211) (lf 134156257230956) (lf 2089211) (lf 2089211))) (node (node (lf 13624270987) (lf 1144030862041055299) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 9150404810258172526636) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 10256777044238822162438) (lf 94564442800144) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 16846225512) (lf 68727060930605) (lf 68727060930605)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 1134999473395925022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999913480043151502) (lf 1135024762163822678) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104664461525) (lf 127552879132686) (lf 139104664461525) (lf 139104664461525)) (lf 116553870237712))) (node (node (node (lf 13221568645) (lf 954870335063883822) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 7822239234749645635624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056403) (lf 137998641856532) (lf 2056403) (lf 2056403)) (lf 14093884496544365527102)) (node (node (lf 94567463469188) (lf 138546787385379) (lf 94567463469188) (lf 94567463469188)) (node (lf 1007677) (lf 9371909854331165917228) (lf 1007677) (lf 1007677)) (node (lf 7047274567) (lf 129752774836280) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 19059081228) (lf 954862082686615568) (lf 19059081228) (lf 19059081228)) (node (lf 44535120453641) (lf 9372080995515052818484) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143666995246) (lf 6051171642093026263048) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3162479)) (node (node (lf 31338833174537) (lf 963865983540641822) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839167571) (lf 1130481580922486792) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 114359276273686) (lf 65428660084791) (lf 65428660084791)) (lf 139646432993296))) (node (node (node (lf 2617434119) (lf 963877534721294388) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864371) (lf 963862685677174824) (lf 64325255864371) (lf 64325255864371)) (node (lf 193520556818512) (lf 1130494776001740822) (lf 193520556818512) (lf 193520556818512)) (lf 3326211)) (node (node (lf 44531361898505) (lf 1144050657881211000) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107757) (lf 9297969756748374245422) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1130534361507938372) (lf 15503777959) (lf 15503777959)) (lf 3309881)) (node (node (lf 1466531) (lf 1135017065582231568) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 1116992771199991862) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792527921232) (lf 9127264264) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3424633)) (node (node (lf 128104447385737) (lf 100062001020958) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098999269653364884) (lf 1130534357481406472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323415) (lf 107763280150566) (lf 140204310323415) (lf 140204310323415)) (lf 10939662366)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369916264488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 7516979230) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8120885333) (lf 1130534357749841932) (lf 8120885333) (lf 8120885333)) (node (lf 8121032761) (lf 114362363281476) (lf 8121032761) (lf 8121032761))) (node (node (lf 79791760605864921497911300) (lf 1144024264971190339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772698647) (lf 9297942734051098345516) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283)) (lf 3211543)) (node (node (lf 12147925139) (lf 963862685005709328) (lf 12147925139) (lf 12147925139)) (node (lf 97926681115941660810297348) (lf 9150548926545760272430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020815994978472) (lf 1130537660848177232) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391821)) (node (node (lf 8412526040113757855906) (lf 1135043453861691408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1495254455284219972) (lf 9298122900026426048596) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 139104933028083) (lf 114358605185036) (lf 139104933028083) (lf 139104933028083)) (lf 13086474256))) (node (node (node (lf 872488965) (lf 107213927219244) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 6641611585233067819048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 680011) (lf 1130533258372415502) (lf 680011) (lf 680011)) (lf 14020088513050675347516)) (node (node (lf 3020005387) (lf 117660831318102) (lf 3020005387) (lf 3020005387)) (node (lf 135252212498582) (lf 9150485875051465343020) (lf 135252212498582) (lf 135252212498582)) (node (lf 16443580645) (lf 1130537658029604902) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 12282159239) (lf 1144008871808172048) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 9150485879449511854132) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573)) (lf 3490145)) (node (node (lf 100617059360903) (lf 819749693805658142) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770662473870) (lf 9372062999808240975958) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298276040563618513108) (lf 91269397528596) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6442737680))) (node (node (node (lf 11074183301) (lf 95668451147822) (lf 11074183301) (lf 11074183301)) (node (lf 1417385) (lf 9150404808059149271080) (lf 1417385) (lf 1417385)) (node (lf 9224371956932425629850) (lf 1044920335634071572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204511772894)) (node (node (lf 17043571204103) (lf 139648916504672) (lf 17043571204103) (lf 17043571204103)) (node (lf 11585104751533025017898) (lf 1144008871808598060) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7986798663) (lf 138005084799032) (lf 7986798663) (lf 7986798663)) (lf 3359023)) (node (node (lf 1288063580368977934) (lf 1135006070465789968) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 5436416069) (lf 9150485880549023481910) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 6124994647185017716744) (lf 17114718439) (lf 17114718439)) (lf 3408241)) (node (node (lf 57728185999397) (lf 1135002771930857502) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134419) (lf 747682759421771784) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672243) (lf 7305793448880598712356) (lf 140204444672243) (lf 140204444672243)) (lf 94568939094046))) (node (node (node (lf 10134560903) (lf 1135014320561684532) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 92366493712424) (lf 64324987297813) (lf 64324987297813)) (node (lf 827427) (lf 1130512368188047382) (lf 827427) (lf 827427)) (lf 3383707)) (node (node (lf 1225023080250851336) (lf 94560953024528) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8523341879) (lf 819750796135940142) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642281) (lf 16845930564) (lf 66528037642281) (lf 66528037642281)) (lf 3473723)) (node (node (lf 55528894308389) (lf 116555749425168) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035269) (lf 9372080996614564446262) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515)) (lf 3375485)) (node (node (lf 3154485291) (lf 109957605818398) (lf 3154485291) (lf 3154485291)) (node (lf 1761367) (lf 16845438984) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363734) (lf 129753513033766) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 136352529055774)))) (node (node (node (node (lf 1335429) (lf 92369916395560) (lf 1335429) (lf 1335429)) (node (lf 15906218155) (lf 136347495825438) (lf 15906218155) (lf 15906218155)) (node (lf 6510256201) (lf 16845471756) (lf 6510256201) (lf 6510256201)) (node (lf 16712122612) (lf 134153572876356) (lf 16712122612) (lf 16712122612))) (node (node (lf 13490004103) (lf 963886881576763476) (lf 13490004103) (lf 13490004103)) (node (lf 65424633159703) (lf 810742497369554988) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876069) (lf 91269867438118) (lf 1876069) (lf 1876069)) (lf 3391773)) (node (node (lf 14295670933) (lf 1134999473395925008) (lf 14295670933) (lf 14295670933)) (node (lf 1026937276696404162) (lf 1116988373153349678) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726059) (lf 16846028880) (lf 15906726059) (lf 15906726059)) (lf 3178841)) (node (node (lf 1368103) (lf 783718697226534942) (lf 1368103) (lf 1368103)) (node (lf 14027415751) (lf 1117009263874408532) (lf 14027415751) (lf 14027415751)) (node (lf 139104664576181) (lf 738668407972724750) (lf 139104664576181) (lf 139104664576181)) (lf 107213926793232))) (node (node (node (lf 1409392645) (lf 1135001675037114412) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 783718701655769128) (lf 11745452199) (lf 11745452199)) (node (lf 1810635) (lf 1130538755930636302) (lf 1810635) (lf 1810635)) (lf 139105000128748)) (node (node (lf 3020038157) (lf 1144031961552699459) (lf 3020038157) (lf 3020038157)) (node (lf 66524279136297) (lf 954857686519414828) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906676933) (lf 107762541953080) (lf 15906676933) (lf 15906676933)) (lf 3211559)) (node (node (lf 963870385950048390) (lf 954858784151683088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15503777927) (lf 9298122882434240004148) (lf 15503777927) (lf 15503777927)) (node (lf 138554371817644) (lf 1108016360619688046) (lf 138554371817644) (lf 138554371817644)) (lf 3195235)) (node (node (lf 8486322024707362447522) (lf 94564442800158) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7584096337) (lf 139646433362016) (lf 7584096337) (lf 7584096337)) (node (lf 9298262528114529304756) (lf 108861583835156) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 10939662352))) (node (node (node (lf 1105927) (lf 95665028358190) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 900812291967615016) (lf 12282405043) (lf 12282405043)) (node (lf 8523620447) (lf 1071941933398343700) (lf 8523620447) (lf 8523620447)) (lf 3187075)) (node (node (lf 9961376916589078724614) (lf 138546787516483) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1400987) (lf 9298276000423524368428) (lf 1400987) (lf 1400987)) (node (lf 16577798375) (lf 2056248) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 10551960982613777367054) (lf 100062001020944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4899512329) (lf 9150539923744552026166) (lf 4899512329) (lf 4899512329)) (node (lf 1144045712696983726) (lf 747672308692598792) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424627)) (node (node (lf 11342766245) (lf 954862082686615582) (lf 11342766245) (lf 11342766245)) (node (lf 7852433429) (lf 882790748243132424) (lf 7852433429) (lf 7852433429)) (node (lf 140204444672215) (lf 127554355527716) (lf 140204444672215) (lf 140204444672215)) (lf 109962102112286))) (node (node (node (lf 11208351879) (lf 963877534855512118) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025196665124454420) (lf 1134999473396514856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 106994141370981130044981282) (lf 1062934734277804054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 10134659219) (lf 116553869934608) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 9371765740242601426990) (lf 1597507) (lf 1597507)) (node (lf 108807456308923179341512744) (lf 1062958374113345606) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 117654187327504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747652) (lf 9298113886230101524552) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224480056519836713138) (lf 666609714423037964) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473789)) (node (node (lf 90068884478223274941366282) (lf 1144024264971190302) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957162926262) (lf 1044942872669356088) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 139646432993310)))) (node (node (node (node (lf 1335431) (lf 1144021519011135528) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1144050653250650142) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900407449786155080) (lf 1130494775464869902) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1024123) (lf 129756331606096) (lf 1024123) (lf 1024123))) (node (node (lf 1006739467) (lf 1117009263874179139) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 9371756731943835041836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149)) (lf 3522845)) (node (node (lf 30238650327059) (lf 819749693805658128) (lf 30238650327059) (lf 30238650327059)) (node (lf 1630279) (lf 1135002771931398190) (lf 1630279) (lf 1630279)) (node (lf 8389501035) (lf 1130534363923857512) (lf 8389501035) (lf 8389501035)) (lf 3359067)) (node (node (lf 56628540203047) (lf 954855485616750622) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845521) (lf 9372062998708729348180) (lf 16040845521) (lf 16040845521)) (node (lf 139104933028021) (lf 1044913185855307790) (lf 139104933028021) (lf 139104933028021)) (lf 107214463729680))) (node (node (node (lf 4630814725) (lf 819750794189783086) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 7379508369780556333096) (lf 16040452263) (lf 16040452263)) (node (lf 1827019) (lf 738675560972320788) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 94567463469188) (lf 13087146080) (lf 94567463469188) (lf 94567463469188)) (node (lf 1405189058262908968) (lf 963864884700430380) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15369543845) (lf 114359611818040) (lf 15369543845) (lf 15369543845)) (lf 3326247)) (node (node (lf 1220745) (lf 1116988373152940048) (lf 1220745) (lf 1220745)) (node (lf 4899528773) (lf 1135006070466150452) (lf 4899528773) (lf 4899528773)) (node (lf 69826572574827) (lf 16846323828) (lf 69826572574827) (lf 69826572574827)) (lf 3211625)) (node (node (lf 1384489) (lf 1144008871808172062) (lf 1384489) (lf 1384489)) (node (lf 53331750363153) (lf 1135043453861691504) (lf 53331750363153) (lf 53331750363153)) (node (lf 69827109511255) (lf 91269531746326) (lf 69827109511255) (lf 69827109511255)) (lf 136352529055760))) (node (node (node (lf 4764803079) (lf 1135014320159031342) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 954855486422417448) (lf 16308953267) (lf 16308953267)) (node (lf 8523603999) (lf 10403086356) (lf 8523603999) (lf 8523603999)) (lf 3260675)) (node (node (lf 11745222791) (lf 139651063988336) (lf 11745222791) (lf 11745222791)) (node (lf 4094074925) (lf 7896017207143898185774) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 1130531062973005892) (lf 16040911047) (lf 16040911047)) (lf 3473719)) (node (node (lf 417827) (lf 954873077803057168) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 100063075106870) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695761) (lf 882780298319167496) (lf 62129722695761) (lf 62129722695761)) (lf 3162487)) (node (node (lf 15637749927) (lf 1135006070465789982) (lf 15637749927) (lf 15637749927)) (node (lf 134705007206597) (lf 1044920334828765192) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 891803990382542886) (lf 136905775308983) (lf 136905775308983)) (lf 117653516083230))) (node (node (node (lf 13356032135) (lf 1135007169977540662) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 9372080988917983051816) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876163) (lf 1130538756467507222) (lf 1876163) (lf 1876163)) (lf 3408145)) (node (node (lf 7748434236364146507923) (lf 136347495153680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 1130537660177088582) (lf 136904835915977) (lf 136904835915977)) (lf 3293509)) (node (node (lf 125905692598437) (lf 1144031961552699408) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249731208) (lf 1135017065582428232) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727597867093) (lf 90169349013516) (lf 68727597867093) (lf 68727597867093)) (lf 3383707)) (node (node (lf 11745452171) (lf 1117009263874179102) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951430) (lf 1130511268005314572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147509) (lf 1071984262045827128) (lf 8121147509) (lf 8121147509)) (lf 783718705078321192))))) (node (node (node (node (node (lf 155655) (lf 954870334661230632) (lf 155655) (lf 155655)) (node (lf 11068316684945203691532) (lf 1117010363385823262) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798001593970114710) (lf 1062934733606715404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131113) (lf 16375513144) (lf 8121131113) (lf 8121131113))) (node (node (lf 40134926016521) (lf 109964249923656) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 5704425477) (lf 819747494782369808) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 1062963871671484496) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260743)) (node (node (lf 125905692565637) (lf 136347495825424) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383245) (lf 9372081006510169096264) (lf 5436383245) (lf 5436383245)) (node (lf 112434676557187077582258228) (lf 1098955282677432332) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3539327))) (node (node (node (lf 1597587) (lf 94564442800163) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 774711501327269928) (lf 34637770711055) (lf 34637770711055)) (node (lf 778323) (lf 1044920335231418382) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 135255768875116) (lf 2056435) (lf 2056435))) (node (node (lf 7453250302387237781643) (lf 1144030866671910996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617260679318) (lf 9297978762848117375020) (lf 100617260679318) (lf 100617260679318)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 84023517546408279781031942) (lf 94565516541968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12027736550504384708614) (lf 7822239241346715402292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194605) (lf 1071986464089030764) (lf 7584194605) (lf 7584194605)) (lf 3375457)) (node (node (lf 88859811120685952352403462) (lf 1144006672784883742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071971074081079438) (lf 1144031961552781398) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104664461493) (lf 135249460641806) (lf 139104664461493) (lf 139104664461493)) (lf 116561319460880))) (node (node (node (lf 10000375941) (lf 963865983540641827) (lf 10000375941) (lf 10000375941)) (node (lf 11745468585) (lf 7896026211044618059816) (lf 11745468585) (lf 11745468585)) (node (lf 1728667) (lf 1130511268542185492) (lf 1728667) (lf 1728667)) (lf 115457101795695841518534718)) (node (node (lf 11543879812) (lf 138549404860512) (lf 11543879812) (lf 11543879812)) (node (lf 516139) (lf 94565516967980) (lf 516139) (lf 516139)) (node (lf 7047274535) (lf 138004547862584) (lf 7047274535) (lf 7047274535)) (lf 3375405)) (node (node (lf 19059408916) (lf 963869282075574288) (lf 19059408916) (lf 19059408916)) (node (lf 7047028807) (lf 7822320307239519846454) (lf 7047028807) (lf 7047028807)) (node (lf 17114718443) (lf 639585917635510280) (lf 17114718443) (lf 17114718443)) (lf 3211631)) (node (node (lf 57728185999399) (lf 95663954444318) (lf 57728185999399) (lf 57728185999399)) (node (lf 7718232147) (lf 1130484879457419272) (lf 7718232147) (lf 7718232147)) (node (lf 69826975162455) (lf 91270471270436) (lf 69826975162455) (lf 69826975162455)) (lf 139651063988240))) (node (node (node (lf 4764917767) (lf 107214464090164) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 963862686750916648) (lf 31339638464533) (lf 31339638464533)) (node (lf 843877) (lf 85222217941014) (lf 843877) (lf 843877)) (lf 3449251)) (node (node (lf 44531361882121) (lf 1144052852273938499) (lf 44531361882121) (lf 44531361882121)) (node (lf 1024061) (lf 9371756733043346669614) (lf 1024061) (lf 1024061)) (node (lf 9076870068535266164902) (lf 1130537660042870852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326265)) (node (node (lf 1351717) (lf 1144024264971190288) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1135007169977909302) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986913395) (lf 107761266884616) (lf 7986913395) (lf 7986913395)) (lf 3449251)) (node (node (lf 15637749897) (lf 100063074762782) (lf 15637749897) (lf 15637749897)) (node (lf 1098995421161226388) (lf 1130537656016338952) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310323383) (lf 108862791794726) (lf 140204310323383) (lf 140204310323383)) (lf 7516741662)))) (node (node (node (node (lf 1106053) (lf 92365419733032) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856010252) (lf 136347495694366) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510272585) (lf 1130537656284774412) (lf 6510272585) (lf 6510272585)) (node (lf 13872496543863466164280) (lf 127556503011396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9740205152082650513412) (lf 1144024269602144328) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424767508519) (lf 9371729710346070769708) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990851) (lf 1071946881670430756) (lf 1990851) (lf 1990851)) (lf 3277079)) (node (node (lf 117110136283283) (lf 92365419511824) (lf 117110136283283) (lf 117110136283283)) (node (lf 125908377215173) (lf 9298122879135705120814) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 1130538760359821392) (lf 7449976939) (lf 7449976939)) (lf 3457357)) (node (node (lf 8412490009117514285188) (lf 1144050653250650128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1495239061718728716) (lf 9371909876321398472788) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 136905641320661) (lf 127552744914956) (lf 136905641320661) (lf 136905641320661)) (lf 92369915805712))) (node (node (node (lf 1409359877) (lf 94568939651116) (lf 1409359877) (lf 1409359877)) (node (lf 11142328842320922066958) (lf 7379481348182792060968) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1558312547588390986) (lf 1071941932995690510) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 1711436586065756220)) (node (node (lf 1140957189) (lf 1117010363385823299) (lf 1140957189) (lf 1140957189)) (node (lf 1107986125593821334) (lf 9298059827641410191404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15638241477) (lf 1130538757541249062) (lf 15638241477) (lf 15638241477)) (lf 3260709)) (node (node (lf 14429642887) (lf 810743593928343568) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 954862084565925940) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554371817700) (lf 1108015261108060268) (lf 138554371817700) (lf 138554371817700)) (lf 3514795)) (node (node (lf 127005875364007) (lf 900814488306286622) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 9372081014206750490710) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513076) (lf 1044916484390191124) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 10939531280))) (node (node (node (lf 13221666949) (lf 95663954616366) (lf 13221666949) (lf 13221666949)) (node (lf 11678351528) (lf 9371765736944066543656) (lf 11678351528) (lf 11678351528)) (node (lf 16980353237) (lf 1130531059751780372) (lf 16980353237) (lf 16980353237)) (lf 140204511707358)) (node (node (lf 25840603766799) (lf 139651063988320) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466539) (lf 1116987273641852972) (lf 1466539) (lf 1466539)) (node (lf 7986798631) (lf 135250333057080) (lf 7986798631) (lf 7986798631)) (lf 3408175)) (node (node (lf 1288081172555022350) (lf 1144013269854748688) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 57729796874309) (lf 9298059833138968330294) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452463) (lf 7305586267904576503816) (lf 140203773452463) (lf 140203773452463)) (lf 3457393)) (node (node (lf 57727112224777) (lf 1144009971319816222) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 1130494775062216712) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 107763145932836) (lf 136905775538391) (lf 136905775538391)) (lf 107213926793246))) (node (node (node (lf 11208302727) (lf 1144021519816441908) (lf 11208302727) (lf 11208302727)) (node (lf 93089501971846011145191444) (lf 1116985074618466344) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 942183) (lf 1130517865746268182) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 1225023080250834952) (lf 95660598870032) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4228243487) (lf 819750797209681966) (lf 4228243487) (lf 4228243487)) (node (lf 62129453998121) (lf 1130517868967493702) (lf 62129453998121) (lf 62129453998121)) (lf 3506491)) (node (node (lf 29140078338053) (lf 1117009263874179088) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455598217) (lf 7896161336625625464904) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880275) (lf 129751499767816) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 7181017131) (lf 109958679560222) (lf 7181017131) (lf 7181017131)) (node (lf 7986667591) (lf 1130481581190922252) (lf 7986667591) (lf 7986667591)) (node (lf 9372063017957968363702) (lf 134151559610406) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 138549404860446)))) (node (node (node (node (lf 1597573) (lf 92366493474856) (lf 1597573) (lf 1597573)) (node (lf 11611185293) (lf 138546787516446) (lf 11611185293) (lf 11611185293)) (node (lf 8120967253) (lf 1130484879860072462) (lf 8120967253) (lf 8120967253)) (node (lf 136905708437736) (lf 114362497499206) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 13490004101) (lf 116561319559252) (lf 13490004101) (lf 13490004101)) (node (lf 93694038668630720082395158) (lf 810742498443296812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315726437) (lf 137999849816102) (lf 7315726437) (lf 7315726437)) (lf 3440925)) (node (node (lf 117110136283269) (lf 1144006672784883728) (lf 117110136283269) (lf 117110136283269)) (node (lf 1026930679425286276) (lf 1135002771931267118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 1062977065811017832) (lf 16040943819) (lf 16040943819)) (lf 3211609)) (node (node (lf 30239724216359) (lf 810740295393411102) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027415695) (lf 1135023662652325972) (lf 14027415695) (lf 14027415695)) (node (lf 134706483601589) (lf 8560027918612425900046) (lf 134706483601589) (lf 134706483601589)) (lf 95668450738192))) (node (node (node (lf 2483134469) (lf 1135014320024813612) (lf 2483134469) (lf 2483134469)) (node (lf 11745452175) (lf 9150368779262130241576) (lf 11745452175) (lf 11745452175)) (node (lf 2056413) (lf 10403037198) (lf 2056413) (lf 2056413)) (lf 139105000128732)) (node (node (lf 3020005381) (lf 7516979235) (lf 3020005381) (lf 3020005381)) (node (lf 66524279119913) (lf 9150539918246993887276) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906676901) (lf 138001863180344) (lf 15906676901) (lf 15906676901)) (lf 3227943)) (node (node (lf 1237141) (lf 963865983540641808) (lf 1237141) (lf 1237141)) (node (lf 8486466154191170060422) (lf 9371909858729212428340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598572) (lf 1130538762373087342) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309923)) (node (node (lf 8486285992611741450374) (lf 94565516541982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223377) (lf 1135043453861691488) (lf 6510223377) (lf 6510223377)) (node (lf 9298276040562678857908) (lf 129752305074196) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7516741648))) (node (node (node (lf 1006706695) (lf 107214061568046) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 9150485872852442087464) (lf 12148170899) (lf 12148170899)) (node (lf 6510338079) (lf 1130534358286712852) (lf 6510338079) (lf 6510338079)) (lf 3195139)) (node (node (lf 9961448974183116652550) (lf 138551552344176) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056363) (lf 9372080991117006307372) (lf 2056363) (lf 2056363)) (node (lf 15638257863) (lf 1130512371275055172) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 303139) (lf 100063074762768) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 963870382258569270) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 7305658325498614562824) (lf 62129856946281) (lf 62129856946281)) (lf 3506547)) (node (node (lf 92919941079177) (lf 98962489376798) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672183) (lf 129753378816036) (lf 140204444672183) (lf 140204444672183)) (lf 109964249595934))) (node (node (node (lf 13355835527) (lf 100066497658934) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 1144006672785473576) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892581) (lf 1130533258909286422) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 12013707411) (lf 117653515780112) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 900815589428756526) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 1130533262130511942) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 117655261069328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 936859236700815496) (lf 963880278936961096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007157) (lf 8559955859918876213260) (lf 2007157) (lf 2007157)) (lf 3506557)) (node (node (lf 11745468587) (lf 963886874261880862) (lf 11745468587) (lf 11745468587)) (node (lf 135804116164807) (lf 1130494775330652172) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 13153894456) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 139651063988254)))) (node (node (node (node (lf 1597575) (lf 783720904101576748) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 1144052852273938462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1549304248956272724) (lf 85221681070094) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1040507) (lf 134154378182736) (lf 1040507) (lf 1040507))) (node (node (lf 5033287691) (lf 1117009268907638868) (lf 5033287691) (lf 5033287691)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852630117) (lf 1130512369261789222) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 47830836371475) (lf 900814488306286608) (lf 47830836371475) (lf 47830836371475)) (node (lf 12027736550504451858498) (lf 1144009971320356910) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68726792478765) (lf 1130537662458789992) (lf 68726792478765) (lf 68726792478765)) (lf 3391835)) (node (node (lf 88858040197222780681601030) (lf 92365419511838) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730767) (lf 9372081013107238862932) (lf 16040730767) (lf 16040730767)) (node (lf 136905641205973) (lf 9529917454) (lf 136905641205973) (lf 136905641205973)) (lf 100066497314832))) (node (node (node (lf 9463472261) (lf 878301994572759086) (lf 9463472261) (lf 9463472261)) (node (lf 16040452239) (lf 7822230227550390878248) (lf 16040452239) (lf 16040452239)) (node (lf 2056415) (lf 747682760227078164) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118)) (node (node (lf 9463480452) (lf 136347495694371) (lf 9463480452) (lf 9463480452)) (node (lf 1405189058262892584) (lf 963864885774172204) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1892455) (lf 138002668585016) (lf 1892455) (lf 1892455)) (lf 3375401)) (node (node (lf 10067542152) (lf 1135002771930857488) (lf 10067542152) (lf 10067542152)) (node (lf 57729259987013) (lf 1144013269855109172) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929839) (lf 16510050422) (lf 62129856929839) (lf 62129856929839)) (lf 3260777)) (node (node (lf 31338833174565) (lf 810743593928343582) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843385361) (lf 1144052852273938544) (lf 62127843385361) (lf 62127843385361)) (node (lf 69827109511223) (lf 10066788374) (lf 69827109511223) (lf 69827109511223)) (lf 138549404860432))) (node (node (node (lf 1543626759) (lf 1144021519413788718) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 954855487496159272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 16845537300) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 95667109314694) (lf 1135043453861691459) (lf 95667109314694) (lf 95667109314694)) (node (lf 499765) (lf 810743596881182766) (lf 499765) (lf 499765)) (node (lf 16040911015) (lf 1062957274601717828) (lf 16040911015) (lf 16040911015)) (lf 3178809)) (node (node (lf 1351843) (lf 109957605818384) (lf 1351843) (lf 1351843)) (node (lf 7047028745) (lf 1116992771199860790) (lf 7047028745) (lf 7047028745)) (node (lf 13577312605488510992464) (lf 891787497708126216) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619)) (node (node (lf 128104447402121) (lf 1144013269854748702) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470204565) (lf 1130531058946473992) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 1044926379994841126) (lf 140204310421719) (lf 140204310421719)) (lf 117660831105054))) (node (node (node (lf 7305658333200028598407) (lf 1135014320695902262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517749035156) (lf 6641611587432091074604) (lf 99517749035156) (lf 99517749035156)) (node (lf 1876131) (lf 16845553686) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 1220629) (lf 138546786844688) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 954858784957300782) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 1130538759688732742) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)) (node (node (lf 99517145063557) (lf 7516979216) (lf 99517145063557) (lf 99517145063557)) (node (lf 876619) (lf 1117002666804641864) (lf 876619) (lf 876619)) (node (lf 68727597867061) (lf 747674507715854348) (lf 68727597867061) (lf 68727597867061)) (lf 3408255)) (node (node (lf 15772016811) (lf 1135023662652096542) (lf 15772016811) (lf 15772016811)) (node (lf 999917328870719638) (lf 1130512367516958732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440393785) (lf 1099005860212703288) (lf 66528440393785) (lf 66528440393785)) (lf 878297596123529256))))))
set_option maxRecDepth 524288 in
private def p27112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ac2ff81f687570bfc2578045062d0e9e1d3843d075507de0e2828f03ee3b2233bc7690ced1ba63be86e90599141626b85049ef303c47bbc3d30076042a7bac56b0bd93dce25580929ee319d4379870b06411c0601787009edf033c7584e91851a3cca72fc1611cbd0ab62ee82ac87d7058474843e787ce10cc1f54f5780d23d5a7b6c5dd08050c6617f83189ed70c8c06b86790e093da626a85069ecf110c21e83fc9ecb095413f4f6387e20c92345c7690d153d86023811888db11b42338f5f851a06927aec2ff00960c5a7adc2210a893d6626c85069eaf3cbc7918ec982b23b227aac0f102493d4e11d8e8e9ea3121424380289e9f0be414a8f051e663c8e79187089e9b016c0474505895e1412793c05b0e033b1479387009e9713241914f498b9a124a7a3c05d1e5d3d1615082da9e87098415c476b86c6142239ac76b0e6a11d20dcc16103711d763b4875c9e83135c2844f3f8dca022a79ec00502493cee0ac805b1d93133c76440938a2214ca048c0910002024a282c3630a093ce617b803306193ad634a86a08df307fc16d46e59d6a1be2339c6730e4a1b9415e4f3780663c5279ac1dd0a0d3cce0ac84d103493af60ac828d1d7a0242798c7091e46068a797c2f9099a0fbc1924f2d847a3a3a795c04f027d3c1e78386bc9e53131c146860d1dee3acc78e4405880a023a793c7690cde023a792c21305b53c8e39286ba9e4312242aa4f1f8436030278ec49709ed3c6e27b8f1986463c5e755873a9e2b0bdc25283d10619101633a86f30e160c8a190c2f90641100e201843b08093c4e1e484009e2315ac25c84929e1f0f4c1864e3f85fe38fa786c059024a00140474f0b8066023a784c2951ded3c1e379874309e53c1626683f506493c0e772805d0e82023c780c7250ce53a960ab8ea48a7316b412c85389def056477b4eff82b20a3c0e381a51d6613e235bc6b70cf31d7c33c4efd82b207140d18efb9d76023a77cc491090608ec03a81b69def131c03281a49deb0564078828d034a049435c868f8e921a3a779c17f022e0a12778c61f08aa0bcc3218eef9c660542776c45f06520ff272fc07d1cbd3bae21b84310c9916de2eb864a8b63057c024818a8a7316dc23d85b08a6b14e423c85349dd3187405a8e9b0a520834773c7750d931d4436440a587560e8c05280de9dcb131427b4ee3897a064a770c4771dbf11e42aa41758de61d0a01bc157006e08140ba4edd8142037a76dc0a1018117d62b585b28be317c424185f48ecb0b343b2876c9db305840ddc4e303753b5e3c386f1859a1bd43784ed58f021b6e3b386da9da717bc2f682a507fd3b4605080be9d9f050c05f4ecd8e061d663b587589d97058c0fc80289d6301747584ec9851e0692763c01d09253b16268832385f20c8a761c2f900d20c92357c6af0eb71d243ad4ec184aa0b6a75fc16109be124a75ec1a51d771ccc3374eb980d6028a75bc08d0d5b1ab475ac76b0ce13ace399873a9d630be4191808d1d5f1c043b4866e8e271d9c389456f8926189c2b7844c9d5b134c28347658efa1ba2333c6670ec90c7e17c831e9d571da43804a43851e290a754c15702e918b630e862c9d4f1874170862c9d4b099c24e803902ed3a8e24d835309ed1ace0ac8065051a068c0fbc2bb0d661da436f40a383ee028c06f40c78b5218da061c0c30022031a750c3b701d53a7e31284610bd2193274ec6250b9a19322d2c5a50b26124a74dc2e50a5218c271cc5231c713a661ea81468cb318a423185470c9d18e631186370c7215ac25984928caf003432c86569d2f18942e6864d087615d274ac4650c8a1a2634d87268cc712740ba43dd8cc61a221edc3db07ba1132749c66d029d3a4626c81b89d1f058426c81dd036d0906051824101bd3a362e5846909ed39de00480011ced3a2e2d186169d13095415447199cfa1b8232fc65f0e321082328c6250ca11b8e3a486e286370bfc18d4e8785fe057c02880289d0b12d418a4e7f896a0c6a618c007000239fa342c76b0d091d163b48744985f30c4617844c9d0739f439e4e81897a014418b46fd8e4a1bf273fc10b1caa108273ec76b0d5939ee2b585f281ef03dc16d40a78286029a73cc23505b539de24d84f71ca20c3272cc7490e311a7e72c869e9cdb39b434f466d8d3e19b473ac72708c939ce31281bb09be138c3284e7189c606e2737c571092539b63be87269cd7396c2324e698c4a118c2a9864e9ccf058427281ba9ccb126c25085648d0f1d243434e559caa1a12731c6230c7139863b586f89cbf13940dc4e5d8d2a1ca272dc76f0e5139663be876c9caf108437c8e558ed61c5a729c6d50ece1a5a325c6250c95394637c876b0e791d3e3a785609c9f1b543b387728a1b11dc2f7450b8a1611dc2864e4d8cd61dda3bdc4db0bdd1d3e3bd877d0e9519a6334874e9c830b8c7204e4985be3922725c16302ca0b6a317c61d0c5d392630e857f0c5d391e334867f01d51a563b886949c8b0c0c182844c8f431e8c3d080289c6f38dc2b24e438a4a0832720c5250c6138fe25c83189c7b1aac399c7690d65195632a873308e91b463a886d08d9b1df43664e3b87920f9271cc5610c6238de3a6876f8ee21dba71ac77d0d3d38ce3c286a78e5e1a9a34dc77d0ef519ae335869a9c6302c40a48e2f81d638b634a87710cf938ae05d80b31251) (q (ReplayFast.packedGroup 6 0x89e24e8031098e015c338866f1cfa1ccc33181771fd23e3c12982dd0446089c37486c70419404e0279012a06b00bc1aa8ffca06701240c75027897a409a818c00f032140be2b6825e9f93013425d827d032111ce25e80510635035604586710cde3aac33b8323064203542398fc8a05b08ec1274f8d805a015c7c6502b81660242814c3611d01409e028831882eb00b426080e70ab605d4046502584523fa27aec3611eb9408e257836d1eb938fe0278e3ea04312bc809501f84d2129c0bb501d84ce28f280dc34106453ac62648eb0a0330db42844eb1805a039c7585017822a0a0a38cc71905753f167e2866e8ed712bc3b54e438442390a80ac4cb00b60394114808d1d76068a809c363062d404627281b6a01f015c7a3900d9d5e022a805c03b04ce05da804c065051a3e3a803c4bb03213a0e01e833f02ee3a0c772500584aa0aaa801c1151c75400609580fc9fff12c40c74ffd87a60c3215fc719057d3fee1f8834306493fe625e81909daf3b5c3204ff7808a0dbc04d4ff5897a063a7f9c217031d3fc67b183f10cbf197c3834f9581e2027401a82f91f2a3d8a7bcc03b05ee03c47748f789fdf01c41b5809a9fdb01141b8809a9fd708ec06f40c18142085c0604fe9898e07240d14fe780b607247c44efd92f22604204896e8487090c77e4f6380ce3d8a7f2c1ff09253f8e72884f89fc30fcc2e54fdf8882112c1d24f1b898a126c78d4fdd9ca213c27edc60d09e13f662d183e09faf134c25585069fab0fc47aa4fd3895a135430885069f9f3cbc1f78fce9fa3125c2ae84f09f9f1c1c72c84229ebf01947af4fcd8dda1a4a7d1c49b1f453f2e7e384f89f93047c32b4fc78e763f167558ec49f87125c2ae84f49f83126c30681a49f7f126430484f69f7b12941864fa59f4a035a7ddc03b1e293ee60ed809a9f6f0a347a74fb587a63e2a7d4c1df1f513dd626a86111ee93e9633c865a89f7076c0378efe89f313ec23384f89c7f0f7c71f49e19336278415a89f09f332de40918b4c9ce7180c7394ed380e23b4a644cc87191211324e8c9d1056a0ac44ed49d193d20adc4e84f8b9ef6126c01d873d1cc20c327bdc49b09e93d3e7628f239e463cca7a5c61b0ad6186279acf031d893cc625a83169e5300d432b4f118876110c1d24f05850e17da35bc0d70d6e068a781c70b0d7a068a77fc23d1dfb137c0db4e9b88623a6a774c68700190cde27283369da7135c19b4ebd8c1a3e5a74dc43507493a462718ed29ce7131c77f4e4380b63bf2720c34b1e0538e60e28ebc9c63187471c477d85c638c23b8c4c71f311da62648f3083ef016c0fb4767838e3ca23b0c2e51dd11d7e0b08e728eaf0b947214755868e3e2a3a8c4d31ef91d2602d8f7a88db0194236473989563cd239bc2ff1e211cbe0348f4e8e5b0be4782472580d23a42331c1570cc51c8e30e8e9a818f188c063417982ae05e20b9c15702e505de0ab8176834f05640d3419f82b2067a192c2f90649068e0ac81a2834305640d046418c3e1902323c61f0c8d190e30f86428c7f187c31f47218c3a3902193c2f9064d18c630e86308c8b187c32246f586a63e92354c6f50d511a7637a869c8d031bd434046eb8e5e1baa388c72f0e591bce39787108cbb1bcc32e46658de61992373c6f30dcd19d637986748cc31c9433047098e4a1c22348c7250d211c3e3a8870e8cff1d4433f471d8ece1c7236ac7670da91b163b886c48d831dc4360470d8ee21c32376c77d0dd903ce3be80f28daf1df436b471f8e921d82341c75f0d05194e3b486528ad31d5c2b4471d8eaa15a223ac73908e91bbe39b8474885f1c8c21746ed8e3a10ba375c721085d1b1638f842e859b1bbc16646c38dda0b32360c6eb059907d636181f48d071b040fa465d8d8a07d2079c68301e5003632e800c8cb7196c00646538ca60032330c66100191996332800c9e8f018c7a54f3380d23cca771c3491e8d128e0af8ee2806f128c01b4ec580d23b12752c1cd1d493a1617f8e849cff0bfc73f424180ea090207ec14101f915d631385748c9b1894326464f8c4a193a0dbc161036d06d60b081b48327057c0c9419182be06420c6c15f0319063e0af818e836705840d945198c52146231bc6230c6d18d63118634866f0c0419b425f82ca097a0c5c15f031518ee311863a9f670b9c317431785fe0c5a18ac2ff062939c603c8e709f0b118c7c24f7f89c23dfa7a9c0751ea5399e03e8e669d030bfc7404fb1859e0aa27d7c029090a06da7cdc3c907f93e5e1a98f9a834b131c0ac8f9703493eb613d82da9f5701bc0b081db047606da7d4c06f01353e9e2ab84f09e1f0d4c7874fa580763c3a7d1c4c31f2e3c227d0c4b51eb91af637986bc9ebf071c7af4f9f88660ff2759ceb309e93e7626d851109253e6e01d8ea31ca23c3a7ccc1c70c063b247cbceb309ed39c60b082a51ce13e5632b87029f27110c2034f918442035a787c2f709363c3a7b1c2f91ec51d8e2618762861b0bdc1864f8f82b206927afc159098e3d7a798c1591e9608a47984f8d81c202320ddc07902c20a940dd4e8d898a0c8a3b1c7430ec63a327c5c4990c0e3b927c4c02f011d3e1e06d80289e33131478c41758cea05d427a4f858aa619427c1c6e5011d3e0635e84750de61ce27bfc30100f60fec19b4ef580ca3bd274ac4551d293df60f385089ef7) (ReplayFast.packedGroup 6 0x329c0e08cf5075e1dac0358be102ea3234018807321e631d23b5c44b0882050c06f823f07451ade06a8c0700960bfc0618175191a05040a1807701be00a47a8823f0476091c6938ca70ed6345c0e1855b102905d606a8c07042e01240a180c481ab0ebc06a8c2b02ea1adc65381d51f191ade0ba86b717c2039c06a8c2b075e05040a18e391d0e442a71cc05b032a01dc0398e3882eb1adc5f0802d01ce03545e08c8d1d76345c1ae81cf093a404c653805b02ea3fa4046501381aa30ac7f5c14300ea3faa7c6c23b00ea3bfc87d4ebb81aa30ac75d8f53194d3aee646838719be3e3416a80a9043e1adc5f081c11d753e3635b8ef786b62f8275dc6b717c2016c01680e7011a19bc75590e506c63b1467a4e118382023235bc0d518560ebc225844121fe08fc35b83a281ab03545f080c9075e112c22083a50d6f442c038804521ce0d9423f831681ab03241d7844b08820ea466286b7005a038c04e814106b603540de81d503ba3e346468d170ce2127473e8177070e407c752826119be34ac628804f07be046206ac23d00ae3bfc758807919ea31d417c80d48d6f329c882835b1f1a3aec04e80e300ae329c35b8d27221231d40ac802d1f1a19c43378e7d1d563b1467a84dd221a3e3c77b84711a2e195c0788c51198a384464681e30ed6442a708c387203e337c7089012a21b0a346625109994e015c883835b1f1a19bc7558ec519ea44343998f8f050e4422886c4c7099e345c6978f7f06c6442e1c38cdea21319bc755805702823b1467a807b026a0fec7138ec919891ade11484cb0d6d441e6539105838a3312881c45d02a5440665381c91a2d43fe0a1806b01bd43f624b81c909e943ee22584411d620e8a87cc2e70c613ac603e9010868b0d147584e39994e31d467a8cc51a0e13441a28e389dd33ba40854ebf8a220b442558fd71d7e174415550f78956142287ac5d507f943ce1f88eae9deb134477a49e393c6033c57550f188fa11fc01450ef896a01141b78316a1db0c042208439088e04f409d83e318860ffc6338cb519720f4c875c3f1112943a618083a2a1cf05040a182ff008a00a2872c0bb123d416622e9058a1830b446dd90c1009a0a0a71ece3d03452fce018802d17e542c602690b0a1c71eac20487a6a1c302ec48c4f6b80c63daa86fc05d0649437613e8118a1b7144475f50d9898a3a8a86bc2ff06020de286ac5110c9d434e02e90d18396023a867c1c5011d433625585329ea305040a18f50a01b403477150cb890214da864c0b31215431e1f78eaea18b0e6c61550c380b202225eacbd500a201145e54bd597aa010c64250c18282050c0c7815f08fa00a2063c44f018d197e1f7865f1e5d42fe05d8148a17b105420b8962a17725b485cc417130d42de182830107fd42d625a84b307c1145e31485170899045e08b85a307cd42ce22a861f0d8942c613e90a2a15f16542d38492a09f0bb482750ada1521cc672e8464887b1a04398420f888610f4200420b841e0b0c10550ab8d3638d4179909102a614ec06483ac9f27117c7c983ac9de30f2422f83291dda0ffc2dc811b1de142a617180b10291429e1a8834f1ad942967068d6706ba383a29cc53904fd428e25d8192a1431754230864c9f0b17547c2509f8b720aa2849c5e9212542062bf82e50a4a18b43b987750daa1b24840509d89c606d23b0c1ed0ec103f61e680fca13701d40d9509983da149c05d820ca12f3dfc19b82a8a12b150c848509382620aaa848c2f308ba1912138c6d504e1423e230864e814f0e0c053508d896e063a82fc0ff20bd422e171904d0b0a1a743bc907a9e43120c79050898dd21b1c10446d38da608c2843c4630c9d421625b818ca107175c32646d38d4e1b4a840c16904120b2c138507f8a8619020a5c6cb0cd6052a827c455209d41f60f6820ca0f714a431645c18b0a170219ac335074d41e62ce8636a0ef06b415350758cc21bba2dec4590b7941ce2bb8fb2a0e313b46fe506f8772158282dc7790af937f61438197056a377c8348dfc8e9f0b842c2862e8e9b1d3c2b0842920b61d32718c5431c6141b62a18644a0a309541414ed588ba4142379c6f30719393e76a864287cb04541f245c185c2393c317415585d6116c09185c102aa0a6c835c6db0d4541a626f81b4a0cf1cd438150558b7e190c82a860e8b7b16f432150658cd2158a831c3c907fd41861988492a0bf15dc141505d832e0a6236ec2330da21b723a7c74f0c89416e38683908d87094c0cb86c30da208b282cc2f30c8638cc0a9465d8cba11d2727ce4f04e5415e21483908afb15f47d950558cce1e02829c5c90c854146176904f8b7e190a826c2dd017604240a5504b89b206d2379c6f30eed412625d818ca08f01340c54ea1823616e41554dbb896206326abc0b5019e054c7508d4f8cfe1a926a6cdbb1a9e01a40338d4c9a9f36ec6ab80651a9d36ee02c805b00ba36ea757c05b069213440478eaf0649395e1e9803b1cae0c32822c4b12087010c0c74ed386d63b4a820d01f04d21c62708c4ad095e384207cc0f9005140fe26881a2a0773b042d94fe9893a00c4338866f1cfa1ccc33181771fd20b740f684c700b63fa481d8f8ea07b1b3c118503b84a60ba411890398da21b0a7c1c0331f063c52372c02f1f121b947874fbd87ae3ef2121c075048540de263860d1d45))) (q (q (ReplayFast.packedGroup 6 0x32d41e9833d16dd02ae0de804507ba02ac6338c43196a325403283d3012e1adc87b850b197213542fc833d0cbe333a1eec4ab09b2025c28440ab888e10e402283e3007e0b44021827f010206f42258441054e02ac6308c3d19022f541e9828d012e1adc5a3833d191102ae223843907c6055c0df8c63187e32645fa826707a62c9c4a289d5024202ac7bc4179902a010c0bc83dd1982322c0df8ca287bb0f740e681c719010f7664181c3192905e601f8043008a00ac0de817907ba319c621800f09f633242608045196a00ac78783530dee3aac3458f631972404472f876b04760a1c1f68c1f00be3d521eec00f008602040de81cd18c230f45ea849b0c1a0d4c72b83ed07e21dac643417985a209fc6388c4d1982322c60180f104ce336c2548c4d0872111c1f18f7707a60f744a286b1016205e240ac1bd028210e41688447028620546268cc10dca09fc64581bf04ce328c0b0806f21ce00a466d83e307a6218a420c375013520560de814102861b9440a81cd038632540b0806f21ce43b40144815889605042208439088e050c6308c3d1906071c640816100de439c01483e3190a0c0485b83d321d632223b5c4fb08961104808833704760da41d446e58086091a35bc4ab1e81198e0a0814321e110160a081430916123401442478432423206ac0d51a0e091c35b8c8d0cc62f841b98d17080a07346624405848e0354683866317c20da467a83731a2e101466f86b7191a12a419c86e51cc21cf44208ee48dcb091c06a8d070cc62f841b48cf506e6345c2028cdf0d6e3234254803d067205041868ffd079e3144020811904c233143068e828cc7198c67a840519be1adc646803d048e0ce437290d319891b9612380810cc610141bc8cf519be1adc64684a9007a0ce421c86710cde39847558f37061a3b8c69583cf1a5e12b42b586111cc616b2331c40519be1adc646803d048e0ce406a8d0706ce345c0e7876b011e1b9462886b7191a0354683824706ce345c0e7840519be12a401e8339028219c47308e7d061a05dc33183cf04c23d8405d8c068ed703543b58d068dcb1adc64680d51a0e091c1b38d17039e101466f83390dca1dae02b90c48d6f101466f82470672035468386b7001e00ac021804d17c2314440a8cf506ce345c37a876b0dfe19d47f3808b0122329c02b81bd202208ec615476b8d6e010c5f0800f0092301c2028cdf01c21dac61548158d6e010c5f0805d063a01346288049180e00ac2028cdf048e0ce421c844707a60de41f181e3102a2f0404580e118563d4c8834bc18d6e091c021831d080a0de40f184b119be013462883d317c2017401583390ce219bc7308eab1f7a3b8c6958d2f17823da240ac6b70092432460346b7880a337c123833901aa341c35b8d1706e60d9c5f08cf50066017440a8d271f9206f40ec8e39011d349e06a8d07048e1adc68b837317c20d9c67a805d0672314469381bd03b23e2471ccfc5194d349e12383390d6e345c06a8d0706ce33d41b98be100ba2054628840519be0f4c5e084b1198a31d47b48d2e98eb181432f4bc18bf2184432f8e26902b1adc68b824701aa341c1b38cf506e62f8419c840519be34ac79b86f71d563b8c69786ff0cea1bec72c83d100ba00cc662860b219e023c2108ca7037a0fc45e046b782be101466f824701aa341c0a084410872111c0a186b717c20da467a88151a560f841e88d27012a04e40148c75216e43aa693c0d51a0e091c35b8be1102a34ac303840519be0da467a84c50936057c19c814105a2050c628803b1ffa3e5c37b81bd1d563d8c63a806d005211f41418190902b091c06a8d070d6e2f841b48cf5098a101466f849b06723314306881518a23e5c72b81bd038e0fbc1f88ca71a5e2f067388c74902b02647e446b7880a337c24d84e902be091c19c8141028600cc35b8cf5060238f4014910100aa1b94628808f0ce239841868f37079e437469546b7880a02042748247063a0de2202c6b701aa341c123836f17c20db468b881501aa341c123836f17c200b41b08cf500ba0db468b84c506721012420c60d19891ade35b8c06902b074466247d58962078c284476b81aa341c0a1839f01be0e6c693823b19ea1304653833f00d21dac0e481c317c2010c64647a18162207a3b5c14301be088411d83231e06329a35bc04b1d9d141602e86f71d56406a123c0d50786341a113c44b08823d4c79683ac82eb00fc04d40d5889611041d786b7074a089c3b580d5180e012c0ba83650286050417f8071005211fc1d786b70882112c1d4875106b2345a113c14302820354603876b00960bfc0ba807100520d9435b8c2b0faa030c3d0809b019e091c420417581aa301c3b5804b05fe1adc6158175191a2f045f0803101ca015c71c88151c7a329c6628ef7011a19c433782271cfa1ccc68b901f1d92141469586111a5d38f60a0814302c201f40144e398d6e110422583af074920560de86b702ea32341d7844b08820704653807d10291dae1d7844b19be1adc6158175191a0354603844101863b3c100800f007e2f84072835100ae1dac0de81c1194e205677f83a88ed712a401e8eb71d511ade0ba8c8d01aa301c0a180c304021dac03b86b701be337c110823f047600f42548ecf1a4e329c01f84cb17c2070402d8e3d1d511dae0ba8c8d075e1dac0358be100ea) (ReplayFast.packedGroup 6 0x82629281ed0411431636882329ffb3ff458950c3827a0a12860c2db04fe060c76550b7830a16841424e479c8e1a92846d0a9136942068548a88a0f742a4550506d933e3c3c5324f8785de054a06ec0dd1f0d417e13f857701fe0b9c81f8146a0af08ac165829ca0ab0e841cf83749e373c6c61550539bd237141468dfa9e1f033c1778f0ea08b30bc81fce4d1f6540de3648698a05b1b3c812c695028d406e64386a0a03301e40db50138b5a0a0a808c5d70c31403e1428c9d07cd403628c8492a017046c09f4ffd819e28327fdd0a9158d3fd67438a889fe709546434fe988c619327f3cbb11d0e2b227cacaa1157a3e544da4fe5859e0b547c64fdd826e0a0a2bac2590ae93f0612c8fbd85020a0c026818e9f7320a441684929f5322e445e84929d2f09642c88e969e37168478d4fa7870214627d0c22b052605327cec2e50a5218c43bb866b217d3c7e2f38f1e9f2b048c0a84f91859e095c122807700513e367258fe505b53de60248ffe9ed3096416d4f61819e054a7a4cb15019e283a7a0c2db1c9607ec2494f3f860643a279ac0a901dd3cc603781b29e5b0b2c116454f8a9e124a78fc5e109253c6e30d861509fe30aa787c45b02a53c0e0248ff29def1a546174ee982463b9622d81509c6f148c1dc8e371d7d3b1e3b78ebf8a4618c275dc11507cd3ade3bb866b185d3ace34a90a89d2b42a434e87790e453a1e3908e4d21513a0e8548acc9cd7124c2ed81af055115e62bc87349c7b03fc0a345db8ba2176c2494e398aee18b26abc45f0751353e19484029a6b0bbc6ab4d2f85da415219dc33b1e3134ae02880bc9a4f187c74a4c0b867e302a601c35f1805346e26390fc9a2f016c8674d078692434a5eec35317b933e619f8f1a99eb0bc48364bf589822fd22fdc4990bf52f562538bd499e300bc8614ce3856e420266fc1c7206d336e1af8fe6999f12bc80c4cc980ce3fea662c05b204900ee01d8ffc8c43012c78f45698c4215a238ec6210e3907d60ad81f48d07056c3414cbd85c642fa644c45d1911320e1768c8299730b9c0a445d388c6174a10ec1dd043932d6034903e994f0d5479b4ca385ca41ea39cc4d90e711cb6033872c993b01447fa4c9983ca41121d5c37107550cde03e8336894701442514c8f8c9e3e743264c8d85e638d434d845d191205442dc811b0801322e1da846499130bcc3214c8785ce1a543b7814720be3eca642c1150b520a0a641c45920a5320622e8e350d360544148864298e3054c6a780ec98cf027401a8ee898c71a2432143e58b460f92630c59d0c69174e2a685d30ca131561dc80ea98a312c410f4c4d816630fe075867b0cfa38d4386905702a530f62a384928cdb19b40a94c2f81660522615c5d31e91309e0378fb8983f010c0f08246981700cc24d84c5011e3904338866f1cc23aac186840d21bd301e018849d1c81300e24d8f370c0e3f725fac4971f4d2fce27181b897c30dac1d54bdd838e3f02168c2d10926141c2c882828bf7130c2fd84f697ab09b40bb4bd19d66068a421c8430aa6223a5e6c28d03492f2e2cd8636978301cc09a4b6f80d60e924eac06913a91da603487688ffb05040a187fd0ffe00a20ecc1d902f12c9e00f8ec693ab134479a44a98952402a40ac5e9080d0f761b08f30831b39ac3184179809205e206ac0d507ba20540c6886381561daa0c6c815037a091c0268863095608640c68945890214ca0c6c4ab04320634283859d0a6920560de844b08823fac10e8bcb128a2d1c40a4945837a2f2c59384ab09b2141c4a2861113aa091c10c800f2181205659381bd179633e410e881508963fac21c8441088e30bc19c894516de2fcc5e04bcb89b23bfc11e801f00f23afc0da4bc180ae302c69a80e120192dbe10e83391fd6112c2208439088e091c0268873001e3cb46178cf91a6a31546718cc900ae0f4c63a4b27888214ec0de821d1fd6112c5938b4786ce0ea2593cfeb0896110429d83ac93ab323c0e58cc8928b02ac5f54891809a091a439c051048d218e05581bd05a21dac14182191b750f761ee80d4902b086c06143dd8156218c113c3dd044e20521eecbd107ba2f72431c0ab0dca06f41238219009a0124007802b00a23bfc8168beb01561b940de886310e6015c4488c0319b60d5404e80e10116403c3378cf10cee3e44758489180ae0d7c0e88c4317f232d437a80e11e7d1b963728bdd179a071c5e848739992074468d4863984e074460f476b90c62f2c5e681bf17a11b96372876a90c7218c0e581c51901218e64a81c11905205666081cf1905089e0e882268ed733040e48c948dcb07440e28ca287bb07340e88bca844f2f740e58c8a843b136487b4179896e08740c740ab827604f40bc80ab037a0f74431837106d61b9403782268dcb110422383ff037a0b4415388150ed60a340df86e507e2025443946e58896110421c84470dca3222439c141028621cc43a80288ed7111c21c83e30282050c61f8c9d0ed63262431c1bd015612ac2258441013601ac03887518ea20eb240ac1bd18c606fc3728c6087bb20547d483dd192920566218c670282110421c844702860dc41b583e3196a0ffc65c876b87a60fc444a8891012a00a21eecc6700ca05646218441088e026c0358071183e0ffc65c83f109a20f748778fa1197a2fe41a18f9487bb310c21c844707c6)) (q (ReplayFast.packedGroup 6 0x3d448608f7519a936f612a82a90b72459c6de89c716320bcc22e91689b7b095415485dd21ba459c2dc82a7027604dc141827f0c22057c37290e722ee176a1cbc19904aa0a9c08d824d05a228cc886899f05de406c0a6428b832e378a0ccc39703320b441458b5d1bde2d7a145cdbd05162c4c58a8def89da0b9c71b48c18a0e3ab426a864a917f118c20f428b832e0ba430e8de3056a3d2445f88c11762283c6cd82e708c6193c20f853b073e0e8408d812302420474145823320a6379c36783bf06421a543608703028e32e40f88f289b7b30f45898b19162a271c17985bf08ba0ad427691691c12380412c8cb189aa17ba61ed18305d2378c15a8bb1141e38cc5dc49ed85ce051c34e905a915301ac04d801101bd107e175814d0d4a1a8c36886db0466415c29d912c872f0b4412690ea852745f45764199849a0b448c281991d2e428420f90a11d2e0e5c14990a11d2e0ba461e89ed019e048c45488ab05ce118c2e9864f216e14ec65849eda1423a5c3f087e31406118c2e9864d08f242dc78d811513da102c4fc4cb1846603fc8164c3d85d230f4067814d0d4a1a8c36886db0466415c29d85b90c9530f61748e970fc21f8c23185d30c9a16e476b441f909a21445768b09138e0bac091845b05ce30f40a84397a1423a5c0cb829390f221dc4f28b571e1e0b9c61e4277997238b4074419984ee0fb413083971962212c4278aed1632271c17982e7033236f46f18291190237c43498e3d083d066617382f3033236b414a828d0526047482c82990d261db465c8fb3028e0f546334dad88ba0bcc6df8151051e1a9c3c28c88996345f48c18dbd1966378c65882911be2107c09e917322dd107e6588cb30bf209846d6916d01e2085c1088d8105b600d413c8def07aa042c72a841e872f09dc08d813b025e04dc85b839723062c644e382f308ba054435086a70ede1e14839910b19110e5e6598cb11ab645bc7258217042208646c082db01c2039c12c82791b3637a430a80df073e0e5c2ec8025201909de8c3918122fa460c6de8de319620a446f8918922de3dd413b813ea31332c4659813d22da084416d825904f217dc26a861aa30f04ec8c34c1b983a306c16d5187a302460c6ad8cb322de32c410b82111b020b6c07082571782366a8c2c2d1049a204440682e722f23a5c8509119187b1a8434a814701fe42dc2e9c4630ba630f43275183832e45f28c0caed16122c644e3917f88b60bcc64181231ddd45f65ae89e516c645ee1778e32a2f328cc5368a49133e29cc1748e329eeb45e416d8211050245bc7ba81c7038a35b28bccbed038a32ca8bbc8cf11560bc422c9168a2eb11ec28350eb85ce30bc72690eaa2e708448b8c27705b53b5e17390b721ba03fc1288147053a1b5c349422385d20a3c1118ed6991f15ac647516f9bc6356c0e58dc6a2db378c6e38285039a18446f5516ba1ba176a8b4c643190e1dfa8b3c2550bae0aa28b2c53b0c9d455e2749156a2bb136c79085eea1db16e432350c5819e3d842a190c50d49055606782eb02aa2edc87686a50da208cc88ac53b210d43b60678f0f02a62e9422890ec8dbb118c36e415585d60ad40aa8ba508c21b76326864f0b7214ec36e905c85a3457412a8a11049a092458b8bb305de38cc5dd82d10bae16dc15582a900f23bfa168c2d1176d430616d90c102223b2a168ca1104922c5c1778bb31c662eec88a80cf22ba09541268e9f174a3c3c35286d105a20654202c233045614ec0f5864f08820b6a168ca71176613b412a88cb118e0aa415385e7026e04a4096827f218206140c18d23080a0b428b1c073014545867198bb2a2bb28445b082eb049a092458b8bb31c662eec5088b17019e44445b08a71224e0ad45db915d22bf41a484e864aa2bb284458b80cf1196231c6cd84630c9a193c1cf85471bd23c6c1df8b7ca2b701bc0dc513ba2763592719c5431ec238cc848515987a237da8abc51b0ac9455622c8cf4a2a70b3c13f5151871218c28a7cf1107fd453684e8e67036601e4201514b9aa6070c6b65111a2222d828a4c5e90ca1443e537910f1491451e0ea82448da7150c3695145962a3d8450742998dae1a6c6449145053141fe2df907ea28b271c0cb899ea287168c80751418b4644fe08a8284a27b03846b2513b9e62378a89ccf730c353bae2eb8eeb0c6d435614284b721aa14ca89bc5a103020a1289ac54d09250cd62a8802901ba0cd27cacabd08b63e52899c27f05b6059c0f5820683ff07fc7d34c3f877230fa898c2c3045544be29d8232a25b16e4328512b89c20eb2894c32906ed449e6cf909b1bc510ae71a80cf1f4210ac0a951258d423c3a891cb1317422834890cf0f223f3ad4617511d87721df288dcb15141e3c3c5d15119a0da28ca722ce450c71445e2dc829896a32bfc0cb8b508a7f07cc29f8230a22b18943118bbaa22739a45dd511194e2065c58b510f9daa267a886ca33019e267a885c5b90c29442688289b4a20f3a1c5da51059d0e2832880c5030c3543fe7438b5ca1fb0ca41d3432f825e0cbc20150fb874e397c12250f79dde3222750cc891d420542878c20702ce0a12876c5d50c9943ae75f8a6ca1d32924640899e9feb3fd458950e78c5207ec16d50dd830a16841404fa19c6a1b347d086e89ec311747b050d380d6026a867c5d71fd1432650687571369) (ReplayFast.packedGroup 6 0x3fea426d12f109a283c509908d141a2794349869b174521360f682e30ee638d42158f6116c520b6414859d109a21444168c3d987a421a416d0a90d261a6c71a8b15138e2c6422e82f302a2046c64485b90b7e40145764829825220b441489b51512033c1778ac722f62b346b981530d421a9434a86d108c6193c29d8231058630ba6b9c4511ae51c7627185ee884f15dc094905b084e07b438e8a1121ee423481b90c88e3b04a42bb905b03da4584177871d05c61dcc71a842b1e1e2d845d28fa184aa424a3b9c2e322d91c762bb903e8a7f0b9430e82ef019e07b405890a90d261a647d086c90eae2d72213d16102522b2c4da842704aa424c8924427825226d417780cf05ce18745638827105615dc5508fb30eda1dcc3bb8e350d9a3e843358f95029a054c29f82cb03e2051c65c8461024203c421380af0cca209c41585770c9e193429d85470a9a16e42b582331f721c740ce849508e94586094912f22c245ce8b5912f221207b405890a90d261a6471a86c91ec21d5c5da512582522b2c55e8c87224945b63498c2ea08b2b2c1739044a2c32eec8b08a10a2d72b344da917b158d40fe81f90a8a2d31db4839514ba06e081a89ed0ff154144d634e8d46a21344245085131816209da897c2ef05e2284a896c19722dd44ae0588acaa23302c456650f7816226d2876c43107c54376222843707c54206058907f8d321b24105507785e238d47b0505b962e2a24840869d0ef2328a80dcec51bf11d361dc82f10a861d3261ec5471879395671680ee9b7b3b740078ed09a47397c1d6460f87aa183a64ac32907fd31361758c70825b04b483b4129849a04a25d1c2e920fd04a61248128919b2ee415a8b6291731674630851b0abe0e44274842921da184a43bd12b0bd91b760598d88883f137c2aa4129825223345fc841f10222034519910d133e29b41778c4c883f04a44668bf9083e21dc3f087e30dba279243bc8cd02522fe420f8e5511822e8c31182ef019e21dc12a8e9f117222f427680b31a4522f682d911a917322e445e86dc90ef04a45fc887910ee2d74626c3b9189a146c31a8e630b2a10c4327865922692e8e426885115da1b76231864f0c9a151c78f441f825223345fc841f0fc21f8c4e38a0d222a43744609071141d107e143915f02522fe431182eb083e23046de80cf032e2e8c5d88c95056a094436e4ba3832e2e8c15a84ed1bbd2e8e06782eb117e0ee4059812301d62e8c33d84610d9a44bc3274c9597620ad40598d7f192a3c926dec84d10a22c4c58a82b509da02cc6c2821b08c618d46b9c6590c9e30f62a690ae97f3169c2968634883f04a42ce90a121ee18dc0b2843121ba214445580cf032e048c20f48cfa1ce1552466c8cd146644344cf8a7314da02cc17790532205233661e81290c4639544668a0f141a279405984ed04aa348c6de85071eb2135415448cd825230f46b982ef019e39545fc88cd16c6233c5da8255077202cc62680eb0a3619ec31a8e631c6a10e40a68f0f21ce046c5d390af0bd60aaa5fcc0cf05de3d8435086a50d2a19fc368829304aa04a40638623016630bc0a280e9058603fc115827f050607140c28211042e16545fc903a9cab43dc0b2825510f243726b9c1290c4621344288b1915da2c4c86e825501662c5427690c11a46136472a4d239b1e348c7924c3d9ae61f8c3f0812921ba284c4e38a0d0a86267c1438a0f056a38148348c3c9ae70a1c8bc8287223205840da909b0366121426c8019001e04a480d90dd017e2c645da8bb90166033c2768d72a233406c58c8129119e233414390dd187943de2ce8c6104320a0280dc2eb2036033c7b081970d421a9434a86d1226230ba80dc45d025221344288b130166437480d84ed056a34bc6c48577043618d286ec59d18c214b429582190502096430d849309aa1852860c45d05e609541548e8f0b72046c87b505b8166414e1dc8e46a05b13548ba85eea0370bac5d88b15032e4312806c3b918993dd60598144968f2d1c1d64bf39cbe04fc201806f17e53d463bc862e9e530b9c0a346839d2e1a822bac3cb0b9e16442ba465b8d06196a78dc2e7185d3bbe179845d1daf3bbc8484e9785ce3bda094c24902513a3e12a82a69a9340fc65c4d478ef218b26a2c69b19051016218843507590a2622483ac84470a2411142d18652066622f83a28307452c6ad4129849a04a40b082d104aa10140c182ab09c606dc00f807500de06625f5cd451a8e07346a4419984aa06645f58e558a0e36f60c284ad05012fae0cc82551caa18448738281042e089e5f58c368333095411390e71caa36f40cc82db1ffa3d2410884ed1ada38040e58dd49cab09548b54227844e085c0cc8beb97d603846094183849a04a4168840504aa01e474781b70276060a6f7ccd51a4a07346494183826e09fc0c182111ea20b6c6deccd51a4a07445f64d4b89c601d40db440584aa06545198a6d221a267c177917b14e6189474f91190d4a1b4420242d1849a04a475881b520d2427479881b32136136403c82d10c960e5e1cb8f9323010e5e0cc917d1ffa033c5098f930a86280c2e48e2885a3192c8bc41999a9636940e88d9e825309341688199072e36f409446e5a27a3622094c255054e0aa40968129026204ec09b828304fe15ac0c28183042237bc31288c10dca0b6a6f7c5ed090a)))) (q (q (ReplayFast.packedGroup 6 0x74c2d38595013e1d6c0ff84230192036c11d80eb075e0e8c79f8f91215e014c19583148eb744143f1870d10f11d4e33d867d0d2a423483d870d85e632022a8c13d1189152e01f8c26866b0bcc88142d582521a0406180b30d7e074c17190a90d3219fc36482d50c6a22e46a142d583a6169c2ca80b301d2032407783af013e188c2a582cf05aa058c0fe823922660e9c088810d06020cd47c6454b83a6169c2ca80b3013e03bc07483af019243ec2a8854b016a3ea235fcaa1144e2b2415a8d888d0304a404f81d30b3a318431b86bf086210d416782550d021c345098acd176a2d8c17588c71ee91c3609481d30b3a02cc06186bf04aa0b3c630851b018e17e4315826111921c346c380f302ce00c42538285022239fc6c183551e2a0f4437d875b0b1503ce079820a8e1b074c094859d0d7e0b3c12a80b3119204a40e9859d0c6e02cc35f825704aa0b3c0b284350862318428d809f0ea61b24105816703960a14408811101ba1c32464c1d30b3a18dc21a843118c2146c094809f136a2b1c1798c3f118f0324386d13908451a0609486810e1922e609e8c1f05091c365668bb5215238b405a46818252074c2ce863701661a0421a843118c21c343a9c69921511c3633f80ef01d20ebc064913907511a060e9859d0c6e10d42188c610a3604a404f89b5158e0bcc1dc8c3f01de032433d867d0d02108c34d870d0ea614ec45c48c5a296010c13f48bb9d0e29b23a5c0790489108e691824483a7108c5088423013e444c094842315960b8c04f824b03a6232c463825521821b2c11d86931c7a09fc355914b00861d2c02482268ee714946984757838e356a3a5c2550df206bc11a8f690925108e04f824b03a604a488484231cd204a47f3825507d644946b94423813e095409486bf084615dc12a812907d61b2c3b68fb28d7f3ef414084b10c35108e8b3823d0b6d02d61dc80b501dd074e0e9809f0252092c21186bf0a6b2b2c89585348daf12c425682848d7f027c73486be8847027c09485f90dae23144648acb16c229c450890a90106021404382eb0d2639a471a8bbb2206117421146d7813e39a409491090e9643fc172812905d61dcc88c8e8314e62ed434986990d3a149436b86c90ef21d5c1058e390596072c0e091170c291dce0948e870ee522de2dc8d4e8ee7117417685f9116e22ec5368ffb0106021404386931c6a440c211c1510196047409186570e2e108a3a5c129136a2a845668a27010e45d455541d3813e39a40e9809f049604a435f8b6114e22edc5088bbb17660ad4276845d1aca34bc700813d0aee326414246bf8252098489e91091fce0fac17585bf08ba3b5482c877f0f0a1a6c06686950ede1a9c0a8811d0ee620ac41382e7028e32e42be8c6683a7027c734812903a62b2c5b0912b14222eec5d990a905d6117434986991c6a19fc881815101de032408d8123075e0efc5d28b7d09df0ca48a741d38252074c1f5d1071599074e094809f227a4424175824b08ba3f3c0e987731c6a1a6c6408151191235942dc82950c32378c03783ea83a71174094913d05d6289c5638aab09de0efc62680c903a638d434d8c811f2a05446448d6502360a5409e8bf31bc5074e173809f0d261afc3a5876d1c7a158c8398283050a14ec1678167048a06540e94fcf825244f488482eb0bf20ce48ba87731c6a1a6c64091031912359406685b91f9e18641b58df8a2eb0ce417585f9025245b471a869b19023e548818c89065203347e78df8a2db0b9c8b6514f88be453a8b5c4b30a6145a60fe80a6a2c311843284297a0d60a5a8a5c27f0d56063a8a2c4b70a6139ae2e486468b2309542d085911cd51be631486f8a24b1b2c3b951058a96154424950f18d3642426b9c255136a35cc365916905053da63138f68a1ab011c0248284a193289c81f8a70a13f0ebc16850938a3618d2286c56b0a1a16b2830c11b032a0a9a7bac5271ee940ce25b82809eeb02d461f4ee7816a3152750c3a9074e0e048304bb98d5640cc13f474d8eda18ba369d14517711b2e22e82f31c6a1a6c75046ab84fe12ec14146778b72101a329c2e5041a3b9c316442d819e1b4c7b0442ba2d62a22213c281096e3ef2079c6cb0cd642a204fc129013e10ac21386350c6e146c218905b158e0ee405980f3159a435407f8f750d3219fc07580cf136903ce059874c81b3033c61f409f82522a2458980b105c6213c425842b084e0984063863515fe146c85486930d320ee433f86c90e1e1df41c880ef07260834105842d013e015c01883090596059c142828101fe0954576824f037a05dc35586770ca6036408e80f2a0b70b8c05881ed21523fd681b820c905b16e432048298bae0aaa215c129109a109c88482ef1fea0b8c0f68829105a0954215853f16c13fd60948acb158e3ade1738eb71f730b9c75f453f8a7e44126b9c0ff022a27b4559484d9fea2c5a416c0b105c61a4c3638e3d21e120a605882e305020a0c0b3914b1c7914d65d980c30a6a149c6c847e189c217ba213c427105220b44268d730fc21f8c61e4d7383da033c3b9823185de38d43668153046211448b2484d905220b40f6859d025244bc42682551ae6284c8468a0d0d26150c34d86cd045a19040ca909e9ae7033c0f682e3016235cc5da90a90efa1a4c34c86cd0d9208c42ac820c9ae73d84350869522f6) (q (ReplayFast.packedGroup 6 0x642318ca95056e2b2213bc2e7013e1a4c3b690a9028e3ecc1358a9484e309c419a9131159909c687b82768467150c702414d82aa027c0a68b3d162e2ecc50882df22f62eec74f9121174905360aa8641029a18c411990cf04e21a0c32e8a0e8d0719040678e9f013e118c32685e1117a15fc27682c79c0e1b0c70042719d3e0b8489142339d3e0b8415b90cf04e2446a117c233058e08ba318c641162618c48678b150cbb15fc2768e071c0212b446046318c820adc8678b14829b0554320824f040218c4369814d1e3518c6170884b109e271c5898b19185e0bcc349862f1c6a032c88142ad8bba04c41568eb1080518be17982e10c3a1a4c34e869b0d961de484882510c6218bc2a0853d0dd214842bd865c8c83027c56f89d715563a7c59986831e1d053689786930d3a38d43bc874f029a284c3208a0c829b033c0a646418a861a4c34e869b0ef233d48aa86410e9e114450185b913f204c4789414d9e1e3d840a9814d174e114408d8b930bba3c4a45fc5590c6122ee0e58d968ecb04c422f8f128da744bc3b282e1223e1b4a45cc59f0c3520468758a70901b0b7c08481468b8304242e047659c921ddc3358f1a8eb70bac774474d8032003c05f46dda13a41a432842b3991a1a4a115c2b716bd05560aa8a710456092445d8a26853739a4539422b856605545198a4914e2027c520822b22f20a6c537857f1c0d0a6e4cf82e9013e290412990a114ca41b409186a30db6442c14d42b382aa28cc538809f14820b8452482b314de45e4850911f20d905560aa809f04921b7459e8b61159644ac15881691b1216c46e546dd82aa092411586dd0d0239a43a640f3816203ca3a6c2e1013e44241f58e070afe3f9c30a861b0b7236ec6448dcb0efe09b48124681813e1a0236ec6dd013e2ca45ae8aa120f614940b490808dbb027c1588681952a3a1c59c4397839e38020d9c0511ff105560d98b61162e0ba40aa8680836708ac0d9809f16520b8457689e505260e5c703857f16be42848908b56872f027c59482e1056e2d7c8508b571e1e09c635086950ede051c1358fb2836708ac36e82710e9a15fc12981b322be0a2c58a89c721420bac30a8b090b7206d6091845b053641ac0a841b38afe0b843ad81972276378c0408e67213a06d484d839703651d6e58a8b130c3613a471b474d813e2b7c0cb89d7019e449a36ec22b1c0e09c604f82b1056a2b7c4eb8b3b032e033c55590a11666048c45f422b8aee08ac864822b0aee09c45508b6101621d4c2928b5c84e3027c11590490aee1b7415882710e9a2b2a138c57704e11d360b48dca84e31b7417082b104a641140b4827121511b7604f8b3d16722a5405885250ea509c613886968d8712b42d7422b849208aa14cce5304e508ae2bb809f053207ac1158a41146629c44cf910d22f20b84361422b83d615dc3ad915f0456055458b422b83d615dc04f86dd04562ca44f282e1019e1b0e118874c845707ac17481970d8603241158e970d9d1b0e174861d0eca0b8488a86c28ecb065c04f89d7019e366a36ec61d0aee027c56f8aed138e0b8412982eb0db91d6e04f875b0c3a0a4c3b2912f032e20344eb8a13141a0b842a186c2901b18740678aab04560b8412990388ecb187456f8b1905c2094c17686dd8eca3eca14cc6dd1192087c2598299101a20448bc8463191e193214cc4b30a36027c06a82990c4a392c16d856d205e16bc01385d28533027c3ad8293118e06cc14c81971172033c55582b1192e366416d80df004240ba555c09f167e45ec59c42998aee2b7c58c89c715560ac412982ed1f660b6c6f1876d205e03ec6d682950531231e149809f003640bc16d8aab118e065c035909b22dd2aae56f82b119a923262bb809f015223245208aab14e1232636e88c901522d8c5db8155813e2cf45b091111422094c0aa4bb79192457c0548577013e2edc8968aab16512ede4648625013e00fc76782db205e008405f4b638aee027c56f8b1715570b8465c869d1ea123362cf8492919302a42bb8d490eb5231e149809f003640bc4638e671e6242740da8397a0d201e426c83968dbb027c0af82170976401c00880170026003c06f902f0db9231e0cb88b9019e306a45cc9d70562378a43bc22705b51b760d9809f0dba189416d84410c9a15ac2e985ae8dbb45e436e875b962e2eec17886808dbb027c14986dd032e306c7fe80cf05ce284c1dc8e308dbb2b7c15886dc8ea70b9c89a8cb88d032c5c8888bbb142243145d9463b813604fa2c5c023002a02fa2c3c30505fe0f822a7c58b08d2161a2a4c5490a9d109e1d682d586520f0a0ffc4270c6904a606186dc813f027c734809f049604a20e9c025002e02f2094c129013e074c31181ff0c76095416a84270b4e1a0235fc45d05e60542340c0b30a66304c37c463b84aa2ee40888137017a0a9c155814303fa3d1216ac1d303fe1a0404f8255190a188c31a8e630b2a169c2188435087240ec73c8239046e3a3c154813110ed09ee2d4844f0c7507fe34082d50252030c05981ff14e623346c441ff825202cc06186bf03fe146c6c482e321521a4c34c86c9041a082c16381cb21d107fe09480c301661afc0e98e63086210d421c8d89025202cc06182e321521d4c34986990d361b240ff81eb040e072c88741ff83a6188c72586350102031c16d827904f6) (ReplayFast.packedGroup 6 0x11c59c809f13ae02cc042824915bd02161798f61019e414a023c0b5049202bc117804707d6021c04289c7162a2bdc16f8c2f05e611743498e350d3605442de8c89023622dc5844085877202bc2a182f11c66283c16f8c2f09da419434c4083816639546174047816a1a0c1178665008e08bc05a868307d61994057829304ee0ac4042404785360fac05780b3025203cc0e581c503a2011c04140f38536188c04f8cd31b1203cc139425b9fae3ab42568634845f02d416f8c2f0d2638d41248b1305e23d8450641f585da1162042c29b025202cc05782df0a42096c34b85770daa18d4137821b0382186c8258d7e81070a6c1f5808105be148409486930d321a5c71a86cd0cd21b5411789c705e611748058150808f0ab414d86230402027c07f813d026e011c05980af05360fac0e881c50396021c04180850c3e0b7c29086930d321a5c3358e350d9a19a436a8713045e212c4278aff138e2c2457b83c505e611740a88335023e1bb4065866106fe07d4166825104ca0a9c15583d91d620c1c1f883790c22362a117c54305e208b411782cb01ca09d429a855e87d7148405986990cfe0ee40774273815e09cc0598d7484e7310c0408623042e3c946d481c11b560a7c09f4047808e3b3c07941298a420424094425b8a4209cc094c69315fe41dc4fc40f39e4a011c12d8118816b1994079809f16722a5429380b121521a64364820b0cfe290409481cb016903ce07986650d8602bc04f86310251098e70190851b95081e16e820304d2098c1f540f38cca03cc363868305362acc40686990cfe027c34680af016604a410383b9039603ba363c6650d8709c40578169013e1a3405882068d1b41248428634840f030c6be40f3815e2b1c0b4820701e514d62bb9092840f2b1c058809f16720b7c14d8b911ff6042434c86970d921b5410582070a360b2c29a4683815e1994079468184a609ca332c1bd015d197622f8c8c852b0a540a8407f866601fa32dc5cf07960ff22b7c4e10add0a663bf86cf0c8e16e414c465183da0b74360442788be109c6ab42778596094c4f2827715d917162c686368a7f14fc16d45c1896e14ba139c2df04e50f1e06783c684e709cc40645838046007406f456988c615a42a386508ae714ac2968f1e815f02bc12480af013e0934520910d05be02cc0a486990cfe3154536456988c6124c78f854d0ca115962b983cd04bd150612e82a88a7f123c013825e8a6b18d42bb82748a430b7c617445988b239aa1e3c0b318a90e4e34a880c8537113c5e542998596094432e427382120a6201fc03f017d05be23b8554815f02bc513824b02dd05c671a869b066a4244064817083df026409f41718a760912080c56b0bdd02be0b7824b133e02bc179829a815f05bc057824b14da267c405809f1482203c05882e31cd229cc22e8c2f0a4e0ee434986990d2e1df434d867f0d921c3c33486d50196033405a820d04160e4c01982cb03de05c408082730a7e159430186428203042408083c714b909ce12582e304e615dc31b844f07a22972080c80b101e04240808a5d0cae166c346853514dd10b628d8e62878f113c31b416f82de2a244da80cf158e027c54a82df016630bc1dc8e2e82df02c4171809f02de275c59c8adf019e07b413b8b3f0462149c363907c84ef0bbc216416f85c60f1c589812902de09dc34c8c2e84ef149c33484630c9e14ec837416f85c630bc0588b190c3e271c179827703de1a64334870f0d9219fc349869b0a420334065884f1096149c105817102de0ee405a83930a7e322430185648a7f117417986931c6a054434c86690d3614fc3a185690a8211d46448c810aca170c1ab87628ad31a6433486930d36191c2af84c306ae13da29fc6e70cca047415e453588ba0bcc71a869b02a216f464485bf02491486179845d05c6447c0a9442b89ae124a1e3c42b08c6193c29d8521078e0bbc88e8a0c8a433ff4293905a88573acc33e842b14262ed40678ee6885707b48978eb30d9e1a843bf82e31ec228342a1822d032a42a430f86930dd2094412989e5105a0aa21e3c1ed1d6640f213bc2dd0cb5067683e9037217d066e22785b2815f14d40578277136a1a045508e69013e2a5412982eb159a11748bf8abd08be45b471a869b1902054464485c1023616e47898ab2815f09dc3408a8908562b1c04f8a950a7e26d4067809f152a2a8412982eb1056209c173861d222a42847ca8abd0d421a9435386950ede1b043688cb9028e07c40f9822f015e04040ce819b0cc20f1c2c1857b0ddd0f1e31685210dde17141e385688d0309c41258277013e2a5421590cf0a7f2b242bf904484ef09c413b86811cd214fc42642778d0642a434e8779219e09da341c2710d0345cc125884c8cb71a4c34c86e90d92196a13bc2770d01197615481950459196e1658263040d18be0f1861a87d71bc46a342779c923f9a138c0f310210536258819081e7053407982490a69055611a8fb081e705341248e6902aa4424110812907d609c40e580f3159a09dc71a833487d718bc85486930d3a1a6c3bc868107d640fc6448e490aee16e430a8fe68c5f032c06682e70c3a027c5638a951056209c56682770cba18bc17986cb0a7a051c1288101020a196c37440f3a15203cc34985251c6a0cd45da427184e238d413b465d84ee43c41f546418086))) (q (q (ReplayFast.packedGroup 6 0x281a1e2c3c50822105c5c743c5975a10245ce437f997a23b216ec4571d250b3620784111f310b2e25b9042858f095c80042c388ee432a15bcc9d07c609f41f040118022003c06f42a38d2a32f214cc0710086026a14ace6d02a10a4e02190d284ef18947604271821a044406e426fa17a25bc20d895c84db01cc035813e84cb286c20b89fe84c72434208891284bf110c1d6425b850615ac120c6ab202508be24784850be508264068eb50eb507ce2c788cc83db123c23e85b2833b02ec293907f197905ae05d8527033902160428e6903da118c32785470a9a011c4878939129219342dc81f312aa0ac412982e920ba1b6434a876f11f2094c3d987af045e20344ba896b214205ac4c08e49130507ce023890f12fe1ecc3d789490c9a3a7c84185e112ea260427682b703e605ac13841f3930225244c1857f058d07c603c83fe82db10e421680d482d7113c2d28636810b07b402389851292243c47c808505620adc4aa898103da011c487897f129205ac124892502d207c414d896b101a1a64364852702d907c60238949121e24940b4897f1306149439087750d9205b605d820a82d71174179804712fe24e4156854312ea097c4c1829b12d620343498e350d3605441f98646810b011c487897f129205ac0b68047130a25fc49c8955010a243a0b5c047121e25fc4a4816b02db0924492816902da260c3468dca82db2524487892502d208220b5c04711f2243c4bf89851272150c12f898302d626042768e0504b638020b5c93908ba0bcc16f890f0f5a1ec41568975053625ac084880d0d261a5c34a82411c6a1a6c36a829903e207cc19a81510c8e09bc069811f0b8e170c0b6816b20e9097e2a182df04be4242116cead09a63b7a104c52504c507b611684630c9e15342a38e69008e25fc49c820912aa252432687b30f5e093416f892503da09944c18639089e25ac05d85271fea4132132c1ed05be0ba4129861d0a4a1ba484486930eda3a9c136814684131ecc3d789490c9a3a7c8418f1f12ea260412688f905be249417781ed04ee260c30e857f0e42149413287750ca61b24103820884ef1ecc3d78639089e09c6206896a84cb15fc2928e070966380a12fcec70efd08b6023898511f211741268925049624e40f682f112fe150c4a482dd0c3e097c4aa8253059a1bc436086a70f0e1b3c32382950459097e126824b008e252447c898508ba249449c81ed05e225fc2a1861f21221dfc3c187850ca21b443538251045a41840a8424185e2187c349869505321ba2118c4bb0b5d08ae1208f44833736943068d9e81f7160c1ec849281d303846c6402180422f0205ac2a301f502be3728d9e8157401c0c884b70c69028e25888c08043008400d80de808f02ac05a80470146086405781bd013e09c473186350862113c25d85f50c99028e0238fe9008e02d405781bd04e20924055809f01d2028c0cd84db210d066e02381bd22be0994312819b0c9e14ec1498231089e08ac12f85471ffa3d2422c84ed1bbe37fc2c08b5084570ac411542319cc614ac1bf419b8862118473d86368147011c05a8249015e06f4074915f015609c4132809f0c4a160c231864f0a76136c2a3837f08720a4c05186350a5a085416d853f1cdd028e22785210d2636f406480af013e15dc319821f03d6028c00d800f0232066c4e882b104622bb20cdc0af037a457c04f827304ee066a149c1bd16722ca459d907115bd09de29081090d2608c457f419b93ae279434089f881d3011c05580af037a09c404f85e107d603a423c85111cc6066c31a40e9808e02d412480af037a09c405582650bce09dc1f586490bc218941bf84391c9603a431a851b0a5a15cc7d487e310a20bbc067900c81d3011c05781bd016a09c431285e7015609241328277078a0fac324837f013e116431982cb015e027c149808102760a9c167821f015203a433d867d0d2a052429082c313ae08c456f437f9cc60dfc28d80d51c951166023862504be3ff47a484ed1b92377c66081c11c9639146b18737089e04f46fa827307a62bfc06789f887d7421c02343c58bce17842c18dbd08c6193c2a383c5043e14b42b983d9964e009406f43c5859e458c153437f9c8a218c7314277815e06f404f81b70032003c0378075017e09dc14982cb9e920adc4eb80cf15bd0a4e5f581d1117509de13b8ffd1e9213b46c280e11ac509de6ca8d9d039e2faa139cdab1b5e070c6d4425f9b3236540e18d9c836b118c1cc864e815702d402380af037a027c312827104e609d40558219042206447318635002610e42c6825f05b502ae0238fe9016a011c05781bd04e209d4124827322be027c31285b90b9a02ac3b58e4b036a0a4c2e941b5808e428404f81b50ba502ae02385cd016a02bc0de827104ea027c139824904ee02ac149c867056221e213bc0470b9a16e405a80af037a09c413a90a1013e06d405542758a5a166431a40ab8c4a09d42e981631c9602ac10f41b58fc6219c428887911560bbc0da42758b1600fc01285d284e7433c0234265918212b42558634836b094c0da40fb81f608ce2b8825e845f0bac0da4129832e0ad4796905c81e7113c1f040eb8b46405a042c197046641a46f14047808e284c5da809f167e0b7c04283b9185e02cc34c867f01d6033c1248b18810b011c04f8b3f0d8e2b32023c09f016a) (ReplayFast.packedGroup 6 0x7646b28ca70dfe19d401983f90c8e37ec2128dbf00b2023c04581bd01ca039c6cf8d891ea6378c0e08dcb08df085c7bc44258c8e37dc3088e0703b2359465386f71d560fe42fc846f0a0639c46f1805b1bf637dc7038ca70dfe19d437d8e590066021c21283b7011511be7bf8df90b4a077423746479bee184470381d91aca329c37f867500660fe400c84d50c8e14240de81dd1e9a378a323cdf70c22381c0ec8d65194e1bec72c83f9010e17e41b385031bf210846b28ca70dee3aac32341d987f218440438df71c0e006426a85f903b20dae6fd83731ef907660f384a503b20fb47698df907e236fc7388de306d61c0c7308f1500760e1401e8db11c0622446e5436b9da6406a0ecc36b1bf2108438b87151cc23aac78a8689070a0e1c01e8de31c0636240ec8dca86d7079c1b586b7070a380a344c4d11d85191e1f88dbf0b4b39c4237cec51bc50fe66fb801909aa0ce41aa8f7d1ac90efe6fc833d1bed0ece706833d1c2d0afe6fb8e151b9e37046f2828d04d20aea0bbc58908de40220b4c6af02ed044e6e783d11bb1021e8ac8e0680330ecc30884ab0c6a13fc1df8b8109620afc00c8169175617745b382b11686450436a8b9680330ecc30884ab0c6a13fc1df8b81057e135425884af0a02262404381691756177400c81131cbe06e403783f8822737846aa8ddb07a20cf45cb8ddd07ce044c7f74169881e2eca00cc635170226240438b67032e2c7412480191aba0d341e18d608033430c5a1898900322b440b480b11af50efe32383bf0c2213fc25582bf07661a2431a898307761692323c3bf0c2213fc25884ab057e0ecc344863513061054207897112f645042ee894d056225622eacde7067a37921fccd5d067a357a1dfc61109fe12c425582bf07661a241df8635008e0fe42eb85d50d46103c3238b5b22820ac459a46a389fe16921fcc4ff096212ac1d98611057e1a241df804707f2169431a8415081e2e7c5d791410bba2d141588b6c87f3184427f84ab057e0ecc34483bf07f216961e18dfa87f3184427f84b109560ecc15f8689077e0fe41e18dd287f3184427f84b1095e140425583b3057e1a2404383bf037e0fe435183c30b490fe614090c304aa0fe48b7833d1cbe35a2351c61109fe12ac31a83b3057e1a2402383bf0b720fdc4ee46898c6a25942dc8b7d13e60f041fb8b870bae17545a78b7b05d6048c3ad86a10d4a1a8c34a86d10db642a4557824915f6033c0cb905687ef115c232868919110ece1fb86d307661b5620a86e48da7184427f84b1095e0afc1d983f70da61b54861858516551b5630884ff096212bc15f83b307ee1b4c8618b2b0dca10245bb8e070bba0ac45a546d387f20f446b88dd90396381a1fbc3b3057e140425784b109fe184436c83f687f31b4c6b343f78daa0f9c07f91410dca0fdc59582e1028e1a5439483b108ca11542298b830baa2dda1fbc6e522820f9c07f840f0dde021c378894b12ee23ec1fc83f705c2051c2ea8693191a262a377c7370dde354c2ee83c907c210c41ff83c30762397c38947379efe39c43788d5307860ec4389cd59037e3582378c355069237cc0e58dcc8ddf1bbc6a981bf1ac91bbe8b78d67066e0cf46b446d596e216e4372840f171217742ea86d48db30ecc36c86e48ddb14a455a46d987660afc28084b109fe184486186ed0db22cbc124896d156a00640b480b11af91bb627f80810db22dc4580896d13f60ef4373c2ef019e115c63843b1876e0ec44b046d596e225b41de8b990daa2d4a372c04712fd1b662578611027a0f9a00cc01902e91b56176857f88aa15fa369cdcf039637da1d9c523076516966e98e1f04d237ea1d9c4ff0786184425884ff095612bc28082bf076635bc26a85a5218604f41f3824901861b4c70e8d9107820eec87246d3808e25ac4a4908b124916962d2806f036d16967018dd7037e37b21d9cdd70396380a15fc501095e12ac25884ff0c220ecc36982bf14aa297c53683b1081e299c2ea83c90c9226842d28a76857f148c2fc8e251c06375c7098269007a0afc80f46d38da61b5429183d11c251b4e36986d594aa105453646d38a4638921d9c6110956140425784ff0c6a29d452c83b314e2103c20a8a6b14c217541e489a514fa19242d2c3e108621692367cdd1067a373a366cf291d6a0542363c255202d1b0e2b086690e551b0627e83748b7b0bcc2de469785be051a341c05d18151a060e78c068cfb00c4683403980722f5206dc0db22d119ee22e90aa8b0f08846fe411780f6425a07cc5a30b0e045c7ec80f907cd199617181488ca704c47b64651822a450a324c45508ae269a323c40f082a2e32319c631110a10244414631881e105444a45f582c23eba163c10d058d179e22a845708a6282a2f0c45508ae24022e3c0cf1f0d0ea621f8449075116ce22a8c870e52119221dc45f07fd097e21d825e8033006400780bc8b5f0f641e2845705e63b5a2d2cc8d1ce90a5614a84648b331394249458f960a1024587458d9ce20ff22c1c58314a210245294583882a103c52d458185c6051a2bfcc6308c90e8e21f84490745043e0098257021e452a2b9c2f3147515c686a8eda858f0f34163453f82623a3a29ac3b108f30edc4844459895a12c4140442d8762258a14ec2ed1c9e0a721f5d0a913790f661ec8411082e27da1ecc9fd0812)) (q (ReplayFast.packedGroup 6 0xd3e0f181e1037a2f7c5e78bc90c060d3c234870b17ca13745ec83470e5d11a60de8f090e661cec35c871f051e180c26384f308d23f82385c6290c46155c2e08be2869f06f478487330e76131c0f086290c4e057c3518bd709363e8c86c84f3069e2f645ed8301092612dc5f18557064b0e645f242bd83c60b4c15381e1037a189c31282bd064a2f7c5e78bc917d2131c7af84e10e661a8c2f7873b17ae17e47514325860218a422482d9087e10dc0af8325194a3194657805909c215bc35184bb193632b438b8400864b016c19284bf09c2348463e8f5f0d761ccc780873b06be1c2a200c3571e150c9602d83010c52189c312815f0d46124c24a84bb064a1c6c38984010bed1c4e63e8d3b0c122f32200c4c700b6189c21f8625088a10042f785f9179a13dc6358c7b0e261cf238dc32519ba3e0c68f47178ce21c4e7308ca6864b0d7c1aa8cdc857b078c16982a703c206f415e86a30dde35343138625064a1c4c5ef8bcf17d22f5c14685ef093617e40d24713864a1c5c38943258c4e18946398c7d18da31ac33c85f70bde0fb42fc83251e2e436238bc28d0e2e1c947af8cf28e2f189c31286b90d761a3c7808f0d011e0fb401985f719d51c4e3138625194a327c6578c9b0bde126c01985f91c810af60f08d4d03c606f425f82bd194a2f3c6328c9f06961c5c389866e8e2f0d2c815808f17ee00bc10b8c41216232b47df87158e761c4e7558f62857b12fc0f08d4d03c606f415e84db1a422fa463e8cff06963d7c35d87331e021cec385d02b011e3efc608802f1a76085c8588c5a857b07846a681e305a60a9c27382bd051a31fa15ec43f088a0ffc15e4705892e155c27942bd837a12fc7c786b90dc618942f885f905790d06676834117d91bc664b8c6919761cbc66846ef8dde2f5c1a48cd68ddf0cf41aa8bd88dcb0d1c65d46e18732336236fc6010c1a334236cc34706a6335a36ac13b18e51b4e27083fb0bed1ade09c8c488d5f32ec0348c968d5b32840348cee862f0d9418b46a38c52189c0af82ff097a124a33cc4c5098e327a323ccf319ba0d045ef46218936126467341d780de010c0eb809a8a530ed4291818c899b149c294898888db0f44252858888430fbc26685ca87f3131c27b435b89a614221a1c4c717a10afe2a18d2683b30f0406780ae81af0b94292818c815f115c33640658a16006426a8508809f1a543b78e991f6500de00186110bf20ce40ec804f006e019405781df078637a201cc03901ae35a2057c339009e0f0c05741778d5a407a032c5f90c22000c0ec804f037a0ce426a80651c2a079c3ea80391ace373c70580311efe41041468dc080cb076419c8355067a01947bf81e71ad101960ec817703c601920bbc61103b20d540f38d7080cb17e400181d907a20d540de806504d205dc0f38d5080cb07640f38d52806f06f419c83af015e00dc0f281df1da63dfc1f68343069a38546e782bf1b821b7c14680650d163cf48204343869a3792027c1d908420d6c236833906860fe47bf804e87f30fe40ef8de688db07746f4435b88420d6c1fc81e703b10d6e30884210c8e18840ec846d06b6078c6e9446d97c2184421086470c4207640f18d5282ef0a3415d86df02ee1ccc23646479c3e0d6c5f08d708c43000c21083391efe191c14681d9037a00642fc8269094e188418c83cf057605de37086df0eb21ccc0bb46479b8a0d6c5f08d508c4300ac820404fa042013c022813e88430ce41e143f987f20d241ad8e1687f335ac1a18d6887bb45bc0e281bf1aa500de01b8e17069a382a1b5c26704d236e2100c3d5147d076600c84d50672142206bc3551c1502be0578d67069a35aa057c35b06aa383201cc33d0692359a01bc31d06860eca001c01909aa07640018037007235945f08df906860daa01cc4d506b6080201bc003067207643088e07003206f401b804f00a2012c0228db11b96359401c83490d6237e47808f7f015e33c46df4037837a0ce426a81e71aca0d6c1a48dfb1bf23d741ee839b1b1202bc7018d9f005a015c04486711cfa00dc35140038006359406b813b1b7d0d8e14387331e65035e0ec80031aca2f846fc80190c22381c1b883f909aa17e428481df1bc613447f8400383b213541b18dbf00b2000c6c4802d01ae022c81580e7037a08066678dfa81af0d8c6df86af1bf20fc402c8f7080070d8c6df86af1bf20fc402c81d9040218846cf83210e0a1c1c38586790d1e19d40458091000600140de80d7024a10841108287213a378a310c20103b2408c6fd83631b7e1abc6fc83f10c22381c00c85f90c420fe421287150e363aac33a8689199202446f184c9037a090c7024621840207641b18dbf0d5e37e41f880590a0610847a98de288431a2438586750c8e16946e5420183b2408c6fd804b06c636fc3578df907e2184470380190bf203946cf8f530142378c31086891c061c0c383849f1cfa396421083f90a06169476d8dcb040200c40e08ea88d5f0d8c04081d91e564082057c0811b1202bc073839b1bf51a8e3ea8dca87f30f3c1ea8319009e36c21b1c1d907f237e41b18f7e87f31a8c1fc8de28d47077473843f983b213547e283f88c8f00c470845a5842e32721fcc3f9037a07046e58ccf193a21cc6fd82171c060e246c443f980ba0fe2212c3f108410fe609b8f891b6107666fb86111c0e) (ReplayFast.packedGroup 6 0x68c1ef817f06ae126c0508f010e820fe416140a1837a068c1ef817f01420b0e6538cac82ff0d5c24d8033037a18a4313862309760b0c26184f70e7a1cec3a08e610e663c0479c8f3b079e16d40bf817b0a6e32a41c5808f17ee015c76d8c1c858712ec1ab849b0c52112431382d9087e10dc0af83510602124c2b784bf09ee1d0478082c284fb0f3c13e85b486a30d5c24d8033193e0fe43a08f0106a10f7e30681a2858732bc050c05b08010246314844905b210fc21b8ceb19ae0c042b7402f834618340d18091014200bc0de82c307be125c24c84a38e2634b21efc02d1c8100be01783df08e50b0e25186a30c46125c24c8c0f1a5a085c16144a3837a068c04880a1005e128c1a58fc707f1128e1a586a30a0200b45fb8217094642c465687550e763aac7718caf09b632ac7a38571183914062fd8e41043212648588cac805f06f42808c410c1a00bc38985fa8a0306f41a586a300a2170c0178501042e3d5c76d8c5b182e136c3b48c568bf732a424b8e408b870d2c7934501805a00bc5f840a1812207840d18bcf03c21a8c0de83470c1a3d5c5f484db17ca1c2c7e540918d4612fc25e82ff03c2068c0de862908920b6421f84370c4a0b4c0af8091179e2f640ac856f09ba0aa45f48be50c060a3c385871316d221ec5f184970a1e1c1439e87350b860cc45ac409181220284273c71319ed028604881bd0346139c25e82ff0c52112416c843f086e057c2b787131952389c02d835f1ce502460de81a309ce0ae42fd86a309ba10fc25e815f05fe10dc314844905b215bc03d8497097e0284301850109e632ac39d87410a1e0d7c3a28f01205602445fb8f5d1942039460e8f5b1db9028624b86a3097e32bc69b805b06be1b7c78e83430e8208a47808c352056028460845fb892e06f40d184e70d4612fc64f850119fe136c67d85fb0e761d043998f01198a30941af902b17fe028610b80a11a5517ee1af8d1a8a03180c7838f3a89cf1a8c38984e7193e33dc02d84970aae33ec26d850119fd139e35184bd05fe18a422482d9087e10dc0af856f09ba139c69b85571c4d139e35184dd09ce34a4655849700b614061af877089cf12f418385570ab61c5c6848f3b1eba1aec6048f01005a0d461af8d1683470ae40f081bd17a6325c0d18cb70d46140465d84d709ba330c66583510d46137466584d7198601ec02882ff02be139c39d87410e663c046628c2106be336c62280f5005202848158bfa89cf1a8c26b8cc306be139a280c50103c6330a280c1a3196e1a8c0f08bd3192e016c0de834b057a3c64273cd1b069d0af625f8713198e155c66584db19a2180478c8f1c8347068c65d81e3198607845e981bd0d05068e314862702be0c040d18cc3096210aa0d1cc9702be0ae40f08bd300b60af466884cf060206f41ab81a309ba332c35a8f7b06a3155c1a7c713198d068e24d84cf03c22f4c17b805b02b206f431486270c4a057c24984b7097606046638ccd06a2159c39e873b0e6a1ccc28781a3199608842aa42bd860206f431484490c4e0b6421f84370c4a3dfc1fd84e10ade0ce42fb85ed092a140414385f9034a330a15cc1e1037a0b4c15381e305722f4c64b8cc318d2016c263834f19a2139c2fd8cb70d16126c31386251ef613dc2fc87130ef60af466346b580b61a2e3a08f01080117ee0f08bd303c6330c273805b0c52112416c843f086e057c17f84bd0ade32ec78c843f02be0bfc21b862908920b6425e856f197607845e981e31986139c26381bd0c4e188c3aa8ccd0bf605ec10c8231198e17e478e45fb887e057c17f84370c52112416c84bd0ade32ec8588c45005e43ca273c357069632dc65d84e10d450d3e0f082b917a6325c02d8c6903c6330c0de8f090d761ccc780873b069e0d7c2fd8ccd21623e24622434f83c60ae46618c97037a31a478487330e76131c0f08bd304320d3c663835d1f850d46313862309360d5c27b85fb0bf208c4666434f83c60ae466181bd03c22f4c10c8217198e2fec1c5835f092e325c6348f090e661cec2dc84c70de213d423482bd8aae332a15cc1e303c206f4314862702be0af42dc834f0d16329402d8f3b0d6a1aec780871b19ba0bdc019808f0112191c1a883011a0a0ae4130872f0e6e05f427384928e6f133c0ac90a30326347c24a84b70ace346439a850f07323472397c049180a03841cd8c2885733cec35c86e3051e0ae238dc1bd03c6329479d86bb1e0216e435184e709460984370c60503ed139e0f18ca500b606f410b8c05005a022407080e7185234141cd839f09cd1a2e15e834f037a1b84389871b1952125c2ab835f0d151c6e389853b0c06130c1a785b9037a016c79d86bb0e663c0439d870503ee098438d840119c11c6e38981e3037a1a8c27384a3042e3024016902b01120d740708d09073630b238bcca1193640a464f46e1857a0d3c0de87170e261c6c24b86e119511c6e30184c309e61cec399868b06ba3cec38d8caa8d17130c30184f30d161cb602d87708d171d04780873b0d16319414883f31e191c5e30184c30e261b846548c651956125c2ae80590e3613dc39d87411d563c0439684010e2d1c6e1ab834b0e2f11a464f47138c52188c2e046e180b63b24399873b0d763c0430184c303ee09841af8771011e40ac78e84950056064c10c8217181111a626e86a30dc1))))) (q (q (q (ReplayFast.packedGroup 6 0x306411d8f30800b13140c9800109c639c40028f6309f63eac63c8f471831001600084e322b60a1c222831d087e39c41ff85b90c0e13141d781930c4a1c0c38387091cc21a3c72c874109e20fec033841d034a0f4478a8005024d107630384c50aae3fc41e884fb19c90fee0008e7107f6155c27d8c78824f0fc45c7841d07ee049a1fdc71318ed0fe6409857914bd0f7e10b80c286bb3aac31486271006124c2718ec519350cfe52c8a510b0a28f218fc2a9038a290a186cc9b196e01a43b842c3994a16e41698cc3055207141478a4a857318a4312823d083d0abe3898be28513331c0e88be284631c4c68c41e187a22e2a07cc4b100021c4c07c850709aa09f40f0819f888a10dc1f0843f063a0ff46968ce1033e389a0f0c4b104fa078438980011d5a141c26a8231097e3d6417c850f0512339c64d8ceb093e0564771856720cd0a2625880010a0e12fc1448d3c8527071479d42898a0a329a13ec0010c4e188c7e490dd0b5908c60c9800119ca34a469b803309423b8c3818e611e2a00ec6998fc918ad03e638983c303c212c40c980010c52189c21b862302be13f42498b27004a005c0c7814d042e03e413e828904620a4c15786230a46206c15c8c0d17f63bfc0e28bf685730e2c0708ce5073e308a157c5230f810a4e31486251a52302477f839f0aaa32a4616822109a202740708f6a85130004311862511d2229c2918ce107a60f446298fc91a5909f63dc80b3182908c6264853b00ba150c19187031cc208c43088ced1e6e34f2118c31d087e11141fe8449087e188c5a38f530462228c4598409119508c611885231952071466342318a46275465441e197da12c418e8001089210fc1b9835b05260eb20cfc3d10bfa0fbc5c541938672064c0cf8e810ddd067e0c980010086067c0a681b304621b64679419f833e01ac21f801f032618a4224862702be08c413e8cf309620784249427d833e01b40c98c6d00de327c0358c2504c20004169867904fa071c14682a7120e266406786b309d6292a118c347046109f60c986e48463067c035806d00de01540c98231194a31cc13e82211986134414681a70d721a3c09e8fd5189d09f66398ca5185210fc314862505a6111413e855509b60abc690840719860fd414789e312a509f621f82888463067c03581930672112421f84b10ea1078626983ac833f000402183390135064e19c800103260a640cf41d582fa07520c9c19302fa0ce41af81d59d0233720d1c8731a1106861478a4c833f064c19c8e8117ad064e1a9817d067200041aa829917bd05f60af84b1004103d6314862706021662060c3ef063d00060ea80008143189c31284e30bd9023e31386250fc100be3038ea2805b181c673402b8cde3c0475587410d1213e41f685f90be1000615c81a3000200bc0f18ca5005617e40508d21011e014401680f50182313a016c1bd1a423cec35d8f01042e30140168e810672345a047c0a119ba00cc0de8d211e761aec780805b06aa023a07ad0b10c2d03063a481f71a3e098485140a1887e02840af84370c52112416c80c119ba0bfc2b78cf30692030466e86a309b6347421f80a102be10dc314844905b20bfc2b78cf30bb2176c02d81bd02fa1da4614807301ea04d20bfc05b02fb1c0462740c181420784183803302fe030468b86711cc2064c68c84a102fa40d48588c4e832718a43118192818302843148623018234640c9c2190a6d05fe19c8f7f0c8d030605082d302fa3f740c98049018105f610b80c187163012050c05b03c206f4313862508ee12f466e8033018233cc32384d101423e3c14385f707da3aba060ccdd00b606f431486270c4a3dfc1fd83390bee0a1c0508f8f033e132c11085551a3902860198efa8057078c017800103460ae40de86290c4e18940af802b0d46337417b80a10602124c24a84b7097605f468c8d1f01820fec2f640c1994a056431182d305523484267828f1e7617fc2b386bd16d62a9428f84748143078c000802b0d4632940f081bd19e6191c05080618c4e18942f685ef07da0a1c030402b805e00040f18ca5037a189405084e109b633cc68e802b0be20a1c1a48f4e80570fb41a48eaf0ed200ac0168c2901823012050c00103c6329401781a3037a0b4c1548d21051e3cec35c86e3037a189c31187131a3202842ff8d1f1e8608c2050c62316ca2dac292824d154901867918688805f00040f081e317bd00863148627060210aa000c1a3057207840de82d3005e02845e78bd7098e126c0bf8bd9058600040308bc5067e0aa45f48603051e0084279870b07422f92010c1e117d2126c26381bd0c4e188c39e873b1cc21ccc3ae81a1044200841f685cb0ace0d4c7cb8be7061a2f1c25d827c86a30124060433f86020784314844905b210fc21b815f0ade0e6c25b8bdb070a2f8a161c1e102fe2f6426381bd0c4e189466f873b0e663b247c78be9050e1b4a0bfccdf067e01a478c40a1805e06f41ef80a100ba33e41a584c505860d2c02e8f1881430f7c01781a3057206f40af80a11936335c02d84c702fe3cec399873b06a20d7466c839919ca1c140d24351898e0b0e78e81a58e2633820bfccd70c4e1894675809107f613847bf84950bee0ce414381a481430f7c0de849b06ae0284730873d09f213dc1fc84c10cf21c4c6558ca90732157465040a1837a) (q (ReplayFast.packedGroup 6 0x1c4c6708fd107122ff478184bb0059091e2748061000a0c74000824717ae072464d82430745091e021806b108103e60318e8c80cf14bc670406180c218a431180670b823382033c00500c233640c9800100ce33742ae8a5500ce03e20f0c2430749062e26983a280cf00040028061096233641c48f0317f901860338385031612c4033806101fe00140c9800103c2437431386230b5a16d42fc861104c2343c65f83d3024d078607f84370c4611141f48d0d07ae07820c5c06700c203fc0028193000210dc3118445031612ec1f48247098a0e1468683d714c2148c7c5418b80ce00140008f030315091e1c28d0483170e141c58c0080cf0014314862300ce1704684406780c203fc002831d03260004314862702be43740c584bb04fa0f4c528880700cd062e03080ff21ba001418e819300020e1c0bc83d714a20dd4389824680c3000421b844500c23f241f0818a82f300046968179181d062e0c58061000a1c4c68480011f92343431183d103c329842918a5e831701841c2838703c2062a123c4b100023c0c60441e1809a00042588f030002091c604418b870e0e140008fc9032603e45288309061604f40c58bfb181e30145e1860900ba0cec86c418b80023f240bc8cc71a3234b45f186091c8103e6002831d06e903060008385070e01a6629817917e101866228005063a064c000862305a6057c86e8061097612c43558c5906ea0cfa030c31d0c52189c21f844500c20ff462d83ef0c0a20245298a6900cf1b04249406180c20fc40338c3b09a239c46204061a1ba0c743148627087e111403483ff1ce231040308689189e1c243a08cde80c318a431384d509260184403861107a23162034c80914a6124c26a837480cf189c31283ed07e230ec7388c4100d20c8c7a78709050e1d042fb8cdf09aa313a002c193000200140c584c503c23f2413e85f900ce3a8c7cb873b1d563d8c61d80c118b639c47628c4081831314060406783c212ec31380011f92062c2628005063a064c314843f088a057c6238cb701f20ffc635806707e23d8c7db88090e0e326c249868f09c63d541488cea81f3078425d80011f92057c0c980f9000a311c09d831d06f22f5c02e8f890cde3aac1ae8ee319d507860c584c5000a03e418e81930002189c21b86230c4a11140af83e10c420c340168ce709ee1cec39f8eab0dc63d8c63581e107aa311c09c837917ae0cfc77190df04c233ac1f68cb706ba0aec23b8f0483c3339c222843707c2064c00082d314a20de409c8c4703c232da186c18b000a1a0c2628193061a0f441e98ccd17ce316430681391d461c5463d430d83161884222843707c2131400280f9063a064c000862305a629444028a6106f2010c18681390506064451f84b7069e333475e8c58869f131417c87550c0e15ec39d8f970caa1474629430d898a0c7421f844507fe296c1f88c690c1a39dc67c418b800a03e418e8193000210fc21b844519ba062c1f08d1f07a229441bc830d02720ffc63983f114b50c366618d1f05a6313c0f0c28304d628fa0c5c0f919ba001418e819300023f2413e90dd189e0f4c528818b06f1001607c8193000200140f08cdd17be0174186834f1f92313c1e9813f0cbe330c69081c51ce232921a7c30d01f2078466e800517be00cc0c980011a3e0f4465386f70df61bfc7558e590cea3b8c2128d2118e639c46528d1719850c3607c81e10bf209f468f860b19850786002831d0c4e10fc312844503c217e4303860104fa2f9c69d81c91d2232b213ec4bb04f907862628005032600040f08bd70392326c15c871319ca33845fa873b1d563b8c7b18ceb1ce231aa0f0c1e1098a00145e9871303920a2464b830d199a300c2ab82b919950c3600084bb1e060e2c5fd41e1898a03e40028193000207440e3860d17ae2f3c15781e109763c0c1c58bc283c32f5c18e8379086e11141f08be707a23fc45b98bc91ce2185a002c0010086001425d8fc9031e0c340f08713042e314c1c58bf0861b00040c980f9000a3f2425d827d031613142fc8cb7034a071c64d84fb19ca2fd439d8eab1ec631ac73880c119d507860c9800101f2010c0028fc9097609f4803826103161bd437b8eab0df61a1c7bb80071d19062e2fc8cdd189e0f4c09d8c7307e23fc42338e56824f0fbc6188c74800b03e40c9800519ba347c36a8cc30c1612941f88e57027a313a002c005032613140c58f6318f6000466681c7195a39c438984fb1a5a049c699418b83261c243a08ccd038e1834656871309f634b45fa8d32800b00140c581e1032613147b187090e82111418e843f02360ffc30386270c4a0b4c15385f709b60c340e38ccb17ea0d3a186cc9b07a23fc20f0c0050276067e63281c718d1062e00286210326062c1e8830d19d5062e00280f9087e0c7422283fd0c0e10dc1f0861703162e2c0e383ef195d00163038621098a111421b83e1032600140cf8f630e0e1c7c0f083d119d6159c2108291196d07860c98ff0833f10fc18e8445086e0f84310800507fa181c07c81930c2e1c4c27d83fb033e1c243a08bf503c1062e21f831d088a0ff4668818b196d0fee07c8617087e0c7422283fd0c0e10dc1f0871309f6067c09381e19a6e33940c5c3ef03c1049e021819300020b4c7a3812702720a0c0c8818b08ee085c7d58bef0716308a093c2d30556) (ReplayFast.packedGroup 6 0x1a62b38f2f1d9a1622033c049005e0014000803b06e2019a030c005060e0d940ea4049805e001400080610092139c0be806790e63462030c02f075e00143518001063a3a042d2887317c6302466380611a520d1414481c51a321364654406189a60dea015c66f06c600aa02dc00500670d94740402f875e0014351802f02fa062a017c001000a06cc239802f0b46186a017c005005e1a8c019802d09b6016c5d883b7130d016e36f8d24805f001400085a51d0200bc1b28389178500be04083af000200140d982610d463a0402d855900c20dec26e802e80c3134c26a84d91a6e332c3708caa80b700141d780011d02016c35184bd05fe057c030817d09a600b2030c0810c52112416c843f086e0dec07a856f0586348202dc08100930ebc00286a309d200ec195837a80773a0400240338aba3492017c55d0ab23472016c3af07450016000802f075e00140168eb100fa0242016c033000a05f4017803b006600b40178193000218a4312855d092e012464d8d1b03c21cec110873307122ff4781835108ee308c662855519c901260308033800a05f4180802d005e064c314862702be1c4c6708d1900660e1c60480491a52137424984bb1a5a019c65484c70392016c1a88c2d01ca023478087411f7e331a033c713000a0124694800100fa3bfa024c713005e00140248ca900023ac429d83af00cd0126389802f19c20e1c604800502fa346401680330326072480a8351185900160028048805b00b4002817d0093335c0178713070a33da016c02f075e0014000802d17b2010c420802f075e112421f8b6e805b00b402482af0e2601a41ef8c0880d301a40608387005d030618086290c4e057c6708ce5096e13742494069834a1304017855b0326000424d80e109e21cf473083870dea03040bc8fc900d103060c984c1005e156c24d80e109e21cf47308fbb027a0302070c5f904fa181c2514049846200b6017802d009200ec0308ce502be189c314830109ba124c25d8ce70326000421b844507c213ec64d8cb7038e1d9c6358139196e0b4c62386ab04d60802048ceff00cf08ec1d44049805e0e145eb402d805e00b45eb8049070e2f0a024c02f0a760ebc1a883a8805b0124260802f0ab2143c0c9800100ce12ec030802d17ea1cec3a2809118460d4415d40918a8a08841148eb11935019e0218001031e085c01782bb00c30e140174049805e00ee1c28cdc805f0014024802f0076019c679806117bd019e00084b102fa2f641b9835b047e33ea01dc02f0092001401d8cf300ce0004258800519ae3c0c1c58bfe80af32ec16984d509b233fc18f8c9e807700bc0be8cdd0076330c0e28ca502fa0004758823b1852015c0af80f50976347c0198193194e1bfc33a808b01c20f7c602403b805e05f466e804900ce00cc250817d032600046618091194a016c68b8f830ce2347c73084bb1f920e2c01d8f031aed02460be81930002057c75880f5047612ec6148d1f00ae3e0a017c005012200bc66b846919c900be0488049005e091c033800503262f6467d82b9193e19e465d82930c1a1d9c7cb86b718d90a4e0e38292848f0184192402f81220124002802f048e33ea149c2b9193d091e0198067092e00140c986290c4a0ae464f867900b632ec3b88cff09b6390c2aa41e18392016c1a1402f860202440248067092e064c3148627086e11140af83991996091c24984bb07c207440c98ccb0066057c31386290602125c1238493097634cc1e880010c4607840178a61098e14946558a2504923ac2123c4e509c232ac3968d3683c3064c00086290c4e057c0f084bb1f92124c62b84bf1f6907866658d33194e18347f1409180920c2412384c100ce155c186830b1cc20c8c0338497000a064c0af833b03a213d439d87410e663c040f08ce7097603d40488293193507861c581930066074437a8d170802015c0f08c0f06a230ca0f0c00102be12ec7e481e08677000465b8ccd0dea3f2462243238092019c18485570982091c186830b1cc2143c0008323194e32da191c4970c46074453a8577088a10dc1f0881707f10c2e26085570a1e125c0c980010e7a1d1c27a8d1b03a20c2c64b430d80ce125c0c98bd3061a1cf47ed430d97ae019c0008437088a1d641c58bc3042e3c0c2d884bb04c22f9c30683d10a9e0f84376430b9eb63ac2184c067000a335c1c583df17fd091e0338557000a064c0008437088a018466b8cbb0c1a2fd439e8e610eb20e2c37a8bff1892085c7e485b1056e33f413083d10dda153a11fc0430a760004224843f21a60eb2030c00100c1078607a8c4080cf0014273817d04620e64000871319c234a4260806117c600cc0338ce1032600040178d2d1f9209f462985f91f2d00be78a8e51005d019e3898001051201861b48298809301243898d088093012466c838b042e3002024ccd9018630040f086290c464512002c00500c2019c600831d089210fc0244067800a019c030871303c30e2c6844061800a0c743148449087e1894184806109a6155411f83a480c30c24033838500c2001418e8001089210fc38981e11a3203e665481c7198d012602482171db60e92033c6290c4603e466e84b1048e019a184c31d000a0e8a123c00519b2091c15dc38917f9091e00080f908de337207cc00519b2064c00084c5048e308c07c87090e82))) (q (q (ReplayFast.packedGroup 6 0x464034809901f223a208cc4551a4e119416082f30e523bdc3c64109911e221c3eb82f3076a349a033c0671a4d0306060837681c301a404c8301060a21643e88411109207641ff883f0236049a06cc1690f710306242847d06020bfc0608374813303840458099115a235c0b7840911350266070817902de036404c863281b305e40b780e121c5026604c80d902f205bc08486990d4a102412387da8213026406c817902de042420487da8213005c0bc816f004e0f04334817f0b3a046433f809901b20384013801f219e39a409a813f010203b4067883f108a082441d40d982f205bc070847d004e007c00b889510121f7c3d583c101b204644328191101a042434c866902fe118c84390cf0c9a3bfc43a8611056209ca0bfc61b0c6a18dc274851b086245942af40d9891611f42ce8c611dd6146c29988750166092417580d9109103e607c816f02fe1ca439586950cd209f444a87ab101a0f0443282898b3a31848ab861a84fb102439486950e4e38d43ed87a7048f42a47878825049221120bcc08b01c222cc204808b05fe228c0bc886d0116091c3498e350116038445990cf10fe1d6c3f9424785be30bc3e0423f88a614a2118c2310f720ef4443423187820eec3d14201876a0ec20f2c70f0e5507863e090a9106d077e151872883b311841808305026220520ebc08b11c1075604587f2836720743ff87cb0f2245ec40c41a582a23ad440641a384aa068a034c08504c201a20d1c59d0505067e12a882883270bfc182844f07c5063e706838b1b19062e1e0846482ff019c23240f988a2115422b845301f105f61db846482f3168c75d41698fd2033c42b40398fee033c42f402d80720ce400f8017013605a40bc81bd00720c0417f817d1c160d4c09d813d1c32370c6da81e503be0f4c36785d5005a099c254828d08361c620bec1bd06020bfc19e83471c1e04ec09e81df1b8236cc77a85d482f30c0417f83be82d3103c20983ed02d2230c0b7808b119500b618082ff112e00b4455416f8b3603ce17f830501e505a631888ab0816225a070c46301c100e617f83010071049e22b82eb052901260248f2882170bbc0ec408d8de643e2045c08d01150386180830521e90236070808d0e521a543b78cb9071643e2046c08d08ca115c3c68eb70fd103e6180830502150386046808b01c21ee478d80b301f1026618082ff0a0602641bc410b8fbe43d43fb40f98d321a54387872908ca10a41c740e185ce14a475f852308521bca060c0990a0d0236030808b8916121423e848f0f663adc7d440698f66027c433406780d2019c45640698812226c033c3c121c501861da83b70f71017644a8411113d015e098877a80a3454465c40499c9a43e201ec477128900ee253803d02d211b2017c05900624342016c3c921da418a015c5a90d8d001e3049040800b14440b7852e80030014046802b005a32fc00286a303260004682817d09aa13640034001805600b465f80050d46064c0008d0b09ba137c26d800799de1ab463a8d0e800300b4015800100763f24625802f000a06cc13081930b4a21cc6008d09006a2fd439e87410d0a3c0408580b3000e03c40458c6f02762f6a01dc02b005a00bc00286a3000206cc13081931a1a126401d8d0b00922fd40d14049805a00ac0c980050d4600040d98261005e343424c82d3050613a425f873d0eb216242b38d0f09c233bc7f88c6f02720dec740403b89ba137c26d8cef0d5a01a4687402f805a00ac00286a3197e18143068d0f09aa3412015c0051d020014017802b00023f24351819306de0db41b0803b0e26019a01dc00506da0124015c00500760d8402e80570056000400281b3005e3f2401686a3097a01440c98061063502462ec83fc80c30984311862505a60f3c2d1806114de29ec2d98a7880c307440e38bc717b22f3c09384e317d1017602b802b000200140d98051032610fc21b82d3088a0dbc0eb82990136409c1f2806d14ae418c153819f16f22d3409189e080af000400281b300a2064c21f8437088a015c1b780610136409c1f2806d20c62de468183f118fd015e0158001000a06cc13086a3097a0bfc0c9862908920b6421f843702be017402b817d01ea15bc5ef8ca503ee348202bcbd919e60db402b405d800a11cc0158001000a06cc0178fc90d4609840c983cf00760db46278bdf024e34842718ca5038a05fa015c001000a1a8c0c9805d17a600ac661817d09aa13641b6805719a21abc81383cf0cbd017600080050d4612fc028819306de0a6404d9027197601b41e78ff118d100ae0008005036600bc25e819302be2f4c0158cbb01ea0d8464b90270392168c52b402b800a2f4c0c9805d0056334432f808d879e11ca015c05d000200bc7e48005188a1a8c0c9862509c6325c66d81c9057a00aa033c625188a331c6618bd319761b7c26d84e31996325c2ab8cdb039200aa02dccd500931834692402f800a11cc000800503660b4c80b402d800a1a8c01684e1075e136c1d1402d811a019c27480050d4600040d98193087e1114745802d005e1b7c5348a57065a0ff2017c00500920ebc0178e8106ca0e8a017c067005e0014351800109be21cc07c402d805e00143518001005a13744398090805b00b40178005000221cc694402d805a016c024402d8a7600b2048ccf707de389a046c4730009) (ReplayFast.packedGroup 6 0x2fb4037cf010cf901a6659805519aa0004649806117da072c76486bb0e1201a403d806f1a0501a666a8001192601845f681cb006232cc02a8ec90d761c24780828f011201bc681833300d101be7718bec80d331fc65980550002324c018815705ae01dc61c80e51a2a0e6469c8245045220f44e08aeb023e032c33040638c4e1894658406199aa0004649806100d2018c0458cb300de079c69284c70c1a0d1c1a98d0319da0e648778d391a620364382406f811632cc0318cd500de0154038806d1a0631fc26887250d761c241f8832680df018c66a800119260b4c0ba806f0135022e0318cd50002324c169854b03b6309c037cc150082317c13f826701662412031c06119aa00040318c9280d3018466a8001192601a4031c1bd1bde06fc659854b00de08747fb806280d333540008c9305a601a465981db184e010462f827f203901a666a819500d234940f3809900ca3502034c0df19a9018666a800100d2022c6f78d2500c2350426180c480c3005c68a86290c4e037c65981610a96138c2498c1500c212d41c38cec81bf0004649849d098e183427b80d98e7a1cec73e87331d4a3d7c62f813918fd03160008c93093a183427b873d1cfa3a9409e8c5e8117005c0348cd50002324c3148627086e188c169844503ce022c65981bf100202646a084d5092612b422c84af1a7a0f8419f409985a616e41548a428117152c10e806080d33454034834d19d901a668a83ab06b23492031cced1a620e2c60a40619a6234541c48c14805b006428440258ad6150200fc2550d95005e00b878d018a007c012802d0492037a016c069002e01843dc80c5005a0c041818249075a1e6423182ef057e1f1a00bc0c5049201a400b8099021200b4245848508fa0c0424780fb01b2215c1e0808b10ba119414d87270e521014422869b0d2a41e4406806281b301a40308069002e026408987e905de042406c866c822701a408483c10226009c3fb411380d20bbc06781531c6a1c9c0c5401780d2005c06288d10fda0f040b588e504920bcc15f885880c720ec437803988aa33d200bc119002e16e42fc8069005a122c242847d003e123c0bc8507036e03ec32581b302260424016830105ea0bfc1e084ed08ca38847078e191b4a37ac700872b0996018c01c815904520ad433481a70b7614f47328f8082f3093406240f98782009e17882be802f0314013801f002e009407c8119049a17d208cc249018903e601680c5049203e42fc848b090a11f4181848f01f6421c21385ec82271214245848f08fa03ec06c819a81f317e4062848508fa0934124850701f21ffc42b84ed1c4503e6242847d018a0924016848b091e03ec6d38e29045237c2079c45502f903860c181c1039e37aa062c0c5075e01a407087950f1a017622b805c81c303cc07087e881e7038406283af00d2115c23287290d2a42a441840e180d203141d780e102d605e2070c0e100d2115406283af08ca1ca434a811301f2121423e850703a642a441984ed01e6363a089d0a90ff503e606283af00d2044c14d811901f200b418083031062226c3be80c9075a102422f88ac81f301a406283af02260a6c08c809901f205e641c87f702df115c85640f980d203141d781130536046422a84650e521a5407c90a90f9d03e603483af08aa11943938e3506020bcc1fb81510b72046c20180f882d307440e68d528233026418083030bc21e343e387a708ca1c9c394867b0d2a10c440690790f39044e06283af00d20264034816908aa044a070c24b018a0ebc034816b023203843c682ef0f3105ae0169086823303843cc87c7057e1ee2089c08b0e620782070c0e1107200e43be40e188aa119439387290d361a54854883119ea2082062c0e1091611f4299801705fe009470e80c5031d03ce059879481c3018403440bf88aa18fa049c2ed1a4d019e85390a480bb1cc465e402d805a0ebc034853b00ce017404980e108ca1c9c394869b0d2a02fc16082df0c8a21bc45385a901e503860848068817f051c61780ff03261e9a049c08b075e05a422a8d2708ca0b043e08ef70e51017605f80690132019c01683af090a11f41e1839d0aa6038402e90d70a0e09340498e63089e226c41280c185c605aa02ec06906020c1409d813d0876064c02e40bf8116235c034809903ae11f401683af090a005c01281d508ae11943948695197a20dc05f87c1049a02cc40d850709da363a033c0c1005a0e742a9864d078601a404c83cf075e019c034809902321cac33f87290d2a044c854824d106220841e387ce8233119420b84570fd9044e0348099079e121423e8301004e007c00b82ff060a00942fa850721ae020409d813d087608bc747819103da044c043836b10761b9c3e940c180d200b41d7853b091612142aa839d02321fdc3e3845708ca1c9c394869521520924060411980d20ebc08c4169811623a2084c45508ae1fda060c301060620e433d87ce80cf1ef420b87a6805b019c18082ff018214ec0338069005a1f5c22b81690e4e1a6c084909105de210a0b4c06904621192084c69b1c6a01a4016830106060bfc22b8153212203241d284630182223a033c53b00d20264016810906020bfc1bb806901320c04182813b0876022c0b781690f8e1e3403387c082df01a404c88dd11ae1fa4033c16f05e6019a0b4c0690782)) (q (ReplayFast.packedGroup 6 0x362062c0150189026e00a809a8133005404c408f802a023a045c0150115022600a808880fb005403e407b802a01ea070c015048d018e00a806280c300540304055802a0152014c0150051033e220864e80cf42940338e1b06ae35aa05ec3dd1bc6372c0e08d64810706fc6f540239c02378c0e18dca803b03840c18dc70392375200ac015003a033c12488350272234c3df83c102de1fba00ac0cf02c2058c0b281b7002a1f0c3c4824902e21e4c3b68720802b04e40db81b307820074067848d08fe058400a815f0046092407d8531017a06c41ee808105ce020a0dbc165019e05840b187b511b21f9412481710d2607da0d9c24b019d059673480ce81f7334c0d940cf819e00740e7405180a21192067c01d091a121c23f8161092203ec14680cf0f7e1e4c3c487970c3a0b9417781d302ca06cc72587c31966088c114879f036e3bba0e9c61d0f2600540af80231922334c05e8c1303a608143cd40cf803a005401180cf051e392c05e87a118250a3e40f885b091a11fc298877310a5033e248847f091a121c07d828d003a033c3f787610f990a3661b8c391c95035e1e080d683b7046c33b41b18ff206c42928d90803b00743da81db049609343cb80c10f25076e00e878f0c46076a13ec3c908be0246198809084ef40fc4f942739cbe16320bbc29f05b5027602f809d1f4905d61b98174805f00bc0e5817683cf01ac0f38fec84bb174412e82aa84e3006445c42698c2a00dc30d42678192046c8a74207800237ba102c205040d088e1148222848f188c722412985d204a2118c3ed0599022e22f808a837b06f42c3407385ae01ca117c46102fe1932110c461031d07b61e4816a831f063c327416582c6059431282da803b188c00a801d03da392c09c824d049205b43fe83b70f92087605981d883ff115485641f7a15220ba0f9cc5d1922099c66941ed8c46123423f8e4b087214cc73141e5a152115434a87291915078622b8d3483b705b472541d982f2075e0678e4683ab1154322418d85ca14941dd818c836f046c0db41d382ca057c82f8280839f123423f816302be162c297821e836f05840b282a68367335472541b181621fe20d6c4350a3106ae2f29160835316a480141a7930226142df89548343133449385231255066e17384570a5106560768193887a11920c7c0590c9905fe2f285df00a905e622b85c682d70ca421d415983ca0e320abc54d0a8e015209cc0470f5d047e2318e9c8233025c04a802880df18dc21884390c9a392c03741138b3a07fa084c5c504ea398c295805480b3136c731851100b103d628884dd00a903967948c671971037e2f982770bd9005e00b8f4081bb005c13840d9802e07ca062c0170ad1026e00b85908133005c882408f802e1522045c0171d41022600b85d280fb005c61e407b802e037203bc0171f1901ce00b8fe480df005c6154069802e436a031c0170bb5018600b90ae80b7005c7654059802e18e202ac017092500a600b80288077011418b4021a2fe2932003c001192633540308bed03960154003805b0042349424e803b00c6340c7bf8c7f06be01640178bcd1e0232cc3a08ed909ee130411e8d3880c700043408c92807700846a0861900423494003805b00c22fb40008c9300761a04681806302c203d473384b3047a0d7c6988d390aae2dfa031c05b19aa00046498bed039632cc0f481a080770084692800700b633540008c9300c22fb41698d3d050209a41af8b2c8043001c02d8cd50002324c0308bed03960b4c0318d41004234f4140861504d2159c596886903ee00ec1a48cb319da340c25780f48043005c0318d4100c22fb466a80011926072c01886290c4e12b403484930042136468190c7196501a60318d4100c22fb466a800700b60004649816119660a3c0fb887104ce0d5462f8e3f19d9018e00b800719aa000464986290c4e0b4c26a80630032184401b84931a7a0a04134886080b733542fc805b00c618146a0400780e6016c0308bed00e63494037816100d2340c07a80011926335401881cb050e001c69e84b919da0d5c19b813118fe19cc017407380de05840348d0301ea33540008c9300c22fb40e58031095a12bc69e8ced203e1ac437e8ca680d3005c03781610c52189c0398d2509b2124c0ee806880e70c740378001192601845f68627087e1894169844500e60aac34085f91d2101ce0008c9300c22fb403782a50dbe1a02037c28719aa0004649806117da072c1698cb305520a9c7bf806e80ab33540008c9300c22fb40e582d300aa0a1c0398cb3054e01ec037cd031e6601bc35d407380aa33540008c9300c22fb40e580310c52189c03a81a900fa06c40d68c391a062c9c0348d25069613145178f6f133501a666a8001192601845f681cb05a612b425784591a7a0d041348a3c80ab33540008c9300c22fb40e586290c4e10fc222805500fa01e46818c7f00d23504203829107ea291c5a481ab06820d2c59384af1a4901a603e8d0317da000464986290c4e18942718b270bde00642fc86811a49015600b8055003a3354314844905b210fc21b8cb300d235040398d0300f6023c2b78c7f0032186c25c828d1a4a2f74676407380d235046598cd50002324c0308bed039618a431284d100ee1aec65a9009044231fc0398c39045234e426d855480ef33540008c9300c2) (ReplayFast.packedGroup 6 0x7c124828e803f39a4006808d04ce056414c83d908ae11943938e3502f22c3420b8afc801b09240468159019a179c13381490386063c0828b11050e1194393801f0019041613380b3031e2c4457583f7024e060c14882291b12086c63040cd82b2032e13a8088801b1c9c3948e350d2a0a340bc80cd0196211c5888add0d7e1a5c0788125020a0032147c28f0bce099c0a484650e4e1ca471a869b0d2a05e42908b0d16222b74827801f15d50a561e083bd16ed0a3e5d38ba1161245ec501428d82f20cd4588426787720edc5d0406380c618520a4c1491415091e3878527072108be092800d8d1e0032114cadd004e2cda111c52d0a560152101c5270ac1056604e8ba5011a080c0ac8a08840b05e471a872708ae05f2101c09d174a02345d58a090216092458741d3897214e2032c61500ca186a04ec09d011a011c04683b71cd2179c0e941f788ca396c39141d383a61192079c1d301e5079e1de90ac83bf3ad485441d183a21d5a0e9ce970e510276046809d1742070e58583b7043a281204eceb701190026004809c81cb0024072400d801200320dfc0090cc106ae004865681bf3da406f417185c214a20acc457175605845614149938a03e450240c58406372a044c4630111023604688f6811319342e68088811b056404680c502920934486897512ee322c1da87290e561a543348463210e005429d89690ac2158c406851b09da251c6308978829305240acc45712e905264ba897b05ce14a44bb408d924625d422b808c818b25f4062893712ee42543c2871108ba322c4ba40f5a12a1dfc3b78fb881c71ba412886ca81c309546438032818b25d44be845d12ee09240288922811b25dc028c1df191500ce350877f19121afc2dc811b2009002e34987270eda0142004c03300121fc40058205011a428414d8228811b00cc00487f1001608143f5828f0822113c0af87dc80670024046878a8017002415e87f48013081422b82fd05f600cc004861d05ce10bc37581710d3a1ddc3948fb308ca3a6444c820507821e92004c0330016002410288a1082e102411188de8067002c004820508ae00cc30e82c9018a22c41e4846101c6237c20d888b01c2070c0a840e18012081422b80e081c70024111800a818b00cc30e8009040a115c06280e19c6a1c9c07140c5806618740048205081e222c1f682950592002c22b82f702a21d6c08d83f310fa175c12e8ce9061e0312019c00905f60bf410284570dd61ddc07080330aee3ecc0b8872901c50386102845705f60bf4217869d001203fc0fb8697022a21aa019c20508ae0bec17e842f0d52002c00483e701c20b0416f82e703a621ac08d905110fa1d6c45883c908c204fc89f803307fd0386102845705f60bf40b887290dd61ddc00480e121f2038e64588d481c3081422b82fb05fa10bc34e814902e21ca41c48464801700241028457057a0bf417d88e70c3a0b9c21786eb02e21a743bb872900a1002611780090792113c005846101c642d431b859301ea45840d580e081eb016407a83fc81c7113c731400b8012113c10284571cc60af4102851b02b2236a004c22f07da081422b82f705fa0be417d8247085e05c4354872908ca0ebc1468e0b05560ce415780090582074c13381528013081422b81710e5211941e082f905ee382c17d82fd085e1a74354800b001211c42358149037e038c07382eb029e36846b4812503ce1a4470c8df90e823f6a157c2bd055e42843e2428d840a115c12381710e520a3423242ab862a3a14149c4b90c69091e17c8d01045e08141238293113a1054194888885270be468082050836105c1948880848f0be468082bd040a4284123428d845e081414690a1076e0aba146c2bd040a091e452841506522232117c20505f20afc14682471a0208bc0da83b71a25091e102845702e21ca42328293057e091c146822f078206fc17582aa8527081415f828d08ae0bf417d82c5085e05c4354872908ca08bc0bc83c105250a3615e828d04090afe14d82bf057a0a6447142bf840a17e4123844f040a104415e822111690aee84883350d7e322429d82ba857b081417e82fb08aa42cc3948c8b01e61eda0e7c2ed039d0aee064811b0b72083a15cc54702ad0abe10287a5082e1eea08fc463023e0224138864c8557433c43d42a98bb2173c02a42a5879219720fbc2fd05f607da151c59d0c290a66231801481c3189406780e1089a144c731420f841e355a0e7c3290c8a190c29d85b9039d0a3e14787d882b30bdc17d83b502b2322a14ac8b10822237a149ce6910a90a3e20b87ea851b22d420488a4848f091c45784171125091e2088409113908be3d484090f4908a63ee84090fb1088e85088b0802b113c00a422188c60052102c0470f6107de7e68f2883af0fcc644408d8fce0bdc17d83b90119074e17e82fb085e1aa40a841cf9ece0b420e1c11b192907062f48402837f0bf417d842f0d521a740a980e302910236291808c836f167477541b3813e260a0d8ce011ada07146f5418f8166075c2e3418381e605fe72e852082e30bec17e86c482cb115422b8a0082c7119422a8457143a105c500404d809a05320b0c3c12159005600a818e82bf00541104157802a08ba08cc015023103d600a80f4827300540ab4109802a05fa02cc01500b103ee00a810881bb005406e40d9802a)))) (q (q (ReplayFast.packedGroup 6 0x93400d8427088610d400e850b06520e9c1d7837306da10ec1fe81bb1fa613541f08507096202f4038401d807e109c221801d049a006c09d816b08760f0c1008eb10085007601f84270892112c21a9087049a015c10b821b1cc605040da8eb10039015e01f84270706110c843801b00ae0ebc1e1839502d60de408d8131019a0c440224057807e0e9c19480e8803b085c109801d229a3d140988f9280a705a46b6403f807e0e841cf801b049a004402988a900d63ae476e80571d5a3f5c628405788be0dd40348ee11e420c6c1e481ed00ae0ff2034c24d057212f405540538036093401f839f074203dc28582010486010e6f48e1b1bf6071c06c403f849a14ec00d803f1dc23ab402182170e9a3bfc126802300d1010e029801b049a00fc049853b00d200040538ee11d5a3c8402184fb01fa21da021c1b10276010c0c882c70a7e00a43bd82e880d30edc32482f508ca087439390f11475014e00d824d007e3b847568f21012614ec10f851b00d2093401183b70c9209743618464807f117c049824d00363a7c32681050a8e042402982170e9a02ac043850b017a0ca40ba803e81573a7c0828023010f0edc22f864d0c4a05dc0388137010e16ac1424087816a039c0f982da80a7093400d8053014612ac10f4053814e09340298187030a12ec25e80cd0156006c74f824d020a05dc0d88081027a0f9c04383af09de0802043c199010e274422b84650e5619fc05980ee80a7029c00d8e9f049a0414029815681fb453475882a1053e06b2049c24d003607ec10a821108be024c07e8ee10aaa3ab419884db036a3e7c73141b58046050207ec1fb049a024c108821303f20b3c07e4157804605da07ec157049a006c0298177017a008c09e850b01fa04620bbc45f076e01c40f690630a1605da029c13702760334029831301d105de0da8dfb01b2386a049d14d1d3e107a022c16301261c9c20b8e35008901c60bb8070835b45347c990051dfe3b84818419388be100c1ff81c30542138c22388ce82f33ac48a681310381024e0bc82fa808b01140c986bf012628542a189ca83330afc10e89fb1d6e27fa0c9caf1043a27a20bbc417057904ae19684d5080503ee230914881ef0dec1bb84af1d59039e516821d132d03663068071946e08744d14045943a08745914041808a01041f1406d80da01c4831405b86523a6a01fc45f074a0e0c01f402d879a016c16b402588c21d7c73381f080370924012824d08be006c1e183290cb6088c012801b0786117c12681ad0c32016421c804a8037009422f824d055a006c016804b09fa10e407d402d805a039a00dc45f04ea188c0d686190c360164154859d087207ec0bb804b0026006c09580f70c7502a615480d90c29020e30c82f90c3501362b682790b69009601283c9049a020c16c802d1fa60064154838103f617748a690a100060504054837306da02f41f083e708720132054d0a105fe0ca422f83a50192004476880a903290136147804c805b176401640e78c2a0b6425684430a120cc42698198815307146f480e71b0100961268083015213f401284ff08be0ca432d805509d242840a081c9032500968a690190bba401401241c9a1420bfc04180a909fe117c194865b09fa01541c0808106e60e940648195876e06520c9c2ff070207ec05e800504320ebc7d384650a761ca439586950cd202cc0c940a98106093403284ad0c22142416c833109a6110c1e181988107093430c85dd229a186c850808304e2168c0a081b10c82008a041c24d0c3217748a690a1046605040118219042217647a5861b097601547d381b108e6415405440238046020c0e381cd1b8d06c60d881d11aca07246f14233849a18642ee914d21420f0c1008dfb1bd205040e38e1a80970ca432d804b044713f407d8223086618d430882d8809709d430c861b0bba1764154859d21ce08cc05a816a800b0b448948005063611cc025821e8107020c6ea41ad84ea18647a585d90552088c07d81fb0359064e2b18cb9163a081450b40a9812e0254040832905fe02a421d84ef079a0ebc08c805b08ca1cac33f8f35014d02a622f812b019a016c1c180a7074a02a41d7819301dd0bfe22a845714323adc50f4141876e0502027c04f0d410bf617a821d0ae602ba17dc9c3024e2ba20a0c2f5043a28e40798a3a81ef050407b42f989760aa217bc5170aa90b6630a8619095a0b6217ac9a7132a009c4d042e98666100a16cc45f0c320ff477683310a11097651a821d134100962ee86150c3212b42da8483004a406412e42d7888a159416d423387961594873805482ef0aa411990e6826704cc02d817682f3059423287271c6a05e4500802713f50b361e08a5e858b0b9c1664091a0f20b14219843101210b36027877e8353113c0d442c9876a009a080c4d502010b161118c608077168400c861a806f00dc70d835306be38346b5827100750b0e10082c1082a25cc4b6802712690b064998967004e258215fcb051d6e2c0215eca31133a042c52f42af91e6105447a42ab882e23f20e8c1d103610a46580841716350a3e000917081d30f0c10080e8851b13f427f805484530cc42ec840281d335ac0748da28387097c21d414982624012066c12f019904a65cc8415170504962df8128820b41a484e9160819b04ac014401f876a261a006c08d001a) (q (ReplayFast.packedGroup 6 0x119439387290d36320c7f989c081b302b401889cf163e115c00689410782119439381331c6a1d6c57a40ad806202b406c800d021203941db82f308aa45fc2bf84650b721c9c71a86bf02364014579829b15d10426204800c81b311544e689c918c209d4048852b1916271403187271a8a2702056c031164a0a6c0488b0708122c42018c031015a115c31581091f3a03cc48c40ad806226a44e789c908aa035c4774031806202b406c845702060392018c0d908ae048c0a6845720f21674218843501860edc8568465151e1c9c1fb80310b7210546c6867b0c260d9c54141239232014449d40d99352273c22a80d8813b025c04e824d001a114c0a0815705ce048c294893a8247015c00681231d6e2bba091c45305d6048c09d86cc82af0034229812b08ca1ca434a8f29027703fc09d4141812e027403790a10b1e045409dd0b70111027604e809681cb24fc14d8934815b2a3414d8a84813b4284056809d08a60394127813b0282175c8b381dd0c31050654089311d0e2bba09dc45305d6048c36680ff226e0222072c9a901b323bc09590ac815b4284056845701ca036409d8141127e053654681611639050614d81b715d104ee0918069024d039605684572142102406cc08d150e099c85640ada14226a44e280d911dd025e0568097139624f409d8a8b001a115c072817c827724f4082c45700d5039639387291c6a321c3ad825515e1025e07280ad012e115c7ce8919015f0b9c1db8731185d025e47789c91d0e03944d4405f80be025c0a340ad815a02bc5908457163a1044028800d151902be08280af16362c8c22b893d07820fdc23290ad0e4e2a2c71a800d07e61afa057c457018e02bc148410588ae031c14880af127a2c0c2048415161a003457c8e9f02be041457884330d260bac71a8151023605aa057c411082e003449a8161150902b64e589cd0822105c4e281a9138500d61718665015a051c01a80ae82673fcc394412b91de0f044e441258246049a084c941151e2c7c06b8b2481ef114c1db84650e4e1ca434d869501ee04246418f1b15e5042675b8b24820b42a454540fd882203f2081c3b7215903f62048b3081ef2c7c6418aee81db039453f40e9800a10440ac40e7956e105455640e58822003206cd0a90d2a1ca4229817c819f2b5c8548990819b10244b6401384a6065c3ad8123052d003e009800f0269016621c844100b2033a05fc25508b2141c7ac84d51d1102d6171909881570ad405540af820608ba02cc0590c99028e2a180a31745018e2ce8062815713b430740a9821a044401440a78d3e1d6a048c575012102960ad815d0dd1028e3c186d10f021b6c092409381261d6a04bc0f101c9025622a86930d2a1a7434d87290ef2424445f846480af16dc8b38057033d024e353878503e901be312859d18c209d4295806e810f07f47604083859e0a0a03ad0ad075e1a540164071896a0a4a035c3b703ed002e173800a80d30ed41db893a80c32624391892680b70ca4025405789be4062026c4331cc5012e34d8e3508be19ec35f8c890886076a01fccbd124d00de22b8050806302cc870401f876e007a017c031005d0036002800c805b1dfc35082ba8037169c31a401589da06f2008c0610c6900161248005049a117c0088eb1229a04c48314011802a00141268011003600fc0f68075027606c2008c45f002200542f0800507920934156827d05b216e4138801b015218a40fd8381005a0ca40f6811b027604dc05e81b1043213a43088fa71c7614ec21c805721ce09441da8086805b019410083c31a220b0401b83db0765006e00a80050022093448b80691de223aa00ad0a1002200142308015049a05e4016803f03da04ec00d403f8a1608041e18e1b1bd2071c6fd402d922223ac0cd891480470b9c2944005849a00140bc914d0262453475881931a96100a002c02d000a0044126807104de0ca403a81b1004604ec04b816b0806016c770915d1d1e0642002c011005a0934035800502da012c161400581060ca4008824d005a01ac22f80050276353c114816b0b72110c223805b009a14ec274837300ae00fc064801d20b2024a002c45f0652196c008824d00d606c405e84e909fe0a3410c82110702146429d8057075e0012049c0bf11ea0b1447f40879276255c4c581970539015e2f0805708ca1c9c395867b0cd2158c4c5408380220b0c016c4610c9e0ae474f90a1049a004413780710036025409d813d012e198c0b5802d030a1b5c01140758652117c126822d00b605ac1fe81312059016e19480110886097c16880c9075e016a038c913082e242a02dc05700b60bcc17789408097117c025404d8c36008c04184bb009a439a035c91112060b2448b4069921224444818917004f0eec013405b815e015e47d88ef004e2402022c98911fe42544c8403f86523f7c01f4043901a23c201fc32908be43f402d8f1105ed00761da898a80230924008401b9d3e04140d880a30179004600e80c90022020422f803f00d609344548329014a0ebc076867f0e56421c00d813b03da058a008c01b049a015c2858329003a3d4c00880c9007e421c22f8043017a12c40a685070a7e1354095832f07fa046c05283c9075e011202bc01d019200fc843824d008600440d88207213601d47f58eb1045604cc2014043876e0bf200ec03f08be) (ReplayFast.packedGroup 6 0x17740a4404d93fe10247c2815880533adc4db400f84ca3e7405c40018002003c014811504f616a4165828480530004014826f009a01cc77e404d80520004137841100e60232004c6bf00120cd2014c001001e188c026802908ae014c163807100da42b41de83c100ce2dfa038c001001e188c026802900a60b1c20b806d0836115c85683c100ce2dc2036c06700e1014e22b806d00a6115c85490ad0d260f0471a8ba90eb62d92029c053158101b62088417156205845c44029800202041ec80b9058e02c485486990cfe03bc1de83c100ce27ba007c00f000201e40ac82c70052263420d806712c900a60008029022a003c03c8159201e15dc036807d08ae0b1c65187770e221194033820080fb3e7447f407980da003c20880779f3a2632036c029001e0004494841b021e019c48f4029801e00041378073000e0562007c00f0052010622b81028053003c01f81150002043c80785770052106c0338276805340fc50d400f807e0454000808100ee003c087900f118a15dc167809700f205641e4845f018601b406d8029008210d421180c908ae065203cc41115aa2a940538fb280ef00fc00089b90836043c03389ae807f000401f80771736102420a815900e62e1203bc411082e106c0ac807316e900fe000803f020a014c0ac807100e70b1c033407181ce105c03e406782820462029c40908222ada007c00f000100fe13280b921521a743bc803e809b095404388c48043115450f400f84aa1542003c4111df900060008623000e003c088816d015a08d41478fad00a61ce431a400f827e001c000800f02da01cc0978021015a02f40d881890a16141c26a84811dda433402640218c4606e426c8e7900a609e401e8634801f188c12a80bf02da0512003c0010c4639a40038115022204dc0438021001e037403b83af00ce13bc038831880ef19240b187270e521a6c34a8143027642b40ab400f878a003c52d841714d1003e204917f1489001e0008e69027e1924003800f0352046c0108077075e019c0388c9d050a165404c808b0192053c35086a70d2a1e140a18417059a04ea03bc163024e1c9c5278e350d7d00864ce84171345003e08d800f2296031c12b815d0a7616ba003c13f0c46095401590511eca04c43558bb90b2a327405f812d022e0df400380770736089c1314007835e138474440019cd200040108007022a044409b80ad014205641e283d9081210448bf8b54800f0084000813f00e6001c1e4900f0b5601e405e81b1056e141c7e9843109ae3e6a03cc3c904e63d6421882b700a5001e0008e69004204fc039811b02b6117c00380bd036212c42858ead0a0e44a419484d5075e3d9c0b183ad0e52032434a82dd06fe42a405c4073801e452c056825700f204d2010ce69000201cc0868115022204dc010807b014201fc0a080a880e739a4324813f02360394087900f0b56165c04b815d000e0554122915300e60cc40a64155819201ec0aa8067062214d20aec00f026a452c167815c81cb192409f811b0042056c03384650e4e1ca471a86950ede050c07284170d7e298a033c3af2252142c033415b993a074c1424067875e019c1be847882ab119416e87290ede0392003c23d000d00860ac83c507b2104401040a19cbe100c286871d08f63f02029c0a100a63592050c0a1072e372a050c1cb02d23752003c45f1cbe08ec12f8272800309540008137010e40141538445000e05ac050400184aa41447b2813f0d562ee4000813102aa096c1208e891df239e469f822719a6181477e4155800209542cb809702be3b0403b8155046e056a0afc44708720ada096c3790b05021e12a812d010e02a20aec26d0e95055e515904f1445050e0ab8a28810f050c043415b89c205320abd0a91225053612f8405056d051673c81b08283030c06d413b922e413c483413387d62402095c3c10776259204ac2e70129048e1dd8464820f023c11c8f6881cb2684072899281371be404d40ad83623ffc05e40978b56165c04c404ba00a03fc12d403f8e42025a012c00d00d6009401f80ad00962afa056c457076a063c046404b83c2023201fca05005b003406089b2804b01ac01280ad000a0814083803f13161a4c34a804b05aa00b2083c2c9018224b2056c06b004a081422b80ad00c3001407b872919160184726803e81ef068434a876f197a43e449540ad88c242840d4864f0c9a14ec2f290bb076a322c39586690ac2146c008402580d60014056802501ee041c084c9b71d6e26ea083c7610182285a056c0ad01ef23b406088fa815b02b44db80f9137902b61db90ad018202b203ec41b155100967d08461000a057c3278433049e19342f285df027201f42a3801103024334142813d004a07a204ac095028d03b650b88ff01f2287a072c7211349013e173804e81b3248420b8928817326e420b89b0815b115450c40118cb2004204ec0b9020e051204bca15082e27ea035c031125e2b8404b8031013a01ac14d840915b50276006803114fe2b840188037137d01ae0188ae3125e01ac07640979d6e2b92035c031137e115c04b806b15c9025e0188ae3137e42a4349869b08222b7404b815f15ce413c644841715b216e43b28ada812f00c4227841715b500c604b809d01ca03640568031001a0384315917f01ee24c2072c0d9015a00c422a800d0256))) (q (q (ReplayFast.packedGroup 6 0x10c016805b02b24284027841b13e63a1c479405b88a6058420788f2809f23f47438a1a808700b414c800e805b010c02783bb005a019c02d90a9031a23fa033c6950d3a1ca43bc846508aa020a016c00f0086013c14d802c80b71154099404f91f628641de81fe808702dc479402d8836287422a816111f9003e016800f1362248422b800101022a42020c183011900de0278066801f003c01b802d0086010422b80d900da2032021c02d001e022a020c417159d003e01b802d0082016c021800e80b7115c0008a9b00462a5a020c03708ae00b4020805b214201cc406869508121ca40c58abe80b700b401b8041001f115c02d800f05e6115c40680990d261a54204811b1c6a1a6c39481530c86075423280c90b7214ec1d783c1041e2afa007c00115a6003c036c3c10e61016e496805b082a247a020c45700022a5c48d83c102161194035872b049619fc3468a211236030c0598d7d01de072c6c44037805a26dc0168001135623b41e0880d082e1a544dc8729081211944d98455214226f2016c02d006e01b402088f521521a6434a86690e5227ec4fe841113ee0f040b1908f0a76080a038c70d0ed901b60168037008227ec0b0845302ca42844fb4037805a23d401b896c80b72034204869300b60232021d0a108120562016c043005a01b40208417142901b602180a500860004016806d082e058422a8a1d1cd201e44e5406d80da105c5a0406d814a105c4ed4043805a42e401b82ab005b00b422b80710206010a016c071008600b485486930d36102450290a106522864329845513ce01b4856402d82c2114422980a12142193c01685531389028622a8429078204cc0588075848e1a62021c001008601d4204808d214202844c5880d00b61a4a050c001008601d422b80a1191501d622b80511295010e47d80430d2a1ca4204808d21421784645407180ea42f420a841713e2115c03890ac80eb000420a80a7081202a405690a1016e115c05a845700ea203205bc9f503ca27ba05ac161025102b614a816f13d502a64b08037055d029e595894313a6029622b816081430e4c394409988ae069204bc13103d902566458465076e249a01ec4090079022e0008a91082e2a62041ca190e42287a01cc9d913be00e40354081876e017a03fc12300131c9c71a86bf0e521a5417185810cca02dc0788e350c3e0bcc052800880f738d434d81d70d7d01e68269037016901c61db842c80cf0004496805f153901961e0805f82fe119202bc98b00a224b201ec4111729003e406894f21522a72000c057007a09840078001004a114c1f680190812017c47a89ff01ae27ea02bc03d04c200040078025081e10244d78071136100f602b82610002009420784090079017e2d191410c5e194201ec03d04c2000401882ef001e0094229806705c6017c0018fb30e4215dc30d896d2282078c328405f92e201c44b240578002003c02f806522ce015c0ee901080cb019402f40718b464404328406584aa00f4130800f000200941f680eb081201c40708ab880bf017c130800f00020094018824f081201942d1862f22810196039810b1569017e1308001004a00c402f917f123a45ec551405f925a042c569403d84c2003c000802507da006683c8439086231842ce86230c2a186c00c8f730c9e00f429984890a2a3b042fb400f80be0984000802508a6003c20880511429003e130805f0002003c012405f80be0984000802500621044032806700ed019620882051251017e130805f005616a4000803105de045401284530822403c03281511c6a1c9c1308001004a114c00f846480cf077c787405f84c2000401283ed07b209840008031004a0fb402f8e2b003e076477e405f84c200042088024801f10444dc40038eda1ddc71a866b02a238d430e8153014a017a000c003000219448a08181022a168c0418ef301d6096412b800e80cb046c0f78230809f0edc496400f813201ec8a34003809e000c03289bd001e00fc05c40658006013c00789b700ca167403389ad05da0ed4885857e80cb000c05c804f801e000401f800f0002013c032407195761024562406580ce318401e824b0546044c12c85f6809f003c00080030b3a115c6309079086a092c30d80651ee6013c84f8464809f41e421884330e4e1cac646866915a624b41e08288805f27ec2048a048007003c000803f0b3a013c63080c30a360a8c134861b000601c405890a91b261a64364820b02ce0a1409b813d1af200bc6a140718bc2014447d40678c46021c0d1404f88ae013c01b810312d9013e027800f0002102401b80411316023483c8cbd086610c4159404f801e000401fc59d20f2318421891390c9d00061258000801f003c01f88ed001e00fc0388079124224b4493804f0812105435f8095011a247c08d80ff058e019c09f4079807e003c039c92101b21024850808c80e300fc007892a807f00fc007807c80db0ebc0e7405388ae0082026c05f0d7d00fe00784571f3a00860288988801f003c125803e801f003c0108e69009a05642048abb157245fc0708a9e809b0984029804d15a22ae45538ad70782105409383f7155e046c45b404d88ae0b9c02683c108ca1c9c3948e350d2a1dbc7948fb307aa208c55d86bf00be0cd2026c0f315a50086020800f8212003c74a8a17078242b4026802080a7) (ReplayFast.packedGroup 6 0x1a9c35f8035003a14ac00b84391cc5000e0108025011a000c01b8011001a0014070800f018e10340114005a2fe00b2001c08d0042009401f801f000600b4002875b00461a84063876f001e3ee401340038042009412a800705de00ec00782e7190e1a840018ee50012046c025403f84c200da01dc0c7000a008a001c021001e0bbc08a83cf04aa098482886ab0aee165c7d9813901f6023422d8002807300e476a4029818239a40154025804a003401080070052003c01d801d04ea009c2a1803718c20244295808d00c6024c0164029800e0094006802101ea00a2012c025006d00ee0608028804f00c401440199f3a0072003c031008200fc021803b0492001c00e8013008a00b415882b5003e004483c8027086610c4010800d00320acc65e40458c46011401b4043808200fc01ec00f0076004c01e80d5049200740038e69001a00dc021802d004201c487c40438086095404d82808087004c014801119c613b400f8f65017e3494043403b806e004c01e80d5000e00ec7b28285008616742d385a9004600a4023800d000a041c847808c8087001c01d827f04a20a142bb8f65005a00f4124801d001e1874172802105d61d4c316876d018a1ba201dc03d01fe00ec02181150222092431a8023003a39fc06180bb1b0e0f446c140438492001c01e804901fe004c06a801d1f5a07ac05d804280930b4c3118629198e45ac14040478c7a004400084ed1c120404700403d849200f2022c0871ec9010e171814b0419001e0188249007a001c00f82492092411c8428e031b6e09ac7124007800e092400e802902ce0672020c24b007f00c4015403d803a149c0144009800e002400889ed004500ee024800880731dfc3c290590d2a1dbc353857d0099000600081a6806f000404240318002011a017c0010f5900b600089548057000449c4029800225fa011c00112d5008600088f8803f00044a4401d80022492009c001121d00460008980801f00044c1400d80022612005c00112bd002600081b2800f000404f40058002027c206898080030034002800b000e28640048011001e002c0028001140a001c50c8009076e2724178857f0b92279c015818313b100460798a16801f0014000802f0017003c0058020801f001c00085e70012001400889cf0026031c007401181f20042009c00700ca277a007ceb701d9002e0028007001200042f38c8b0e4e1a6c3948695001600c407c84091401002e0038521007100260028007120223ec16488ee800b00140188205001600140048007131645fc4ab82550062104400980eb0199002e0028031021600c4164800b0012115c003800f00462642007c0070056256c00e8124801700c41648007001e25ca002c005040a002c008c18300d5002e0358457000e019458f400588ae0014005806b02e224ea005c001011a00141778457002245fc30e82c91296255c170801f00150046003894f02e2262a002c001011a115c0038005128224ec645807b0e4d00160028001011a0044009829b00520b2400080cd011900a614d8007081225ca009c007131e0b244c34011800e26441648988800b0004208808c800300140004007800e00361248000800f00a40038013000200340028221089e03f4231864d210e153402c8011042a037a014c0290025001e00980070053032c0004007800e00860068000800f114c16f8013005208842278021000e322c3948695101a30bc47a402188a601a402f8020800f042c003402980260884227803c802700a40098001000a056422980ae8053004c000802900020014173823f02b100a60028159082210244c3811f12d9004e000800502b2114c009806b127e019458e4013800200140ac8029002600b408589dd004a00140ac80290216104450d402d878200140ac845300bd004e00088ff002625340168025131900b607480008027118c0028159005a420c126811f12b20824009402d800a0564208898c805310442048bbd023e2e5a013c06f007d0096231808900761932003c3ed000d004e49a89510026242a010c93d081a24d200dc2550036169c819401385620bbc009401f9c6a1a6c0718153044a4242007c4090013098401240018012003c000801f08ae0254394869501ee3c6c2908a9a803f26ec01488ec801f0024007829b089e08840138457006e00840008201003e3bc4208802c80430024007844f0442009c22b8037053600042328727054a0084016c0411525008622b84650e521a54393869b0002104401085211531009e00089ab137a060c4764021925a16f44944009805a115c0818009005a008403b841102b2115c0304009801e00b40108009089e088422b810308ae015c778808d0822007c02e4021801e047c016800f00120a6c7ce845700a605848548bbf0d263bc40104009805a115c004810308ae01444b0402180f60562004cf9d005a115c0f380090042003c2278221005a106c22b81e7130e263c013845703ce261c03f898e801300b422b81e7001e0a6c021802d08ae262409584650e521a54393869b019e0114004404384d2167c044402d805a013c0168043085201f405890a9078201d2021c16100f900b6016800f0536113c02188fb142a42a434982210d362864827841113ce025c5024043801e113c110805101421782016c043005a013e7ce8a16805b)) (q (ReplayFast.packedGroup 3 0x2e015802d00261b7415a828a8013001c315824b0079001e01b8005000600940138007001200a400e4009804a000c0028037000e118432685df211e14ec0078027005a00445fc824d1182023c00980150055001e00780c70046009c1308021005a0bac1f68011005e0034000845d0c8641643bf87810f0a1a5433386a70d7e0474090800705c60074124802b013a028c0688013035606fc0bd84190e061ac4005832102e60ca46e840078236051c07f80ab002607bc20c800a800b00dc0018e9f001a0a1c1f68021005e09540708033000e003c34a81310352006c3119005004616e42f185eb1912416402a878501a6) (ReplayFast.packedGroup 1 0x31005e00940088021000a00b401b8261000e0b9c001800d000200e2001c009000611840038005004a0044005824d0031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27112 : (runProg 6 (evenMask 217) (s27112,get4 s27112 0) p27112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h72 h76 h80 h88 h92 h94 h96 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4274,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z5297 u79 79),Z1095,Z1095⟩,⟨(R Z2238 u108 108),Z6072,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3060 44),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z141,Z4563,Z141,Z141⟩,⟨(R (R Z1355 u92 92) u94 94),Z5419,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3399⟩,⟨⟨(R u14 Z465 14),(R (R Z4783 u72 72) u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5568 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R (R Z6599 u64 64) u128 128),Z2669,Z2669⟩,Z3642⟩,⟨⟨Z924,(R (R Z4895 u72 72) u112 112),Z924,Z924⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5784 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2962,(R (R Z6970 u64 64) u128 128),Z2962,Z2962⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5314,Z1148,Z1148⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6128 u92 92),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z4667,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R Z5449 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2528 49),Z6420,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3462⟩,⟨⟨Z529,(R Z4806 u72 72),Z529,Z529⟩,⟨(R Z1787 u39 39),Z5584,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2745,Z6668,Z2745,Z2745⟩,Z3739⟩,⟨⟨Z958,(R (R Z5204 u79 79) u120 120),Z958,Z958⟩,⟨(R u103 Z2022 103),(R (R Z5853 u112 112) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2987,(R (R Z7144 u64 64) u128 128),Z2987,Z2987⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,(R Z5347 u112 112),Z1186,Z1186⟩,⟨(R u109 Z2321 109),Z6184,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4699 u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 Z1468 29),Z5496,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2576 49),(R Z6510 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4825 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1822,(R Z5647 u120 120),Z1822,Z1822⟩,⟨Z2792,(R (R Z6712 u64 64) u128 128),Z2792,Z2792⟩,Z3799⟩,⟨⟨Z992,(R Z5223 u79 79),Z992,Z992⟩,⟨Z2050,Z5935,Z2050,Z2050⟩,⟨Z3009,(R (R Z7361 u64 64) u128 128),Z3009,Z3009⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4430,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨(R u109 Z2420 109),Z6238,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3325⟩,⟨⟨Z354,Z4724,Z354,Z354⟩,⟨(R u29 Z1507 29),(R Z5517 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2615 113),Z6552,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4864 u72 72) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1845,(R Z5700 u112 112),Z1845,Z1845⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6831 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3855⟩,⟨⟨(R u88 Z1027 88),(R Z5248 u79 79),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2183 u108 108),Z6010,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3038,(R Z7585 u92 92),Z3038,Z3038⟩,(R (R Z4234 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1117 u24 24),(R Z5301 u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z2243 44),Z6084,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3067,(R (R (R Z7732 u64 64) u92 92) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z162 u12 12),Z4579,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1362,(R Z5426 u112 112),Z1362,Z1362⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3418⟩,⟨⟨(R u14 Z478 14),(R Z4789 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u38 Z1729 38),(R Z5572 u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2677 u120 120),Z6612,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3649⟩,⟨⟨Z929,(R (R Z4899 u72 72) u120 120),Z929,Z929⟩,⟨(R u38 Z1940 38),(R Z5839 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2970,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2970,Z2970⟩,(R (R Z3982 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4350 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5324,Z1167,Z1167⟩,⟨(R u45 Z2303 45),Z6148,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7851 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z247,(R Z4674 u112 112),Z247,Z247⟩,⟨(R (R Z1408 u92 92) u95 95),Z5466,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3467⟩,⟨⟨(R u76 Z541 76),(R Z4810 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u103 Z1796 103),(R Z5593 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u38 Z2754 38),Z6676,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3759⟩,⟨⟨Z970,(R Z5208 u79 79),Z970,Z970⟩,⟨(R u103 Z2027 103),(R Z5857 u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2991,(R Z7204 u92 92),Z2991,Z2991⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4400,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 (R u88 Z1229 88) 96),(R Z5358 u112 112),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3254⟩,⟨⟨Z300,(R Z4703 u112 112),Z300,Z300⟩,⟨(R u29 Z1476 29),(R Z5500 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2587 49),(R Z6518 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3531⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z4833 u72 72) u112 112),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u44 Z1827 44),Z5666,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2828,Z6742,Z2828,Z2828⟩,Z3823⟩,⟨⟨Z999,(R (R Z5231 u79 79) u120 120),Z999,Z999⟩,⟨(R u109 Z2110 109),Z5968,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3018,(R Z7516 u92 92),Z3018,Z3018⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4458,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,Z5405,Z1322,Z1322⟩,⟨(R u49 Z2492 49),(R Z6252 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3335⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4732,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),Z5525,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2628,Z6563,Z2628,Z2628⟩,Z3589⟩,⟨⟨Z894,(R Z4883 u72 72),Z894,Z894⟩,⟨Z1851,(R Z5704 u120 120),Z1851,Z1851⟩,⟨Z2916,(R (R Z6855 u64 64) u128 128),Z2916,Z2916⟩,Z3866⟩,⟨⟨(R Z1039 u92 92),(R Z5255 u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2187,Z6024,Z2187,Z2187⟩,⟨Z3044,(R (R Z7611 u64 64) u128 128),Z3044,Z3044⟩,(R (R Z4240 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4296 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1122 88),(R (R Z5305 u79 79) u112 112),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z2248 44),Z6096,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3080,Z7760,Z3080,Z3080⟩⟩,⟨⟨(R Z166 u12 12),Z4650,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨(R u113 Z2519 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3428⟩,⟨⟨(R u76 Z499 76),(R (R Z4795 u72 72) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1753,Z5576,Z1753,Z1753⟩,⟨(R u113 Z2708 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩,⟨⟨Z933,(R Z4903 u72 72),Z933,Z933⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z5843 u112 112) u120 120),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2976,(R (R Z7030 u64 64) u128 128),Z2976,Z2976⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4356 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),Z5333,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2313 109),Z6156,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u14 Z261 14),Z4687,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1415,Z5488,Z1415,Z1415⟩,⟨(R u113 Z2552 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩,⟨⟨(R u76 Z548 76),(R Z4814 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u103 Z1808 103),Z5635,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2782 u120 120),(R (R Z6688 u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3764⟩,⟨⟨Z982,(R Z5215 u79 79),Z982,Z982⟩,⟨(R u38 Z2041 38),(R (R Z5863 u112 112) u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2995,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2995,Z2995⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4404 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5375,Z1254,Z1254⟩,⟨Z2382,Z6214,Z2382,Z2382⟩,(R Z3263 u95 95)⟩,⟨⟨Z314,(R Z4712 u120 120),Z314,Z314⟩,⟨(R u93 Z1494 93),(R Z5504 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2591 49),(R Z6528 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3540⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4842 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1831,(R Z5688 u112 112),Z1831,Z1831⟩,⟨(R u103 Z2832 103),(R (R Z6778 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3830⟩,⟨⟨Z1009,(R Z5235 u79 79),Z1009,Z1009⟩,⟨(R u44 Z2150 44),(R Z5986 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3029,(R (R Z7538 u64 64) u128 128),Z3029,Z3029⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4474,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,(R Z5410 u112 112),Z1329,Z1329⟩,⟨(R u49 Z2497 49),Z6270,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3352⟩,⟨⟨(R u1 Z408 1),(R (R Z4771 u72 72) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),Z5529,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2649,Z6578,Z2649,Z2649⟩,Z3596⟩,⟨⟨Z901,(R Z4887 u72 72),Z901,Z901⟩,⟨Z1860,(R Z5770 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2934 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3875⟩,⟨⟨(R u29 Z1056 29),(R Z5274 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z2198 44),Z6036,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3048,(R (R Z7632 u64 64) u128 128),Z3048,Z3048⟩,(R Z4247 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4300 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1134 88),(R (R Z5309 u79 79) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2256 44),Z6108,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z7786 u64 64) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4659 u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1382,Z5440,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3455⟩,⟨⟨(R Z510 u78 78),(R Z4799 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1762,(R Z5580 u112 112),Z1762,Z1762⟩,⟨Z2731,Z6656,Z2731,Z2731⟩,Z3729⟩,⟨⟨Z944,(R Z5196 u79 79),Z944,Z944⟩,⟨(R u103 Z2009 103),(R Z5849 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2983,(R Z7096 u92 92),Z2983,Z2983⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4368,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1178 88),Z5338,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z2317 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R (R Z4694 u112 112) u120 120),(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R (R Z1434 u12 12) u32 32),Z5492,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u113 Z2556 113),(R Z6498 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3503⟩,⟨⟨(R u76 Z593 76),(R (R Z4821 u72 72) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1818,(R (R Z5643 u112 112) u120 120),Z1818,Z1818⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z6700 u64 64) u128 128),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3774⟩,⟨⟨Z986,(R Z5219 u79 79),Z986,Z986⟩,⟨(R u38 Z2046 38),(R Z5867 u112 112),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2999,(R (R Z7291 u64 64) u128 128),Z2999,Z2999⟩,(R (R Z4036 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z5380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2394 45),Z6224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3320⟩,⟨⟨(R Z326 u39 39),(R Z4718 u120 120),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1498 93),Z5509,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2605 113),Z6540,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4847 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1835 44),(R Z5694 u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2843,Z6810,Z2843,Z2843⟩,Z3843⟩,⟨⟨Z1019,(R (R Z5243 u79 79) u120 120),Z1019,Z1019⟩,⟨(R Z2161 u46 46),Z5996,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3033,(R (R Z7565 u64 64) u128 128),Z3033,Z3033⟩,(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4496 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1342,Z5415,Z1342,Z1342⟩,⟨(R u113 Z2507 113),Z6280,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4779 u72 72) u79 79) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5548,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2653,Z6586,Z2653,Z2653⟩,Z3633⟩,⟨⟨Z908,(R Z4891 u72 72),Z908,Z908⟩,⟨(R Z1868 u108 108),Z5776,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2952,(R (R Z6931 u64 64) u128 128),Z2952,Z2952⟩,Z3879⟩,⟨⟨(R u93 Z1076 93),(R (R Z5293 u79 79) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2232,(R Z6058 u92 92),Z2232,Z2232⟩,⟨Z3052,(R (R (R Z7704 u64 64) u92 92) u128 128),Z3052,Z3052⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4276,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R (R Z5298 u79 79) u112 112),Z1101,Z1101⟩,⟨(R Z2239 u108 108),Z6078,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3061,(R (R (R Z7726 u64 64) u92 92) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z147,Z4564,Z147,Z147⟩,⟨(R (R Z1356 u92 92) u94 94),Z5421,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u113 Z2512 113),(R Z6358 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3401⟩,⟨⟨(R u14 Z466 14),(R Z4785 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5569,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2674,(R (R Z6600 u64 64) u128 128),Z2674,Z2674⟩,Z3644⟩,⟨⟨Z926,(R (R Z4896 u72 72) u112 112),Z926,Z926⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5785 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2964,(R Z6982 u92 92),Z2964,Z2964⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4341,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,Z5315,Z1160,Z1160⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6132,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7842 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z4668,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1402,(R Z5450 u120 120),Z1402,Z1402⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3463⟩,⟨⟨Z531,(R Z4807 u72 72),Z531,Z531⟩,⟨(R Z1788 u39 39),Z5585,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u38 Z2748 38),(R (R Z6670 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3741⟩,⟨⟨Z959,(R Z5205 u79 79),Z959,Z959⟩,⟨(R u103 Z2024 103),(R Z5854 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2988,(R (R Z7151 u64 64) u128 128),Z2988,Z2988⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5353,Z1193,Z1193⟩,⟨(R u109 Z2322 109),(R Z6190 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4700 u112 112),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1470 29),Z5497,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2577 49),(R Z6512 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3524⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4828 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 Z1823 44),(R Z5648 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2796,(R (R Z6730 u64 64) u128 128),Z2796,Z2796⟩,Z3800⟩,⟨⟨Z993,(R Z5228 u79 79),Z993,Z993⟩,⟨(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),Z5956,(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120)⟩,⟨Z3011,(R (R Z7369 u64 64) u128 128),Z3011,Z3011⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4444,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1309,Z5402,Z1309,Z1309⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6242,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3326⟩,⟨⟨Z357,Z4727,Z357,Z357⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5518,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4865 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1847,(R Z5701 u112 112),Z1847,Z1847⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6833 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3857⟩,⟨⟨(R u88 Z1028 88),(R Z5252 u79 79),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2184 u108 108),Z6012,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3041,(R (R (R Z7587 u64 64) u92 92) u128 128),Z3041,Z3041⟩,(R (R Z4236 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4293 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1118 u24 24),(R Z5302 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z2244 44),Z6086,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3068 44),(R (R Z7740 u64 64) u128 128),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R Z163 u12 12),Z4583,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1363,Z5428,Z1363,Z1363⟩,⟨(R u113 Z2516 113),Z6378,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3422⟩,⟨⟨(R Z483 u12 12),(R Z4792 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u38 Z1730 38),(R Z5573 u120 120),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2679 u120 120),Z6616,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3651⟩,⟨⟨Z930,(R (R Z4900 u72 72) u120 120),Z930,Z930⟩,⟨(R u38 Z1943 38),Z5840,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2972,Z7006,Z2972,Z2972⟩,(R (R Z3983 u72 72) u79 79)⟩⟩,⟨⟨⟨Z35,(R Z4351 u112 112),Z35,Z35⟩,⟨(R Z1169 u24 24),Z5326,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2304 45),Z6150,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3158⟩,⟨⟨(R u14 Z249 14),(R Z4676 u112 112),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5468 u112 112),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u113 Z2549 113),Z6436,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩,⟨⟨(R u76 Z542 76),(R Z4811 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u103 Z1797 103),(R Z5613 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2769,Z6678,Z2769,Z2769⟩,Z3761⟩,⟨⟨Z972,(R Z5209 u79 79),Z972,Z972⟩,⟨(R u103 Z2028 103),(R Z5858 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2992,(R Z7216 u92 92),Z2992,Z2992⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4401 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 (R u88 Z1232 88) 96),(R Z5359 u120 120),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R u109 Z2326 109),Z6204,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z302,(R Z4704 u112 112),Z302,Z302⟩,⟨(R u29 Z1477 29),(R Z5501 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2588 49),(R Z6520 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3533⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z4834 u72 72) u120 120),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1828,(R Z5668 u120 120),Z1828,Z1828⟩,⟨(R u103 Z2829 103),(R (R Z6747 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3826⟩,⟨⟨Z1003,(R Z5232 u79 79),Z1003,Z1003⟩,⟨(R u109 Z2121 109),Z5974,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3023,(R (R (R Z7521 u64 64) u92 92) u128 128),Z3023,Z3023⟩,(R Z4192 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z5406,Z1323,Z1323⟩,⟨(R u49 Z2493 49),Z6256,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3337⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4768 u72 72) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),Z5526,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2645,Z6564,Z2645,Z2645⟩,Z3591⟩,⟨⟨Z897,(R (R Z4884 u72 72) u112 112),Z897,Z897⟩,⟨Z1854,Z5705,Z1854,Z1854⟩,⟨(R u113 Z2921 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3868⟩,⟨⟨Z1042,(R Z5271 u79 79),Z1042,Z1042⟩,⟨(R Z2188 u108 108),(R (R Z6026 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3045,(R (R Z7622 u64 64) u128 128),Z3045,Z3045⟩,(R Z4243 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4297 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1124 88),(R (R Z5306 u79 79) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z2250 44),(R (R Z6098 u64 64) u128 128),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7762 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z167 u12 12),Z4651,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1374,Z5437,Z1374,Z1374⟩,⟨(R u113 Z2521 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3451⟩,⟨⟨(R u76 Z500 76),(R Z4796 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1754,(R (R Z5577 u112 112) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2713 113),(R (R Z6627 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3710⟩,⟨⟨Z934,(R Z5193 u79 79),Z934,Z934⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5846 u112 112),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2978,(R (R Z7035 u64 64) u128 128),Z2978,Z2978⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4360,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),(R Z5335 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2314 109),Z6160,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3201⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4688,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1417,(R Z5489 u112 112),Z1417,Z1417⟩,⟨(R u113 Z2553 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩,⟨⟨Z554,(R Z4816 u72 72),Z554,Z554⟩,⟨(R u103 Z1809 103),(R Z5638 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6692,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3765⟩,⟨⟨Z983,(R Z5216 u79 79),Z983,Z983⟩,⟨(R u38 Z2042 38),(R (R Z5864 u112 112) u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2996,(R (R Z7256 u64 64) u128 128),Z2996,Z2996⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z4406 u120 120),Z87,Z87⟩,⟨(R u29 Z1255 29),Z5376,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2383 45),Z6216,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3317⟩,⟨⟨Z317,(R Z4714 u120 120),Z317,Z317⟩,⟨(R u93 Z1495 93),(R Z5505 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3542⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4843 u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u44 Z1832 44),(R Z5689 u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u103 Z2833 103),(R (R Z6805 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3832⟩,⟨⟨(R Z1012 u24 24),(R Z5237 u79 79),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u44 Z2151 44),(R Z5988 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3030,(R (R Z7545 u64 64) u128 128),Z3030,Z3030⟩,(R Z4204 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4490,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,(R Z5411 u112 112),Z1330,Z1330⟩,⟨(R u49 Z2498 49),Z6272,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3357⟩,⟨⟨(R Z429 u13 13),(R (R Z4774 u72 72) u79 79),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1569 29),Z5530,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2650,Z6580,Z2650,Z2650⟩,Z3613⟩,⟨⟨Z904,(R Z4888 u72 72),Z904,Z904⟩,⟨Z1863,Z5771,Z1863,Z1863⟩,⟨(R u113 Z2939 113),Z6895,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3876⟩,⟨⟨(R u29 Z1057 29),(R Z5275 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z2199 44),Z6046,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3049,(R Z7688 u92 92),Z3049,Z3049⟩,(R Z4248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1137 88),(R Z5310 u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2259 44),Z6118,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7807 u64 64) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4660 u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1383,Z5441,Z1383,Z1383⟩,⟨(R u49 Z2525 49),Z6412,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3456⟩,⟨⟨Z512,(R Z4800 u72 72),Z512,Z512⟩,⟨(R Z1763 u102 102),(R Z5581 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2734,Z6658,Z2734,Z2734⟩,Z3732⟩,⟨⟨Z953,(R Z5198 u79 79),Z953,Z953⟩,⟨(R u103 Z2010 103),Z5850,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2984,(R (R Z7106 u64 64) u128 128),Z2984,Z2984⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1180 88),Z5339,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2318 109),Z6172,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R (R Z4695 u112 112) u120 120),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1437 u12 12),Z5493,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2557 113),(R Z6500 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4822 u72 72) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1819,(R Z5644 u112 112),Z1819,Z1819⟩,⟨Z2787,Z6704,Z2787,Z2787⟩,Z3793⟩,⟨⟨Z988,(R Z5220 u79 79),Z988,Z988⟩,⟨Z2047,(R Z5868 u112 112),Z2047,Z2047⟩,⟨Z3000,Z7323,Z3000,Z3000⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4414,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z5397,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2395 45),Z6228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3321⟩,⟨⟨(R u103 Z342 103),(R Z4719 u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z5514,(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1836 44),Z5696,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2846,(R (R Z6817 u64 64) u128 128),Z2846,Z2846⟩,Z3847⟩,⟨⟨(R u88 Z1021 88),(R Z5244 u79 79),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2170,Z6000,Z2170,Z2170⟩,⟨Z3034,(R Z7578 u92 92),Z3034,Z3034⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4499 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,Z5416,Z1343,Z1343⟩,⟨(R u113 Z2508 113),Z6284,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3392⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4780 u72 72) u79 79) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5549,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,Z6588,Z2654,Z2654⟩,Z3637⟩,⟨⟨Z920,(R Z4892 u72 72),Z920,Z920⟩,⟨(R Z1869 u108 108),Z5777,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2953,(R Z6948 u92 92),Z2953,Z2953⟩,Z3880⟩,⟨⟨(R u93 Z1077 93),(R (R Z5294 u79 79) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2235,(R Z6060 u92 92),Z2235,Z2235⟩,⟨Z3054,(R (R (R Z7711 u64 64) u92 92) u128 128),Z3054,Z3054⟩,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4285,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R Z5299 u79 79) u120 120),Z1114,Z1114⟩,⟨(R Z2240 u108 108),Z6080,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3062 44),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z153,Z4568,Z153,Z153⟩,⟨(R (R Z1359 u92 92) u94 94),Z5424,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3413⟩,⟨⟨(R u14 Z476 14),(R Z4786 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5570,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2675 u120 120),Z6608,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3645⟩,⟨⟨Z927,(R (R Z4897 u72 72) u112 112),Z927,Z927⟩,⟨(R u38 Z1936 38),Z5786,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2965,(R Z6986 u92 92),Z2965,Z2965⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4344,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z5320,Z1164,Z1164⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6136,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7847 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z4671,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,Z5451,Z1406,Z1406⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩,⟨⟨(R Z536 u12 12),(R (R Z4808 u72 72) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨Z2749,(R (R Z6672 u64 64) u128 128),Z2749,Z2749⟩,Z3756⟩,⟨⟨Z960,(R Z5206 u79 79),Z960,Z960⟩,⟨(R u103 Z2025 103),(R Z5855 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2989,(R (R Z7162 u64 64) u128 128),Z2989,Z2989⟩,(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4396,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1200 u95 95),Z5356,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 Z2323 109),(R Z6192 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4701 u112 112),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u29 Z1472 29),Z5498,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2578 49),(R Z6514 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3525⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4831 u72 72),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1825,Z5652,Z1825,Z1825⟩,⟨(R Z2810 u39 39),Z6734,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3818⟩,⟨⟨Z997,(R Z5229 u79 79),Z997,Z997⟩,⟨(R u45 Z2084 45),Z5960,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3015,(R (R Z7376 u64 64) u128 128),Z3015,Z3015⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4448,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1311,(R Z5403 u112 112),Z1311,Z1311⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6244,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3327⟩,⟨⟨Z360,Z4728,Z360,Z360⟩,⟨(R u29 Z1509 29),Z5519,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),Z6556,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3586⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1848,(R Z5702 u120 120),Z1848,Z1848⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6838 u64 64) u92 92) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3860⟩,⟨⟨Z1031,(R (R Z5253 u79 79) u112 112),Z1031,Z1031⟩,⟨(R Z2185 u108 108),Z6016,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3042,(R (R Z7596 u64 64) u128 128),Z3042,Z3042⟩,(R (R Z4238 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4294 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z5303 u79 79) u112 112) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2245 44),Z6088,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3072 44),(R (R Z7747 u64 64) u128 128),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z164,Z4587,Z164,Z164⟩,⟨Z1368,Z5429,Z1368,Z1368⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3424⟩,⟨⟨(R u76 Z488 76),(R Z4793 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1736,Z5574,Z1736,Z1736⟩,⟨(R Z2680 u120 120),Z6620,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3672⟩,⟨⟨Z931,(R Z4901 u72 72),Z931,Z931⟩,⟨(R (R u38 Z1945 38) u46 46),Z5841,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2973,(R (R Z7015 u64 64) u128 128),Z2973,Z2973⟩,(R (R Z3984 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4352 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),Z5327,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2306 45),Z6152,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z255 14),(R Z4680 u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5470,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u113 Z2550 113),Z6440,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨(R u76 Z546 76),(R Z4812 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1799,Z5614,Z1799,Z1799⟩,⟨Z2778,Z6680,Z2778,Z2778⟩,Z3762⟩,⟨⟨Z979,(R Z5210 u79 79),Z979,Z979⟩,⟨(R u103 Z2029 103),Z5861,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2993,(R (R Z7226 u64 64) u128 128),Z2993,Z2993⟩,(R (R Z4029 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4402 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5360,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u109 Z2328 109),Z6210,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z305,(R Z4706 u112 112),Z305,Z305⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5502 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2589 49),(R Z6524 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3536⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4836 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u44 Z1829 44),Z5669,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u103 Z2830 103),Z6766,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3827⟩,⟨⟨Z1004,(R Z5233 u79 79),Z1004,Z1004⟩,⟨(R u109 Z2122 109),Z5978,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3026,Z7522,Z3026,Z3026⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R (R Z5408 u112 112) u120 120),Z1327,Z1327⟩,⟨(R u49 Z2494 49),Z6260,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3341⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4769 u72 72) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1566 29),(R Z5527 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2646,(R (R Z6568 u64 64) u128 128),Z2646,Z2646⟩,Z3594⟩,⟨⟨Z898,(R (R Z4885 u72 72) u120 120),Z898,Z898⟩,⟨Z1856,Z5707,Z1856,Z1856⟩,⟨(R u113 Z2928 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3873⟩,⟨⟨(R u29 Z1044 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2189,(R (R Z6028 u64 64) u128 128),Z2189,Z2189⟩,⟨Z3046,(R (R Z7626 u64 64) u128 128),Z3046,Z3046⟩,(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4298 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1125 88),(R (R Z5307 u79 79) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u44 Z2253 44),(R (R Z6100 u64 64) u128 128),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R Z7767 u64 64) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z176 76),Z4652,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1380,(R Z5438 u112 112),Z1380,Z1380⟩,⟨Z2522,(R Z6406 u92 92),Z2522,Z2522⟩,Z3452⟩,⟨⟨(R u76 Z501 76),(R Z4797 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1759 u102 102),(R Z5578 u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2714 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3725⟩,⟨⟨Z936,(R Z5194 u79 79),Z936,Z936⟩,⟨(R u103 Z2004 103),(R Z5847 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2979,(R Z7084 u92 92),Z2979,Z2979⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4362,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1175 88),(R Z5336 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2315 109),Z6164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u38 Z263 38),Z4691,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1422,(R Z5490 u120 120),Z1422,Z1422⟩,⟨(R u113 Z2554 113),(R Z6494 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩,⟨⟨(R Z564 u79 79),(R Z4819 u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u103 Z1810 103),Z5641,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6694,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3767⟩,⟨⟨Z984,(R (R Z5217 u79 79) u112 112),Z984,Z984⟩,⟨(R u38 Z2044 38),(R (R Z5865 u112 112) u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2997,(R (R Z7264 u64 64) u128 128),Z2997,Z2997⟩,(R (R Z4034 u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4407 u120 120),Z88,Z88⟩,⟨(R u93 Z1281 93),(R Z5378 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2385 45),Z6218,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3318⟩,⟨⟨(R Z322 u39 39),(R Z4715 u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1496 93),Z5506,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩,⟨⟨(R Z750 u13 13),(R (R Z4844 u72 72) u112 112),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u44 Z1833 44),Z5690,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2835 u120 120),(R Z6807 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3837⟩,⟨⟨(R u88 Z1016 88),(R Z5240 u79 79),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u44 Z2152 44),Z5990,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3031,(R (R Z7556 u64 64) u128 128),Z3031,Z3031⟩,(R Z4214 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4492,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1332,(R Z5413 u120 120),Z1332,Z1332⟩,⟨(R u49 Z2505 49),Z6274,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨(R u65 Z434 65),(R (R Z4777 u72 72) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,Z5531,Z1659,Z1659⟩,⟨Z2651,Z6582,Z2651,Z2651⟩,Z3620⟩,⟨⟨Z906,(R (R Z4889 u72 72) u112 112),Z906,Z906⟩,⟨(R Z1865 u108 108),Z5772,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2942,(R Z6906 u92 92),Z2942,Z2942⟩,Z3877⟩,⟨⟨Z1065,(R Z5276 u79 79),Z1065,Z1065⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨Z3050,(R Z7691 u92 92),Z3050,Z3050⟩,(R Z4251 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5311 u79 79),Z1140,Z1140⟩,⟨(R u44 Z2263 44),Z6120,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7811 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z4663,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1386,Z5442,Z1386,Z1386⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3458⟩,⟨⟨Z524,(R Z4801 u72 72),Z524,Z524⟩,⟨Z1765,(R Z5582 u120 120),Z1765,Z1765⟩,⟨(R u38 Z2742 38),Z6660,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3733⟩,⟨⟨Z954,(R Z5201 u79 79),Z954,Z954⟩,⟨(R u103 Z2011 103),Z5851,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2985,(R Z7122 u92 92),Z2985,Z2985⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4375,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1181 88),Z5342,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2319 109),Z6178,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4696 u112 112) u120 120),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z5494 u112 112),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u113 Z2558 113),(R Z6502 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4823 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u44 Z1820 44),(R Z5645 u112 112),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2789,(R (R Z6708 u64 64) u128 128),Z2789,Z2789⟩,Z3794⟩,⟨⟨Z989,(R Z5221 u79 79),Z989,Z989⟩,⟨Z2048,(R Z5869 u120 120),Z2048,Z2048⟩,⟨Z3005,(R (R Z7331 u64 64) u128 128),Z3005,Z3005⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4416,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),(R Z5398 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2398 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3323⟩,⟨⟨(R u103 Z345 103),(R Z4720 u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1505 29),Z5515,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2613 113),Z6548,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3577⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4861 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R (R Z5698 u112 112) u120 120),Z1837,Z1837⟩,⟨Z2852,(R Z6829 u92 92),Z2852,Z2852⟩,Z3850⟩,⟨⟨(R u88 Z1022 88),(R Z5245 u79 79),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2179,Z6006,Z2179,Z2179⟩,⟨Z3035,(R Z7579 u92 92),Z3035,Z3035⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4507,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z5417,Z1353,Z1353⟩,⟨(R u113 Z2509 113),Z6288,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3393⟩,⟨⟨Z455,(R (R Z4781 u72 72) u79 79),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5566,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,Z6592,Z2662,Z2662⟩,Z3639⟩,⟨⟨Z922,(R Z4893 u72 72),Z922,Z922⟩,⟨(R Z1870 u108 108),(R Z5781 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2958,(R (R Z6958 u64 64) u128 128),Z2958,Z2958⟩,Z3881⟩,⟨⟨(R u93 Z1082 93),(R Z5295 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2236 u108 108),Z6064,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3055 44),(R Z7719 u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4288,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1116 u24 24),(R Z5300 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨(R u44 Z3066 44),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z160,(R Z4576 u120 120),Z160,Z160⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3417⟩,⟨⟨(R u14 Z477 14),(R Z4787 u72 72),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R Z2676 u120 120),Z6610,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3647⟩,⟨⟨Z928,(R (R Z4898 u72 72) u120 120),Z928,Z928⟩,⟨(R u38 Z1937 38),Z5788,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2969,(R Z6989 u92 92),Z2969,Z2969⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4349 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R Z5322 u112 112),Z1165,Z1165⟩,⟨(R u45 Z2302 45),Z6146,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7848 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z244,Z4672,Z244,Z244⟩,⟨(R (R Z1407 u92 92) u95 95),Z5452,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩,⟨⟨Z538,(R (R Z4809 u72 72) u120 120),Z538,Z538⟩,⟨(R Z1791 u39 39),Z5591,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u38 Z2750 38),Z6674,(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3758⟩,⟨⟨Z962,(R Z5207 u79 79),Z962,Z962⟩,⟨(R u103 Z2026 103),(R Z5856 u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2990,(R (R Z7172 u64 64) u128 128),Z2990,Z2990⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4397,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1228 88),Z5357,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2324 109),Z6196,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3237⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4702 u112 112),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1474 29),(R (R Z5499 u112 112) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2579 49),(R Z6516 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3527⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4832 u72 72),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u44 Z1826 44),Z5665,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u103 Z2827 103),(R Z6737 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3820⟩,⟨⟨Z998,(R (R Z5230 u79 79) u112 112),Z998,Z998⟩,⟨(R u45 Z2095 45),Z5964,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3016,(R (R Z7500 u64 64) u128 128),Z3016,Z3016⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4452 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,(R Z5404 u120 120),Z1321,Z1321⟩,⟨(R u49 Z2490 49),(R Z6250 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3333⟩,⟨⟨Z366,Z4731,Z366,Z366⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5520,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2626,Z6560,Z2626,Z2626⟩,Z3587⟩,⟨⟨Z883,(R Z4867 u72 72),Z883,Z883⟩,⟨Z1850,(R Z5703 u120 120),Z1850,Z1850⟩,⟨(R u49 Z2895 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3861⟩,⟨⟨(R u88 Z1034 88),(R (R Z5254 u79 79) u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2186 u108 108),Z6020,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3043,(R (R Z7604 u64 64) u128 128),Z3043,Z3043⟩,(R (R Z4239 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4295 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1121 u24 24),(R (R Z5304 u79 79) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z2247 44),Z6092,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3074 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z4588,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1369,Z5430,Z1369,Z1369⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3427⟩,⟨⟨Z495,(R (R Z4794 u72 72) u112 112),Z495,Z495⟩,⟨Z1752,Z5575,Z1752,Z1752⟩,⟨(R u49 Z2682 49),Z6624,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩,⟨⟨Z932,(R Z4902 u72 72),Z932,Z932⟩,⟨(R (R u38 Z1946 38) u46 46),Z5842,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2975,(R (R Z7026 u64 64) u128 128),Z2975,Z2975⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4354 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1171 u24 24),Z5330,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6154,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u14 Z258 14),Z4683,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1412 u95 95),Z5471,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u113 Z2551 113),Z6444,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩,⟨⟨(R u76 Z547 76),(R Z4813 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1800,(R Z5634 u120 120),Z1800,Z1800⟩,⟨(R (R Z2781 u102 102) u120 120),Z6682,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3763⟩,⟨⟨Z980,(R Z5212 u79 79),Z980,Z980⟩,⟨Z2030,Z5862,Z2030,Z2030⟩,⟨Z2994,(R Z7242 u92 92),Z2994,Z2994⟩,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4403 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5362,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u109 Z2361 109),Z6212,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z308,(R Z4708 u112 112),Z308,Z308⟩,⟨(R u93 Z1493 93),(R Z5503 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2590 49),(R Z6526 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3538⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4837 u72 72),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1830,Z5670,Z1830,Z1830⟩,⟨Z2831,Z6770,Z2831,Z2831⟩,Z3829⟩,⟨⟨Z1005,(R Z5234 u79 79),Z1005,Z1005⟩,⟨Z2136,Z5980,Z2136,Z2136⟩,⟨Z3028,(R (R Z7530 u64 64) u128 128),Z3028,Z3028⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4468,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1328,(R Z5409 u112 112),Z1328,Z1328⟩,⟨(R u49 Z2496 49),Z6264,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3351⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4770 u72 72) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1567 29),(R Z5528 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2647,Z6572,Z2647,Z2647⟩,Z3595⟩,⟨⟨Z900,(R Z4886 u72 72),Z900,Z900⟩,⟨Z1857,Z5768,Z1857,Z1857⟩,⟨(R u113 Z2933 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3874⟩,⟨⟨(R u29 Z1051 29),(R (R Z5273 u79 79) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z2197 44),Z6032,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3047,(R (R Z7631 u64 64) u128 128),Z3047,Z3047⟩,(R Z4246 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4299 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1133 88),(R (R Z5308 u79 79) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2254 44),Z6104,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7775 u64 64) u128 128),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4656 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1381,(R Z5439 u120 120),Z1381,Z1381⟩,⟨(R u49 Z2523 49),(R Z6408 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3454⟩,⟨⟨Z505,(R Z4798 u72 72),Z505,Z505⟩,⟨(R Z1761 u102 102),(R Z5579 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2719 113),Z6654,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3726⟩,⟨⟨Z941,(R Z5195 u79 79),Z941,Z941⟩,⟨(R u103 Z2007 103),(R Z5848 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2982,Z7089,Z2982,Z2982⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1177 88),Z5337,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z2316 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u14 Z264 14),(R (R Z4693 u112 112) u120 120),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1428,Z5491,Z1428,Z1428⟩,⟨(R u113 Z2555 113),(R Z6496 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4820 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1815,Z5642,Z1815,Z1815⟩,⟨(R Z2785 u102 102),Z6696,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3773⟩,⟨⟨Z985,(R (R Z5218 u79 79) u120 120),Z985,Z985⟩,⟨(R u38 Z2045 38),(R Z5866 u112 112),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2998,(R (R Z7286 u64 64) u128 128),Z2998,Z2998⟩,(R (R Z4035 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4408 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z5379,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2386 45),Z6220,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3319⟩,⟨⟨(R Z323 u39 39),(R Z4716 u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1497 93),Z5508,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2604 113),Z6536,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4845 u72 72) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1834,(R Z5693 u112 112),Z1834,Z1834⟩,⟨Z2841,Z6809,Z2841,Z2841⟩,Z3840⟩,⟨⟨Z1018,(R (R Z5242 u79 79) u112 112),Z1018,Z1018⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨Z3032,(R (R Z7560 u64 64) u128 128),Z3032,Z3032⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4494 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R Z5414 u120 120),Z1341,Z1341⟩,⟨(R u113 Z2506 113),Z6276,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨(R u65 Z440 65),(R (R Z4778 u72 72) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5546 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6584,Z2652,Z2652⟩,Z3632⟩,⟨⟨Z907,(R (R Z4890 u72 72) u120 120),Z907,Z907⟩,⟨(R Z1866 u108 108),(R Z5775 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2946,Z6911,Z2946,Z2946⟩,Z3878⟩,⟨⟨(R u93 Z1070 93),(R Z5292 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2229,Z6052,Z2229,Z2229⟩,⟨Z3051,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3051,Z3051⟩,(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4314,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1146 u94 94),(R Z5312 u79 79),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6126 u92 92),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7816 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z4664,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1400,Z5447,Z1400,Z1400⟩,⟨(R u49 Z2527 49),Z6416,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3460⟩,⟨⟨Z525,(R Z4803 u72 72),Z525,Z525⟩,⟨(R Z1786 u39 39),(R Z5583 u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2743,Z6664,Z2743,Z2743⟩,Z3735⟩,⟨⟨Z957,(R (R Z5203 u79 79) u112 112),Z957,Z957⟩,⟨(R u103 Z2013 103),Z5852,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2986,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2986,Z2986⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1184 88),Z5345,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2320 109),Z6182,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4697 u112 112),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5495 u120 120),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨Z2575,(R Z6504 u92 92),Z2575,Z2575⟩,Z3508⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4824 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1821,(R Z5646 u112 112),Z1821,Z1821⟩,⟨Z2791,(R (R Z6710 u64 64) u128 128),Z2791,Z2791⟩,Z3797⟩,⟨⟨Z991,(R Z5222 u79 79),Z991,Z991⟩,⟨Z2049,(R Z5871 u120 120),Z2049,Z2049⟩,⟨Z3006,(R (R (R Z7352 u64 64) u92 92) u128 128),Z3006,Z3006⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4420,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,(R Z5399 u120 120),Z1304,Z1304⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3324⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4723,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5516 u112 112),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2614 113),Z6550,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4863 u72 72) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1838 44),(R Z5699 u112 112),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2863 u24 24),(R Z6830 u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3854⟩,⟨⟨Z1025,(R Z5246 u79 79),Z1025,Z1025⟩,⟨Z2182,Z6008,Z2182,Z2182⟩,⟨Z3037,(R Z7582 u92 92),Z3037,Z3037⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨Z139,Z4508,Z139,Z139⟩,⟨(R (R Z1354 u92 92) u94 94),Z5418,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3395⟩,⟨⟨Z459,(R (R Z4782 u72 72) u79 79),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5567 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,Z6596,Z2668,Z2668⟩,Z3641⟩,⟨⟨Z923,(R (R (R Z4894 u72 72) u112 112) u120 120),Z923,Z923⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5783 u120 120),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2959,(R Z6960 u92 92),Z2959,Z2959⟩,Z3882⟩,⟨⟨(R u93 Z1083 93),(R Z5296 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2237 u108 108),Z6068,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3056,(R Z7720 u92 92),Z3056,Z3056⟩,Z4260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27112 ok27112)
