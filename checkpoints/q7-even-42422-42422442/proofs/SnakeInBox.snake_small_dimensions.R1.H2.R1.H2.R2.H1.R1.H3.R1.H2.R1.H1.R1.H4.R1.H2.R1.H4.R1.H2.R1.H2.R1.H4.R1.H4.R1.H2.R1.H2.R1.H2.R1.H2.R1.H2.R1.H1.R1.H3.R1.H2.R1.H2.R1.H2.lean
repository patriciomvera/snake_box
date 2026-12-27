import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s17599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783713201681711134) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 1130538762775740532) (lf 15772016811) (lf 15772016811)) (lf 2056395) (lf 3342697)) (node (node (lf 83572078723204) (lf 1062934733338279944) (lf 83572078723204) (lf 83572078723204)) (node (lf 1107989974287270038) (lf 134153707094086) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 16040927463) (lf 107212584845336)) (node (node (lf 10671562903) (lf 891797948437413910) (lf 10671562903) (lf 10671562903)) (lf 1564735) (lf 2023543) (lf 86871619387416)) (node (node (lf 1351717) (lf 138004279394352) (lf 1351717) (lf 1351717)) (lf 14966907023) (lf 3440927) (lf 786508))) (node (node (node (lf 1409359877) (lf 963862685005971496) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 8560172030501967134728) (lf 131403384938639) (lf 131403384938639)) (lf 6510338079) (lf 3441021)) (node (node (lf 774704907278172292) (lf 891797947766325260) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416622745) (lf 17181884534) (lf 12416622745) (lf 12416622745)) (lf 7449960491) (lf 89620667432988)) (node (node (lf 31337759301641) (lf 16845946950) (lf 31337759301641) (lf 31337759301641)) (lf 1441187619047669808) (lf 1693418338862694456) (lf 117658213859356)) (node (node (lf 10847144904496058220550) (lf 1130534360702631992) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1098999269854691476) (lf 3244337) (lf 711652309108768792))) (node (node (node (lf 11074183301) (lf 9298023799943902789678) (lf 11074183301) (lf 11074183301)) (node (lf 1466515) (lf 1153055654958497812) (lf 1466515) (lf 1466515)) (lf 1892547) (lf 10603749406)) (node (node (lf 1543675923) (lf 1130504671069667342) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 1044926379994775590) (lf 1548467) (lf 1548467)) (lf 1648378493627318318) (lf 98967589773364)) (node (node (lf 972878684850651272) (lf 891802896575283236) (lf 972878684850651272) (lf 972878684850651272)) (lf 1663171) (lf 3162371) (lf 11274879016)) (node (node (lf 31338833174537) (lf 1130538759554515012) (lf 31338833174537) (lf 31338833174537)) (lf 135804116066455) (lf 3178821) (lf 1134990677303197720))) (node (node (node (lf 11208302727) (lf 16845438984) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 15570108464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15638241477) (lf 786467)) (node (node (lf 86321931657349) (lf 137998641790996) (lf 86321931657349) (lf 86321931657349)) (lf 4362575925) (lf 1990771) (lf 1135006070465912884)) (node (node (lf 10551960982613777399830) (lf 1062940781927301158) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 57730333745223) (lf 3195149) (lf 138550143057966)) (node (node (lf 101716168335497) (lf 1130531064315183192) (lf 101716168335497) (lf 101716168335497)) (lf 14564384921) (lf 3391835) (lf 9297942725255005323292)))) (node (node (node (node (lf 1335429) (lf 864777994974527518) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 91268592222216) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510321741) (lf 3309933)) (node (node (lf 92369178402948) (lf 1130537656016338952) (lf 92369178402948) (lf 92369178402948)) (node (lf 1515577) (lf 135254426697816) (lf 1515577) (lf 1515577)) (lf 16577847527) (lf 83569326710808)) (node (node (lf 14429659287) (lf 11006148635) (lf 14429659287) (lf 14429659287)) (lf 4228243487) (lf 16577880279) (lf 98966247473176)) (node (node (lf 88255274414891845003001860) (lf 138004682096688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1728659) (lf 3195173) (lf 16912449632))) (node (node (node (lf 2483134469) (lf 963865989312331822) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 1153030365385375752) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1827031) (lf 3383707)) (node (node (lf 774704907278172292) (lf 1130531059214909452) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115288703145) (lf 8781397866791225835556) (lf 106115288703145) (lf 106115288703145)) (lf 1639378441399517284) (lf 810737553727979550)) (node (node (lf 48932092846101) (lf 16846225512) (lf 48932092846101) (lf 48932092846101)) (lf 106115624304824) (lf 2056427) (lf 11544018974)) (node (node (lf 127004935774343) (lf 891820488761327684) (lf 127004935774343) (lf 127004935774343)) (lf 1761367) (lf 3391797) (lf 7084306412609045069848))) (node (node (node (lf 1006706695) (lf 864790089602433076) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864371) (lf 91270471270436) (lf 64325255864371) (lf 64325255864371)) (lf 8929278100447367282850) (lf 11678277678)) (node (node (lf 1220629) (lf 1130512367651176462) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 1153055656166457382) (lf 1564851) (lf 1564851)) (lf 16040911023) (lf 117659287601219)) (node (node (lf 1302683) (lf 1071946881670430756) (lf 1302683) (lf 1302683)) (lf 11953940559313576148996) (lf 3227907) (lf 12081004596)) (node (node (lf 26940786647049) (lf 1044943975603830854) (lf 26940786647049) (lf 26940786647049)) (lf 9076770979996205891734) (lf 3293509) (lf 7084261378811794538524))) (node (node (node (lf 13355835527) (lf 1130494775062216712) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 107764488110136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16443547845) (lf 16912769148)) (node (node (lf 12147957909) (lf 891797948303196180) (lf 12147957909) (lf 12147957909)) (lf 8389107765) (lf 16577896691) (lf 1135012670153392192)) (node (node (lf 999903581552459926) (lf 1130537658029604902) (lf 999903581552459926) (lf 999903581552459926)) (lf 48933166948361) (lf 3244303) (lf 117659824472116)) (node (node (lf 128105521160357) (lf 1130533264412213352) (lf 128105521160357) (lf 128105521160357)) (lf 12765570287955020955674) (lf 3375457) (lf 85767007830044)))) (node (node (node (node (lf 1597575) (lf 783720904437121064) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 127552476479496) (lf 26941189349415) (lf 26941189349415)) (lf 6241755165) (lf 3252619)) (node (node (lf 13624254603) (lf 698139315498287116) (lf 13624254603) (lf 13624254603)) (node (lf 31339638497305) (lf 135255500439656) (lf 31339638497305) (lf 31339638497305)) (lf 16577781927) (lf 711654507528044572)) (node (node (lf 118208171532423) (lf 1269808) (lf 118208171532423) (lf 118208171532423)) (lf 12953575599) (lf 7986913337) (lf 117657945423896)) (node (node (lf 8412526040113757855906) (lf 882806692436803640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16443482329) (lf 3162407) (lf 6420169582758764707864))) (node (node (node (lf 4630814725) (lf 105564659613760) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381430824) (lf 135249326424076) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1585320401457348696) (lf 3539327)) (node (node (lf 25840603750407) (lf 1098963530625744908) (lf 25840603750407) (lf 25840603750407)) (node (lf 864792845361676440) (lf 972867685371478052) (lf 864792845361676440) (lf 864792845361676440)) (lf 16980484325) (lf 86866519416862)) (node (node (lf 101715094462601) (lf 16846323828) (lf 101715094462601) (lf 101715094462601)) (lf 140750441922744) (lf 9445872513900345000124) (lf 10603790366)) (node (node (lf 1384489) (lf 1044942876092203076) (lf 1384489) (lf 1384489)) (lf 65426780905495) (lf 3522875) (lf 6641611576436974796824))) (node (node (node (lf 1543626759) (lf 1135012667535753280) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 135250937036836) (lf 64324987297813) (lf 64324987297813)) (lf 7047258149) (lf 12885450816)) (node (node (lf 29139004497941) (lf 1062934733740933134) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466539) (lf 7969885260326791331908) (lf 1466539) (lf 1466539)) (lf 1958125) (lf 1135002774548742190)) (node (node (lf 10478164998020038606868) (lf 1130504672680280102) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12027736542807803314182) (lf 3449251) (lf 14362706006)) (node (node (lf 57727112224777) (lf 1071965573368102982) (lf 57727112224777) (lf 57727112224777)) (lf 6510288983) (lf 3227975) (lf 783720903631814684))) (node (node (node (lf 1122313) (lf 1130504670667014152) (lf 1122313) (lf 1122313)) (node (lf 12819308711) (lf 17181376568) (lf 12819308711) (lf 12819308711)) (lf 7449944167) (lf 878287699444989976)) (node (node (lf 1237015) (lf 1071941933398343700) (lf 1237015) (lf 1237015)) (lf 12953559197) (lf 8389566565) (lf 117660831105100)) (node (node (lf 303139) (lf 138001057775664) (lf 303139) (lf 303139)) (lf 1663115) (lf 3277079) (lf 12885524544)) (node (node (lf 1044936279962468516) (lf 1130537662458789992) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1810587) (lf 3514795) (lf 756691603649003550)))) (node (node (node (node (lf 1597587) (lf 7895990182247599030312) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 9002758780282980319240) (lf 61026184060967) (lf 61026184060967)) (lf 16980353181) (lf 3219847)) (node (node (lf 1206980094170578948) (lf 747682759690207244) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543129) (lf 135255903092846) (lf 4362543129) (lf 4362543129)) (lf 13282128667113555558440) (lf 878307490923020316)) (node (node (lf 1253401) (lf 13153894427) (lf 1253401) (lf 1253401)) (lf 12819226783) (lf 7852597337) (lf 95667980976156)) (node (node (lf 1368103) (lf 1130522266074546232) (lf 1368103) (lf 1368103)) (lf 16443449493) (lf 3326247) (lf 9297861658262689251352))) (node (node (node (lf 13221568645) (lf 810743595539005486) (lf 13221568645) (lf 13221568645)) (node (lf 11289920812058490978322) (lf 9932505108) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 106994141370981130044981282) (lf 10940022812)) (node (node (lf 96217938911367) (lf 738675560569667598) (lf 96217938911367) (lf 96217938911367)) (node (lf 516123) (lf 1153040262869221412) (lf 516123) (lf 516123)) (lf 1135037413930598572) (lf 107213658587176)) (node (node (lf 119309428007061) (lf 747687708499165220) (lf 119309428007061) (lf 119309428007061)) (lf 614467) (lf 210014640521278) (lf 138549069316126)) (node (node (lf 57727112241189) (lf 1071964473856475204) (lf 57727112241189) (lf 57727112241189)) (lf 135804653084887) (lf 3440961) (lf 7084360455804573614104))) (node (node (node (lf 4764917767) (lf 1130481580922486792) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 127554489745446) (lf 134702591025317) (lf 134702591025317)) (lf 7852564549) (lf 622659)) (node (node (lf 86321931657363) (lf 1130485979774369812) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056363) (lf 1153040265016705092) (lf 2056363) (lf 2056363)) (lf 17248919785) (lf 963869287243235380)) (node (node (lf 990895282651873428) (lf 1130512369261789222) (lf 990895282651873428) (lf 990895282651873428)) (lf 1035945575395639430) (lf 3211529) (lf 105564793733166)) (node (node (lf 57728185999369) (lf 1107994370387132486) (lf 57728185999369) (lf 57728185999369)) (lf 6510288969) (lf 3424599) (lf 6641611578635998052380))) (node (node (node (lf 79791760605869319544422404) (lf 1130512367248523272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16577405079) (lf 135253084520516) (lf 16577405079) (lf 16577405079)) (lf 7449927751) (lf 783709901133471768)) (node (node (lf 10256777027746147745798) (lf 747682760361295894) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 16980091061) (lf 16980549861) (lf 138546787221571)) (node (node (lf 1351843) (lf 138001997414448) (lf 1351843) (lf 1351843)) (lf 1958087) (lf 3490077) (lf 14362001480)) (node (node (lf 10994736874783047434250) (lf 1130537662727225452) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1826971) (lf 3342691) (lf 963864888861179934))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7895990176750040891422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 140754334679156) (lf 130303739076749) (lf 130303739076749)) (lf 1663131) (lf 3178861)) (node (node (lf 92368171745412) (lf 1130533257969762312) (lf 92368171745412) (lf 92368171745412)) (node (lf 1107986675349635222) (lf 135253218738246) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 16577798375) (lf 83567984533528)) (node (node (lf 118208171548823) (lf 972862741730230294) (lf 118208171548823) (lf 118208171548823)) (lf 4362592303) (lf 974963) (lf 92369177608216)) (node (node (lf 10773132748219717271556) (lf 129752774836272) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 16040648847) (lf 3490079) (lf 16912449612))) (node (node (node (lf 2483101701) (lf 810743601981456430) (lf 2483101701) (lf 2483101701)) (node (lf 855780147877691534) (lf 1153029265873731592) (lf 855780147877691534) (lf 855780147877691534)) (lf 778327) (lf 3506557)) (node (node (lf 85771370446980) (lf 1130512367516958732) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953526441) (lf 747687701318516772) (lf 12953526441) (lf 12953526441)) (lf 16040960235) (lf 85768349966364)) (node (node (lf 48932092846103) (lf 14496235547) (lf 48932092846103) (lf 48932092846103)) (lf 1441187618913452080) (lf 1693417238545760312) (lf 10469769244)) (node (node (lf 10847144907794593103878) (lf 1130537659237564472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1098997070428668052) (lf 3309873) (lf 7895918115857467949080))) (node (node (node (lf 13221666949) (lf 1135002771931070510) (lf 13221666949) (lf 13221666949)) (node (lf 1990835) (lf 108861718052886) (lf 1990835) (lf 1990835)) (lf 1892515) (lf 11275624488)) (node (node (lf 3422740499) (lf 882790748645785614) (lf 3422740499) (lf 3422740499)) (node (lf 1548459) (lf 1098969576328527910) (lf 1548459) (lf 1548459)) (lf 1958123) (lf 11543347235)) (node (node (lf 237595) (lf 1130512369127571492) (lf 237595) (lf 237595)) (lf 1728707) (lf 3187075) (lf 117659019165736)) (node (node (lf 57728185999399) (lf 140754334285892) (lf 57728185999399) (lf 57728185999399)) (lf 9076798002144061571270) (lf 3195205) (lf 9298122867041077215256))) (node (node (node (lf 13355786375) (lf 738675560167014408) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 15972810800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15638241445) (lf 1335392)) (node (node (lf 99516339658901) (lf 1130504671472320532) (lf 99516339658901) (lf 99516339658901)) (lf 4362575901) (lf 7986913395) (lf 105558217089088)) (node (node (lf 10551960982613777399822) (lf 1130533259983028262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 48933166964745) (lf 3244301) (lf 105565196386356)) (node (node (lf 128105521160359) (lf 1130537661385048152) (lf 128105521160359) (lf 128105521160359)) (lf 14564376728) (lf 3440987) (lf 810733699934355484)))) (node (node (node (node (lf 1597573) (lf 9298023791147809767454) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674252) (lf 101164197019656) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 8389402717) (lf 3244399)) (node (node (lf 1138699) (lf 1130538755527983112) (lf 1138699) (lf 1138699)) (node (lf 35737953542185) (lf 17181638744) (lf 35737953542185) (lf 35737953542185)) (lf 16040911047) (lf 1134996726496591896)) (node (node (lf 118208171532435) (lf 11007123492) (lf 118208171532435) (lf 118208171532435)) (lf 516143) (lf 16577781975) (lf 105563317338136)) (node (node (lf 99517413531813) (lf 138005084799024) (lf 99517413531813) (lf 99517413531813)) (lf 16309215443) (lf 3227941) (lf 5829873772398985314328))) (node (node (node (lf 4630618117) (lf 1135002775152721966) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 8560262102494514708488) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14967038111) (lf 3408255)) (node (node (lf 94568470126724) (lf 1062934733606715404) (lf 94568470126724) (lf 94568470126724)) (node (lf 106115288703129) (lf 9002758795676143108132) (lf 106115288703129) (lf 106115288703129)) (lf 1639370194860933196) (lf 810734798842003486)) (node (node (lf 48932092846089) (lf 15838961772) (lf 48932092846089) (lf 48932092846089)) (lf 1153027620231151800) (lf 1711436585662906428) (lf 95668115193886)) (node (node (lf 11745419399) (lf 1130512371275055172) (lf 11745419399) (lf 11745419399)) (lf 65426915254343) (lf 3424565) (lf 9297915701458217795608))) (node (node (node (lf 1543577607) (lf 963869282075770932) (lf 1543577607) (lf 1543577607)) (node (lf 64324987412501) (lf 11006246948) (lf 64324987412501) (lf 64324987412501)) (lf 7315726437) (lf 12080930868)) (node (node (lf 15944596496403) (lf 972862741193359374) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564843) (lf 1044936275599491120) (lf 1564843) (lf 1564843)) (lf 1958063) (lf 11544060000)) (node (node (lf 1269907) (lf 1107975678689460260) (lf 1269907) (lf 1269907)) (lf 11953940561512599404548) (lf 3260675) (lf 12886310976)) (node (node (lf 57727649128485) (lf 1130531063107223622) (lf 57727649128485) (lf 57727649128485)) (lf 9076798002144061472918) (lf 3342661) (lf 711654508132024348))) (node (node (node (lf 11208417415) (lf 85221278351368) (lf 11208417415) (lf 11208417415)) (node (lf 12416606375) (lf 108863999754296) (lf 12416606375) (lf 12416606375)) (lf 16443547813) (lf 16912449603)) (node (node (lf 10537312389) (lf 1130522263658627092) (lf 10537312389) (lf 10537312389)) (lf 8389107741) (lf 16577880275) (lf 1135012667535679552)) (node (node (lf 999903581552459918) (lf 1130538757541249062) (lf 999903581552459918) (lf 999903581552459918)) (lf 57729259970569) (lf 3277077) (lf 12080382004)) (node (node (lf 128104447385737) (lf 1071984265065775208) (lf 128104447385737) (lf 128104447385737)) (lf 1827037) (lf 3408225) (lf 1134992876326420508)))) (node (node (node (node (lf 1335435) (lf 94569274867752) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 135249057988616) (lf 26941189349391) (lf 26941189349391)) (lf 8389369885) (lf 3424633)) (node (node (lf 7453250302387237781643) (lf 698140415009931276) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825639465) (lf 17181769832) (lf 3825639465) (lf 3825639465)) (lf 15503777959) (lf 94568940011548)) (node (node (lf 14429708439) (lf 2056240) (lf 14429708439) (lf 14429708439)) (lf 12953575583) (lf 7986815065) (lf 10201333784)) (node (node (lf 8412490009117514285188) (lf 1130511270958104632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14832836757) (lf 3211559) (lf 6641530511643681980440))) (node (node (node (lf 9463472261) (lf 1135012670757371968) (lf 9463472261) (lf 9463472261)) (node (lf 167129056133160) (lf 9529851918) (lf 167129056133160) (lf 167129056133160)) (lf 193520556818524) (lf 98966985793588)) (node (node (lf 1215997189164187654) (lf 1107970729880502284) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516157) (lf 1044925280483147812) (lf 516157) (lf 516157)) (lf 15906676909) (lf 1134993975838007326)) (node (node (lf 119307280507017) (lf 16846340214) (lf 119307280507017) (lf 119307280507017)) (lf 140750441906360) (lf 9445872513899808129212) (lf 10603823134)) (node (node (lf 26940786663461) (lf 1130531062973005892) (lf 26940786663461) (lf 26940786663461)) (lf 103367511432038939215151174) (lf 3350935) (lf 783709903146827800))) (node (node (node (lf 2617368583) (lf 1135024762163740748) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 17181212708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7852630117) (lf 13087801408)) (node (node (lf 29139004465157) (lf 1071941932995690510) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466523) (lf 8560181070686570725444) (lf 1466523) (lf 1466523)) (lf 17248936169) (lf 864790095440904244)) (node (node (lf 10478164998020038606860) (lf 882796796832153638) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 98531217821732469624815622) (lf 3514795) (lf 1409120)) (node (node (lf 31339370061833) (lf 1130534361642156102) (lf 31339370061833) (lf 31339370061833)) (lf 53332287348761) (lf 3293511) (lf 864785696924631068))) (node (node (node (lf 9740061028098481635332) (lf 882790748243132424) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16577454265) (lf 108864805060676) (lf 16577454265) (lf 16577454265)) (lf 7047274567) (lf 711652308504789016)) (node (node (lf 17044108140563) (lf 1130534358286712852) (lf 17044108140563) (lf 17044108140563)) (lf 16980123837) (lf 8389566517) (lf 10939531340)) (node (node (lf 319523) (lf 107762541953072) (lf 319523) (lf 319523)) (lf 59928551661581) (lf 3424537) (lf 117660629778496)) (node (node (lf 1044928033423917192) (lf 1108013062084804712) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1827027) (lf 3539297) (lf 783720903766032414)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084360464600666636328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 1098953083654111240) (lf 61026184060943) (lf 61026184060943)) (lf 1826911) (lf 3375485)) (node (node (lf 1207006482449645572) (lf 85221546786828) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3825541145) (lf 17181818990) (lf 3825541145) (lf 3825541145)) (lf 15638241449) (lf 85766739353628)) (node (node (lf 13745439023113) (lf 13154607172) (lf 13745439023113) (lf 13745439023113)) (lf 1581121) (lf 7852597305) (lf 98966515908636)) (node (node (lf 10846892702916925472774) (lf 1044936279022436408) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 16443285653) (lf 3244331) (lf 774706007527112728))) (node (node (node (lf 10000375941) (lf 864786790799114286) (lf 10000375941) (lf 10000375941)) (node (lf 1482931) (lf 127553281785876) (lf 1482931) (lf 1482931)) (lf 1892581) (lf 10469531676)) (node (node (lf 10671480967) (lf 747682759824424974) (lf 10671480967) (lf 10671480967)) (node (lf 417819) (lf 1153055656032239652) (lf 417819) (lf 417819)) (lf 1957999) (lf 95669055676462)) (node (node (lf 119309428007049) (lf 90170355744804) (lf 119309428007049) (lf 119309428007049)) (lf 680003) (lf 210014103650366) (lf 11544100904)) (node (node (lf 31339370061863) (lf 1130534361507938372) (lf 31339370061863) (lf 31339370061863)) (lf 135804250415303) (lf 3506497) (lf 810731500911099928))) (node (node (node (lf 4765048839) (lf 1130484879457419272) (lf 4765048839) (lf 4765048839)) (node (lf 103915996881045) (lf 130853024677926) (lf 103915996881045) (lf 103915996881045)) (lf 7852564517) (lf 14362001443)) (node (node (lf 99516071190675) (lf 9932333076) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056347) (lf 8560262136579375169606) (lf 2056347) (lf 2056347)) (lf 1941737) (lf 963869282075697204)) (node (node (lf 990895282651873420) (lf 1130522264866586662) (lf 990895282651873420) (lf 990895282651873420)) (lf 48933166964805) (lf 3227913) (lf 11677532206)) (node (node (lf 101716168335525) (lf 1130538759688732742) (lf 101716168335525) (lf 101716168335525)) (lf 53332287234073) (lf 3490135) (lf 7084333436405832597532))) (node (node (node (lf 9740205152083657170950) (lf 1130522262853320712) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16577257623) (lf 17181474884) (lf 16577257623) (lf 16577257623)) (lf 7449927719) (lf 810737553325326360)) (node (node (lf 87421443301523) (lf 85222217875478) (lf 87421443301523) (lf 87421443301523)) (lf 12684992669) (lf 139104664461493) (lf 138551552344140)) (node (node (lf 1368227) (lf 118757658394672) (lf 1368227) (lf 1368227)) (lf 1630351) (lf 3522845) (lf 786504)) (node (node (lf 11745468587) (lf 1130537662861443182) (lf 11745468587) (lf 11745468587)) (lf 1728715) (lf 3178857) (lf 1135001674701570078))))) (node (node (node (node (node (lf 1106053) (lf 9297942726354516951070) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 140754334695542) (lf 846771849111306380) (lf 846771849111306380)) (lf 9224371956932425629850) (lf 3195245)) (node (node (lf 756688309476966532) (lf 1071941932593037320) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1107989974287171734) (lf 17181491270) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 15638257863) (lf 963853888912908312)) (node (node (lf 10268893319) (lf 1044920335768289302) (lf 10268893319) (lf 10268893319)) (lf 4362592287) (lf 974951) (lf 11543969816)) (node (node (lf 10773348927599102173218) (lf 138004547862576) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 1071978770662473870) (lf 3522847) (lf 14362083414))) (node (node (node (lf 4630585349) (lf 864786797510000686) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 7969885227341442498568) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6376054815) (lf 3539325)) (node (node (lf 94567463469188) (lf 972862741059141644) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953526425) (lf 6789149506826970382372) (lf 12953526425) (lf 12953526425)) (lf 9224444023324234301610) (lf 1134996726765027356)) (node (node (lf 31337759285257) (lf 16846094424) (lf 31337759285257) (lf 31337759285257)) (lf 141300197744825) (lf 2072827) (lf 138548935098396)) (node (node (lf 11745435815) (lf 1130538758749208632) (lf 11745435815) (lf 11745435815)) (lf 1098999269451923604) (lf 3195187) (lf 774711505085333528))) (node (node (node (lf 13221798021) (lf 1135002771931103278) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 127553416003606) (lf 1482805) (lf 1482805)) (lf 1990851) (lf 1409187)) (node (node (lf 10134659219) (lf 1130511268139532302) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 8560118003799113007142) (lf 1548443) (lf 1548443)) (lf 16040943791) (lf 11544059980)) (node (node (lf 253979) (lf 1044925283906158628) (lf 253979) (lf 253979)) (lf 1613893) (lf 3195139) (lf 11275075624)) (node (node (lf 57727112241161) (lf 972886381565771846) (lf 57727112241161) (lf 57727112241161)) (lf 8191327264458147414166) (lf 3227973) (lf 6420178592157042720796))) (node (node (node (lf 10134610055) (lf 1130493675550572552) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 16509747248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906676933) (lf 786499)) (node (node (lf 10537345173) (lf 882790749048438804) (lf 10537345173) (lf 10537345173)) (lf 8389140541) (lf 7852679219) (lf 107215269232704)) (node (node (lf 855771350710796430) (lf 1071947981182058534) (lf 855771350710796430) (lf 855771350710796430)) (lf 57729259986953) (lf 3162383) (lf 12080185396)) (node (node (lf 128104447402121) (lf 1130538760896692312) (lf 128104447402121) (lf 128104447402121)) (lf 778333) (lf 3539291) (lf 864776895462899740)))) (node (node (node (node (lf 1138823) (lf 963857187447865374) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 107761266884616) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510321693) (lf 3285391)) (node (node (lf 1006739467) (lf 140754333794312) (lf 1006739467) (lf 1006739467)) (node (lf 35737953542169) (lf 129757942218856) (lf 35737953542169) (lf 35737953542169)) (lf 16040911015) (lf 1134990677303123992)) (node (node (lf 14429642899) (lf 11141341222) (lf 14429642899) (lf 14429642899)) (lf 516127) (lf 135805928259798) (lf 10201137176)) (node (node (lf 125906229502117) (lf 138005219033136) (lf 125906229502117) (lf 125906229502117)) (lf 16443449555) (lf 3260709) (lf 6198808653873847435288))) (node (node (node (lf 2483200005) (lf 98967589847092) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 1153040260990173192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1826975) (lf 3441023)) (node (node (lf 1171471) (lf 1130533258238197772) (lf 1171471) (lf 1171471)) (node (lf 101716973658265) (lf 1153012775078117412) (lf 101716973658265) (lf 101716973658265)) (lf 16980484331) (lf 864777994370547742)) (node (node (lf 10330573028832560988180) (lf 15973179502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1153027620231151800) (lf 1711436585126035516) (lf 98966650126366)) (node (node (lf 15503581351) (lf 972885282054144068) (lf 15503581351) (lf 15503581351)) (lf 48934106488855) (lf 3359035) (lf 94568201158680))) (node (node (node (lf 2617319431) (lf 1135006070465986612) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 101166076067876) (lf 31339638464533) (lf 31339638464533)) (lf 7852597349) (lf 13087703092)) (node (node (lf 29139004465171) (lf 1044920335231418382) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564827) (lf 972885277557686320) (lf 1564827) (lf 1564827)) (lf 16040960233) (lf 138550008840227)) (node (node (lf 1269899) (lf 91269867372582) (lf 1269899) (lf 1269899)) (lf 125357547602052) (lf 3293443) (lf 1409096)) (node (node (lf 31338833158153) (lf 1062958374113345606) (lf 31338833158153) (lf 31338833158153)) (lf 9076798001593970114710) (lf 3162439) (lf 9297870667660967264284))) (node (node (node (lf 13355901063) (lf 137997836484616) (lf 13355901063) (lf 13355901063)) (node (lf 12416606359) (lf 127555697705016) (lf 12416606359) (lf 12416606359)) (lf 15369543845) (lf 16913031292)) (node (node (lf 12147990677) (lf 1044920335634071572) (lf 12147990677) (lf 12147990677)) (lf 12953559221) (lf 9224480056519836713138) (lf 1135014321366990912)) (node (node (lf 8191210140077751713934) (lf 140754334040102) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 57730333745161) (lf 3162391) (lf 138550545711156)) (node (node (lf 128105521160329) (lf 1130534363923857512) (lf 128105521160329) (lf 128105521160329)) (lf 1810643) (lf 3440993) (lf 963856087936237596)))) (node (node (node (node (lf 1597579) (lf 94569274900520) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 17180983304) (lf 61026184060971) (lf 61026184060971)) (lf 2072797) (lf 3449251)) (node (node (lf 1155085) (lf 10403020812) (lf 1155085) (lf 1155085)) (node (lf 3825639449) (lf 135255768875116) (lf 3825639449) (lf 3825639449)) (lf 1908841) (lf 810737553593761820)) (node (node (lf 14429642887) (lf 12349300792) (lf 14429642887) (lf 14429642887)) (lf 1564847) (lf 7986815033) (lf 138548666662936)) (node (node (lf 8412526037914533249156) (lf 891813891691561016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443449541) (lf 3227943) (lf 7084252369413516525592))) (node (node (node (lf 10000343173) (lf 117659287601228) (lf 10000343173) (lf 10000343173)) (node (lf 1369129474381430824) (lf 135249460641806) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 193520556818520) (lf 10201096216)) (node (node (lf 96217938911371) (lf 698140415144149006) (lf 96217938911371) (lf 96217938911371)) (node (lf 499739) (lf 1098968476816900132) (lf 499739) (lf 499739)) (lf 16980484269) (lf 94569275613224)) (node (node (lf 101715094446217) (lf 2097307) (lf 101715094446217) (lf 101715094446217)) (lf 565315) (lf 9335178535360133824700) (lf 117658348077086)) (node (node (lf 31338833174565) (lf 1062957274601717828) (lf 31338833174565) (lf 31338833174565)) (lf 103366625961301253300994070) (lf 3375425) (lf 7895990173451506008088))) (node (node (node (lf 4764852231) (lf 698134917183275016) (lf 4764852231) (lf 4764852231)) (node (lf 99517816152213) (lf 11140464678) (lf 99517816152213) (lf 99517816152213)) (lf 7315693637) (lf 1597512)) (node (node (lf 83417800140907063963435012) (lf 1130534357884059662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2056371) (lf 1153030369411907652) (lf 2056371) (lf 2056371)) (lf 1958121) (lf 878307492533633076)) (node (node (lf 846763051944411276) (lf 1130511269750145062) (lf 846763051944411276) (lf 846763051944411276)) (lf 15503909063) (lf 3547567) (lf 16912842876)) (node (node (lf 57728186064937) (lf 1098987171132375110) (lf 57728186064937) (lf 57728186064937)) (lf 48934106505241) (lf 3342663) (lf 94568469594140))) (node (node (node (lf 9740205143286557491204) (lf 1130511267736879112) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508055) (lf 118760409858116) (lf 12416508055) (lf 12416508055)) (lf 7047274535) (lf 878288798956634136)) (node (node (lf 47830836387863) (lf 1130538756333289492) (lf 47830836387863) (lf 47830836387863)) (lf 12685058221) (lf 16980549875) (lf 6443073603)) (node (node (lf 352291) (lf 138001863180336) (lf 352291) (lf 352291)) (lf 12249124504285601153092) (lf 3375389) (lf 12885688384)) (node (node (lf 1044936279962468488) (lf 140754334580840) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1827019) (lf 3162467) (lf 810742501530304542)))) (node (node (node (node (lf 1089541) (lf 810740296735686696) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 7305793433487435923464) (lf 61026049810447) (lf 61026049810447)) (lf 6510338135) (lf 3391869)) (node (node (lf 95118293049483) (lf 828747552983023628) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953526453) (lf 135256305746036) (lf 12953526453) (lf 12953526453)) (lf 128108541542568) (lf 85767007789084)) (node (node (lf 31337759301653) (lf 16845930564) (lf 31337759301653) (lf 31337759301653)) (lf 1441187619047702584) (lf 7852466233) (lf 105563585773596)) (node (node (lf 10847144907794660253730) (lf 1130531062167699512) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1098999269854691524) (lf 3178801) (lf 6420178589958019465240))) (node (node (node (lf 11074117765) (lf 864786791067549742) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 134150351650836) (lf 12148170899) (lf 12148170899)) (lf 1876163) (lf 13087506460)) (node (node (lf 11745353871) (lf 1130494775464869902) (lf 11745353871) (lf 11745353871)) (node (lf 11584834534455200006170) (lf 828753594659766310) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7449960495) (lf 107214062059566)) (node (node (lf 828746454143238280) (lf 828752501791981604) (lf 828746454143238280) (lf 828746454143238280)) (lf 1614019) (lf 17249050817) (lf 95668786282536)) (node (node (lf 26940786663433) (lf 1130537660042870852) (lf 26940786663433) (lf 26940786663433)) (lf 119311441649815) (lf 3522881) (lf 864774696439644184))) (node (node (node (lf 9597689991) (lf 1130485978969063432) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 135251071254566) (lf 134702322458773) (lf 134702322458773)) (lf 6778560549) (lf 14362001475)) (node (node (lf 10537312403) (lf 738675560972320788) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150015983770) (lf 1153040265150922822) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2105581) (lf 98966986031156)) (node (node (lf 8117414155484147122316) (lf 1044926383417786406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 57729259987013) (lf 3293449) (lf 117659421818926)) (node (node (lf 92919941079177) (lf 140754334302278) (lf 92919941079177) (lf 92919941079177)) (lf 6510288921) (lf 3539287) (lf 783712102170083356))) (node (node (node (lf 9740205152083657170948) (lf 1044920334828765192) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 855785096216887446) (lf 118760544075846) (lf 855785096216887446) (lf 855785096216887446)) (lf 7986798663) (lf 878300893584719896)) (node (node (lf 118207768879251) (lf 1130504671606538262) (lf 118207768879251) (lf 118207768879251)) (lf 16980091053) (lf 16980549813) (lf 1135024762163740739)) (node (node (lf 1400995) (lf 138003205521456) (lf 1400995) (lf 1400995)) (lf 1958031) (lf 3359007) (lf 16912449608)) (node (node (lf 15772000427) (lf 1130538762373087342) (lf 15772000427) (lf 15772000427)) (lf 2056403) (lf 3211625) (lf 6641611579735509680158))))) (node (node (node (node (node (lf 1138821) (lf 810734799445983262) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 90169080578056) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1810525) (lf 3244397)) (node (node (lf 92369178402950) (lf 1130534357481406472) (lf 92369178402950) (lf 92369178402950)) (node (lf 1107989973884518550) (lf 127557845188696) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 15638257831) (lf 963877532842246168)) (node (node (lf 118207768879239) (lf 1130537656955863062) (lf 118207768879239) (lf 118207768879239)) (lf 532543) (lf 974935) (lf 95667712540696)) (node (node (lf 10773348921001831055364) (lf 130852286480432) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1761491) (lf 3178789) (lf 138552827412566))) (node (node (node (lf 1409392645) (lf 95669054963758) (lf 1409392645) (lf 1409392645)) (node (lf 1071952929991475342) (lf 8560181037701221892104) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 778271) (lf 3359103)) (node (node (lf 94568470126730) (lf 1044920335097200652) (lf 94568470126730) (lf 94568470126730)) (node (lf 12416524441) (lf 8560036937906308562980) (lf 12416524441) (lf 12416524441)) (lf 1941613) (lf 94568603738142)) (node (node (lf 48929945329673) (lf 15570526312) (lf 48929945329673) (lf 48929945329673)) (lf 141300197728441) (lf 2056435) (lf 92369580261406)) (node (node (lf 11342766215) (lf 140754334187576) (lf 11342766215) (lf 11342766215)) (lf 1098999269854576788) (lf 3326259) (lf 6641584554839210524696))) (node (node (node (lf 1105927) (lf 9298122879135705120814) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 135249997512726) (lf 31339638579221) (lf 31339638579221)) (lf 1990819) (lf 1597612)) (node (node (lf 7748434236364146507923) (lf 891797947900542990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056381) (lf 1153040263003439142) (lf 2056381) (lf 2056381)) (lf 1958119) (lf 13087637580)) (node (node (lf 1286299) (lf 1062939682415673380) (lf 1286299) (lf 1286299)) (lf 97926681079912863791333380) (lf 3219847) (lf 11678351406)) (node (node (lf 31339370061861) (lf 1130522267014070342) (lf 31339370061861) (lf 31339370061861)) (lf 9076798002144061571222) (lf 3260741) (lf 6641539521041959993372))) (node (node (node (lf 11208351879) (lf 747682759421771784) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 2097200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15906676901) (lf 1597536)) (node (node (lf 99516071190661) (lf 1130511268542185492) (lf 99516071190661) (lf 99516071190661)) (lf 4094074909) (lf 7986896947) (lf 963877535526600768)) (node (node (lf 999886538786652302) (lf 1130534359494672422) (lf 999886538786652302) (lf 999886538786652302)) (lf 57730333745221) (lf 3211535) (lf 12080218164)) (node (node (lf 101716168319113) (lf 1062977065811017832) (lf 101716168319113) (lf 101716168319113)) (lf 761939) (lf 3318163) (lf 9298023790048298139676)))) (node (node (node (node (lf 1335431) (lf 1134993975838081054) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 108860778528776) (lf 1433647) (lf 1433647)) (lf 8389369933) (lf 3342703)) (node (node (lf 9597722763) (lf 698136016963354636) (lf 9597722763) (lf 9597722763)) (node (lf 4362543157) (lf 130857453863016) (lf 4362543157) (lf 4362543157)) (lf 16577781959) (lf 734173611149213724)) (node (node (lf 10671546503) (lf 16845684774) (lf 10671546503) (lf 10671546503)) (lf 1581247) (lf 7986913385) (lf 10201169944)) (node (node (lf 6641602578041397330052) (lf 17181925424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14564352149) (lf 3309861) (lf 774704908015468568))) (node (node (node (lf 4630683653) (lf 1135006073687605300) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 127552744914956) (lf 35737416622121) (lf 35737416622121)) (lf 1585320401457348696) (lf 3506559)) (node (node (lf 25840603750411) (lf 1071941932861472780) (lf 25840603750411) (lf 25840603750411)) (node (lf 106115288604825) (lf 828752495148138532) (lf 106115288604825) (lf 106115288604825)) (lf 15906726061) (lf 878307491057238046)) (node (node (lf 84122774184073) (lf 16846274670) (lf 84122774184073) (lf 84122774184073)) (lf 140750441922748) (lf 141304224719085) (lf 105563719991326)) (node (node (lf 8486285992611741450374) (lf 1130522266879852612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 65426915254295) (lf 3391803) (lf 963864888458526744))) (node (node (node (lf 4764803079) (lf 963875879145537600) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 127554355527716) (lf 64325255864341) (lf 64325255864341)) (lf 7047258181) (lf 12886237248)) (node (node (lf 15944596496389) (lf 1130531059349127182) (lf 15944596496389) (lf 15944596496389)) (node (lf 2056383) (lf 140753863868464) (lf 2056383) (lf 2056383)) (lf 17248936173) (lf 138550009159804)) (node (node (lf 1286173) (lf 137999849750566) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 3326211) (lf 1409100)) (node (node (lf 57728185999397) (lf 1130533262130511942) (lf 57728185999397) (lf 57728185999397)) (lf 1777753) (lf 3211591) (lf 756690504137375772))) (node (node (node (lf 13356032135) (lf 828747552714588168) (lf 13356032135) (lf 13356032135)) (node (lf 16577405107) (lf 135252279214136) (lf 16577405107) (lf 16577405107)) (lf 1892455) (lf 734172511369134104)) (node (node (lf 6641530511650192507012) (lf 1130531059751780372) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953559213) (lf 2007157) (lf 117660831105096)) (node (node (lf 1335331) (lf 101165472088112) (lf 1335331) (lf 1335331)) (lf 1925323) (lf 3211543) (lf 12885491776)) (node (node (lf 828755251310133384) (lf 1099005862830047336) (lf 828755251310133384) (lf 828755251310133384)) (lf 2056413) (lf 3490145) (lf 1134992876326453276)))) (node (node (node (node (lf 1335443) (lf 783718698971414568) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 9002749773083725561864) (lf 26941189316623) (lf 26941189316623)) (lf 1810589) (lf 3187075)) (node (node (lf 42333143932939) (lf 738675560435449868) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362543145) (lf 17181802604) (lf 4362543145) (lf 4362543145)) (lf 7047028777) (lf 864780749122306076)) (node (node (lf 7895918115861830975622) (lf 16845832248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564831) (lf 7986683961) (lf 11544002588)) (node (node (lf 8412526040113556504708) (lf 1130512370469748792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14564237461) (lf 3309863) (lf 702645109854011416))) (node (node (node (lf 11074084997) (lf 138550008840268) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1153040261392826382) (lf 1466419) (lf 1466419)) (lf 193520556802136) (lf 13087473688)) (node (node (lf 10671480971) (lf 10403037198) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 8560118002699601379364) (lf 516147) (lf 516147)) (lf 139104127590573) (lf 92363808899107)) (node (node (lf 119307280490633) (lf 2097403) (lf 119307280490633) (lf 119307280490633)) (lf 581699) (lf 210014640652382) (lf 10603986974)) (node (node (lf 22542605918217) (lf 1130533261996294212) (lf 22542605918217) (lf 22542605918217)) (lf 103367511432038939215151126) (lf 3408193) (lf 9297942723055982067736))) (node (node (node (lf 2617434119) (lf 1130480481410842632) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 101166210285606) (lf 101716973625493) (lf 101716973625493)) (lf 7315693605) (lf 1335372)) (node (node (lf 10182836929063844724740) (lf 1130537656418992142) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1400987) (lf 8560262135479863541828) (lf 1400987) (lf 1400987)) (lf 2105583) (lf 98961147322420)) (node (node (lf 990878240020267148) (lf 891803996086911014) (lf 990878240020267148) (lf 990878240020267148)) (lf 14430036103) (lf 3178761) (lf 98967723868206)) (node (node (lf 57727649128457) (lf 1130537660177088582) (lf 57727649128457) (lf 57727649128457)) (lf 5973401625) (lf 3391821) (lf 1135001674567352348))) (node (node (node (lf 9740205152082650513412) (lf 891797947497889800) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16577405095) (lf 127556503011396) (lf 16577405095) (lf 16577405095)) (lf 7986864231) (lf 94568939978776)) (node (node (lf 47830836371475) (lf 738675561106538518) (lf 47830836371475) (lf 47830836371475)) (lf 12685058205) (lf 139104664576181) (lf 13087014988)) (node (node (lf 417827) (lf 108862053597232) (lf 417827) (lf 417827)) (lf 1663175) (lf 3391773) (lf 138551351017536)) (node (node (lf 1044936279962452104) (lf 1130534364192292972) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 2056415) (lf 3309923) (lf 94568603811870)))) (node (node (node (node (lf 872488965) (lf 864783492264230952) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 7969876220142187741192) (lf 61026049777679) (lf 61026049777679)) (lf 794719) (lf 3416479)) (node (node (lf 95118293049477) (lf 882790748511567884) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622761) (lf 17181868148) (lf 12416622761) (lf 12416622761)) (lf 7449976939) (lf 963859940924637212)) (node (node (lf 48929945346069) (lf 13288824902) (lf 48929945346069) (lf 48929945346069)) (lf 1441187619047702576) (lf 7047159865) (lf 10469605404)) (node (node (lf 88859811084653856798556166) (lf 1071957876786708536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 990910679371776148) (lf 3211569) (lf 7084261376612771282968))) (node (node (node (lf 13221601413) (lf 7896071250339426730030) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 135249863294996) (lf 16308936883) (lf 16308936883)) (lf 1876131) (lf 10940039198)) (node (node (lf 783713206178758790) (lf 85221681004558) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 972868784883105830) (lf 1564861) (lf 1564861)) (lf 7449927727) (lf 98967590559796)) (node (node (lf 972878684850667668) (lf 882795697320525860) (lf 972878684850667668) (lf 972878684850667668)) (lf 1630403) (lf 17249042624) (lf 105564391079976)) (node (node (lf 57727649128487) (lf 1107993270875504708) (lf 57727649128487) (lf 57727649128487)) (lf 135804250415255) (lf 3547567) (lf 83567984574488))) (node (node (node (lf 10134560903) (lf 10402988040) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 17181229094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16443580645) (lf 14362894422)) (node (node (lf 12147925139) (lf 85222083657748) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1153052360986968152) (lf 1548349) (lf 1548349)) (lf 2105577) (lf 1135006073083625524)) (node (node (lf 1302559) (lf 1130531060959739942) (lf 1302559) (lf 1302559)) (lf 40136939708425) (lf 3326217) (lf 11677728814)) (node (node (lf 128104447402149) (lf 1044953871208480856) (lf 128104447402149) (lf 128104447402149)) (lf 5973286937) (lf 3359067) (lf 7895990175650529263644))) (node (node (node (lf 92919001325703) (lf 1130531058946473992) (lf 92919001325703) (lf 92919001325703)) (node (lf 1107989974287270054) (lf 127556637229126) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6912794663) (lf 878307490654584856)) (node (node (lf 87421443301511) (lf 882790749182656534) (lf 87421443301511) (lf 87421443301511)) (lf 16980091037) (lf 1135041812513980596) (lf 85772107743256)) (node (node (lf 1466531) (lf 127553751547952) (lf 1466531) (lf 1466531)) (lf 13624729743) (lf 3408159) (lf 14362001484)) (node (node (lf 11745452171) (lf 140754334629998) (lf 11745452171) (lf 11745452171)) (lf 1728667) (lf 3309929) (lf 7084333437505344225310))))))
set_option maxRecDepth 524288 in
private def p17599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169c11c41f98b3607e2001c54b000515262a480028a831504001454d8a9a000a2a7c54f0005055e0a38156976701545d94269827609a25d5c05b17552e4e0bc8b9296df05ec5b74bd188ae00a25bcc05b16f102ae0e780aa962b0c4458a4b4380da2d0a063c14b018d13b629384ec835f05ec0d74155828e05520aec14702b9065e0bc8196832b05e40ca419182f206420c9c1790325129629484a48a6314942984359867e0d620c7c179031d059e0a4816682db05240b641658292059229ac5250a692bee1758afa869b0cf41a643c1891e0f025a3c33d168d0b0e16882cb04fd083607d801a84130824161820c979f00e419f846906992dae0df8b6a850b0cfc1dd8284979b11945dd4bcb862a2c122ccc5b30b312f260ea8498978f09ac16e4b6b82e608645b54b5d883e2d725e2c3fb07990d2619a8348834305cc0d04bc388e60d421f9c17307e5178e19a844f069117661d983e90bb218542f14bc188ea170a048c09108092efe22784710931150e2af854309312ef62a1855e8ba304d42e84ba996e201ca1c7c38f08090e061c0840487830cfc03683c106b1181630c86048acb185c2b2460b8c22182a5d3c45506e62ee211ac1730469183e09b85d1806a0212260c4c10b3216cc30745ad8c5216b415e45c382e606f45d443ed826e00d404043a780b6170c5d543a387460fb41d345c3974e16622cec0b30ad2174203ec5c30c32016c03e4235833e08d42c8c59d0b212ec624381e5176115b630b856c97770cf401f834c9773127c2554bb7818203e25dac4410886006a136c26d05b92e865d085d296a70cfc2418b52976711e41a84bb188c2127203ec5cf16f101ee03d800100f92ebe10c84c0975b0cd40128348975705cc23f81a09753085c0cf4ba78b6617545bc4ba5870e0f325d1cb310b9d2e862f3859687e708640cf43cb866a11641a443c987920fcc1e54b5587c22d52274c4e908d211225cfc47d07620d4a5cec5ff00f215762f3855c859304cc02f8084850b123c031835885070a0c16482849737117c24e40ab82e202aa306c1730c192e662ca85698c2215a2306c47500ae06822b8c60d0ae109a60f6808684cb09a41608264972f051420f830d0a722bac0b04b95820610ac1e3482f81ca105c1d047b985ca0b844174581860a10842c0429b85360a5c3dc4b9388da065a0abc41702ad09ce274846909fd02de05b801a84df09cc13782dc8c030c5413e45438b6618020c3c5430bf500a60b88029030d2e460768262971f10a42024b8d811e02925c5c5250a7d037606e8b88966f0c4459b45b1857a16fc2d84b89882e0c8a0b5c31902d52e1e286827b07892e1613c83c482b7051c0ad4b83811e028a5c0c14d028e028a5b4c04f16d12dfe57482af01dd2df618883288b9b155c2a1c5430b9a0d425bdc00f08912de623f8351866e0d425bbc33700b60d4a5bac23b05b9081616282d704092dce0bd848d08912dc657a855696df07842468061035d2db603b85898b1218642ac45a18c2216825b5c499033e2bd42fd459d8c2e16725b4c33706a201dc2e686170aad2986287893089d7112429384eb08092966171831c8c27188429085518aa2184a1a3c335068d293e30b85cc9497292c5308a590366293a530c1cb037e2922525ca4b14c206e452a4b6782e2061a5b2c05f01010e361c6840481570934228802d0311029e27e8530800f029c00380aa95f30c5c57c45818b0210c25a7c303169d2d8e27c84f5089114de283853696c310cc2c0c31f0a8f17bc2f885ba82d305240b44333876e2cac2c0433182f200dc235825903ce0652044c333057e0cc2043c089000a021a2a2c0030a8e15125afc09101492d762198b5b8a762d6631385e88ae718542b94b5788a2061a5a1c33f16852d561c383c696a70eec1ac4b5184860b725a7c2e5063d2d3619e8179008a006a5a5c8d511a610125a4cb450bf92d1e2368045069917262f385c8968b18642c44b43877a0d62049c14d01252cee1bd8379045115562c284330aaa17ca2becb3b0af92d0625d8228967f02f41144b3d85f6056259dc6290bd12ce607580dd00352cde0fd822882b3105c0ac4b35965a10ca0b5c42d029202f40b545c58b8a158e308856296670bcc19745c781ae171c2b5c60d0ad5181e30886068a6714942994b318c32170a597c5770bd52cb630e85ea8bb717c42ed4b2b8aa21762593c147164d2ca62e485e70b1d2c9e20c82ff02b52c96183830b10752c8e27982e90a552c860fd8224963f154c3114b1d812a129c5874b1b8c4e186a58cc62b162f18745864b1585de0ca2586c2e716190aae1558ae696270a1c168822c962305f40bf82dc961f07ec1054b0d882613cc2954b0b95fe0c72584c5b70aef187c2bb45a98c3e16a2583c34106861012582c23b160707ec17a82dc9603050c209815095ff18742db4afd85ee038c1914afb882614aa0a0c0e902812be60a4810102d12bde2c38af58c2e16422dec5550b7917d62a185f508710316062801a95e705240b54af1870e0e8230ec61f0c392bbe2da8aed8c5215f2575c62f0b0717c42c146278c52189a574c2a915cf0bb4194457985ea081a2a9c5530af12b9617f841902b3051c07281588647051c0ac432186460acc1904ae3828610341718150886f0514210830502c110d621b83e508692b8625282d70809) (ReplayFast.packedGroup 6 0x13040cf45d38ba60b1416b820b02960b340a686c50d7a31a411246bd8d7a2584201814b07f20534468817b00360cfc1c24961829a052405f4947843602fc44748d191a2086c10b896491a3100c1fc83f107fe22ec455c21916951b1616282d704161b122e9c2c505ae082c2e986c59306226c0a5814d0d8a0dcc4b9833d1156006a2e9c2cd058a0b5c1058c6b06fa088c2e9814b029a251c46886bd00360cf4362837312a6085c46149479132223c10b86bc91a30b1416b820b0c8922060a5814d032605e421e801a8d8f0c1418e46c58296053436286c70035219e44081b30392219a440c939037a218a2e9c2c505ae082c635814b029a174c00d8881136a22ae21f834c910325840bc8947036622ac614858715ea22041bc89cc910311fc02d88808ba70b1416b820b18d62584455833d067e26d44e6802b08fe016c2e9894708ba06cc5b3858715ea22065d0837d11a1174e4b0833f139a11fc19e89b5005610f40c981b10ba6279c0f5888106be2da22e9c1b112c20cfc4e6805b08fe0cf44da835d18da174c1a84c6d80b611fc0a681490b2e2a9c0cf88d1041e02fa635c14b029a31a60bd86470035319e2398b688d7b052c0a686bd0d76006a632c14d02962d3444f803700822154448836b16d5029e20a82f9014d064612c819098c7103461b459b964e00ec16541118216044400d44fb883e050c206859a896307fc11444ad896212b422444f789ee13ec2244c61862e10ac0898168820710ac081816898bb058c2bec57d0861316e1f08c5c98b3189c576830d189e058c25d80ad07092f162148bc507092e5e28080f1172d312620c8c488597106462c422b8832316a113c22b0596089a0abc0e502ad313617b8c4c98bf140413f4c5d81ca0e7a161c1a5058608921f4c5bd07d1316e0718c5985fe0c8a62bc40b16453156179853298a70bc40ac4c51878217c413f4c4f861a109c29d4c4d81c6055261ec0c91879312e18882aa8c5b14843168538968302b45a04c4985fe14ca623c1ab0c0112be25984af089131062118c40988b141c621c3070a712f661878bd8876f176c1db45ab85d216aa234c46906992f8e1208be29883141c29c46218c362c8a2d5c2530b5618842954c3f8316098261ec4ef04c530b60f38c2c98770f4421a4c3995d6058a61bc0d102a130d630e8b2298670b441034c3181da0c8a58dcb1b0a5518b62a8862c985f0c441974c2d806e02122edc5db0c5d148e31085510a452b9e187829d15cd30ae078850105010cb618782a5065930a622e8028984f01240394bef824a2fbc2c4807a818b01940624c2596da00a2611c02316da305a610c475009a06825ddc46d177508860338220979311d40248bc90aad307e01e8192983b09340c1461588ba185260dc42b15e53066020846b04ba065260bc4510051305618782aa982716841194c1188e60d940118451181101e6012807897cf11442388be70051303e00f8c0d809201da605c3bd0be130262a18076980f11845dd438188b600a21bfc37f07010fce23d83f2980b095c0ca45c388f6170a5fdc47b003e2fea601c24d1039300623c8bff803e2da25fec23b05012fee10f807717f32dc40cf4bf795c201e25fac46309392b86570855897e7121c24e4bf1892606ba5b2c13316c9185e029861697df00bc12681888c2f023430b4bed88d606525f5c23b062a0a025f4c2f5161d2bc60748af0818f03f4063413180be04c4042407d88b200bc03e4be7968a17f424c4b8f870e2e3a5f2cbc10b0d2ca60e5836716512f8e1c480c6965311745b38b2906912f86236819497bf1de438680f50e612f76236819280fb01f41a44bdb885a05a230ac0310691184623a81c5033d0e4e23f805b04321852110c2210c210e3e1c9838e97b30a94194432b861e0caa5ebc4310b3617aa2cec0551766086c2ce45c58476097a04dc455011a00ac04d85c5068d2f562bb8ae297a70f741e8871097932bd40d04bc1949e2de2274c4a309d12e8e22785e69743085c0cf4b9f973e02ca30bc2170c2d2ade1788322955f0c4c0b24aa5805e0f2a0e1c1c3156e2a940df8aae973f15a42a44b9997460d4a2a2c08d0a89250e01c8ab2880b25044a1840496270c545894b87885a059a5b5caa3089e00bc5abc5fd15c32cc41a44ab388c20d32553c053042e11d40cf4aa3889e1262314cba11755186602a86188c2b18545bc461f88ca0d3230ccb7908fe085c30a461781662e640cf46158baa16640cf41c383862acc0dd8aa68387070c0ea8aa28c2312340d745f9805e0d222fbc56b000517c624983588bdf12445c345e788ea2daa2f2c44b179117862948ae08bbf01245e045c3809a170a274c33d09d1175e19b8b9e8b7f05c45ab40a78a4a029a29bc4230a6d05460a1815082c705140b1418582e206120c1c171030506260b8818882a7050c0a9434b866a0d2a0b0c14502c1068e0b981a2833705cc0cd4353866e0d4a0cfc173033d06760b9819c8b0b16fc2c2457b8b7e15ea2d9c5f10bdd152e2d9854a8a9f16cc2a7455f8b66157a2a6c5e70a99174e2f385d28b5718542d5459b8c3e166a15ec61f057916be30f85d68b4b18a42d241f98c2207e211cc6190471158630c85608a83185c2a044398bf210e22d3c5f708710fa62f283e88b4b177c1f4459b8bc20fa215ec5af057908e62d282388a97)) (q (ReplayFast.packedGroup 6 0x26c41b089ac90c7218c4e44035806a21ce26e893490df119401c834c85030a0448d486386b6277a303c6070a85215601b8880906b242c0e38914904f233410b895c8d8b24e410b88b8817f0b5c166814d029202fc1c182248323064460e46c380ee2dc41f946c1809a2ea41f946bd8296051c0208257027203ba304c1d31335180e00f8025113d17d657b83f28bc301041d245d38046007c44b44e186f2174c1b5836509c1174e43b835d10e508ce00f81d708060fe41f883ff080a26a44e889c5182e187c021858b0b1e23a41ca85a10aba2754119809b0a1e086448089d904f6255a2d1c0490096232c5a188b4822f045c47f459f935224fc2cec04f1821164602d85e68ac702342ce45438396305a270c3791351045e0a58149077a045a255c04d0096253413a88fa893706c40ec81d112de301449d4461829605345da43b188c22fca0c8c58900e500d648880351255026e025811b00e500d616282d70416174c01a809b10be064401c86bd12350a0648f835d124d064600e8855007200dc44f889703221354453426987e20ffc1cf419188aa072c2df8b450bfa0de4450835d08e6126204dc895006a174c00e82c505ae082c0c882690136032c1be88cc8197013c22581d706ca11cc604409b809e0cdc00e808d0502026c4d8804500862514476817103922f442c3858b0b1e15042b1855d0132032c039409b86be026a140c44b03ae0d942398543181d09a600e83791392075c13485590b260a0402188e906fa231c5538c2712ae046c0928901068f09d44ca42818d7a26a2134c44b0806052c1fc83f107fe05345988b4517a210145a689a906e60dac1a3419189aa00d204dc373013500d62e9800900160b1416b820b08060fe416683f105a60ffc2f08281044a126c0d880350392075c0e983b104d225244f58191133d0ec616983ff112e229c44e819188c6121c13b819084d30fc420185d307f20ffc2f082d7059a0a04112849b036200d40e481d703a609a4114801d0012002c162820b07621d3c1b9859087630ec44d88455174e0dcc1af84798c1217241a343b188f20cdc24f8487076224f44c8846308aa2e9c1b984490c061b0c27085f48763121c16983ff04ea09dc1d88463032311240c884ec87630fe41a783ff079a24fc47b894b06e60ec441a42698012002c16983ff008a2514255893c806b126c0d882d7059a0a0411283f107f2100c1ff85e10ba6002400582d3006a09a41a288270396071c43e886f0957121c230827708922e6c2764269806a215416282d704161af443940358ba600e416282d704160b341408225093624b41fc83ff006a209c0e581c71362264413b827504d226fc47f89ad078e0ebc3a8403585ae0b3414085d3006e00d424d8225003a0b1410584ab0d7a225a255c1b107e20ffc0e581c709560dcc453889d090e2e6c13483a08957115424f86c50955126e16b8281041e174c162820b093600742d1859f10aa00e401b889f112e1154360459f8466167c3028b45174e2f44413c827008a00e4431482790e600dc49f45a3915e221401c86bd1371126e16b82cd05020894114820f0ba600742d1849b102b115c360cb670c0f304c2c545a385ae0b3414082250452174c162820b008205340a58b4d041e00743038815104e1b04119859f0b4618142ae8ba700e6239408d8125112723fc13a89908d83227c1af86c0904f01dc609855a902b22bc4dc8373034a2052303c14d02962d3402786c10c0e0dec4e846c186f62282303c2330b3e18145d3859186f626a224dc01d08060fe41f883ff112e2524119859f0b4618142ae8ba7127e010c46e849b0b2201ca24dc125023624f413a88f685030a0424d890a8b23013c1bd840489832ef403b449b89820a0424d81b110ce07240e581af090e21f224dc49b125a2f442c585a1102605340a480bf116d12fe2108c5c8937130416282d70416174c140892d07e20fe420183ff0bc2007444b885508ae07245b3858715ea164424d8899009a0fca24dc49f112e115c00e81c916ce2d142fe858f0aba161c2b681710012002c30388a7090e078c44e84bf113e0cd436085f509c2126c22446c188ee11e445988a116a60dec452888f0256309a25fc89d112e05c4004800b058a0b4c02184611122097c224824d09c21b0441184bf0be9181e238849906d60d941b6889f114222940218c0b0be2224444983a90096046c5db4591858a0b5c105814d0292251c40844c1912a174c01c82c505ae082c140892d029a0524260859117a2162c30385a1174e204c05f88c29027086c1194591807205340a4893f06e6209c10d80bf1171130601c84c10d7a24fa260c1b10072072c0d9874f06e626c4260895285030a0449644c1890e06ba140c14d02962d342e98037058a0b5c105849f0502164442a84c1113206bc2378487114e075c63244c1837a13022c8c5910d7b0dcc3a7459190e616444a981af0926121c4d489b106ca075c4094591843206f44084281808200dc0a6814b169a00740d886bd12c221cc472828112a6086423d804d046616440cf4281836205340a58b4d03b6077c4c889b1024a11c414085e5177a01ea140c2cd05a60d941b689a9135a17c42498b4307760a024b0c37308aa2e9c362c6090b920d2a35ec1b1093e00dc42a84c11132077c453847118c9130610c847b009a) (ReplayFast.packedGroup 6 0x18c02f83c5017e01d44bb88fb12f6065c1d6877880eb01d4025811b006a0b3403082d700ba088c0c480bf00c60fe41ff805f078a24ac0a48197033e1d0403f8bde833f23e410b88b4832f21bc431418980c60fe41ff805f078a05243ad873d0eba1cac03f83d50e0d02fe08d80351256133403180be823724f45c0404b8236012c031833f127a232c2308359077a0a1416982cd050d049e0408083027607c2025c01d10be24f4025892b05ae0b344378b81006a018402e82230312049c488418980ba22da093c0610502243410b875a8237007442f4117806211745b340bf88060fe402e838480d700445bd401d803a012e26d892a803b01c403a892b05ae051c166806b00962f342e1892706ca0dac44089a91702001400e803b007a1384472893f13720dec11484511186012410d8719017e01cc36085590aae254c5a2856d092617c40c48b430752033407c88fe817f046408d8116815305e401e801a8097249c03580711256012c19f80a9003a0094011802111962f340cb40a980960de4035804b01520cfc03a80bf119600fc01d803d033d02fe035804b0152049c03a892b179a254c05f804d00ee25cc4688232824f24ac03a8005008e01bc034861f00ee254c5e488c28153012c03580751256051c0a68345024e0814002804700d20de4054820300ee22e449d86c5046508160258379024e113c1a2804b067e01ac038807505ae0b341128205129a261c0268257007a07cc1bd84a3102d095e03a814b029a006c0bc88b91275081605f88d1040a012403b82338aae157457a85ff0c221822102c8bb040a01342f3412780d6012c19f88cb0076113c03a8b57024e2efc1bc88f0824f01d4025844f15c2113c5ab849300ee01ec02481270b460e0c5df820588060fe41f883ff06f62d2a0cfc93f11ca11444dc8471093217f42ff8b450aba02ac04d8892832f24fc472846704d2080c0cb825703e9012e035804b003a0094011892b028e053405482030c3e24fa025c04b00ea067c2ac8077009e247a0cfc0751256100c0a383f907e20ffc0a68b450152080c2df819f0809012e01e803b007e01d4102855900ee013c026804b135223a44a089571202113c5f78346840b01d42cf81a99662178a0cfc07518cd01ae03a892b006a067c03580670352225c102889912ae30044b2420580ea00d40358067035224ac0cf8897040a08cc301801f0042226c45088af11221644226839b116108ce23a8035008e01d403b855715ea1844119821916d225da119c07508ea2da44e84205806a011c4bf88a712ba27ac00f86c283530df4035c19f006a011c03a806b035227244bb88c7114202341028c0f0aae1594059821b13a21344495420586d62d1c4d441a9806a011c03a81a906ca11cc5ff847306ca01d444785cd093506a6495897f119a229c01a8005040a158c26889ea80d7067c01a804700ea24ac2e9823300ee15645a2806b035106ee0d58222835327242df894080d706ec03a85d31256067c1198c67006a01c40f981a900d6011c03a85d31256067c11980770aae293c2ac8b45001e25fc4a288a7119a24146148c250ac6175c4d8845b13d627cc27489ee846700d40028885040a2724450836b06da1344119420586ca0d7c30f89b0837701d4102873a833f01c401a806f037607cc166806905ae088c023800500ea24ac1bc861f033e257449c88990956254a0cfc035008e067c4f58949115e26e4255c36b1845067e2e98205006a011c0cf85970aba01dc255821f1021170e4bf836b12e5067e23d83f3033e128e10f88be837700d4034806f00da011c0388075037607d41bc8b470946261c4b9894d117e25fc44d836b17f5128e03a84a30b86234c46688bb1746230a2e1c49b0aae157457a85ff0c12177c2e189ea8c1325744b28bbf12a5128e03a8b470c0612ac251836b1102254c47f86bd0bbe23942cb855d0135128e301890512ba209c4d88369094512ae466836b1185128e45989df0aae1af404d88ec8937303c44a41bb837625fc44d803500d222fc037894d008e01d424d8bfb06f2261a24dc36b168e25ca0ddc03500d201bc03a81bb06f223420ddc2cd006a01a416b806f04461cf203ac92b0362136c0dd8877106a09a401a806f0362136c0dd883504d200d443b80670376100c1fc83850946136c0d882d307fe21dc304827500ea075c0e4894508ce09a401a8011000a2dcc0ca825904ee13b203ac4db0c1206c444288fb12ee25fc25581d108e624ec1a8846704d2175401a889b0abe001400f80750936046c46f46098c1207640eb896e8c1318244bf4269807a09a242ac867129a24ec0db886a837706ec42f483592160744493413f821204fa134c4670406064a0ddc1bb121a018413481b1122200d442a8834837709a448a81bb122109a648d813b026a21bc13448558406215249ec005006600d248dc1b1010d240e57b8b66800f0b5c1628147029a028c003803d040d23de1af835091bb00cc04148cb829605340bd806f003522e622e803116da2d9a1d0c257074122ce57a819a914b109c0b1489f88260bac296489d95de0c7244bc035000a249c1b583650c3e26a2442c97f06ca25da440c36b06da26b243ec06f17e10f561ea80f5120521de43b894d03ae257243bc1bd038a25fa2fbc5f701ad218e43b886306ba0d9c4e248779352))) (q (q (ReplayFast.packedGroup 6 0x26b620f8c429353107c1838b60933f10d42a38320930705e44c1499d883214d2449c30716b9074e0e988929067137441a8ae70a7d1fae205840d0fd5175e175883285ef0bdc2eb470d87b20f74386499b881a102438f49958a7e225625a883483a722540e981d7133926461ff85ea846b086411a498785c6054a4bbc97715ae0d7c56d498382fa081a4bfc35d144925de1b2836b15a10c7e172831e8973119c25c47e987b21fa211ac47b04690aa6154853e87132cb42954205883e0812063c389018d08f60bc8976818f08f4063497b8816103420487ee8723102c2048782871b0e441c6497782f607ba3adc22f0eb525ce17182e50fad25be0318965806e020a2bec4210afa0582033c0370d8901960328067113525862058409101d25762058866928b25143a549578436085c52d47278e561cbc117872692a7108418280be929b0f443d7494b88420c1462e49498b6610d24a2c9450e8d251e1728754928b08bc39d493b861e0cba35ec2eb0aee187408d86bd012a24ea135c2dd04d6088a4a0c46b09fd170e20b85c2873f105c1cf493f813e03840aa486b885a21aa276c42b09d903ae20b82fb013e03aa413c2370ef10f1e21483c689630b94296445d964e166c22e8b8d096103fe20b8b8e816f02dc07f801a89d7123c2754583861a160c620416d862a0694186842702da209c13f493d85fa0b72482c2e7120924ee25382089273069418a887691870c1c461473d95da189c39e4533882a14ca495c2e11229243625a853d121918c6175862b0c62249e47b8562923f05e40bd81f092370c4c177832e91d3104c4744915860e2402488c5b50c4e3102242c4850891243620a8c549217069458948fb862a23ea482cb170b6e2406147831c91ef0bac47b454f819a034c2a748ff88c6065247dcaed0c4e1de4168873c8af715ec3128b2291f304242148b5491d323a458648f78aee1874580824f15f523c617584130aee1874478473d861a1cf2478c11b163a14b2476c04517c123a631185530b45239601e8bec91bf0d0c19e839c91a700f401d825e916b22d42da48d1862208ca466c26300820982052c00d000a029245dc427061a0582452c30d1149038e17b80e28327064c01b825e81c7038c45d8c4c91970bb45be445f88c6117c13242d385d62c04169811a918f12ec0568226821f043c62348c3905e14ea45fc36f171d22e6627830d084e30e20c9c25f1172064a2f1c5270bc5176e1c38bcd07490ece2ed83b28def13f430146f38de61bdc00d48bb9172307c12f4779884e0c3457686270ef122e612f846b04c522de28083cc8b0718bc2c182cc916b189c201431f860e0c7a459caff15f522c62168af8839f073c56048af87fa0fbc1cf48a796120c72199c425066503fe07f8b86820b041462348278a0203c441348a18a7a029a1fac3f5013a024a2a4c2eb1601129625784a5089107e60fc854890ef0c3443b489b847609f244cc16900ca2bca44bca551466087c5314895912621c40ea887e912721b44b881d91301224629f8a8a911f00cc04041cd911e07340e08a48911f28240da8a06910b0c2c620425584aa0b72003c4a7000d21de0fd8223164202b425d8877114922060d6822490ef2bac62744cb8632132a435c0f102d1175e20b85d690cf0b942954863971624da265c4cb167d217e0c58208827f0a8409f43f9854208ec1fc4835882a0be427e8534905f158c318482788062bac0b04779880630ac0b0475b852e0c8239ecc4f16822292106c0ff04191b1602e80828d870b4413140b7817602da0c4c18b094e13bc0c446c187c20e1c41746bd882614b20a5c14b047a2c0a308c41305d618440a840b5817202d2308cb1f15f51826074825e817b040405e460385ee2e42300c0e904c913b60888168816b02d400d423f847e13b2252c36f094917fe13482668bef0c8c0ad803b014917c60ad832300762e322f1c23f05b9177e49a8bca8baf03b40ae445b882e116a2b1c5bd0639131e17b856287ab16f41ea44c38986131c22444c983f6081a262c4c509921122054c35d0151174e0188b288b9b013c47b45c3870e316a04dc0210135168e1738c368b3f0bd461f459d805a30722cbc1cb17cd07460e8859c8adb014c5d0454b82ee152a11cc177047107e60ba81f88807109c201411b85d6046a2b2c06311b9158e20b8c308aab01b460544e9837e2a9a270c0590bad02f621680bc89a301145ee44cd80de17c2255c04517250f1e1868aed0c4e0f1a251c31302050f1e213840302c2140407883c6893710242194461881a0b9c1ee8431165e318a22ec15b0b36029222dc32302b6023c59c40eb81d60572202c4270c36189457686270b7a058c627821b169d100e186853887ff0bac20985770c3a054461e8afa87f30be407484fd04c505b60d28600817b0c6405e816c87e3107c21843e5883a103421843d585320c821dbc113170d0cce1998160868f0bdc0ac42d3811a009c2fb42cd884a03d40b04257884210cc5ae85e909762bb459b80ad02c508ce29e8b32840b10c4101cb590a71067e1f383e5060e141c1db8538832f040418b827c83130bd461982608237104c0a940bf8aaa058a054c025089e2fdc2398025089e0f5c5cc834880ff0134308404b82960534054401d803a012c42f4075855e07ba025c04b12560fe41ff811b006a) (ReplayFast.packedGroup 6 0x21ec44483bb0a1e222a049c33f00f60b6420082c702f2159404280930416006c063818e83b724a40cdc17908c6121203dc07b03ea076c0ef8179030e11ac49489310a36245a03dc07b1241061e2948527067e124a03dc1f503b6077c0cd807b10fe21c44bc807b0336061c43a835103ea077c43f847303b621c40d885270a4a146c444894104ba2dac42d418783ea076c16382d5030d0d460fa81df033601ec43f81db058e0b541ae836110ea21ec0c3c395072e098c255407b80f607d40ef892882430b1c1678329171501ee0fa807b08da1244090851b0a3e1132090c1f500f611b424881db11ce269203dc36508e6013c0fa81db036201ec4c98aa3004a130203dc18703ea06c403d80a906a2278c1c98121120e145450083bf10b90e4e1b2804f14490d4602781f503620d4412e839300f215642afcb3113f10e4e092812111b209ec28a88f486a3149c292894080f7061c4de807b025604941c989ae80f70d94239804f03620d442ea855f00f5061e0fa81db030e146c4c9418783620d94239804f030e266242ec52710b926662398aa290bb124428646298a4e123a154c50f12d107d60fa890e84f30d7455241f5855217ec57a819b03ea266431481b104b22224287888b04f2183442e42a9833607d44cc852513fe21d444682a9095527fe0cd89990c5211d44ff88890a3221ec293850f111628141ae8879091f123c1dd850c940b06c455149ff84b207d24fcc44f13f126665a3899893a7275c28789da933307d412c89990b262cc43148a4d13a627e61b58bac93a714944e182a30a7d12ae2558483808a0b64163848284b3149c2928258933318a40d88c2084b309644a0462983ea07a449444839776187c105427f8a4e14341d4862883eb07d449482cf05aa120c0bc8463090a266448b88cf0a52149c236844904fe1a0626f89dc84ff0b3c16a827f13a60d7c0d885270a1a0ea41df81090c52256c09586808c5318a450449d389be270a4ccc1f50336263443f4483890609fa4c6c4df111912162948527067e12120fac19b092a07d24bec52908020b6c1fb83ef138226ac19f84ea92f3147c43d48e78a1e253c1ca89a280f30dac03c48d786ca0dac4d548cf85aa0b3c13e48c993860d7c446419b859e0b540ee81e7033609f2462c99906c2265a1c9c39911cd06764d385151409066e0f381dd059e0b541c9819b050a06721e0c3c106ba0d844d743c1938e0d9c4d5428592420d745a3891c833b07ac494419b83d60a140ce819b1395067614281eb119207745e0895e83370a140f581b111922bd40ee895f13020674467821700a6066a0cec1eb03ba0a144c081b111922bd44af838313da11ec10c819c850b079c0ee82cf05aa09f40ee8285118a295a142c1b111922bd414281a1050a07744648a4f07820d444ac43c183ba079c4a883c113a5231616a82cf03ba079c1c9c3c104fd0a160d881dd03ce232414283930bfa2cc457a852908020b6c1fb83ef02f200044bc897d067e123c275846d08d623144aa83cb12d12316274819d0432263446283cb11ad26361be892e92fb0774490805b121d25e616a82cf03ba079c13f494f8a2a144c4cc428595ea253c4b88515131a147c4be8285175625e2464c1e703d61704464898112e2146c4c5851f12fa0e544ba844f06920e6401788e0919317ec0f381dd03d606c41c9892888db14a42938179067a11b422443938a52100416d83f707de05e41c9833f0bca11b427588c88bcb17944a8899308ea2a8a2f2c33f0a52100429382db07ee0fbc0bc85e509d6112424589f90a2a27024fccbbf0a2a27f2460c9f7177e26da2f2c46708d6179423a851b12d117962f2851b13f10e4e1c989ff14ae29544cb895106fa18644604a5788e611d44ac4a558bca2a8c4db84cf138527fe294852702f20cf42368449091223224e9c51512d52326464851f0a262692464c8c9133226941ca850f1345232628d844d889a14544f2444d872a145450043938726265c4e98bbf0a36147c4d589d7072a271a1c9c473072626842f289f709ba27fa1c9c473177e126422688c907262552464c39312a225a428f839512b522f652a88c9117a164446a4a55949e2bd4274896717662562526c44f089a26f2524c47f036615b4519caf7022d020e030803703ba020a0aac2f102a927ae183840b13d528b6182842116c128a601284550691035608e80c1005e0352472c25911c9289601281d908e62e745514a23944628945144a2b86fa2b7a512cad506d22b72511ca23145a0d7c56c4a2386b60d8c511423580b608d250fcaf51755282e02681bd00ed282623f8b7688f30dcc0158479174d281e5268a57036e282a4f9c42108662d6420149ef87ba10d2276c31309d927ae17283f1040a17ac2f9861d0b7a219c288831c93cf184c43349df85de2f624ecc4350a8e24524eac30d18812406170890093a310741e88430939b0b9c0a849c986160812054c04f0151175e17185d685af0b9c63142c585ae007425382c50415095e1868256938b109c62c406d80da3142453c2e3114d10161818404937f107c5ad8430929b0f744a648a7914e054a063c0db018d26e63138884936b0e54131473f860a0b32381c30514b10f1621483c48927124c22444a58e7e0a6438141fd889207f4252497f943e25fc51549b189ba20d2101c2030865)) (q (ReplayFast.packedGroup 6 0x1ee32a833f00de01ec53f406f867e01bc26f8a8480df07d41af84df142a10f42208a67093a136c0d881ed03d6079426a8a9714e2294c52f8a9b08aa00c402d85f500dd07d619e84df14f5077e0ba81770579076e22084450a19074e183831c838b0a5c45341a389de0324308419d84e22f1a0cdc0610ba1063e2288498830f0bc4617417385e2116a063c0c714860ebc54140c7875a0eac523407b8a362a02037c1c716cd01661758b0b113d00065a38000808f0f744f5404182760212000c0010082011c4e580410d01011e0ed80018002011c1bc892e80030004489404780822482000c07b018e25bc063847100b2112c023807b05b20b3c000887503ae12642fd8af502e601bc4aa4173843201fa000c0590896011c03d847902e6061c42b88e51112000459885fd177e017c28782771115000602383cb0a1e000444585e704ee21a20c3c04703ae2efc2fe8b31145105ce24a81d300f6011c3a040c780b212ec2258041008e26ac23c88a3018e2efc2fe85fb166205cc514887882e70164225804700f6237402e80611179031e02081d5037e075c4cb895902e621e202cc04100b2031c4e7417384ee0cc44e941398a1e275a063c4dd13b90166023807b0a52149c0bc833f033601644d989e904d2119c454818708922604015895f08de122c4f68219018e25bc43f40c7837a01345fc8a0a80b30de403d82d9059e0164037891300bf06fc4874059818e017c09c805913ed04e6023807b177e17f459880590272009401588830aca22b209cc44f008e0d22063c04102f226dc233817312f9017e19f80470a52100416d83f707de05e402f813911822efc233818709d617944fe8259018d04e60238bbf1311017e02f898509ba263a02fc5fb15ea05e402f89f708ce061c4b384e906f6235202fc5fb15ea017c03d807d85b20b3c037cb3b10f9017e03d82d9058e0b3c112805f09ba082c4b18565043201fc441405f808e01ec0d140598a52149425c404180820f3c0378041079e0fbc1fe839c808307d402c804100be0104090405f8a36269a02cc05f12520164227844b136e13744e1405980fa17f42fd8b3103be24c4527818f008e01ec0bc846b00b204e44e08a4f0a52149c35c844909222de44aa4139808e0d240008bc280fb077c2398041008e01f424c805980f630642398041031e011c09c89a51326238c01783490b82293c0ce827b10ba23f41d4805906a5067603d82cf05aa25440e28871033a09f209cc1d5122501f602389a3093207544c54041831e017c0238259008227c45008473149a09dc4b4807d0bf612640df898a80fb09dc4b4805b08e6149c52783530752143424489fb0b22262a020c18f126601f402f804700f609dc10f895f045a23bc02081390876021c13f825d10fd08b614289b2843f087c13b890e843f0964526804700f608b426b82ab043e06fc2c8827f137610ec13c804111e5087e023807b12ea09e44708041027210ec043821f10d90aae2398b310bfa12640df8912845b09641f783fd045a0e92142caa50b82293c142849116f2257a142c5270a1a0ea413b8a0912bd08b602f804700f6010409c843b04ee021c116887f12be09fc12ec1bd130108b6446896d043f071413f407d831e0d3c023807b0a4e0fdc1fe89af13ca09644f1807d11d6010421d8b850a1901f61a7852707fa0fdc2f7807d12b5063e0c7805f12520964530418f80be063c4a789e0831f063c0fac05f1251063e0fa805f043e14540c7844f008e135c4b881d3134216440418950843f11f4023807b154617ec52784e10a2a23f40ce85cd10e107d602f81731365067601b82c8831f14040c78259033901060208c0483bf01bc4f1418f93ea143c501406f80f63064457405f80be01bc03d846309aa011c29482d90a4e0b3c0bc84df031e1ae4224898f090e08940d1c06712d9063e26f818f090e25b40de898e80df135449740678432205a02fc98d069e01ec20083f709aa019c1c2404780be01bc5a3804709be23220c7c07b17e9011e023868100df01bc494409391ae21e41ae887480df011c142405f808e01ec01b806f012623fc476818f13960f04043806100be0b3c16a813b03ea265a0c7c07b012623b401b88ff00de017c0308087123a0d741ad89e10276233a049c07b010e01bc02e83f70022011c29484010a4e05e404981a31396118c0c78448834701bc02f804700c20b3c16a81f5132e04ec0d1409380de0b3c02f806105aa024c1ae81df03eb0a2413e41df858e0b540d1813b026e26d44c941a3808e0fbc1fe88c506620e82049c06f00ba0fdc0238401012624a40c7c4810709024e16782d900de01740308223002201ec294852702f21124231818d13020aac4a2406f80f62592023c04700de024a023c0470336063c5a389b2831f011c1b6818f00f6120c268418f8a4e26bc0b9848f138105ce28a850f132609644de40c78a1e27ea049c047168e21d2023c1790a4e14a419f80470892122c1fb83ef08020b6c275818703b60dac03d82d9059e01bc434888b110e0d541bd822d10b2087c43681bf0a0e2062037c07b12dd011e0ed836706d611ac233844f066a0dec049804700de018c434887b1106222442c847506f2221c24f821f018e18a444540c782e6138c21c85990345024e235834507de0ff42f0843b06b20dec23584670126) (ReplayFast.packedGroup 6 0xcfe579889904b109ee171827a867b2bb421b42d985120eaa0d0c307040900ee01181b7009a240c0d0400b811e00ec00542c795e60afc0ad407389fa176c41a401f8092007c0394239818608e42b780f8818b186c3118aed0aa60b4c0b1400b80160312154c00b09d907f600581fc816f002c05b420d80160832142c00b098502d600580b484b3002c22d4235801612ba0f9c00b09890446005811082e7002c2564139801613da090c00b1671024e0058b628037002c00d40878816107c102843105660e2203ec00b02e501c61cc826080bf24dc02f812080cf2d24055405f867a096449b8001122601f4043807103e6024c26b805f05b20b3c112806681270d941b5813909ae137449082d9059e089402f8629046a024c4b54235846a0dec142423580020b64163823482730db44924087827224dc12c891300fa0de404382d9059e089402f8001058e21a40f988870432137411ac2071021021e49b82c717162f641518086827324dc489807d00be248426b82c717160c6c5ec82a3010e21a411a8886812725541ca82a880fb24dc03e82a3171501f6489833f068609dc1fb83fd00fa2184049893304ea141c1e6882081270db41b28093138e276c1ca8138868700040e581d710c90cfe13b81e1010e04ec499851312490cf612c8928865b078402042d58826229a033c90f00ce24ba142c40107ee0fbc1fe821711550a06239818e84b3137c49b41bb851a0d620a5c03f08d10196005831503f608ec5e5814b029a0b14469801b00ca06ea037c1cb0c0d012e02587a9051e1e9a025c2950532206a008c00b009600d2005c00b00de0f84008421f85c22762005c259043e002c1e886668017199c005841f18862524317421f8cce002c18386ef07b2087c10242598a0e197a10fc66708121bc20edc3d10409004600886548017002c329406f8cce0fac10f806f07ba19c2037c21f079e0da410f83cf00de03b412c406f843e10f4222828509fe0e840ed841b08560e94140821f079e0cfc33e867505c21b1c03785b4850310ec10fc00b043e0fac34c82d50502002c10f83eb0d320b54376840b086a17ac30e8b230daa0cf41a1841706590b56005821f083e0eec16a843087770fac005821f0d320eec0ed421f87d618f44f5866d03b6087c214865e843f27ac33681f5043e19321ddc5e915da10a421683ba8877002c1ee867e87d7002c329863707970f7414c83c1881a0fc42a383aa877f2f542f5421f81da087a1dcc2e1077101be5768627086e01bc62143bb801619fc35781c30dcd0ee6146831c875f0b942c043ad9296160410d89be87570b8c0e943a18742002c14c82950da90e86005867f051e19f215bc0ad056d0b362f48434838f0c3c0e341cf86222c82005c00b039d0ade4ab8896839f073c33382b70cce0b3431185b30c6e107c1d042cd95ce073c3368b230c99073e4868646838f0a745fe41c3861a0b320dcc50713e506d60e181b5038e072c0d98ac4836b06e40da81ce8017314c31e81e500150e961ee866687430f7421841b9957a06e4565439f854a2c521cec2ed0459045e08b82d6872702b445c438587320b2a1b9c00105b20b1c1034369882e237a1adc2f106510d6639f8aef0d8d0d4620682e314590d2e20582e51459002e005866c868b0b2c1cc8a8a86830a3c279850113cd0cb607683a48657151c18e42db85fa12d429942d588121b92164cc350bd50ade20584090df50aae55d8acf03662b22142c3dd07a21a1a140c43d088a131c27f427f862e04045fe427b82a215dc2db81d284f30a3c27982e5164616ac31282b70ac509c629e84b518a909a625a84c884bb2bfc36341f5860e07d212cc33d06860e7a0aec2ff02b908b614e832a839b0bb40e6421f867a0d0c27e8415074907d61708911122907ae2838b19080506f655a8aab037a285a0f2c2f30a7a0cb20edc525028e106458341cd84760a741314117965e10d2037c0f10a020f22015c1cd140d00661898c1a8023004403783610056006419e84df14ed01be19e802b067e29ca015c01106b60d9c19f806f14fd0066008833f067a2a141ad8a7a802b115c5b3401183b60054008802b03d62ae400c81e500b607d40ed801503620cf456c81171492161c51b8af507e628aa0f2c1db0022005401581e5158d07d600a80110056079400c81b1157e07d450f858683eb0cf400a801100562b340f58ab10362045a0edc4df005700ac543407b87d60c8a015c01906ba0cf453a4019867e29f200ac33f14fa110421e849d067a2a1c1ae8a7480230cf419f8011002a137c511401592ee0d8c1b6836915a5004600c84df0022005200cc33d067e288a008c33f067a00441ad83611441005619f833d12fd004650e8367144d002e32a833f067a01bc00a8a7314ee0d941b08a0d14ea199c21a85eb0c3a2bec005813b0a3629a2005c0110016020200ac65500f60d6c00a8095023615dc2f584350ccd005632a807b06ba01bc1ad8a8706be28440ed8a6d15260064008800b002a28bc01581f507da2d940408a3b148a0464060822d11ee171c10f422d8bd610d4379421f8c3a2bec22c834a83eb0dcc26e8a8c83b7004400581da80f71954037833f0022002c53f836b06ce283c53e807b14d6076e09d808080f7195419f806f14fe0d9c53e8921067a0a041a0807b071a145454183b903b5)))) (q (q (q (ReplayFast.packedGroup 6 0xd340028039035e284c0fb809b055d01be0378a3103962f3440a8a9480930a1c544401f947e04bc51a8a6502562a0c00f8a5d001a061200fc943142600840248ab3030200fc5288a310392023400f80b3041e21f40f18a6f024a16742c48c26803f023401085670ad215845a2855b0132060c068801e8257299451f819114ba2d1c0958a50832300345a38a5080830104537412f825e06165288181808a2aca097ca3f024e2974532837b150604ae0168bb11426072402783b103c629bc0928190824f00345324125825604945448397147d01de5448395009b146c54e4023825e28fa006c02314260034541804d14f2250c548845103660de44378a99152a086424f8077146a13a42c985950c0a2d142d08bb9095200540c28231081e00b413c404d809a28d403bc00d06f62a0a026c053001a2a0c0d98379153228cc1f94023809a29e4011800d150601dc03fc37b1469016e2f3805c809b01340068a830366016c548807f07e613a454c8383146901fe0118593168a150c00a8a31179a2a5203bc217001a2a0c0d98127002a2a5403b84db152101de02681b306d601fc57a8076824f01342c38af507e6017202dc00d15060dec51a81b3180e28c402d805d86f22a6202dc47b0c2d00360d9805b001a01740938a1306be0d8c53c8a89180e28c426a8a9907e6164c5a2839507022a72093c47f00b606cc0938a7914660fcc2b68a9906fa28d2093c943001902961be8a9880bb0d3c16c400d952201740068be50a850176548847f036606040cc836506ba0d845098a791512003401c81270a8601742c38a3515ea15b2006ca9103020664518832706ca0d741b08a1314f22a240198127001a029420b82fb072e0c8a03bc0230aae01da193c45108fe06cc5e085fb09310c062748a3485e7163c2e4861485b30b6454140c78792031c41042d983660e9a157c275148d0aae28d8a6e850f147c537427d881613cc3098b2284d70bfc4ce42478182047407c411f85c616d42db8aed0aee10dc08f8150844b0f841d24073882a01ca0ddc2e10375082620f8c44833707840cd41fd862a09aa0f7c28503f906de61d85e9032f189c4ea417d865610c2062c2fd0189042626c8325123d003e3228225001e0bbc4c18649061e06da007c2250c8a05f40bc800f130608242bc82fd05f6025401a81090dd2065c34b4109806a02540f78303021219a42098211851e229a0f7c1090da2065e209857b0235003e11286450c9e084415f8301094e12d4324817b0012003c0bc822f0cd2195c32182e5081e14b431285bd063a0a240f78081051e065c3254211894e05fc0be801d048e19240db866905f60842123c5251279084618184b502120b8c0a184a702f605e444f80590c36188c14485530346152401a8247049a16b41088215155a133c55441b7894e0074588817b121e24dc10c84cf036d08960be8225099618fa112c17b02fa0c54112822309760e4a134c8a50436313a0b7c05707e618345474101888200aa062c4b51305028617e8268808f0b8c2088150806b1b4c08486dd0dbe02840bd817f006a0c5c02383fd02020a1c28083eb04fa16d431389ac808f1b7402386de806b042436e86df0142103406286dd02121b7c0508035060a0aaa062c5110a3a0682050c40d0c6605bc308895d0c36188c3128aed0b6616f44e886d904fa1aa418284210142058c21b80510182031213ec17b02fe0c5c08982d904f90aae1718179063a05742db86bd080106de0be817f125a24bc16e41a385ea05fc0bc82610346097a0cbc17f02f21822084c6a5021219bc02386a082131a940cb869f021206dc34782ab0d2a0a0c35042ab82f605fc0bc82a111360afc304428388160976172828f04ba2c8a0dbc19718c21a7a0cbc6a502f605fc0db868f032e040418b82a10d420a1c34a840b07a20d020dbc1b705420fba11ec40b12ba06f659689d0836f0ea414180f1084a0c1435282e5036e1a5414783a0836f05fc0bc80e904be0bd434941b5853e06d411e8009001e02020dac1790c010576459831c826b22944638c4e814310841ee8089881610c203ac41902b900ae187802a806b13cc354402b80be00ac21d80090026003c0be817f05e600d416e402b95ce01d4015817d02fe022405082dc811310fc22382f1064e13fc200813501121ad415781bc826b002400b813501dd02260bd8179055501d619482ed0d7e1b3c178869300ea05ec0bc81b480eb05ec0be817f0112134c3658b0d044a186c20f86bb0c4e0c2c62f8538805700ac197808905e20bb403a8401087e05ec223817909fe06dc35a4075887e002400b844700ea2dfc27f840107ee2902197c32f005705f40bf802b05ba00ac194817902f621540a3843f0012005c22386b515d201d45bf840109fe06f61fb8a3c80570c9c0de817902f600aa0dec327047a1ad20dbc1bd087a2b0c0db8a1a80eb05ec0bc8074814300240078013028e00d60508034888305f40bf82ef130621cc16e443d839206cc50c443b828e149417f8b108507110c0bd84470a1a0a0a20dc51114e1100635f84f30d9d0ff633d84f30d150fde35f867701a21a4a1f7c1f50d290fae22184470a190eee080850d050d0e9627e8af0836b07c40da86b4801b003400280a2874322740b0438984760a84131436987a603d4186857c86b30f4c2184343885a) (ReplayFast.packedGroup 6 0xcec20e83b5165617b4218840b0136028c35980850dd5028e19b833b083a0ed459585ed08621024358841d066e0cec1da8b2b0bda10c4204807d0dc501fe277850700fd01f617f807c8137199420e833706760ed459585ed033e10c204cc337067610741da8b2b0bda10c4049c4090d39022e19b833b083a0ed42ee85851175002617f831700110216178807d86260022022c2f106260112037c07d057201ba041c691028a01f2040c2a306b501fe14a852080fb0cec19b83390846141c2ec407b8d82170c0a5815680f3129c277826a806b036401a4077860e01be19d83370a0e310421183b280cf0a641d5406585ca1b1a031c3dd133d018641a84fd0bfd01760fd82c10482081c587803d001d016e576862704d1015e0ba81f880ab0c54161405385fe106422e404f860e0b944f5840b063a145c28e8b1b1359013625a88331891012617d815a801300241a1400b8012002a022c009067d010e00480648083002403e403980120aa201bc00903dd00d600480b680670024106403180120a12017c009016900b600482588057002411a4029801207ca012c0090221008600481728037002409c401780120482009c0090125003e00d80098012137c0124009801205ec0bc8a4a8013190c004800f0059002600482ff0832031400985f6801f00ac00782ef1306244c533810902010026321817b02f2002401582ef1306003c4898a6702020c9426c81f08013190c010802d001e031400480170052003c53388350a5e06d2016c53f004900a607783f71471008632780210c860a9c01486390cd2198c31f8283006a068c3224029818a1912012c00f14cd008e177893a8043110c0bd844702fe0c5c08183ba802b03c445b400d80a202345cf400594ca00840068a91000a29e400a836b14260d74541806306ce01045444021801a2a440028a79002a0dac509835d15060de454c802100c6008c5288a65004a164c2ca86050c162a8426e8a95093e2e9c51888dd03ba2ebc52e4025801a2a440028a79002a0dac509835d1506008c5288a6506f20d9c5448025077a291c0b7808314b900960068a91000a29e400a835d1506133452e837b0601008e0128a6f002a001453c800d15220d74541836715120dac509833502e200c40148133026e291c51f80c1015609342c3858d0ad603540a7837b14ca28d4011805114621504019808b014500a600a800514f20034548835d15060dac5098063111e28c45328023801a2a440028a79002a0d7454183791532113c0114025801a2a440028a79002a0dac509835d15060de454c806306ce2a24227813b111e29945188c2d14a2008e014858b0b42204c03f401f80f605a200ac0151426001453c800d1522157c00f4021801a2a44238805c803f29942fe85cf0ab2001453c8015142600940068a9103ae2efc6068a99146a0e0c54180a9009e11cc544835300f20ea408c83e2802b001453c800d1522113c19a801f14ba01840118a8308e600b401080150d6e183c51f802f006e173c2fe8bbf153223742468221146206bc51a8055011a0d4c1d483e302ae04ec09983490f9e2fac2e5854f103900de0028a790042007c52e8061002a183c51f802f001a06a454840158042007c52e800d1522077452881e114de146c54e8015073228fa010c00d1522007c52e8a8900420784143402194ca2a24010802d001a2a4401180c702620a1a016c00d152200b452881cb14c900b600f8a5d00c200345488005006e29940ea802d14de0cc40cd83a28047007c52e8061001a2a445328023007201060e5802d006e294201cc01f14ba00e40418a508073008c00f8a5d00c201043078a3f10fa13341de8a65007228c4019832d14de2fac6014041803e29740ee8a5103c229bc0118061001a2a440028a7906f22a641f68bbf00ce28fa01cc00d1522165c02e40239512008c00f8a5d03c229bc006851f1521008e5328a890042007c52e84cd00c223e40424021801a2a440028a79006e174c528401f801a2a4400f81bf14c9007e532801f1506008430c8a3480430034548800514f2113c532801f15061644052401f94ca008400f8a348043001453c800d1522113c029805a803f018c0938a5114ca00dc0068a91000a29e422783831532179c5df80570bfa291c59885f90046020200ac00d1522001453c82f30155003626f8aa0800b0014021800d15662a42006c00507362a740068519151100361cb800594ca00540068a51008a001451a801f152200841ca8a9d0d8a079c155402d836207540204021803e2a4400a8a89001a29440168331004100b60248a908043146454e40159426007c5488a3f0042005454a802d01962a0a016c00500fd00560068a51008a187a006c005146a007c5488a3f005a072c0068039002a17f201cca131522072c1bd8a8306ca0a02006c00d14ba2a440e58039009a2d142fe837b150601dc53781e10d8901360e585be802b2d142df4005968e29440068a5d003e2a440e58a3f005a01bc107821b1532001454a8015168a17f402680991425013600f8a9116de29bc03b8a83179e013203bc473031e0d8403b4099803e2a445a38a51039628fc01680150b1e15740068a5d181a026c0e8836d148e2a0c2aa8a88800b2d1c528800d14ba007c5488a3f005a01bc10d8a99091a083c0e58465179a28c42a1858f0aba)) (q (ReplayFast.packedGroup 6 0x10ca054c8fb0bd1023e015805c806b027401a4081861e0202031c41904e10116022841f0f0901160228784809b0a6403140458152011404787350ea202cc3b98307016a22c406182e1009a1da2061c71117a602de14c817c816b10243bf40b3811e01f439a40458f0e01143b9808f0e6a02d44f54045811e1cd42168045015302cc05487210a7a1dcc05b899b08622f4c04788b10e6902de18382e3011e1cd42f485f30c4e16f4621831d00ce24ac28082890e2209fc3b440b3815214fc3c3899b0e42023c39a80b3086202d64588bd2816717ac30e8b0d15ce1da2054c0a90f0e0b6c3a840a98e421d444cd80a90ee610cc05985eb0be61d742bb861d0b7a23c42a48afb07560bd4127876881670c1c39082eb0286266c4d48893086608bc10a85e90bd61d0c2d685770c3a1af40c5854915f6092c3b440ab8a8e013a054c751011e246c39a4093886617cc2de892a81230bb411d829d132102262da85e90c360c74044851d12b9023e049878501221dcc3bf8409011e1da417089a8811f023c3c388950ea102463a880b3011f002c04980910eba109c18681450cb6023c3b9831f080a0b942da85b715da189c45d88a50a7214ec23b821d097a0af406184e70efe103c258886708a610e4591854a811f02a4390877f0f0a103c2138c5317a610c404785eb186a1da2054c0910eba109c18680a915da189c452853b043a02aa054c75105de109c2ba85e90c36046c2a480a915f6227c04a80c90ed213bc253829d0d86082a055c2eb061a051418780770ed22c34474861b0e2216b4152882680ef0a74176823b07fe01da049c75101261da4048875d00b616d4055892b0ee502ae05580b3921a1e1a055c0930ed202443ae805b0c3617a421380a9961a1c84629877f0f0a103c5e9843081271d4444a878701221d7402d861b0b6a0c3404987210efe103c054877305ca08bc18e84b110ce1d0c1448188815302443ae805b0bd2109c3c2843118a62f4a049c2f501221d7402d861b0aea046c2a4889f15f6025406484a709de082c42f82d10e86098c117829d0ee5024604987510152024417f84b5014209ac587803d08d624e40ca40a98ea2149404881471795024e0498750814708ec14f816c81271e1c051876905d2024c3b981fb061a0c5449c873d0e8616d4145831c8127024c3c240a381220bec0a381fb062a2f2c43b85e306e606b401540918ea202a43b480a30f0e02443b98721061a0bf425a8b0f0f0a0254206821081531d44051878705f202443b98721061a24e43a184b5161e1e1404a840d0389028e39080910ee6109c186875103f6028c3b486310a7612ec05488f111ee0afc1d5873d0b6902a62bf88a5015a0c5411440a5834a04d2051c2e3084e0c3417a88f10c5615fc2db853911760c7428080f105122faa048c72101221e1203ccaed117601e4452409b8bd2126a049c40b062207ec39e862081231d442068256811f0c342be80410409022e14e88ca80f3002c279805111d22c3430886230182034c2a980f9023615142b740778afe18ac20188bb0083140407881c68017199420f800b081a0cec19c84fb0bd610ca01fc387078d00e61c5823e8017199401c800b07b21a6a01cc03f00160f3c20f804100720f7434686f90812314c37586c10b860e1c19d8339098e2cf437082730f720a3c5ca86b3028a0fa4363403995ca00e2020c04107ba0f44572868480830f4437e403f801601041e883dd007e1a12020c039083e102c19d833902b22cf436082bf05be13bc081852b0c3616940a286a68073002c1ee8634803310ac1c38417028e059c57982c7004a0b3c048400b808218ec332800b0072102c20f833506760ce4045807717ae10c415a85eb0c3a14ac48c8923098e2d1c48483970032236c12886aa80ef27ac32840398816107c01c4069859210c201fcb3d0d9100e621885eb0c3a2c8c049400b8082197401c8665083e18ec01f8079001601a433980730d560a5435882cb019201da041c4ef039901a6034865880f318ec01f80830d661be433280698812022a01fc0390cca107c01f86eb0d1a1be42048068807f00e4332863b007e194418380c9083214940a380790d060e1c03986d7051a0ee42da85b90c4e15cc4d6812d0a0203c42148b8f079a0dc41ab801680f3102431a841f00d30a64034407788120cd419d8339085e17a42f585a50b5216bc15a82bb06ea01e4129403f859618ea01cc03f0cca18ec020803901ca107c19d833905961bac2518ab70d66101c03b403f863618ec020803901ca0b2c1f0889080732b9437e401988560cd419b8019062605540478169007200fc53a83bd14e501d603a84190bb609aa039c0ed00e601d2005c42b00320c4c59382cb001605a2049c4c70db5022e19d8339028a10845eb408388560112020c08b01061a4445880408107022c049815f0105024e04580930d45022e0208ae50cd6026c332841d011622c4320409b8816103c37a406f863200bc0b2404180821a2403784090d05022e19d833900ef05145eb4041811603d40208691062e21aa034c33b067210c403485e9056a1692020c08b01ea1994020807701e21ab418b8bda8133102c0de8b2280d30cec19c817d05722f5a020c2f1171203d402086b1081201ba020c0f1155e01040348335066e29cc1cb8a7c8117199404c808b066e) (ReplayFast.packedGroup 6 0x23c3c1871f083e11844508766811f027c38f841f11d210c4048876680b7201c23087ca802b00743a38c610e1a005200cc717022e1d2200ac4350bd2189c00c801d08121ca40478015097617a457688a500b621f415b405b861e0a8c02d40e5879e00fa02dc32905821de2009c52500920dc420a8147007a0d541ab801300b500563138aed0852271445d840307f6005206ec30b0f3902fe08e83be80c30be403040b7881a047a000c25b0001025e17e80fa80eb0074022407385c60572033c3050741010e17a804280bf0f2c3e5404f803a1d3a026c40b05ca05f201dc2e505c61fba018c3dd016d00b620682e302f90066018805f00763184016804d084210cc2f985bd0032013c415404d80321fca01dc04d00be00c401d8067081201cc1ee821f1071019e01d805f00ce0c142108031086617cc2de83b900ea0064411407580e6013201dc04d00be00c43d98409007601cc3d8404d80620134037c40d08121f72026c3a90062017c033830500de108421985e90bd617cc57685770b7a05841dc804d0fb222543e8406f860a10843d986790f22102421989530bd217ac2f98aed0aee16f40b08ae3130e0eac0608051048e009c04b806e80cf017c0188c6110021e742048307083e10cc2f985bd07721ff403380730f89017e01880191049016e00b8074809b0b8c571811d0d8d00c60188c6100ca017c02d804d12c1016e0268409081a1f2c1ee8073043e201a026c04d07ba016c166405f80ca107c21985e9017e016c00e805e817f318405dc01d0e51019600e874a80631c2c1818065081a1024018879700e61eec05d890080cb318438580bf0752019438a870b18c202fc06e80e50e11037621084330be616f406e40e5884210cc2f485f30b7a08ec44a875b00b61e941a8829f0dee1e3a05fc0190f3501961828421086617a457681610be616f42f5861d12a602c40a2834b05ca14ac03282130b6213941248238817716ec2d9843507b21efa001c56b0005017e21985f307aa1c1201bc2ff0832166c0ad8b5f006d01260a380fe802307ec008401d8032017c00384290091001e00e80070589017e00c89df0032017c1ce883300bf0064486839100321c344868c61061e107c1c382ef086217a42f586270c3a023c25d80a1061a12fc05a8329056e0a8c02f40b58ec2315c3ab40a18e5a315c39c408f937e313c185872a80bf10a443e827704ea0f3201ec529117d00460d5803d00220b72024c05f162a07ec177826f016a07f40ce8ba50706073a01ec243035a023a01bc525082a2e3a018c40b08121f02016c40b0812211200cc04918c21cbc210803d003224dc49a899b00620c34219802d0bd202b45768627007e100c28080ef047600da038c415044901260188049007a24dc2ef404980920f840188049007a0f3c00c899b05ea029c11d8c61083e10c42f985bd0142062c14f807104bd028605082970949028619087270d8e019405f404980620124049c0e9027d012601e870d151500f64ca8030806f10a417a835506ee0e3c1c6803904ce063401b403b883e024a018c01918c200c44cd872f0ec61c7405d842108c210c438585e907c200fa018c019133600c46308387085200ec25a841505fa14d420f84f909ea10c401b85f306aa16f4083850b11f20f340788307125603e201dc99b0a7e107c5458431060e0f842f985bd13d60122018c38701ca12d417e84150a6a13e427a803706aa0f3c21483c30bde14040188019020200ec0508b0f007a089a080c40d08121fa2072c3cf003231844bd841f01ca0f643be82830e6100ee1ec803a807b00f45c140e581ca1cb207cc7090e5a0f6c2be40dd8606240205fc2e30e4900ee20f8b25040500b621080be804b0454086800e803300ec20c8525028e0e1c07580e100320f3c5c7836f06e2004c1aa83c501f200b401283dd0e01027e1ee870e803300ec0398387013e1064292814701c200642148b8f06de004c1aa80dd08121ccc1c280f881bb0c1c1f881010be603c42de857d12561cb204fc09f01770f643b7409f85f600ec292841900e61d8c07084ef013e1cbc3b88409083e10c42f48323073200fa04fc3870ee2102420f81470856056438583dd052a10c42f68551076e044c05d852080931c541dc876c807703ac01d81110b8500ee20b853f07220bec3868a8b098e037419180490206027c1cc8397153e29ec22c841b0a0a143c1588a93034e07a40f68a5f14a600ec50a40ef9176313c07880ee822311a4360410383421ddc081876282170c340d0872e821306844e48758820f1dbc495876480d7142c284806a8003000412a410389e6021a080c3c5079a0f3c28081a081fb17cc2de8900805b041c016409f813a027a07dc4b5161d03e621483c5172e0f0a077c4bb17890396219803f0bd1038625a826a805f10ac18c8af302d2042c01740bb86fe22da016c0fd001d006600c82fb017600b200cc0eb0031036629e893a813f027c00740358596038401a8b26818b03e4037c571000500ce20684090fd9007e18c81fb05f6031400f806f005e00cc1fa8af2803f03ec06c801e81ab0b9c0a940cb81d20bd41c440c585f624fa061c0c30189015e2938b508017002c02b400d80160032063c00b05a5000e0058002818b002c2d340c38016153205ac31105de07ec1368b1481670a5413e40ab8156))) (q (q (ReplayFast.packedGroup 6 0x1d400a83e1007600e41848421007e022441b40a5810a0294055805312c2006a055c0530e7102a61a38014814b021439740a1881610343e6408780021e8a037c3090759016e08c800080a701c400a40398eae002e573800b0816006c01c83d9107500e604280390016014c210840b086217ac30e83470fb62bec27780cb10490026028800902a1014e205801b0ffd002e01c8c15001500b60c58052801700e400583f907b2210a005c039010a002c02d802d1082211c1828091080e103457e87e08007009c001402d807200b4115806e805b021c18282f9084200e421885eb0aee08ac05080910059028618280911051021e41f81970bd22744204883c80b71ffc401830701221024400400b8072046404283a9010e10840508841060a0d1c3f0840d05c610c44a5857d0bd217ac028857715c6261c0608027011a26fc005805a805b1f7c0168ae3055a062c06485c4805b1f7c40c829700590286038803880171284005408780e2201201cc087010a000401c84c70f22103404880150f69027e000879c813b1024048408f88160eba042c8b1010a22c4047409b881a024628381da811f000420f8015008a1c3c4dc809a810f00043d8401987a20062014c01b0f8600a41e889c8810b0004383408393a217a4313820880ff0f44022407d80021bfa030c4b709f209aa02fc8b50755017628088f880b7051431385ad0806140c11c405384761822025c23b01c5003e06d80e7001d000e00180d6808305d40bb85ac80730c3406e4031898e1e62014c5070f8500863c6828b0f25005e6308044802320bc62140098182031a002c0eb002e2f8c0074001800200840028009002a0114263803103ea1d9a002c0010042001400a800900220f4c2038039005200dc2c181f5100d00e617f853d068a14c2014c583101100461ee80371096087c0084021802a0024002840b10a60004010885103ea131c4264021800a102c004800107ce0084042880e80430054004885307a603d41868507066500160008005005200dc0048015004200c6004807d0ee1008617f841900220f4c1b480391012201c2f6853d0aa201fc298401185fe03644274005800a002400a80210036214a002c001000a131c0004005802a002402080390bd2189c1b4804b1092201c1788507110a14dc0028839097600445be82770061012e0048015008202643c14041883e214c425803387ba01a2000c009002a0004020840d006625ec183804b112a017c14c882f0411012e0fa87e2808300040048015008200843f64041879600060048001081a25ec3f2890d0fa90006004804100a6012c00080579362029a000c04b007217a42f586270aee187400087e510a2221408d889f107a02542538be91061000601c85e90c4e0f4c0a4831305da015c3f78507110a021c3ee84ef04760a740e68261021e233406f800103fe003a02bc0390bd617a4313861d0aee310444282b302a2032402b808b1089015e0418afa809700e42f585770095014e0048015109e005400487ed083e0f742308431109617ac11d829d05da0ffc4508852808301040048053081a160c3e5405380b6010420f800900ae2284029405b808200244bd80530012107c4bd805705da016c02e822c80a70da4029405d847600e42f5853f05da0a741ff8369101d016e1b487ca80af00e42f48aed0386016a020c015083e002401987ed109e0054004880d061a0f7423082050afa01044254011862e0bec0a481fb002100e620e8358806f08ec07682f70dee0a7c030402b83fe00e2004c009081200a600a804500430f4c28381a080130024010874a8023004402b84b3005600a4440401183f60c5c17d8147161e081c1b9809d00220b7411180b900b9002601b8409002a00840228009098e1d8a004c50706d21cbc1e980b300121dda01bc01500420114204841f07a610c42f5857710c600dc0a483d30e3a168c18b85070ec62c140844037881201141b4872e8063089c20b85f080430084189823300622b9c0b5841f07a6102421785eb0c3a17a43138885016900c600a804480430054022840907a60da4204841f086217ac30e830f15ce08cc05040198a0e272200ac0190e1e00c400e8015028e006401b802080f30b84416402187ba27ac3c1401580321c7c00c8031002a00840b58732806300c400c877080430b8c2068421060a0084218817d017e15f202fc2e30fa9014e02f8808809f2c3403c861a80971c7c2d18766806300c400a818700321c3c00a88d112f60064047403198c2006400e87ad13de006400e853d002a17ac30e85e9106e1fdc62b88fb053a20b200cc01502d6006200dc41f0155006600c801d0e09006600d80bb0be616f42f4862715da006400e8015006222ec4528c4f080603c405684bb0a020c5448580530a7e1d2c025894717d60a240e94039862a2dd2018c01905e2005418885e90e7a07fc00e84170bed006600c801b883e1024386843080330074394801d002a108400c8039060a006c2048973006100e600c8064803717a43138c4f0976100c2808aed117603c445280ad162606b418a80a90e7a013c100801a803317a4072801d15ce0062010c2e3004202dc363857502460cf2010cae305c602dc09486c68037006c01c80211069013e2f4862715da0294158404b856229c402582910535005600a804e811f) (ReplayFast.packedGroup 6 0xb60f5804e80230c1c008400b8066006c0058003052e0074144802105ea00b2019c299000500060008660805700043af402980021e02013c0010e6d00860008752803f0004391401d80021d1200dc0010e2500660008788802b00043bd400f860e0b52006c30508260b8c3818067005216d2003c00700f60112005c0010ed60a3c3ba4007800e131c004c0010ed5001e0fa8c53167a1d2a001c7750003001c00180010012312c431803e800f003c00589df000e1034036800d01061d8a007c00d00b60172006c00f0e1a0032007c00d07a201b2006c00d001e00542068019081a107c21885eb0aee0b5c38a4015802a102c00cc41f00d1005600a800f001a016c3cc400f80820024006841f0032003c20684310bd615dc16b801b060e0f040d08043137e0a241458501097601543d5401b881a107c21885eb0aee0b5c385400f801e006603681f500da026400c800d00da0f942f486270012275405e880a8033003403681f5002a02643f3400d883e007400d840d05ce10c42f5857705ae03544e68027019a107c21885e90012083c00680190e01006e00e801500f9003e00a805b001e006c3ca401d800e002c004840d00da0f942f5857701aa025404b40078012002c1cf806d002a001a00dc30705c2005400481a1005626fc2808289051a008425d8054802b016c00a401982d6002200ac01500320004032807e80330054629806d0012002c00f839107a2141c0858090802b005402e8525028e0024005806d003e00642f48895006e1d9a00cc0090c4e2f2c4ea872c802b00540228009003205ac62981b70e01006600a8045003600640fa81b70e5d006e385830700f100260428008803300d400540098032002400d880500720074019879c803b002400c801b100a00e4037800a8037002400c801b0016027a00dc009003200e403a81f5121a1ffa00cc0190012006a00cc00b00ea00740048019081a0284486889500a61f1a019c40b083e00ca00ec009003a0c2c02d803b013a1e8200ec009001601d4629801d12c2006200ec0750616225400e809d100d007600c840903ea202200dc05b0e010026004801d0842006c0264009801601d4004804b007202643b0404b803a266c038401d8012006c043807f075200e42c1804a803701fc004830907220242004c009003a006c03f404d80721c6423087068037006c486800b0099006e18683a90136006a00ec07f00120c2400e40098012021c03f830d00b602743d940878072002c629807503ea1d62004c309001201e403fc015008901e602d809d0e1d00260058c5300ea22540388409001101c6184800b012201d2024c049008900764cd8090802b005400e800a80df026403a406d80ea002a032c70901321c5202ec0010e11014e0fa87c88037006c3ed404d801e06e2025c7b501321eda021c2e70bd6249c2f94029805216da020c9df001500fe150804280770054043400f80b600fa005c003001622c4629803b001e1d54394842100821d2459a8b0c8083002c62987168077103420487d48063125c1498522801f0794005c74b0006003c018800b007500c60078421081200c400187488017003c210800b000601e4416828f00ce03c40fa804507c20e1c00983c4807720b414188368057107c015403788122742015c30702f9003e458800f116224ac2da81f50c4e1fe402e89ac801f000c3fa400b8e961c5c206802b00061d24005800e8063002c219402b91621ca200dc01b007100365768145061a0104006401b83ea1f7a005c30501f900263b381f50ee1001e38d81f50e39000e0048245000e02140258003014200ec00c800a80070914003803b07a2000a004c3470001000e00083470006012c018400380020d1c12280070076107421885eb0aee002c184857d01ee17a425f80b1015e006c0258309048a000408c80030fae27ac3e940038bae00240a881530d9a000a00dcc150001001e003800102d600ac1a380370096006a01bc04b00561034003816b006d012e1fc80008037028400d87cc806f006c3fd40298aee0026576814502c6010400440078146001a007c4210865001e00080070052149417c800e801b22ec00688a4801f08ec150800e8063102c20687d6805300a4015c74b18960002007c00f032500a6263800100520f3c049807e8053266c0158029052e1cea015c16b0e51001e00082a1000d00a62108305128e05f2007c23b020a00a4007400780020504465800107f2001a014c14d0055001e000804b04760c541e7816b0a7e285453880e907c200a409e841f00da29ec0788a8506be1fac21885e915da001c0e081d914be2a4c0d6845f093900a61ca8036800f1fc421b881e8003091401480010116218c0038bca800300544a68031098e000401f841f086200042f486270f36275400a87ae807f10342048796806f13441cb8264806309140b5802995ce00e401d8001007e021402983a9009a00dc0188028806f01942068409006e1e5a032c30301210136172840b028a0c0c20e83d1047a2744026808f129615f427785eb05120a5c10980b101ee15dc0ef82bd018e08dc301878f0b3e1e32018c40d0061014e1818091081a131c3c5403f80720004042879f00760c2404e87bc80772b9c02280a500ca00e400a803b015201c403a8973081201bc1ec874c8077029403280a900a6)) (q (ReplayFast.packedGroup 4 0x972002c0010042002c0018009000e006c292800f004e06ec002400f8042002c00180090002001c00d828d18c2011418380e109de108c28383d70c59002e0058020801b103c014400b8002002c000806313be002400c82e9003600a400a840f07be00c2002c06101d6105c0a3804500920e1c009803d08520dc401283cd00d60012005c081003900060108001002e008a000c011004e007c00080450016000c283805e8003007c00182e30022009c182800b0002109c1d5805f1186019c2da85b70a0614145768577114a01440168019120a0164039800f001a152424f84f1011a03cc06780c2805b0044013800b0006007c171842700ce03c402f8501002e029c004842916aa00cc00d4017802e14fc0168057001100b600f8017001600440138003060a0b8c18e85b70aee16d43138aed000200b401589d51176229402880af006a011c014402d862a007c00b800b0022009c001830505c60c742da873d03f6008200bc01f0022009c00b802d001100d606980cd01a20312016c0010a7a00b400c40178022009c00f853d00ee0062008c01f006a000c171800b006e00442838016806b2b9c0048313003e08cc00c84131646186c31380350073221400b40378846005a018c4f3006214aa019c0d1051a00ca01ac16b005500ce13d84110051) (ReplayFast.packedGroup 1 0xc26380008007001400c800d0042001400c8007001213cc00080eb0016000c433861b0c4e00e41838c41005600bc02240078016000c0048027001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17599 : (runProg 6 (evenMask 217) (s17599,get4 s17599 0) p17599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s17599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5226 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z6704,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2325 109),Z3800⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z6010,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u91 Z1409 91),(R (R Z7458 u16 16) u80 80),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u113 Z2602 113),(R Z4084 u100 100)⟩,⟨⟨(R u91 Z544 91),Z6258,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1553,Z2999,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z883,(R Z6472 u88 88),Z883,Z883⟩,(R u103 Z2021 103),Z3463,(R (R (R (R Z4871 u8 8) u72 72) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5376 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z6842,Z1193,Z1193⟩,(R u45 Z2386 45),Z3876⟩,⟨⟨(R Z294 u72 72),Z6066,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1442 91),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u49 Z2694 49),(R Z4170 u112 112)⟩,⟨⟨Z573,(R (R Z6316 u16 16) u80 80),Z573,Z573⟩,(R (R Z1631 u16 16) u64 64),(R (R u60 Z3075 60) u64 64),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R Z960 u27 27),Z6520,(R Z960 u27 27),(R Z960 u27 27)⟩,(R u106 Z2185 106),Z3547,(R Z4928 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z7291 u64 64),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u113 Z2513 113),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u1 Z408 1),Z6128,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),(R Z7572 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2810 u39 39) u56 56),(R Z4319 u22 22)⟩,⟨⟨(R Z617 u80 80),Z6366,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u113 (R u65 Z1704 65) 113),Z3317,(R (R (R Z4789 u8 8) u72 72) u100 100)⟩,⟨⟨Z997,Z6564,Z997,Z997⟩,Z2235,Z3632,(R Z5027 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5972 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,(R (R (R Z7428 u16 16) u80 80) u88 88),Z1355,Z1355⟩,(R u113 Z2551 113),(R (R (R Z4029 u8 8) u72 72) u112 112)⟩,⟨⟨Z496,(R Z6188 u88 88),Z496,Z496⟩,(R u29 Z1501 29),Z2893,Z4463⟩,⟨⟨(R Z747 u16 16),Z6430,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1826,Z3373,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z1023,Z6632,Z1023,Z1023⟩,(R u106 Z2272 106),Z3735,Z5113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5259 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),(R (R Z6780 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2331 45),Z3816⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z6020,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1413,(R (R Z7472 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2612 113),(R Z4103 u112 112)⟩,⟨⟨(R u91 Z548 91),(R (R Z6293 u16 16) u80 80),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u29 Z1567 29),(R u91 Z3041 91),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z907,(R Z6480 u88 88),Z907,Z907⟩,(R u109 (R u106 Z2116 106) 109),Z3489,(R (R (R Z4896 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5425 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),(R Z6855 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 (R u103 Z2419 103) 109),Z3881⟩,⟨⟨(R Z298 u102 102),Z6080,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1450,Z7497,Z1450,Z1450⟩,(R (R Z2756 u22 22) u56 56),Z4202⟩,⟨⟨Z581,(R (R Z6328 u16 16) u80 80),Z581,Z581⟩,(R (R Z1653 u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4769 u8 8) u22 22) u72 72)⟩,⟨⟨Z972,Z6534,Z972,Z972⟩,Z2189,Z3564,Z4941⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5599 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1311,(R (R Z7398 u16 16) u80 80),Z1311,Z1311⟩,(R u113 Z2521 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z459,Z6136,Z459,Z459⟩,⟨(R u93 Z1489 93),(R Z7631 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u120 Z2820 120),(R Z4347 u22 22)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6386,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1736 u42 42),Z3321,(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨⟨Z1001,Z6578,Z1001,Z1001⟩,Z2239,Z3639,Z5062⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5980,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,(R (R Z7434 u16 16) u80 80),Z1359,Z1359⟩,(R u113 Z2556 113),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u106 Z501 106),Z6198,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u29 Z1507 29),(R u113 Z2921 113),Z4546⟩,⟨⟨(R Z773 u80 80),Z6440,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1833,Z3385,(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z1030,Z6656,Z1030,Z1030⟩,(R (R u45 Z2312 45) u61 61),Z3758,(R (R Z5148 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5313 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,(R (R Z6787 u16 16) u80 80),Z1149,Z1149⟩,(R u45 Z2338 45),Z3854⟩,⟨⟨(R u65 Z227 65),Z6034,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1427,(R (R Z7477 u16 16) u80 80),Z1427,Z1427⟩,(R u113 Z2616 113),Z4123⟩,⟨⟨Z556,(R (R (R Z6302 u16 16) u80 80) u88 88),Z556,Z556⟩,(R u93 Z1581 93),(R u60 Z3056 60),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z931,Z6494,Z931,Z931⟩,(R u106 Z2174 106),Z3498,Z4907⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5455 u22 22) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z6944 u16 16) u80 80),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,(R (R Z2458 u16 16) u64 64),Z3886⟩,⟨⟨Z317,Z6090,Z317,Z317⟩,⟨(R Z1465 u124 124),(R Z7505 u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u120 Z2771 120),(R Z4219 u102 102)⟩,⟨⟨Z599,(R (R Z6340 u16 16) u80 80),Z599,Z599⟩,(R (R Z1657 u80 80) u88 88),Z3207,(R (R (R Z4774 u8 8) u72 72) u100 100)⟩,⟨⟨Z989,Z6546,Z989,Z989⟩,Z2209,Z3596,Z4966⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5723 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,(R (R Z7409 u16 16) u80 80),Z1327,Z1327⟩,(R u49 Z2526 49),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z471,Z6150,Z471,Z471⟩,⟨(R u93 Z1493 93),Z7734,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u120 (R u104 Z2869 104) 120),Z4414⟩,⟨⟨(R Z694 u16 16),Z6408,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1788 u39 39),Z3333,(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨Z1005,Z6586,Z1005,Z1005⟩,(R u60 Z2248 60),Z3645,(R Z5088 u22 22)⟩⟩,⟨⟨⟨Z141,Z5988,Z141,Z141⟩,⟨(R u91 Z1391 91),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u49 Z2576 49),Z4052⟩,⟨⟨Z512,Z6218,Z512,Z512⟩,(R u93 Z1529 93),(R u60 Z2957 60),(R Z4600 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6452 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u103 Z1912 103) 109),Z3427,(R (R (R Z4850 u8 8) u72 72) u102 102)⟩,⟨⟨(R Z1037 u88 88),Z6664,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2317 109),Z3763,(R Z5198 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5334,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,Z6815,Z1155,Z1155⟩,(R u109 Z2365 109),Z3868⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z6050,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u60 Z1432 60),(R (R Z7484 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R Z2651 u56 56),Z4148⟩,⟨⟨Z565,(R (R Z6309 u16 16) u80 80),Z565,Z565⟩,(R u93 Z1593 93),(R u60 Z3066 60),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z936,Z6508,Z936,Z936⟩,(R u106 Z2178 106),Z3506,Z4919⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5512 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1278 u27 27),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u49 Z2505 49),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z343,Z6114,Z343,Z343⟩,⟨(R u29 Z1475 29),(R Z7551 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R Z2785 u102 102),(R Z4276 u100 100)⟩,⟨⟨Z607,Z6350,Z607,Z607⟩,(R u49 (R u1 Z1678 1) 49),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z993,Z6554,Z993,Z993⟩,Z2221,Z3616,Z4980⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5960,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,(R (R Z7417 u16 16) u80 80),Z1348,Z1348⟩,(R u49 Z2530 49),(R (R (R Z4015 u8 8) u72 72) u102 102)⟩,⟨⟨Z486,Z6172,Z486,Z486⟩,⟨(R u93 Z1497 93),(R Z7753 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2877 120),Z4446⟩,⟨⟨(R Z720 u80 80),Z6416,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1815 u100 100),Z3352,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1009,Z6594,Z1009,Z1009⟩,(R u60 Z2259 60),Z3719,Z5102⟩⟩,⟨⟨⟨Z165,Z5996,Z165,Z165⟩,⟨(R u91 Z1396 91),(R (R Z7451 u16 16) u80 80),(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R u49 Z2587 49),Z4065⟩,⟨⟨(R Z536 u27 27),Z6242,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u93 Z1533 93),(R u106 Z2989 106),(R Z4615 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6460 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u104 (R u103 Z2009 103) 104),Z3456,(R (R (R Z4862 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z1065 u22 22),Z6680,(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u109 Z2321 109),Z3774,(R Z5216 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5229,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,(R Z6708 u64 64),Z1140,Z1140⟩,(R u109 Z2326 109),Z3810⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z6012,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u91 Z1410 91),(R (R Z7459 u16 16) u80 80),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u113 Z2603 113),(R Z4087 u102 102)⟩,⟨⟨Z545,Z6266,Z545,Z545⟩,(R u29 Z1555 29),(R u63 (R u60 Z3000 60) 63),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R Z904 u22 22),(R Z6474 u88 88),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u103 Z2022 103),Z3465,(R (R (R Z4874 u8 8) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5418 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u88 88),(R Z6847 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3878⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6068,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u91 Z1444 91),(R Z7489 u88 88),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u113 Z2708 113),(R Z4171 u112 112)⟩,⟨⟨Z575,(R (R Z6321 u16 16) u80 80),Z575,Z575⟩,(R (R Z1632 u16 16) u64 64),(R (R u60 Z3078 60) u64 64),(R (R (R Z4763 u8 8) u72 72) u112 112)⟩,⟨⟨(R Z962 u27 27),Z6524,(R Z962 u27 27),(R Z962 u27 27)⟩,(R u106 Z2186 106),Z3550,Z4931⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5549 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z7298 u16 16) u80 80),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u113 Z2514 113),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u1 Z420 1),Z6130,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1486 93),(R Z7575 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u120 (R u103 Z2816 103) 120),(R (R Z4333 u22 22) u102 102)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6368,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u113 (R u65 Z1705 65) 113),Z3318,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z998,(R Z6568 u64 64),Z998,Z998⟩,Z2236,Z3633,Z5045⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5974,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,(R (R (R Z7430 u16 16) u80 80) u88 88),Z1356,Z1356⟩,(R u113 Z2552 113),(R (R (R Z4030 u8 8) u72 72) u112 112)⟩,⟨⟨Z497,Z6192,Z497,Z497⟩,(R u29 Z1503 29),(R u49 Z2895 49),(R Z4519 u102 102)⟩,⟨⟨(R Z748 u16 16),Z6432,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1827,Z3375,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1024,Z6644,Z1024,Z1024⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3737,(R Z5118 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5266,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2332 45),Z3821⟩,⟨⟨Z194,Z6024,Z194,Z194⟩,⟨Z1424,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1424,Z1424⟩,(R u113 Z2613 113),Z4114⟩,⟨⟨Z551,(R (R Z6294 u16 16) u80 80),Z551,Z551⟩,(R u63 (R u29 Z1568 29) 63),(R u91 Z3045 91),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z920,(R Z6484 u88 88),Z920,Z920⟩,(R u109 Z2121 109),Z3491,Z4904⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5429 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),Z6863,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2421 109),Z3882⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z6082,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1451,Z7498,Z1451,Z1451⟩,(R (R Z2757 u22 22) u56 56),Z4203⟩,⟨⟨Z585,(R (R Z6330 u16 16) u80 80),Z585,Z585⟩,(R Z1654 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z6536,(R u91 Z979 91),(R u91 Z979 91)⟩,Z2197,Z3566,Z4950⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5619 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1317,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1317,Z1317⟩,(R u49 Z2523 49),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z460,Z6142,Z460,Z460⟩,⟨(R u93 Z1490 93),(R Z7637 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4350 u22 22) u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6394,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1737 u42 42),Z3323,(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨⟨Z1002,Z6580,Z1002,Z1002⟩,Z2240,Z3641,(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5982 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u91 Z1388 91),(R (R Z7435 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u113 Z2557 113),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u106 Z503 106),Z6208,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u29 Z1510 29),(R u113 Z2933 113),Z4547⟩,⟨⟨(R Z774 u80 80),Z6444,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1834,Z3417,(R (R (R Z4833 u8 8) u72 72) u112 112)⟩,⟨⟨Z1031,Z6658,Z1031,Z1031⟩,(R u109 Z2313 109),Z3759,(R Z5155 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5317 u22 22) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,(R (R Z6791 u16 16) u80 80),Z1151,Z1151⟩,(R u45 Z2339 45),Z3860⟩,⟨⟨Z244,Z6038,Z244,Z244⟩,⟨(R u60 Z1428 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2617 113),(R Z4130 u22 22)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u93 Z1582 93),(R u60 Z3060 60),(R (R (R Z4746 u8 8) u72 72) u112 112)⟩,⟨⟨Z932,Z6496,Z932,Z932⟩,(R u106 Z2175 106),Z3500,Z4908⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5462 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3923⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z6094,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),(R Z7506 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u120 Z2773 120),Z4247⟩,⟨⟨Z600,(R (R Z6344 u16 16) u80 80),Z600,Z600⟩,(R (R Z1658 u80 80) u88 88),Z3208,(R (R (R Z4775 u8 8) u72 72) u102 102)⟩,⟨⟨Z990,Z6548,Z990,Z990⟩,Z2210,Z3613,(R Z4970 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5805 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1330,Z1330⟩,(R u49 Z2527 49),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z476,Z6154,Z476,Z476⟩,⟨(R u93 Z1494 93),Z7735,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u120 Z2871 120),Z4426⟩,⟨⟨(R Z695 u16 16),Z6410,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1789,Z3337,(R (R (R (R Z4808 u8 8) u22 22) u72 72) u112 112)⟩,⟨⟨Z1006,Z6588,Z1006,Z1006⟩,Z2249,Z3649,(R Z5091 u22 22)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5990,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z7444 u16 16) u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u49 Z2578 49),Z4055⟩,⟨⟨Z513,Z6220,Z513,Z513⟩,(R u93 Z1530 93),(R u60 Z2959 60),(R (R Z4602 u102 102) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6454 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1943,Z3434,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R Z1038 u88 88),Z6666,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2318 109),Z3764,(R Z5208 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5341,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,(R Z6826 u88 88),Z1158,Z1158⟩,Z2382,Z3873⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z6054 u88 88),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u60 Z1433 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u120 Z2667 120),(R Z4151 u100 100)⟩,⟨⟨Z567,(R (R Z6310 u16 16) u80 80),Z567,Z567⟩,Z1606,(R u60 Z3067 60),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z957 u27 27),Z6510,(R Z957 u27 27),(R Z957 u27 27)⟩,(R u106 Z2182 106),Z3521,(R Z4922 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5532 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z7196 u16 16) u80 80),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R u113 Z2506 113),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨(R u103 Z344 103),Z6118,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1478 29),(R Z7565 u64 64),(R u29 Z1478 29),(R u29 Z1478 29)⟩,Z2787,(R Z4314 u22 22)⟩,⟨⟨Z611,(R Z6354 u88 88),Z611,Z611⟩,(R u49 (R u1 Z1679 1) 49),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨Z994,Z6556,Z994,Z994⟩,Z2223,Z3618,(R Z4982 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5964,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,(R (R Z7419 u16 16) u80 80),Z1350,Z1350⟩,(R u49 Z2531 49),(R (R Z4025 u8 8) u72 72)⟩,⟨⟨Z488,(R (R Z6173 u16 16) u80 80),Z488,Z488⟩,⟨(R u93 Z1498 93),Z7776,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u120 (R u104 Z2878 104) 120),Z4447⟩,⟨⟨(R Z721 u80 80),Z6424,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1820,Z3353,(R (R (R Z4816 u8 8) u72 72) u100 100)⟩,⟨⟨Z1017,Z6596,Z1017,Z1017⟩,Z2260,Z3722,Z5104⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6004,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1406 91),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u49 Z2588 49),Z4070⟩,⟨⟨Z539,(R Z6246 u88 88),Z539,Z539⟩,(R u93 Z1534 93),Z2990,(R Z4616 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6466 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u104 (R u103 Z2010 103) 104),Z3458,(R (R (R (R Z4863 u8 8) u72 72) u100 100) u112 112)⟩,⟨⟨(R u93 Z1070 93),Z6692,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2322 109),Z3793,(R Z5220 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5233,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),(R Z6712 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2328 109),Z3811⟩,⟨⟨(R Z191 u100 100),Z6014,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1411 91),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u113 Z2604 113),Z4099⟩,⟨⟨(R u91 Z546 91),Z6270,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u29 Z1556 29),(R u63 (R u60 Z3004 60) 63),(R (R (R Z4736 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z905 u22 22),(R Z6476 u88 88),(R Z905 u22 22),(R Z905 u22 22)⟩,(R u103 Z2029 103),Z3467,(R (R (R Z4889 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5420 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1196 u88 88),Z6849,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2395 45),Z3879⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6074,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u91 Z1445 91),Z7490,(R u91 Z1445 91),(R u91 Z1445 91)⟩,Z2731,Z4182⟩,⟨⟨Z579,(R (R Z6324 u16 16) u80 80),Z579,Z579⟩,Z1639,(R u109 (R u93 Z3141 93) 109),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6528,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u106 Z2187 106),Z3555,(R Z4937 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5557 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,(R (R Z7301 u16 16) u80 80),Z1307,Z1307⟩,(R u113 Z2518 113),(R (R (R Z3990 u8 8) u22 22) u72 72)⟩,⟨⟨(R u65 Z434 65),Z6132,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),Z7582,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u120 Z2817 120),(R (R Z4334 u22 22) u102 102)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6378,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1712,Z3319,(R (R (R Z4794 u8 8) u72 72) u112 112)⟩,⟨⟨Z999,Z6574,Z999,Z999⟩,Z2237,Z3635,Z5059⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5976,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,(R (R (R Z7432 u16 16) u80 80) u88 88),Z1357,Z1357⟩,(R u113 Z2554 113),(R (R (R Z4031 u8 8) u72 72) u112 112)⟩,⟨⟨(R u106 Z498 106),Z6194,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u29 Z1504 29),(R u49 Z2902 49),(R Z4520 u102 102)⟩,⟨⟨(R Z771 u80 80),Z6434,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1828,Z3382,(R (R (R Z4828 u8 8) u72 72) u100 100)⟩,⟨⟨Z1025,Z6648,Z1025,Z1025⟩,(R u45 Z2297 45),Z3741,(R Z5139 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5279 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),(R (R Z6783 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2333 45),Z3823⟩,⟨⟨(R u1 Z195 1),(R Z6028 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1425,(R (R Z7474 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2614 113),Z4115⟩,⟨⟨(R u91 Z554 91),(R (R Z6298 u16 16) u80 80),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u63 (R u29 Z1569 29) 63),(R (R Z3046 u124 124) u127 127),(R (R (R Z4741 u8 8) u72 72) u100 100)⟩,⟨⟨Z927,(R Z6488 u88 88),Z927,Z927⟩,(R u106 Z2165 106),Z3493,Z4905⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5434 u22 22) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1200,(R Z6868 u64 64),Z1200,Z1200⟩,(R u109 (R u103 Z2423 103) 109),Z3883⟩,⟨⟨Z300,Z6084,Z300,Z300⟩,⟨Z1453,(R Z7500 u64 64),Z1453,Z1453⟩,(R u120 Z2762 120),Z4211⟩,⟨⟨(R Z588 u16 16),(R (R Z6334 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1655 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z6542,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2198,Z3589,(R (R Z4957 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5623 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,(R (R Z7400 u16 16) u80 80),Z1321,Z1321⟩,(R u49 Z2524 49),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z465,Z6146,Z465,Z465⟩,⟨(R u93 Z1491 93),(R Z7645 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u120 Z2867 120),(R Z4361 u22 22)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6402 u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1761 u100 100) u102 102),Z3325,(R (R (R (R Z4803 u8 8) u22 22) u72 72) u100 100)⟩,⟨⟨Z1003,Z6582,Z1003,Z1003⟩,Z2241,Z3642,Z5071⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5984 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1389 91),(R (R Z7438 u16 16) u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u113 Z2558 113),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u106 Z504 106),Z6210,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u93 Z1527 93),Z2942,Z4548⟩,⟨⟨Z776,(R Z6448 u64 64),Z776,Z776⟩,Z1838,Z3422,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1035,Z6660,Z1035,Z1035⟩,(R u109 Z2314 109),Z3760,(R Z5159 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5318 u22 22) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1152,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1152,Z1152⟩,(R u109 (R u106 Z2361 106) 109),Z3861⟩,⟨⟨Z247,(R (R Z6042 u16 16) u80 80),Z247,Z247⟩,⟨(R u60 Z1429 60),(R (R Z7481 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2628,Z4138⟩,⟨⟨(R u91 Z558 91),(R (R Z6306 u16 16) u80 80),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u93 (R u91 Z1590 91) 93),(R u60 Z3061 60),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z933,Z6498,Z933,Z933⟩,(R u106 Z2176 106),Z3501,Z4910⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5475 u22 22) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z7080 u16 16) u80 80),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨Z340,Z6106,Z340,Z340⟩,⟨(R u29 Z1471 29),(R Z7509 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u120 Z2775 120),(R Z4254 u22 22)⟩,⟨⟨Z605,(R (R (R Z6346 u16 16) u64 64) u80 80),Z605,Z605⟩,(R u49 (R u1 Z1669 1) 49),Z3209,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z991,Z6550,Z991,Z991⟩,Z2211,Z3614,Z4973⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5954,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1341,Z1341⟩,(R u49 Z2528 49),(R (R (R Z4012 u8 8) u72 72) u100 100)⟩,⟨⟨Z480,Z6156,Z480,Z480⟩,⟨(R u93 Z1495 93),(R Z7740 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u120 (R u104 Z2872 104) 120),Z4428⟩,⟨⟨(R Z718 u80 80),Z6412,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u103 Z1808 103),Z3339,(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨⟨Z1007,Z6590,Z1007,Z1007⟩,Z2251,Z3651,(R (R Z5093 u22 22) u102 102)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5992,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1394 91),(R (R Z7446 u16 16) u80 80),(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u49 Z2579 49),Z4056⟩,⟨⟨Z519,Z6228,Z519,Z519⟩,(R u93 Z1531 93),(R u106 Z2978 106),(R (R Z4603 u102 102) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6456 u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1945 u40 40),Z3451,(R (R (R Z4854 u8 8) u72 72) u112 112)⟩,⟨⟨(R Z1040 u88 88),(R Z6672 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2319 109),Z3765,(R Z5209 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5342 u100 100),Z35,Z35⟩,⟨Z1164,Z6839,Z1164,Z1164⟩,(R u45 Z2383 45),Z3874⟩,⟨⟨Z281,Z6058,Z281,Z281⟩,⟨(R u91 Z1440 91),(R (R Z7486 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R (R Z2678 u100 100) u124 124),(R Z4155 u102 102)⟩,⟨⟨Z568,(R (R Z6312 u16 16) u80 80),Z568,Z568⟩,(R (R Z1629 u16 16) u64 64),(R u60 Z3068 60),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z958 u27 27),Z6512,(R Z958 u27 27),(R Z958 u27 27)⟩,(R u106 Z2183 106),Z3545,Z4923⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5533 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2509 113),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u103 Z346 103),Z6120,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7567 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u63 Z2802 63),(R Z4316 u22 22)⟩,⟨⟨(R Z612 u80 80),Z6358,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R u120 Z3305 120),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z995,Z6560,Z995,Z995⟩,Z2224,Z3619,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5968,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R (R Z7421 u16 16) u80 80),Z1353,Z1353⟩,(R u49 Z2532 49),(R (R Z4027 u8 8) u72 72)⟩,⟨⟨(R u106 Z492 106),Z6178,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1499 93),(R Z7781 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u120 (R u104 Z2880 104) 120),(R Z4450 u112 112)⟩,⟨⟨Z722,Z6426,Z722,Z722⟩,Z1821,Z3357,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z6600 u64 64),Z1018,Z1018⟩,(R u60 Z2261 60),Z3724,(R Z5106 u102 102)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6006,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1407 91),(R (R Z7454 u16 16) u80 80),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u49 Z2589 49),Z4072⟩,⟨⟨Z542,Z6252,Z542,Z542⟩,(R u93 Z1535 93),(R u106 Z2991 106),Z4687⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6468 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u104 (R u103 Z2013 103) 104),Z3460,(R (R (R Z4866 u8 8) u72 72) u100 100)⟩,⟨⟨(R u93 Z1077 93),Z6696,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2323 109),Z3794,Z5222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5238 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),(R (R Z6779 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2329,Z3813⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z6016,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u91 Z1412 91),(R (R Z7468 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u113 Z2605 113),Z4100⟩,⟨⟨Z547,Z6284,Z547,Z547⟩,(R u63 (R u29 Z1557 29) 63),(R u63 (R u60 Z3005 60) 63),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R Z906 u22 22),(R Z6478 u88 88),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u109 (R u106 Z2110 106) 109),Z3488,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5422 u22 22) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1197 u88 88),Z6850,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u63 (R u45 Z2398 45) 63),Z3880⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6078,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u91 Z1447 91),Z7495,(R u91 Z1447 91),(R u91 Z1447 91)⟩,Z2734,(R Z4195 u22 22)⟩,⟨⟨Z580,(R (R Z6326 u16 16) u80 80),Z580,Z580⟩,Z1645,(R u109 (R u93 Z3150 93) 109),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R Z6532 u64 64),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u106 Z2188 106),Z3561,Z4939⟩⟩,⟨⟨⟨Z88,Z5575,Z88,Z88⟩,⟨Z1310,(R (R Z7305 u16 16) u80 80),Z1310,Z1310⟩,(R u113 Z2519 113),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨Z455,Z6134,Z455,Z455⟩,⟨(R u93 Z1488 93),(R Z7617 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4336 u22 22) u102 102)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6382,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1735,Z3320,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨Z1000,Z6576,Z1000,Z1000⟩,Z2238,Z3637,Z5060⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5978,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z1358,Z1358⟩,(R u113 Z2555 113),(R (R (R Z4032 u8 8) u72 72) u112 112)⟩,⟨⟨Z499,Z6196,Z499,Z499⟩,(R u29 Z1506 29),(R u49 Z2908 49),Z4532⟩,⟨⟨(R Z772 u80 80),Z6436,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1832,Z3384,(R (R (R Z4829 u8 8) u72 72) u102 102)⟩,⟨⟨Z1029,Z6654,Z1029,Z1029⟩,(R u45 Z2298 45),Z3756,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5283 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R Z6784 u16 16) u80 80),Z1148,Z1148⟩,(R u45 Z2337 45),Z3825⟩,⟨⟨(R u65 Z221 65),Z6030,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1426 60),(R (R Z7475 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2615 113),Z4122⟩,⟨⟨(R u91 Z555 91),(R (R Z6300 u16 16) u80 80),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u93 (R u91 Z1580 91) 93),(R u60 Z3054 60),(R (R (R Z4742 u8 8) u72 72) u102 102)⟩,⟨⟨Z930,(R (R Z6492 u64 64) u88 88),Z930,Z930⟩,(R u106 Z2166 106),Z3495,(R Z4906 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5441 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,(R (R Z6940 u16 16) u80 80),Z1206,Z1206⟩,(R (R Z2456 u40 40) u64 64),Z3885⟩,⟨⟨Z314,Z6086,Z314,Z314⟩,⟨Z1456,(R Z7501 u88 88),Z1456,Z1456⟩,(R u120 Z2764 120),Z4212⟩,⟨⟨Z593,(R (R Z6336 u16 16) u80 80),Z593,Z593⟩,(R (R Z1656 u80 80) u88 88),Z3195,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z985,Z6544,Z985,Z985⟩,Z2199,Z3591,(R Z4960 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5719 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,(R (R Z7405 u16 16) u80 80),Z1323,Z1323⟩,(R u49 Z2525 49),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z470,Z6148,Z470,Z470⟩,⟨(R u93 Z1492 93),(R (R Z7686 u64 64) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u120 Z2868 120),(R Z4362 u22 22)⟩,⟨⟨Z671,(R Z6404 u88 88),Z671,Z671⟩,Z1765,Z3327,(R (R (R (R Z4804 u8 8) u22 22) u72 72) u102 102)⟩,⟨⟨Z1004,Z6584,Z1004,Z1004⟩,Z2242,Z3644,(R Z5078 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5986,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1390 91),(R (R Z7442 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2575,Z4050⟩,⟨⟨Z506,Z6212,Z506,Z506⟩,(R u93 Z1528 93),Z2946,(R Z4568 u100 100)⟩,⟨⟨Z830,(R Z6450 u88 88),Z830,Z830⟩,(R u109 (R u103 Z1911 103) 109),Z3424,(R (R (R Z4849 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z1036 u88 88),Z6662,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2316 109),Z3762,(R Z5163 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5330 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,Z6803,Z1154,Z1154⟩,(R u109 (R u106 Z2362 106) 109),Z3866⟩,⟨⟨Z256,Z6046,Z256,Z256⟩,⟨(R u60 Z1431 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u60 Z2648 60),Z4146⟩,⟨⟨Z560,(R (R Z6308 u16 16) u80 80),Z560,Z560⟩,(R u93 (R u91 Z1591 91) 93),(R u60 Z3062 60),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩,⟨⟨Z934,Z6500,Z934,Z934⟩,(R u106 Z2177 106),Z3505,(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5479 u22 22) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R Z7157 u64 64),Z1254,Z1254⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u103 Z341 103),(R (R Z6110 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1473 29),Z7516,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2778,(R Z4273 u100 100)⟩,⟨⟨Z606,(R (R (R Z6348 u16 16) u64 64) u80 80),Z606,Z606⟩,(R u49 (R u1 Z1675 1) 49),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4779 u8 8) u72 72) u112 112)⟩,⟨⟨Z992,Z6552,Z992,Z992⟩,Z2212,Z3615,Z4977⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5956,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,(R (R Z7412 u16 16) u80 80),Z1347,Z1347⟩,(R u49 Z2529 49),(R (R (R Z4014 u8 8) u72 72) u102 102)⟩,⟨⟨(R Z483 u42 42),Z6160,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1496 93),Z7748,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u120 (R u104 Z2874 104) 120),(R Z4435 u102 102)⟩,⟨⟨(R Z719 u80 80),Z6414,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u103 Z1809 103),Z3351,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z1008,Z6592,Z1008,Z1008⟩,(R u60 Z2252 60),Z3672,(R Z5100 u22 22)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5994,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1395 91),(R (R Z7447 u16 16) u80 80),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u49 Z2586 49),(R Z4062 u22 22)⟩,⟨⟨Z525,Z6238,Z525,Z525⟩,(R u93 Z1532 93),Z2979,(R (R Z4604 u102 102) u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6458 u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u104 (R u103 Z2004 103) 104),Z3452,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R Z1041 u88 88),Z6676,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2320 109),Z3773,(R (R Z5213 u22 22) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5363 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z6841,Z1167,Z1167⟩,(R u63 (R u45 Z2385 45) 63),Z3875⟩,⟨⟨Z290,Z6062,Z290,Z290⟩,⟨(R u91 Z1441 91),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u49 Z2682 49),Z4166⟩,⟨⟨Z569,(R (R Z6314 u16 16) u80 80),Z569,Z569⟩,(R (R Z1630 u16 16) u64 64),(R u60 Z3072 60),(R (R (R Z4759 u8 8) u72 72) u102 102)⟩,⟨⟨Z959,Z6518,Z959,Z959⟩,(R u106 Z2184 106),Z3546,Z4926⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2510 113),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z347 u72 72),(R Z6122 u88 88),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1484 93),(R Z7571 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u63 Z2805 63),(R Z4318 u22 22)⟩,⟨⟨(R Z614 u80 80),Z6362,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z996,Z6562,Z996,Z996⟩,Z2225,Z3620,(R (R Z5012 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5970 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1354,Z1354⟩,(R u113 Z2550 113),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u106 Z495 106),(R Z6186 u88 88),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1500,(R Z7829 u64 64),Z1500,Z1500⟩,(R u120 (R u104 Z2883 104) 120),Z4462⟩,⟨⟨Z724,Z6428,Z724,Z724⟩,Z1822,Z3359,(R (R (R Z4821 u8 8) u72 72) u112 112)⟩,⟨⟨Z1019,Z6630,Z1019,Z1019⟩,(R u60 Z2262 60),Z3733,Z5109⟩⟩,⟨⟨⟨Z175,Z6008,Z175,Z175⟩,⟨(R u91 Z1408 91),(R (R Z7455 u16 16) u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u49 Z2591 49),Z4080⟩,⟨⟨Z543,Z6254,Z543,Z543⟩,(R u93 Z1536 93),(R Z2994 u124 124),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6470 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z2016 103),Z3462,(R (R (R Z4870 u8 8) u72 72) u102 102)⟩,⟨⟨(R u93 Z1082 93),(R Z6700 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2324 109),Z3799,Z5224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17599 ok17599)
