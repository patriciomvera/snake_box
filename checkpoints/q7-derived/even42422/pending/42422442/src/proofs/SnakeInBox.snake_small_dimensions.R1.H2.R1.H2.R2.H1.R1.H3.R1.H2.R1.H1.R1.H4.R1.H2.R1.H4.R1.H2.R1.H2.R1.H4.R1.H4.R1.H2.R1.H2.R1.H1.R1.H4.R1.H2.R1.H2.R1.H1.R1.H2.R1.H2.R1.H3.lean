import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s26772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754099167117364) (lf 57349) (lf 57349)) (node (lf 103915728511117) (lf 5905842203) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 1044943977013116998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577798329)) (node (node (lf 42334217805837) (lf 1008922877850550356) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 96766418747404) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1044949476047650886) (lf 778333) (lf 778333)) (lf 3309861)) (node (node (lf 1499289) (lf 7084333436405832597532) (lf 1499289) (lf 1499289)) (node (lf 499765) (lf 891802890870751264) (lf 499765) (lf 499765)) (lf 1925283) (lf 3473751)) (node (node (lf 12148056197) (lf 7084369475098456277038) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 1108019656671526944) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315497005) (lf 774702703288090648))) (node (node (node (lf 873787397950750852) (lf 1008905283517022260) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1360147564766552106) (lf 74772696530952) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 14295916691) (lf 140753059053672) (lf 14295916691) (lf 14295916691)) (lf 17181884654)) (node (node (lf 2214699017) (lf 6715389545532692463640) (lf 2214699017) (lf 2214699017)) (node (lf 12416639143) (lf 7305793435686459179020) (lf 12416639143) (lf 12416639143)) (node (lf 6510321741) (lf 1062977062656868440) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 48932092911641) (lf 8264961085922410414108) (lf 48932092911641) (lf 48932092911641)) (node (lf 1441187619047702584) (lf 101166881374240) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906709733) (lf 3473761)) (node (node (lf 11879637157) (lf 7527091336166825705524) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 936849888569131044) (lf 110514274869385) (lf 110514274869385)) (lf 16040911023) (lf 963859940656201752))) (node (node (node (lf 10000375941) (lf 918841539252813888) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 140749300629512) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 114361558040632) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 46732801155093) (lf 7527082313574408159256) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515703) (lf 81369766297620) (lf 1515703) (lf 1515703)) (lf 6510338135) (lf 3440961)) (node (node (lf 103914386137229) (lf 6715398563727063498796) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 140749836845088) (lf 680003) (lf 680003)) (lf 7986798631) (lf 3457387)) (node (node (lf 828759099600830600) (lf 8265096207105371308084) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 614411) (lf 1044925280483475492) (lf 614411) (lf 614411)) (lf 7852679221) (lf 878307490923020316))) (node (node (node (lf 13490004101) (lf 1008916278633300040) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864357) (lf 8707754990291166740488) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650887) (lf 9076689904751377694788) (lf 16577650887) (lf 16577650887)) (lf 3490065)) (node (node (lf 117108525703317) (lf 7896125281440327368728) (lf 117108525703317) (lf 117108525703317)) (node (lf 516139) (lf 828743701202665492) (lf 516139) (lf 516139)) (lf 843877) (lf 3391821)) (node (node (lf 1335331) (lf 8264961094718503436332) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 140750776483872) (lf 117111747289221) (lf 117111747289221)) (lf 1908967) (lf 3449251)) (node (node (lf 15772016811) (lf 8265042170506912530496) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 882806693846089784) (lf 130305886871749) (lf 130305886871749)) (lf 13798700558169410289718) (lf 878300894926897196)))) (node (node (node (node (lf 548871) (lf 900818892459933748) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 17181311003) (lf 130304812884133) (lf 130304812884133)) (node (lf 183625824583754) (lf 1107994371796418630) (lf 183625824583754) (lf 183625824583754)) (lf 17248886969)) (node (node (lf 112711552835723) (lf 6346382606463792283672) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 140746883858444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 1071965570348023878) (lf 778323) (lf 778323)) (lf 3260711)) (node (node (lf 1761427) (lf 6715425576528734748700) (lf 1761427) (lf 1761427)) (node (lf 12953559221) (lf 1062939679260966944) (lf 12953559221) (lf 12953559221)) (lf 8929278100447367282850) (lf 3293529)) (node (node (lf 125906229502117) (lf 7527136368864564609070) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 936839992964333604) (lf 57729259987013) (lf 57729259987013)) (lf 130307833233612) (lf 819738699561877528))) (node (node (node (lf 2483101701) (lf 900819991971561526) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 792723703497785352) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 140753864360052) (lf 1744981) (lf 1744981)) (lf 2105569)) (node (node (lf 1204243) (lf 7895981166252251250712) (lf 1204243) (lf 1204243)) (node (lf 1107986675685277862) (lf 1062963870664851468) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761941) (lf 140753863868504) (lf 761941) (lf 761941)) (lf 3424567)) (node (node (lf 10330573028833030774804) (lf 7896071240443822080028) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1441187618913452064) (lf 11811880992) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 15906676933) (lf 3162467)) (node (node (lf 11879637129) (lf 7379562419573154644020) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035269) (lf 8560172045895129923620) (lf 128107132035269) (lf 128107132035269)) (lf 24696963180) (lf 1008889885857701912))) (node (node (node (lf 13221666949) (lf 963875879145439267) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 828737104132898824) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 140751448506424) (lf 990909030104334484) (lf 990909030104334484)) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 7084369463003828371480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 1107966880112705556) (lf 12953526453) (lf 12953526453)) (lf 53332690018337) (lf 3547567)) (node (node (lf 120958896808076) (lf 7895990184446622285868) (lf 120958896808076) (lf 120958896808076)) (node (lf 1728707) (lf 1044942872669356064) (lf 1728707) (lf 1728707)) (lf 15638257863) (lf 3457393)) (node (node (lf 1044936280432230536) (lf 8265006136212335362102) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1053954476615417994) (lf 882802295128490022) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662549) (lf 918820090991370268))) (node (node (node (lf 1155211) (lf 954875284275494988) (lf 1155211) (lf 1155211)) (node (lf 93089501971846011145191444) (lf 1062963870396416008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603545) (lf 1044942872669519940) (lf 48934106603545) (lf 48934106603545)) (lf 3408153)) (node (node (lf 99516339626117) (lf 8265105198911463276568) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455200006170) (lf 891794095985967124) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 106994141370981130044981282) (lf 3359055)) (node (node (lf 417827) (lf 7896071249239915102252) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 134154378182688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742795) (lf 3391869)) (node (node (lf 59926403964965) (lf 7896161332227578953792) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 1062950678941237304) (lf 114912724033677) (lf 114912724033677)) (lf 16577880247) (lf 918828892922937388)))) (node (node (node (node (lf 1204357) (lf 918841538447507508) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 666607513789169672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329734856) (lf 129756332163180) (lf 123159329734856) (lf 123159329734856)) (lf 140753999036600)) (node (node (lf 112711552966797) (lf 7084252369413516525592) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 891809492638416908) (lf 31339772796967) (lf 31339772796967)) (node (lf 614427) (lf 8707908146763358076998) (lf 614427) (lf 614427)) (lf 3375405)) (node (node (lf 18143619751945) (lf 7822230220953321111580) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058205) (lf 882796790993436704) (lf 12685058205) (lf 12685058205)) (lf 7047258181) (lf 3440987)) (node (node (lf 56628540203047) (lf 7896107279136445759534) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 114361021792292) (lf 57729259986953) (lf 57729259986953)) (lf 130307430383788) (lf 900809545872900120))) (node (node (node (lf 4630618117) (lf 963870386754863158) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 1153011673687425032) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610133) (lf 882806687940509752) (lf 64327403610133) (lf 64327403610133)) (lf 3162371)) (node (node (lf 1466515) (lf 7084333434206809341976) (lf 1466515) (lf 1466515)) (node (lf 35737953558553) (lf 140746884317196) (lf 35737953558553) (lf 35737953558553)) (lf 761885) (lf 3277113)) (node (node (lf 12416393365) (lf 7896107269240841109532) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620096901296) (lf 134152230699040) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 9003074085041038983332) (lf 3309923)) (node (node (lf 15637733513) (lf 8265006135112823734324) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747652) (lf 1153030367264423972) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577896691) (lf 783712101566103580))) (node (node (node (lf 4765048839) (lf 1008911876090232867) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 882780299661443080) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 9076861034940148318264) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211529)) (node (node (lf 86321931657363) (lf 7379562404179991855128) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 828759098391986196) (lf 12953526425) (lf 12953526425)) (lf 1585320401457348640) (lf 3293509)) (node (node (lf 53328528777241) (lf 7379508371979579588652) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 140750642249760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3277173)) (node (node (lf 7181017131) (lf 7822338321638029361206) (lf 7181017131) (lf 7181017131)) (node (lf 12249052438445024641036) (lf 1153022670817132582) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16443416757) (lf 954870333855924252))) (node (node (node (lf 1663115) (lf 1008918477656555596) (lf 1663115) (lf 1663115)) (node (lf 101716973740197) (lf 1062924286098604040) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 1107993268392230980) (lf 53332287332425) (lf 53332287332425)) (lf 3440925)) (node (node (lf 6641530511650192507012) (lf 7084324429206577840156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12617924778) (lf 1044916484390453268) (lf 12617924778) (lf 12617924778)) (lf 1876163) (lf 3490127)) (node (node (lf 1466531) (lf 8265060173910305767468) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 129749620555808) (lf 6912811079) (lf 6912811079)) (lf 16040943819) (lf 3506557)) (node (node (lf 11068532865973856059404) (lf 7896161336625625464904) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306960629957) (lf 891820490170613828) (lf 130306960629957) (lf 130306960629957)) (lf 16577781943) (lf 1008900885470511148)))) (node (node (node (node (lf 1335435) (lf 963869287243235380) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 828737101985218568) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159329734856) (lf 127555160834136) (lf 123159329734856) (lf 123159329734856)) (lf 208914994659388)) (node (node (lf 918828892453707914) (lf 7895909108658213191704) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11437260579666835947558) (lf 140749300662284) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1728715) (lf 127557308317784) (lf 1728715) (lf 1728715)) (lf 3408175)) (node (node (lf 48929945329673) (lf 7379517370382741323804) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 1044926379994693664) (lf 4362592303) (lf 4362592303)) (lf 7315693605) (lf 3318163)) (node (node (lf 12282355879) (lf 8265096203806836424750) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745161) (lf 1071953479344177188) (lf 57730333745161) (lf 57730333745161)) (lf 909415) (lf 954852741401444376))) (node (node (node (lf 9463472261) (lf 900825489529700416) (lf 9463472261) (lf 9463472261)) (node (lf 12953460911) (lf 891809492369981448) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726246480931749908) (lf 891813887195267128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3285391)) (node (node (lf 29139004465171) (lf 8264925054926368129048) (lf 29139004465171) (lf 29139004465171)) (node (lf 1405158271937314840) (lf 747678904554356756) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 14832804045) (lf 3522875)) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 891813885987192864) (lf 1597507) (lf 1597507)) (lf 7047274567) (lf 3260777)) (node (node (lf 15637717129) (lf 7822338320538517733428) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249731208) (lf 1071971071530221604) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16309182643) (lf 819740898585133084))) (node (node (node (lf 4899151881) (lf 918844288233209928) (lf 4899151881) (lf 4899151881)) (node (lf 64324987412517) (lf 1153029265873731592) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996333166656897094) (lf 891820484265033796) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3244301)) (node (node (lf 117108525670547) (lf 8265006119719660945432) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 96766956077076) (lf 516157) (lf 516157)) (lf 15101296848) (lf 3260743)) (node (node (lf 4362346521) (lf 8264952087519248678956) (lf 4362346521) (lf 4362346521)) (node (lf 125907840344261) (lf 1062958370958917664) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3252619)) (node (node (lf 11745468587) (lf 8265105215404137693238) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601103884) (lf 1044926379995103270) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 65427854778423) (lf 1008892084880957468))) (node (node (node (lf 3020005381) (lf 963886874261880899) (lf 3020005381) (lf 3020005381)) (node (lf 134702322573461) (lf 9076861008551869251592) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691792317210438565912) (lf 1153049061109858372) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3178789)) (node (node (lf 7822230220957683957892) (lf 7895981168451274506268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 1153051256911921172) (lf 4362575901) (lf 4362575901)) (lf 1892547) (lf 3539285)) (node (node (lf 88255274414894044026257412) (lf 6715425586424339398702) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1108013059601661984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893035) (lf 117660831105059)) (node (node (lf 130304007577771) (lf 8265105227498765598796) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 1107993272284790852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577896681) (lf 864786796906020910))))) (node (node (node (node (node (lf 155653) (lf 864790088797028387) (lf 155653) (lf 155653)) (node (lf 130304812916909) (lf 129749620097051) (lf 130304812916909) (lf 130304812916909)) (node (lf 1504262754990112838) (lf 1062958375522631750) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 17248985321)) (node (node (lf 81000834017453136196747268) (lf 1008923970718318627) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6936804533563976614036) (lf 114358604791820) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 140751448621126) (lf 761939) (lf 761939)) (lf 3326245)) (node (node (lf 1761433) (lf 7527055294175667142684) (lf 1761433) (lf 1761433)) (node (lf 4094009373) (lf 114360215437344) (lf 4094009373) (lf 4094009373)) (lf 1990851) (lf 3178841)) (node (node (lf 15369412773) (lf 7822239238048180518958) (lf 15369412773) (lf 15369412773)) (node (lf 126458200121538) (lf 140753998102560) (lf 126458200121538) (lf 126458200121538)) (lf 7315497005) (lf 810737553325326360))) (node (node (node (lf 1089541) (lf 1008905279020490804) (lf 1089541) (lf 1089541)) (node (lf 1360147564766552102) (lf 1044909887320227848) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 16309215443) (lf 1099008063262589036) (lf 16309215443) (lf 16309215443)) (lf 2097398)) (node (node (lf 18253709320) (lf 7084324427007554584600) (lf 18253709320) (lf 18253709320)) (node (lf 16577405111) (lf 882782498684698636) (lf 16577405111) (lf 16577405111)) (node (lf 794717) (lf 1108013059601662040) (lf 794717) (lf 794717)) (lf 3424565)) (node (node (lf 48932092846089) (lf 7379562406379015110684) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 107763951239200) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443580645) (lf 3490145)) (node (node (lf 11208532105) (lf 7822239241346715402292) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035271) (lf 7305793448880598712356) (lf 128107132035271) (lf 128107132035271)) (lf 131407344877742) (lf 963853888912908312))) (node (node (node (lf 11074117765) (lf 954868679756480547) (lf 11074117765) (lf 11074117765)) (node (lf 3691405331) (lf 7231952413996934955016) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206549) (lf 1044949475108126776) (lf 134705007206549) (lf 134705007206549)) (lf 3416479)) (node (node (lf 29139004465157) (lf 7822230218754297856024) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639129) (lf 1044916484389994516) (lf 12416639129) (lf 12416639129)) (lf 794719) (lf 3473729)) (node (node (lf 103364630315148) (lf 7084333445201925619756) (lf 103364630315148) (lf 103364630315148)) (node (lf 1614019) (lf 891820483057057824) (lf 1614019) (lf 1614019)) (lf 6912794663) (lf 3285391)) (node (node (lf 1044936280432230564) (lf 8265105214304626065460) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772262603) (lf 140748494929956) (lf 15772262603) (lf 15772262603)) (lf 7852564533) (lf 900805692213452828))) (node (node (node (lf 13490135177) (lf 1008916274136809539) (lf 13490135177) (lf 13490135177)) (node (lf 64325255864341) (lf 1153030365385375752) (lf 64325255864341) (lf 64325255864341)) (node (lf 135254360342726) (lf 1153030369411907652) (lf 135254360342726) (lf 135254360342726)) (lf 3522833)) (node (node (lf 99516071190661) (lf 8265060162915189489688) (lf 99516071190661) (lf 99516071190661)) (node (lf 516123) (lf 7305793440084505690132) (lf 516123) (lf 516123)) (lf 942181) (lf 3457357)) (node (node (lf 303139) (lf 7379562415175108132908) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 13959364640) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241481) (lf 3187075)) (node (node (lf 8633859947400709554314) (lf 7822338327135587500096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 891813893100847160) (lf 112713566560397) (lf 112713566560397)) (lf 1684411688424226870) (lf 819749701120606252)))) (node (node (node (node (lf 155659) (lf 900827139937992756) (lf 155659) (lf 155659)) (node (lf 6936768500368374268044) (lf 108857557303323) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 183625824583750) (lf 140750777352262) (lf 183625824583750) (lf 183625824583750)) (lf 140753999134952)) (node (node (lf 95118293049477) (lf 6420169582758764707864) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 792723703766220812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 1098987168514900038) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 1761463) (lf 7084360458003596869660) (lf 1761463) (lf 1761463)) (node (lf 12953559213) (lf 1107975676205760544) (lf 12953559213) (lf 12953559213)) (lf 1876069) (lf 3342681)) (node (node (lf 8412526040113556504708) (lf 7822284274044454305838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 828759099465728036) (lf 40136939708425) (lf 40136939708425)) (lf 130307833233580) (lf 864780748853870616))) (node (node (node (lf 4630585349) (lf 918834384642531382) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 7231862342004387381256) (lf 16040468655) (lf 16040468655)) (node (lf 64327135158341) (lf 140753998577782) (lf 64327135158341) (lf 64327135158341)) (lf 2105537)) (node (node (lf 1220755) (lf 8264916047727113371672) (lf 1220755) (lf 1220755)) (node (lf 1515577) (lf 1098992667683880972) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 9076861061328427384936) (lf 6241820701) (lf 6241820701)) (lf 3473719)) (node (node (lf 10330573028833030774792) (lf 8265006121918684200988) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 141300197728441) (lf 127555160834080) (lf 141300197728441) (lf 141300197728441)) (lf 16443547845) (lf 3195235)) (node (node (lf 15637815463) (lf 7527136372163099492404) (lf 15637815463) (lf 15637815463)) (node (lf 114912455598217) (lf 936857585150640164) (lf 114912455598217) (lf 114912455598217)) (lf 24696963176) (lf 1008913529116033048))) (node (node (node (lf 13221798021) (lf 963875884313002048) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 1153022668803866632) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 1044936275599753272) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3547567)) (node (node (lf 83418980840616371656237074) (lf 7379517368183718068248) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416622745) (lf 140747420729364) (lf 12416622745) (lf 12416622745)) (lf 1585320401457348696) (lf 3178821)) (node (node (lf 990895282651824268) (lf 8264925065921484406828) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1613893) (lf 1062957271447273504) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3482023)) (node (node (lf 1044936280432214152) (lf 7527172402059630149686) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1679437) (lf 891809494383247398) (lf 1679437) (lf 1679437)) (lf 16443662517) (lf 918841536836894748))) (node (node (node (lf 11476770955) (lf 963882476215304259) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 1098992667415445512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 1062957271447437380) (lf 53332287348809) (lf 53332287348809)) (lf 3424537)) (node (node (lf 117108525670533) (lf 6420241642551826022428) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 8560181044298291658772) (lf 1548467) (lf 1548467)) (lf 1892581) (lf 3408207)) (node (node (lf 1351843) (lf 8265006130714777223212) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 135253889826848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13355938164705535279146) (lf 3416479)) (node (node (lf 59926403915789) (lf 8265096213702441074752) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 1098979475960266808) (lf 130306960662733) (lf 130306960662733)) (lf 2023655) (lf 954857684640227372)))) (node (node (node (node (lf 1335429) (lf 954862087988478004) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 6789068426640514777096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423944) (lf 130855843790958) (lf 14027423944) (lf 14027423944)) (lf 140753864818872)) (node (node (lf 774704907278172292) (lf 7379400274593406222360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638441930791) (lf 114361021595660) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765570287955020955674) (lf 1153049061244076102) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3391789)) (node (node (lf 31338296188949) (lf 7896017197248293535772) (lf 31338296188949) (lf 31338296188949)) (node (lf 12684992669) (lf 891803990382395424) (lf 12684992669) (lf 12684992669)) (lf 7047258149) (lf 3473755)) (node (node (lf 10847144912193109418018) (lf 8265042160611307880494) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 96768029818916) (lf 57730333745221) (lf 57730333745221)) (lf 1957999) (lf 900827138058944536))) (node (node (node (lf 2483200005) (lf 1008906383028650038) (lf 2483200005) (lf 2483200005)) (node (lf 1071953480082866342) (lf 7231871349203642138632) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 64327135043605) (lf 8560172056890246201400) (lf 64327135043605) (lf 64327135043605)) (lf 3187075)) (node (node (lf 1728659) (lf 7379481339386699038744) (lf 1728659) (lf 1728659)) (node (lf 35737953542169) (lf 9076861010750892507148) (lf 35737953542169) (lf 35737953542169)) (lf 15101305045) (lf 3359035)) (node (node (lf 101165338624136) (lf 8265042150715703230492) (lf 101165338624136) (lf 101165338624136)) (node (lf 140750441906360) (lf 135251742343200) (lf 140750441906360) (lf 140750441906360)) (lf 1892455) (lf 3342691)) (node (node (lf 12416589989) (lf 7822320306140008218676) (lf 12416589989) (lf 12416589989)) (node (lf 936859236700815496) (lf 114360215863332) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443662547) (lf 810737553593761820))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 8560172030501967134728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1153051259327840312) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 99516071190675) (lf 7527136356769936703512) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581241) (lf 882802293920530452) (lf 1581241) (lf 1581241)) (lf 1585320401457315872) (lf 3342661)) (node (node (lf 4362346525) (lf 7527082324569524437036) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115941660810297348) (lf 114362497417248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959) (lf 3309941)) (node (node (lf 3154468875) (lf 7896125297933001785398) (lf 3154468875) (lf 3154468875)) (node (lf 12249124496039062568972) (lf 7305793449980110340134) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1103514964915290292) (lf 963856087936163868))) (node (node (node (lf 1155085) (lf 1008918473160097859) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 1098953083654438920) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332377) (lf 140750642413636) (lf 53332287332377) (lf 53332287332377)) (lf 3473693)) (node (node (lf 7822122132367603810436) (lf 7379472334386467536924) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 1098959680724205588) (lf 1548349) (lf 1548349)) (lf 1876131) (lf 3539279)) (node (node (lf 1351717) (lf 7896161321232462676012) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 134148203937824) (lf 6912925767) (lf 6912925767)) (lf 16040943787) (lf 3539325)) (node (node (lf 11068532865973856010252) (lf 8265096218100487585864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121509793800333) (lf 114362364067908) (lf 121509793800333) (lf 121509793800333)) (lf 16577880247) (lf 1008900880973979692)))) (node (node (node (node (lf 1597579) (lf 963869282075697204) (lf 1597579) (lf 1597579)) (node (lf 1360121175480811558) (lf 882780298318970888) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 5839167571) (lf 129754184122456) (lf 5839167571) (lf 5839167571)) (lf 208914457788476)) (node (node (lf 918828892453707908) (lf 8264843990133075312664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855654) (lf 936849886958518284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14765670602) (lf 129756331606104) (lf 14765670602) (lf 14765670602)) (lf 3440943)) (node (node (lf 48932092846101) (lf 7527091322972686172188) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309039) (lf 1062940778772611104) (lf 4228309039) (lf 4228309039)) (lf 7852564549) (lf 3375457)) (node (node (lf 15503581351) (lf 8265105211006091182126) (lf 15503581351) (lf 15503581351)) (node (lf 12101460469257547055112) (lf 1098975077108449316) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7449927727) (lf 954846689523949592))) (node (node (node (lf 10000343173) (lf 900825483422752832) (lf 10000343173) (lf 10000343173)) (node (lf 12953460909) (lf 114361021562888) (lf 12953460909) (lf 12953460909)) (node (lf 134704470319301) (lf 8560181064089500958776) (lf 134704470319301) (lf 134704470319301)) (lf 3293443)) (node (node (lf 46731190509587) (lf 6715425574329711493144) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639157) (lf 96766955618324) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 8265096193911231774748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 114361557778464) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3309929)) (node (node (lf 12416589961) (lf 7896125296833490157620) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 1098992669294493732) (lf 1663051) (lf 1663051)) (lf 1108019665060905138) (lf 864776894657355804))) (node (node (node (lf 9740205143286557491204) (lf 954873085252239432) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987412501) (lf 936857583271591944) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856315822162) (lf 8560181070686570725444) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3260685)) (node (node (lf 117110136283283) (lf 7822320290746845429784) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 1107982275289464852) (lf 499755) (lf 499755)) (lf 17181712604) (lf 3293511)) (node (node (lf 6509830169) (lf 7527091331768779194412) (lf 6509830169) (lf 6509830169)) (node (lf 117111478853765) (lf 1071965570347876384) (lf 117111478853765) (lf 117111478853765)) (lf 7047274569) (lf 3277175)) (node (node (lf 11611234443) (lf 7527172407557188288576) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 1071947978161979430) (lf 114912724082885) (lf 114912724082885)) (lf 1684411689229664342) (lf 1008913529384468508))) (node (node (node (lf 3020136461) (lf 963886881576763476) (lf 3020136461) (lf 3020136461)) (node (lf 103916265447589) (lf 1153055654153191432) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 9076861041537218084932) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195173)) (node (node (lf 7822230220957885309060) (lf 8264916049926136627228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 532541) (lf 747687700647411744) (lf 532541) (lf 532541)) (lf 1892515) (lf 3359063)) (node (node (lf 12148121765) (lf 7084360467899201519662) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575462789314) (lf 1108015258624950304) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 893029) (lf 123156241842243)) (node (node (lf 103915728511141) (lf 8265105231896812109908) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 140750643134532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896633) (lf 1008901980485607470))))) (node (node (node (node (node (lf 155655) (lf 864790095440904244) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 135247849324571) (lf 130304007577741) (lf 130304007577741)) (node (lf 183624750678086) (lf 1071965574777389126) (lf 183624750678086) (lf 183624750678086)) (lf 17248985273)) (node (node (lf 95118293049483) (lf 1008923970718318659) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 1062926485121400844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 1044943972181147718) (lf 761931) (lf 761931)) (lf 3162407)) (node (node (lf 14429905049) (lf 7895990175650529263644) (lf 14429905049) (lf 14429905049)) (node (lf 499757) (lf 90165859352608) (lf 499757) (lf 499757)) (lf 1990819) (lf 3211609)) (node (node (lf 15369281669) (lf 7896026214343152943150) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 792724804888477732) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 810731500307120152))) (node (node (node (lf 872488965) (lf 1008913530995081268) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1107960283042938888) (lf 11879702699) (lf 11879702699)) (node (lf 16309182611) (lf 1108015262517346412) (lf 16309182611) (lf 16309182611)) (lf 2097390)) (node (node (lf 18253873164) (lf 7527046284777389129752) (lf 18253873164) (lf 18253873164)) (node (lf 16577388723) (lf 891789697939456012) (lf 16577388723) (lf 16577388723)) (node (lf 6510321693) (lf 1108015258624950360) (lf 6510321693) (lf 6510321693)) (lf 3359031)) (node (node (lf 10330428900450345582600) (lf 7527136358968959959068) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1441187619047702560) (lf 108863462883360) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15638241477) (lf 3514795)) (node (node (lf 15637733541) (lf 7896026217641687826484) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614601) (lf 936856485638996004) (lf 114912455614601) (lf 114912455614601)) (lf 7449976937) (lf 1008889885857439768))) (node (node (node (lf 13221601413) (lf 954868679756505152) (lf 13221601413) (lf 13221601413)) (node (lf 7717969971) (lf 7305739390291907379208) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 1062963873617641528) (lf 134704470204565) (lf 134704470204565)) (lf 3449251)) (node (node (lf 46732801187861) (lf 7896017195049270280216) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 1062930883167911956) (lf 12953526453) (lf 12953526453)) (lf 778327) (lf 3506497)) (node (node (lf 120956816359564) (lf 7527055302971760164908) (lf 120956816359564) (lf 120956816359564)) (node (lf 1630403) (lf 114362363183136) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 3375473)) (node (node (lf 1044931881714614408) (lf 7379562420672666271798) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980235) (lf 9076861023945032040484) (lf 13758980235) (lf 13758980235)) (lf 7852433461) (lf 900827138327379996))) (node (node (node (lf 109961364447364) (lf 1008916280780783688) (lf 109961364447364) (lf 109961364447364)) (node (lf 64325524299813) (lf 114358336815112) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287348821) (lf 114362363347012) (lf 53332287348821) (lf 53332287348821)) (lf 3195157)) (node (node (lf 117108257235077) (lf 7896161310237346398232) (lf 117108257235077) (lf 117108257235077)) (node (lf 417835) (lf 882786896731209748) (lf 417835) (lf 417835)) (lf 827427) (lf 3490125)) (node (node (lf 319523) (lf 7527136367765052981292) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 127557308317728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908965) (lf 3219847)) (node (node (lf 1417261) (lf 7896125303430559924288) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 114361558761528) (lf 121510062301381) (lf 121510062301381)) (lf 2023667) (lf 864785697394393132)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833290969448500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 13959364635) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1504262754990112838) (lf 13960085592) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 140753999134904)) (node (node (lf 112710479093893) (lf 6641530511643681980440) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 936838891842076684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778267) (lf 1107994367903858758) (lf 778267) (lf 778267)) (lf 3326247)) (node (node (lf 117659959230610) (lf 7379508363183486566428) (lf 117659959230610) (lf 117659959230610)) (node (lf 12953559197) (lf 140748494503968) (lf 12953559197) (lf 12953559197)) (lf 7315726437) (lf 3359067)) (node (node (lf 1368103) (lf 7896071250339426730030) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 882802294994272292) (lf 57730333745223) (lf 57730333745223)) (lf 1067481769849749676) (lf 864774695835664408))) (node (node (node (lf 1409392645) (lf 954863187500105782) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 7305649318299359805448) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610181) (lf 7305793459875714990136) (lf 64327403610181) (lf 64327403610181)) (lf 17248821441)) (node (node (lf 12013707411) (lf 6641611576436974796824) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 140751448145932) (lf 35737953558581) (lf 35737953558581)) (node (lf 761933) (lf 9076870070726705397868) (lf 761933) (lf 761933)) (lf 3178809)) (node (node (lf 84628054252200188107194376) (lf 7527172387765978988572) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 141300197695665) (lf 129754184122400) (lf 141300197695665) (lf 141300197695665)) (lf 16443547813) (lf 3228003)) (node (node (lf 12416508041) (lf 7822284277342989189172) (lf 12416508041) (lf 12416508041)) (node (lf 128106595131529) (lf 891802892078989348) (lf 128106595131529) (lf 128106595131529)) (lf 24696946792) (lf 774708756574732316))) (node (node (node (lf 2617319431) (lf 963875879145463872) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 7305793433487435923464) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 140749837107256) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3383707)) (node (node (lf 83418980840614172431630340) (lf 7527091320773662916632) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515701) (lf 792723704303091732) (lf 1515701) (lf 1515701)) (lf 12986944728738600517664) (lf 3195205)) (node (node (lf 2214830105) (lf 6715425585324827770924) (lf 2214830105) (lf 2214830105)) (node (lf 46734412161093) (lf 1098986069003108384) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 3506545)) (node (node (lf 1400875) (lf 7822320307239519846454) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 140749300875302) (lf 59928551661581) (lf 59928551661581)) (lf 16443547861) (lf 954852741669879836))) (node (node (node (lf 13624254603) (lf 963882483530252364) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 140751448113160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 1071964470836396100) (lf 53332287348761) (lf 53332287348761)) (lf 3375389)) (node (node (lf 117110136348821) (lf 6641602571436743295004) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 1098992668220751892) (lf 1548459) (lf 1548459)) (lf 1925349) (lf 3440975)) (node (node (lf 1368227) (lf 8265042159511796252716) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 17181573152) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3441021)) (node (node (lf 11068532865973856059428) (lf 8265105220901695832128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121510062301325) (lf 1107986675215024184) (lf 121510062301325) (lf 121510062301325)) (lf 2023639) (lf 954870334929666092)))) (node (node (node (node (lf 1597573) (lf 954862082686738484) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 666607517547266056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034097868) (lf 135253890302070) (lf 15034097868) (lf 15034097868)) (lf 208914994790492)) (node (node (lf 918820095354028164) (lf 7526974227183351070744) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508519) (lf 1062946278478807052) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 9076861042636729712710) (lf 1810643) (lf 1810643)) (lf 3457325)) (node (node (lf 48930482233365) (lf 8264952078723155656732) (lf 48930482233365) (lf 48930482233365)) (node (lf 864795044384964764) (lf 114360349671456) (lf 864795044384964764) (lf 864795044384964764)) (lf 7852630117) (lf 3490139)) (node (node (lf 10847144907794593103878) (lf 7896125293534955274286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1044931881579905060) (lf 48933166948361) (lf 48933166948361)) (lf 909419) (lf 918823944382414872))) (node (node (node (lf 4630683653) (lf 1008906378532118582) (lf 4630683653) (lf 4630683653)) (node (lf 11879702701) (lf 1153012773199069192) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 1153029269094957112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139)) (node (node (lf 14161436819) (lf 7527055291976643887128) (lf 14161436819) (lf 14161436819)) (node (lf 1405154423445291032) (lf 1153051256375050252) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15101305037) (lf 3391803)) (node (node (lf 237595) (lf 7822338307344378200092) (lf 237595) (lf 237595)) (node (lf 140750441906352) (lf 17181311008) (lf 140750441906352) (lf 140750441906352)) (lf 7449944167) (lf 3178857)) (node (node (lf 11879620745) (lf 7896107282434980642868) (lf 11879620745) (lf 11879620745)) (node (lf 1044945627757707400) (lf 1044949473765949476) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662515) (lf 878300893853155356))) (node (node (node (lf 1677795335) (lf 1008911876090257472) (lf 1677795335) (lf 1677795335)) (node (lf 1482805) (lf 9002893888271801679880) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1153055657374416952) (lf 65426915254343) (lf 65426915254343)) (lf 3326217)) (node (node (lf 117108257235091) (lf 7822284261949826400280) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526425) (lf 891809493175287828) (lf 12953526425) (lf 12953526425)) (lf 1585320401323098144) (lf 3162439)) (node (node (lf 6509830173) (lf 7822230229749414133804) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115943859833552900) (lf 108857557303328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781927) (lf 3162487)) (node (node (lf 7181033515) (lf 8265060179407863906358) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153036) (lf 882796792335859750) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2023543) (lf 1008892084880695324))) (node (node (node (lf 1946263563) (lf 1008918479804039244) (lf 1946263563) (lf 1946263563)) (node (lf 99517816152213) (lf 1107960283043397640) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972287513) (lf 8707908145663846449220) (lf 48933972287513) (lf 48933972287513)) (lf 3490077)) (node (node (lf 7822230220957885309074) (lf 7527046286976412385308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575925) (lf 9003074038853966594068) (lf 4362575925) (lf 4362575925)) (lf 1925351) (lf 3391829)) (node (node (lf 10773348923200854310916) (lf 8265096202707324796972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839052807) (lf 135247849783328) (lf 5839052807) (lf 5839052807)) (lf 1071986469458493610) (lf 3383707)) (node (node (lf 97318390292645) (lf 7896161338824648720460) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 107763951403076) (lf 130305886822541) (lf 130305886822541)) (lf 16577650871) (lf 1008913530458210348)))) (node (node (node (node (lf 1335443) (lf 963877534721294388) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852390) (lf 891787497707929608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430150867) (lf 130853695766616) (lf 14430150867) (lf 14430150867)) (lf 1711431637323710524)) (node (node (lf 1433739) (lf 6420241640352802766872) (lf 1433739) (lf 1433739)) (node (lf 11437512784544570728498) (lf 8707691942095406694412) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1810525) (lf 17181573208) (lf 1810525) (lf 1810525)) (lf 3506479)) (node (node (lf 31338296188937) (lf 7822239228152575868956) (lf 31338296188937) (lf 31338296188937)) (node (lf 1581121) (lf 1071947978161569824) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 3408225)) (node (node (lf 15503646887) (lf 7084369478396991160372) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 1107982276363206692) (lf 114912455614661) (lf 114912455614661)) (lf 909359) (lf 954870333587488792))) (node (node (node (lf 11074084997) (lf 900827140743299136) (lf 11074084997) (lf 11074084997)) (node (lf 105564995961004) (lf 1044931879700856840) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 8707755016679445807160) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 29139004497941) (lf 7084360455804573614104) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 828743699054985236) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 8265105201110486532124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 101160975794208) (lf 581699) (lf 581699)) (lf 7449927719) (lf 3342697)) (node (node (lf 15637881009) (lf 8265060178308352278580) (lf 15637881009) (lf 15637881009)) (node (lf 630859) (lf 1107999868549251108) (lf 630859) (lf 630859)) (lf 2007157) (lf 864780749122306076))) (node (node (node (lf 10268778629) (lf 963880277192015939) (lf 10268778629) (lf 10268778629)) (node (lf 33538930286629) (lf 891787498916200456) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672326) (lf 8707755023276515573828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408145)) (node (node (lf 86321931657349) (lf 8265042148516679974936) (lf 86321931657349) (lf 86321931657349)) (node (lf 499739) (lf 140749300727828) (lf 499739) (lf 499739)) (lf 140752589652176) (lf 3457353)) (node (node (lf 53330676293657) (lf 7822239236948668891180) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 1098987168514752544) (lf 125907571875973) (lf 125907571875973)) (lf 1621353597059760200) (lf 3309943)) (node (node (lf 15772000427) (lf 7822320312737077985344) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323595) (lf 9076861025044543668262) (lf 130306155323595) (lf 130306155323595)) (lf 1684411689229664310) (lf 810742501865848876))) (node (node (node (lf 5167620109) (lf 1008922875703066708) (lf 5167620109) (lf 5167620109)) (node (lf 103916265447573) (lf 666609712812425228) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 1153051260133146692) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227941)) (node (node (lf 1253523) (lf 6641611578635998052380) (lf 1253523) (lf 1253523)) (node (lf 4094074925) (lf 96768029392928) (lf 4094074925) (lf 4094074925)) (lf 1990891) (lf 3408215)) (node (node (lf 11611185285) (lf 7896017207143898185774) (lf 11611185285) (lf 11611185285)) (node (lf 117661167575234) (lf 140753326932000) (lf 117661167575234) (lf 117661167575234)) (lf 893005) (lf 734172511369134104)) (node (node (lf 97318390243469) (lf 74772696489992) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 114362498285638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17249001705) (lf 1008913530592428078))))) (node (node (node (node (node (lf 286727) (lf 864790088998453300) (lf 286727) (lf 286727)) (node (lf 103915460010125) (lf 129754184122395) (lf 103915460010125) (lf 103915460010125)) (node (lf 183625824419910) (lf 1098987172541661254) (lf 183625824419910) (lf 183625824419910)) (lf 16443580601)) (node (node (lf 112710479093899) (lf 1008923977362178134) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 1107962482066194444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 1062958370959065158) (lf 761883) (lf 761883)) (lf 3211559)) (node (node (lf 1499283) (lf 8264925057125391384604) (lf 1499283) (lf 1499283)) (node (lf 499741) (lf 1044925280483049504) (lf 499741) (lf 499741)) (lf 1597603) (lf 3277145)) (node (node (lf 99517413499013) (lf 8264961095818015064110) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 6789149506826970382372) (lf 48933166964805) (lf 48933166964805)) (lf 130307497500845) (lf 819744752580083736))) (node (node (node (lf 1409359877) (lf 864791194952532022) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 140746615422984) (lf 11879702695) (lf 11879702695)) (node (lf 8929188018558074372242) (lf 140753327489132) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2015470)) (node (node (lf 18253873160) (lf 7822194189957278826520) (lf 18253873160) (lf 18253873160)) (node (lf 16577388711) (lf 1153030365653811212) (lf 16577388711) (lf 16577388711)) (node (lf 6241820749) (lf 140753326932056) (lf 6241820749) (lf 6241820749)) (lf 3408183)) (node (node (lf 10330573015638421438472) (lf 7822284264148849655836) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441187619047669792) (lf 13960085536) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16443613413) (lf 3539297)) (node (node (lf 12416589991) (lf 8264961099116549947444) (lf 12416589991) (lf 12416589991)) (node (lf 128106595147913) (lf 882795692824231972) (lf 128106595147913) (lf 128106595147913)) (lf 202317522370664) (lf 1008895936929988632))) (node (node (node (lf 11074183301) (lf 954870336271843392) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 936849886690082824) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1107999869891428408) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 8264952076524132401176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288703129) (lf 1098959680723746836) (lf 106115288703129) (lf 106115288703129)) (lf 1843297) (lf 3522881)) (node (node (lf 120958896808084) (lf 7822203208151649861676) (lf 120958896808084) (lf 120958896808084)) (node (lf 1663171) (lf 107758045659168) (lf 1663171) (lf 1663171)) (lf 16577798375) (lf 3408241)) (node (node (lf 1044936279761125512) (lf 7896071254737473241142) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772246155) (lf 1153051257985663012) (lf 15772246155) (lf 15772246155)) (lf 13724904574675183108148) (lf 918823944650850332))) (node (node (node (lf 1138699) (lf 954875276826345539) (lf 1138699) (lf 1138699)) (node (lf 64324987297813) (lf 1044949471886901256) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603593) (lf 1044949475913433156) (lf 48934106603593) (lf 48934106603593)) (lf 3277077)) (node (node (lf 117110136316053) (lf 8265096191712208519192) (lf 117110136316053) (lf 117110136316053)) (node (lf 352283) (lf 8560172037099036901396) (lf 352283) (lf 352283)) (lf 942183) (lf 3539277)) (node (node (lf 352291) (lf 7822284272944942678060) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 129756331606048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908937) (lf 3375485)) (node (node (lf 24741897609229) (lf 8265060184905422045248) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 101166881636408) (lf 130306155323589) (lf 130306155323589)) (lf 16577880279) (lf 864785690951942188)))) (node (node (node (node (lf 1138821) (lf 918833285130903604) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1152998479547695112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 127557308907624) (lf 123709085556937) (lf 123709085556937)) (lf 135256306679992)) (node (node (lf 112711552835717) (lf 6715317487938654404632) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 8707601870102859120652) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 140750776631366) (lf 680011) (lf 680011)) (lf 3244331)) (node (node (lf 1253401) (lf 7527082315773431414812) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 96768163627040) (lf 12685058221) (lf 12685058221)) (lf 7852597349) (lf 3391835)) (node (node (lf 30239724199943) (lf 8265006131814288850990) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 891809494249029668) (lf 48933166964745) (lf 48933166964745)) (lf 130307833036972) (lf 878307490654584856))) (node (node (node (lf 2483134469) (lf 954863182198366262) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 936838891573641224) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 936856486981173304) (lf 48933972254741) (lf 48933972254741)) (lf 17248821441)) (node (node (lf 14161191059) (lf 6715398552731947221016) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 1062926485121859596) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241755165) (lf 1153056760375722092) (lf 6241755165) (lf 6241755165)) (lf 3211577)) (node (node (lf 10268876937) (lf 7822320292945868685340) (lf 10268876937) (lf 10268876937)) (node (lf 106115490054320) (lf 130853695766560) (lf 106115490054320) (lf 106115490054320)) (lf 15369543845) (lf 3260771)) (node (node (lf 15637880999) (lf 7896071253637961613364) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035209) (lf 8560181053094384680996) (lf 128107132035209) (lf 128107132035209)) (lf 7986913395) (lf 878296495806578716))) (node (node (node (lf 4764803079) (lf 963877535526600768) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 936856483759947784) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 8781713129760258621496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 83418980840616371656237060) (lf 8264961083723387158552) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622745) (lf 936838892378947604) (lf 12416622745) (lf 12416622745)) (lf 12986944728738600517664) (lf 3260741)) (node (node (lf 35736342732825) (lf 7084360466799689891884) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 1107993268392067104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047) (lf 3539313)) (node (node (lf 3154485291) (lf 8265042165009354391606) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153092) (lf 8707691956389057855526) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16443547829) (lf 954848888547205148))) (node (node (node (lf 1400971) (lf 1008918473160097827) (lf 1400971) (lf 1400971)) (node (lf 93091568025196665124454420) (lf 1044909887320686600) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106505241) (lf 1098986069003272260) (lf 48934106505241) (lf 48934106505241)) (lf 3391773)) (node (node (lf 117110136283269) (lf 6715389547731715719196) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 140751448211476) (lf 1466539) (lf 1466539)) (lf 1990885) (lf 3457359)) (node (node (lf 1400995) (lf 7896125292435443646508) (lf 1400995) (lf 1400995)) (node (lf 5839069255) (lf 127550328864800) (lf 5839069255) (lf 5839069255)) (lf 15906726091) (lf 3473789)) (node (node (lf 11068532857727317475340) (lf 8265060189303468556360) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 140749837828152) (lf 130306155323533) (lf 130306155323533)) (lf 2023607) (lf 963864884029186092)))) (node (node (node (node (lf 1204363) (lf 954870335466537012) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1153002877594271752) (lf 1433647) (lf 1433647)) (node (lf 15034097864) (lf 17181573296) (lf 15034097864) (lf 15034097864)) (lf 208914994790460)) (node (node (lf 918828891447050372) (lf 7822122132363240767512) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65425170161703) (lf 1107982274752593932) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810635) (lf 1153055658313941062) (lf 1810635) (lf 1810635)) (lf 3359023)) (node (node (lf 31337759285257) (lf 7084369465202851627036) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 91265370996768) (lf 4362592311) (lf 4362592311)) (lf 7315693637) (lf 3539291)) (node (node (lf 10847144912192639614982) (lf 8265060175009817395246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1062946280089419812) (lf 57729259970569) (lf 57729259970569)) (lf 7449960495) (lf 918817891968114712))) (node (node (node (lf 4630814725) (lf 1008913531129298998) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 882802293115224072) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 936857586492817464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3219847)) (node (node (lf 1220629) (lf 7895990173451506008088) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 738671705165398036) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 15101304989) (lf 3506491)) (node (node (lf 1286173) (lf 7896125283639350624284) (lf 1286173) (lf 1286173)) (node (lf 140750441873584) (lf 882806686598234144) (lf 140750441873584) (lf 140750441873584)) (lf 7986815079) (lf 3211625)) (node (node (lf 15637815461) (lf 8265042163909842763828) (lf 15637815461) (lf 15637815461)) (node (lf 1044949476249747592) (lf 1062963872275464228) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880243) (lf 819744752848519196))) (node (node (node (lf 4899020807) (lf 1008913531800387648) (lf 4899020807) (lf 4899020807)) (node (lf 31339638579237) (lf 9076680864566774104072) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 936857587298123844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149)) (node (node (lf 99516339626131) (lf 7896071238244798824472) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515673) (lf 114361021661204) (lf 1515673) (lf 1515673)) (lf 141302345474257) (lf 3211591)) (node (node (lf 53330676293661) (lf 7896017206044386557996) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 1044943972181000224) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3211639)) (node (node (lf 90068884478223274941366282) (lf 8265096208204882935862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 891803991590617126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 65428660084791) (lf 1008895937198424092))) (node (node (node (lf 1946263557) (lf 963886879429279828) (lf 1946263557) (lf 1946263557)) (node (lf 134702322573477) (lf 140746615881736) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287234073) (lf 9076843027138708570180) (lf 53332287234073) (lf 53332287234073)) (lf 3522845)) (node (node (lf 7822230218758660702340) (lf 7822194192156302082076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575917) (lf 9076861015148939018260) (lf 4362575917) (lf 4362575917)) (lf 1990887) (lf 3424597)) (node (node (lf 10773348927598900822020) (lf 8265105209906579554348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912794631) (lf 17180590112) (lf 6912794631) (lf 6912794631)) (lf 1941613) (lf 116561319460899)) (node (node (lf 97318390292621) (lf 8265096220299510841420) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1044942877501489220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17249001717) (lf 819750800632234030)))) (node (node (node (node (lf 1597587) (lf 1008905279020367907) (lf 1597587) (lf 1597587)) (node (lf 1360147563759878182) (lf 114358336356360) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 16309199059) (lf 17181311064) (lf 16309199059) (lf 16309199059)) (lf 17249001711)) (node (node (lf 1425546) (lf 6641602569237720039448) (lf 1425546) (lf 1425546)) (node (lf 12416639155) (lf 1153022669072302092) (lf 12416639155) (lf 12416639155)) (node (lf 6510321749) (lf 1108015264664830060) (lf 6510321749) (lf 6510321749)) (lf 3522863)) (node (node (lf 48930482233353) (lf 7896026204447548293148) (lf 48930482233353) (lf 48930482233353)) (node (lf 11806208975238779568160) (lf 1107976775717404704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 6778560549) (lf 3440993)) (node (node (lf 1035927981531652258) (lf 7379517383576880857140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147973) (lf 140749300858916) (lf 128106595147973) (lf 128106595147973)) (lf 16040943791) (lf 963853888912646168))) (node (node (node (lf 13221568645) (lf 918839882200670272) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 1062946278210371592) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1153030368606601272) (lf 134705007206597) (lf 134705007206597)) (lf 3326211)) (node (node (lf 46731190542357) (lf 7379508360984463310872) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 114359141662740) (lf 12953526455) (lf 12953526455)) (lf 1008927826794610844) (lf 3408193)) (node (node (lf 85837127663780156267462668) (lf 6641611587432091074604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 1107986671322202144) (lf 614467) (lf 614467)) (lf 7986798663) (lf 3391851)) (node (node (lf 15637815433) (lf 7896161325630509187124) (lf 15637815433) (lf 15637815433)) (node (lf 876619) (lf 140751448342564) (lf 876619) (lf 876619)) (lf 7852679253) (lf 864776894858919964))) (node (node (node (lf 110511187370117) (lf 963880284506996808) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638464533) (lf 8560181037701221892104) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134471) (lf 9002902928456405270596) (lf 14430134471) (lf 14430134471)) (lf 3457297)) (node (node (lf 99516339658901) (lf 7822338305145354944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 936849887495389204) (lf 516147) (lf 516147)) (lf 17181712592) (lf 3375437)) (node (node (lf 6510092321) (lf 7896026213243641315372) (lf 6510092321) (lf 6510092321)) (node (lf 125908377247941) (lf 1107994367903711264) (lf 125908377247941) (lf 125908377247941)) (lf 15638257865) (lf 3342711)) (node (node (lf 11745452171) (lf 7896107289032050409536) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1153051258119880742) (lf 114912724082829) (lf 114912724082829)) (lf 1684411689229533238) (lf 810742495423397932))) (node (node (node (lf 5167751181) (lf 1008922871206674499) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025301) (lf 8707529812508821061644) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210304249880) (lf 114362497564742) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260709)) (node (node (lf 14429659283) (lf 6715398554930970476572) (lf 14429659283) (lf 14429659283)) (node (lf 4094074909) (lf 828752495148040224) (lf 4094074909) (lf 4094074909)) (lf 1925315) (lf 3424599)) (node (node (lf 15369347237) (lf 8264952088618760306734) (lf 15369347237) (lf 15369347237)) (node (lf 126457260597442) (lf 1108016358136594464) (lf 126457260597442) (lf 126457260597442)) (lf 892973) (lf 702645109250031640)) (node (node (lf 130304007577765) (lf 101158828113947) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 108863463030854) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249001657) (lf 819754091852234787))))))
set_option maxRecDepth 524288 in
private def p26772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe26a0c5e51a1b18ac3114b2f8632353258ec3050b06186a58cc2fb09461304589c15f15f71344341c32507b31c8c39286c487a70f4c24283d88cf7127c23884ca8cd712b42be8ccc8c6f18b431240fb81f6226c0a988d881f705340ac892a81eb03d400880fa8c6b194400686370c6918e62b883c88a97179431142b7846e3432004c7610cd5000600480011abd04161a284610aa60e0a02bc52506c5001e026804f00ae0154050854b020a2c945898227056e14cc003458d8a2605d2003c1ab16ae001c00081a1034e2c0431c8b38856f06ac5ab816d000e00040d3819f167206841538b0116be144c29b82b6820b0d14050804d020a16345938b150d06155c57d8d388b1b0414050805500ae013433d86831a822c742a7858d1ab20e745884683844e08ac58e467b961e2cbc1188d40820b152c050805500ae01340038001020a2c9c58a8227035634e45b282a1034214d459d8b030c73144c15bc55d0e6e1ce431b86390cf61ac40ba82b703ca0c7411e41058142013408286831632089c6a04b199ac62c62341c105068a152c050805500ae01343418d410b1a2c441ce837d0216040c4654d419a72155c694c34515f7042c1c14683820a028402a8057009a089c2c68afa820b0d14050805500ae01340278b0f0aae358c1c18d5916562ca4229839d0a6a2c8c3418d611a522bf4214842d15762cc40558047050203dc6bf81051a8110fe21d843f093535e621483688c671ab435886330c721d5439c85e109c615726b0c009000235826b7c24f05e1359625c83fc9aa7012407b4d4d85f60c92357cd690d5d348e3b187348ccb0014000866505692d6e0f2823c96b302ac0864b1b8e861ac22a5cb1b051e028402b804d009e001c0008b53164a2c4c113816d033e13ac27a85330aa2152c0d08b5b16ae2c0428986830aba353439b86370cf605d40f281eb1af22d6258dc0a100aa015c02683451b022c545878b1b013e003c038858d16220e746ac837d09d6117c1b383e50935163658b8d6316320d142c68b1d0a9e0e0c2308d650a6e2c7a58dcd81009a028458a8b171ac62c64587805500ae08ac58e858d15f7354c1ce8d6f0b4a2c6a2c6cd63163214d41a28d65070613ac27a8553163e348c1e583cd0d062c6c57d81ff0b1935966b18b190a22114c2308d65163d360614780a11a7236041138b269b030a3c69c8557014201346c08d53073a35626c0c28f1a72089c6bfc557068a028402a80570462358c1c18b2f1656114c23085110a6a2ca45998d659a460f2c6b2855c9afb0d0c0b5804b004135ee20e849a9af30f9c2c64665819a19943574d77885211ea6bac39f1a6d35ce29483f106d535be1f384128ea735bc2ae46658eca199231ec63d0ea535c622f849a9adf35a439b4d6d8a5e012c1b34d6b8e321b42694c42f000a00046944d698eca19ea6b3c45308f5359639c8639082a1c1c263847c9ac70e8c69bc5491ab11a0e29a8511000e000469b855d00fe1cf40ba86418c821a0a6b0c5110aba34841a94d2988f634a4382876500fa19940644d5f88f6349c1a94d5d8e861c1a6adc34506f935661a2837e9aaf153c2ab82329a9f0d146a74d5582fa0082116c22d05e1348e29b8d229aa72c8c1138b109aa3067c2a885550c4d353e2ab837e9a9b2d0c69c8b109a9705b40cf4c058b4a30126a4c40f09b1351e25b8cc09a8b0c4c19446e98dd21dd438d4d4381d6036401040d581aa03940104d41964a34e4587432989760ca269fc4b9089134f61a283829a6334c42684d3b868a155c1c14d3982da155c0cf46598eb2196269bc5351a4534d63ba86e88ccf1d0c3334d338eca1b3237dc7750df51bbe337871c8c8f191c37746938ed61a4a698ccc90e39191632286fe9a5f12f4696c30d029134ae36887190d0134a60048001069e11ec693c6cd0eca1c12661c4bd1985349635187610ce1348e00480010a220d442ae8d218d9a1d9439b4d1f8ada162a68ec2391a15346e35187610ed934660ec82329a2f07642c3817f0419345665e87709a2701cc2bb8d049a2303bc1b084509a1f33ac2bf876f0b521d26323874899d70c0c6754d0d86160cba685c2d1065d342604681489a0f05bc0b882f09a0b07641084cdb862e336a681c64d0645340635f866f8ed619ba67fc64d0641198636280a50c9319243304cfd861e076411a817b19f60fbc1064cfb82f60c3c1054cf98d7e1a863b586a099ef0d1c1a4849a99eb0c142588cba99e7106c22d4cf1999616b2677c0b70b7a112a676c57f03e133ae2588ce98afe186a673c2470ed3076418782f08e8b04d4258813a8c9b332435f4643860a15fc2d487450e8e193432186e90ed2186c672c481198d338e18880df028d3386187817b0425337e0ac8153112533760a48145062203da66dc24105393366258861899af14ac1b44cd58cf21b1e3b186848c97192c363469f8c961a7a394c6330e5213a2669c2210e8a1a5e3ba869699a302ac0104ccf883a112a666c5a90c36332e3a38cc98ed61da2663c4850811331627487350ec61ca2661c09119830c4c0a44cbf86320be409a832500f61b1409e8cbd8c9219d265dc13500f604f465cc0a50cde1dac32e4cb789861342194c0e1028d0c9e19482d9064d32d609a84a505f2055c09d4cb380c604ca26ac59d0b55134e26a848109a532c61588317064d) (q (ReplayFast.packedGroup 6 0x11446bc8b91159e38f432a86530d761c6439e875f0d1611845de85371b3a15745c484e30aae39243134df1976628bc09184511af2114c2ac8bab076e0cf429c804f06f237b436d86d5174a1c643b1873b0c9e1574701805b0a162edc7148df09af338fc6bc82c11c3538fe6bc8b91145e069c5c4804d145e2ecc7278bbd159e114429b8d791c7a195435d8e3e9c9f35e41518e4f1c362b3a727cd7917662e4451784510bf6069c5dd8b890a1e14ec5dac04d0aba2ed471e4e4d9a020c7a725c1a7172137b60158ded1abd1996214866504c610fc5dd4e4982da08a40cf828f0bb939162d9849b0166109a6e4c2051b9135e622885591af2071a720c2271b7535e669d8d78888302bc24d443d888210f26bccbb3145e2e8409184510ab22eac1db804f1af22ef47208b891c8a37f66fe805a9af3013c22885390246383c22a86db0daa217c38c87630e76193c381855d1abe016c23d850b174a008c6bc4e419c822e421a9c33b06a5391e0b281969c8b059422885390caa194c35d87190e7a1a2c0ca82171c062edc2ce8bb91c87153470e4e41844e15560b682a70aa938fe39e855d0a1e1c4271ec0270232016a388cbbb0c0a2efa37fc4930dfe1d843884e3b8a1e376a71bc5271b8315b42c44bb59b821952228ce3708a20e1469b8bb487030d1423083809c7312e42254369888a0da23aec04d0a821d7271bcbab08a22ed45d9838f145e06fc5c84e338a3610cc2e346b38eea1acc1744e21823210c423d4e1986220bc270bc4fd0b4537de01d806489c3159c032445189c228bc5da8451068a15241d3837e8ebb36742d785e11bee1a32228c4e1145e2ed470b875c889b113424a84508ebb1d745d54e0d80a238623aecba1176606c45c48e0d0a86014422a82951c1e1b6c38c875d0bc216bc7104e2f959e04545814e1186860da26c8c1211605359e25d8144951b13b42d145df8932118a272c30d028513865da8d67151a0d142a484e11c222e843038bbb0a36177a270ce1717422a347178549068a359c27284e1172238dc0d58b8900b6194c38c868b1b3a065c5de8e350bf20e045dd839f0a362e92546cd91175637f45468b909c530d0c0228e289c5b0894178427d84fa09cc1784a8d9ace13845468e329c33383c7028d9c951b013c02d8e2d00d22a326b3cd671c3138de0268e3383562e226cec1651b39359e5c885650ace15840d58b8902ca01347198bab068a38441c08e351c5e016c32886550ca61d9435d87190d9a1c2c34581970a822ef42fc8bb31ace2eea71ac29508c22ef2719cb91151a06ac5c48543009a01a47168b031bfa047402d4e318d9a10bc3b2870508fd2a3654680a1160538be2a483450056177a716c1650ca61c6434581951c57085c04f4e059c0a1b6a714c3f506cd389e1f983e309350f861f0849a9c4b17942844e2388a60e0a6fbc6bb0ebd1cae3b2872b09d118f631e86d09b2337fc5d94d678a92359c1cf8ba5067600ac6fb4d67868a0e046c88d669c432eec3018bbe9b2310a46c84e1f82ca01346cec5411b3938762b685a29c3704c45ac4e199742385e3048bbe9b2310b42188ba51b222b3a2f1c1e105e1177e5d2839f06fd139e2f184e70bbd38560158df89c2705942a181969c2304745814e0d9c1a2ef2707c33d0a7e11541bc4e0d8bfa2efa705c73b0ab9382610081f705e1381e13f80f69c0b1c643454e038a1a1572700cd870e6937fe08f8b029bfb009c56780ab00562e941a18df100462e44034802102e205bc1788dcf840205046e74dfb82ca14ec2744df98676146c6fbc42d06a5364e1a283a11b2537d62d8852b0a1137ce217835299af0d0c66b4df1805200945464def9bb6013c6f6c73b00b637ae38c86529aff058c6bf437b868a0dea146c18101de0a2614682eb051137a607084bb08951d5e27485db0e561d943ab4de785f60c144a74de595822af408c8b3c9583045c0918ac08eab1cd43b187550bb9378e05580f09bc312cc26c4591802e021c66e458f8b2213b42c74ddf895a01fc58e858303e237763b786958e961a526edc5390ab937662fb8bbe9baf073c1104dd58a5e062a6e9c2a70546070a21ec43d093537462518dca9a1f16746874dcf80d2024a6e6c4b709b1372e2bf8ccc9b9314a41fa85909b8f0ab446c4dc58dc21dac3754dc380fe24e26e0c6bb0e7936fe2948d1e82eb058c01781eb02e936f605580f69b7701a404f4db980d2025a609cd0705e216dc1294c119822304c2d28c0e9b4f08ec1858da69b1f0ba46c787669b6f02cc24d45558aaa067a6dac62f09bd36ce2ce866a9b63027c0ed8069042536be1a184b3096a0daa6d6c2d3066d36ae6d5815f02b61e2a6d5c8531b5305643d346b985d21b2435c46a98ec21aa26bec3430a5e35f406c836a9b4f0b4c19740fb81f636960af815b02aa22426d1c0690129368620f85ba9b3f05bc0ed80209b3b0a540cb4d9b867a01441bc4d998cfe1d463a187509b2f1b1c39a4435886a36563b686f78ec21bda6c9c03f06d1364602483689b1f1dd43594d8d82c634ac0bc4d8b86320c826c4c2fb0c2d0d4619d83509b0f1d8c36a4d8582c605d26c1c06503952a4e0508a929b030c0430b45b38b66126a6bfc25f0a2600cc0bb4d5f8a220e4c2ae46ad856a1a143b186ac813702ac07940998132003c04d46838d06133a6a6c4b906ae) (ReplayFast.packedGroup 6 0x32fe29d81949977073c18d86310d4e0a72200c04d1c790fee1fd849708012ef62a180510d8e38ac0ca4bbb846215446a54bb9899e2ede31d871c97671b3439c4bab849e36825d2c1e10a112e86222836a80d715cc03581e28a8b151470e46d99c1e115436c429f853e04325c8ce3109c52e262a78d3c959f14442ae4ac19a661cdc6af47758a1e15723b5c51b06a51d9601f852506cd1d8e18681468db31b646ae847c8ec312f40a2475d89320fe23adc44519ad1d6670285908e97332467547438c5e0cda3a0c62909bd1cfe25b81448e67155c1bd47318a920dea397ccf71c891cb61c88dee8e4b0c0c65d4723860a377a38cc04b1af91c5e0b68d508e2b0c14676471382a632fa1bfc34306fd1c3e1c68e3a8e1b0a543ae458d868637d20b1c1630b191c2608e8ac08e0f12e4688413b826a04ea382c4bd1a1105e60b1817882ef058c0bb413d826a04f209fc135027d0d3e19d834e86ab0cec1aa46f5855a336a1bcc33d06f106560b28194832705940c946c9846a345a271c39309c519de36486768cc71b24331463f8e4a18fa378c7250e451b9639286f08d771c9437246338d7618ca32ac6bb0ca918e638c86388dc71c6438446db8e321b6a2b5c74b0ad51b863a586e28dbb1d2c36e465f8e96197a351c7610d451ade3b586b68c771dac31d46318ed618c2368c76b0dc119963ba86648d4b1dd435246cd8e861d6a0ebc75903ad195e3b28656801b1d8c006456b8e8215aa35bc73f0ad513a639984e88d6b1cc427446b18e5e13a2347c72d09d1124e38b84928d1b1c4c24946658e1a124a31fc715092518ee387849285d31adc17446318d6a0ba20ebc68f03ad0036318800c8c7318ec00646338c7e00322c8c0511c2514660b58dd482eb14640ba447b868e18e202bc34300ad078e0b781e287930d1c1e4418b82d6062a1b2c34306c90dae1a1836a84a705c412944278692109a228c30719b10d9e1a1836686c70d0c1b143818aa60e021fac3431ad90dfe1f4836686fb0bbc154400180022eac1fa80510b21085620e8462833f03f4010400180022ecc6c8819e800300046a78215033f2e845c8819e842b00040cf8bb308a22e2429d847b0c662e24000834506fa38d42288bb3042a067c0978acf00020d141be80ff06fe13ac27d803f1b260d9c01083c50cc918ce5c48001068a0df471a8453020a2ef46ce868d0d761d7c273447b80ca00fc01d8ba5159e0e0e1c986f4842b2e941c98d228003067c5d98001171206b45d08215025e02ac01d855708f611441d08ba50a220e141a2810507062ef422985370aba18cc39c82b50e8609543838d7701ed08560cf8bb300022e242ab845107422e941c28345159e10bc27186cd0eca1c145db400188a214ec23d819f07422e942888bb3070a348c0828bbd042a00ec05586d10d62114c0008429085a03dc5dd825504fe2e8431982b48d6302ac0cf803b08f611441d08ba50a220e14086855d1ac21ce4214874301ee1ac412a82bb056a2e82368c4510a22065a10ac4510a76067c1d08ba517660e1410a41978a760594329819688f711440cf83a1174a2ecc1c28345051e11ec5c4816d1a7201840828bbd0a6e1bd456780ab0baf0274010447b870a067c5d983a1174a11440828bbd1a460a545d0853b051e14442eb8acf007602ac70d84530aba1ce43a1870708f610a42168cdc8baf04145de8385033e2ecc1d08ba508a2144419d8345085e138c36886cd0e321d94398870508f6114c2eb83831bf6153c2ca8bb8972306ec5c84d2388a214ec0cf812f042b1bd4567420f841e0bb410a4cdd9c0e2eea5dfc49305d22efc38a4bb79c4611ea271c03509c51b562a78d5887eb1b545d98e2f033e114436a810f007602ac691850b0a1e14342888bbb176e2e94222834301e60dac6b983f519b9348e055845117562ecc1c685910daa043c342c5390d0a348c6ed4d798162043233ac67505d22efe39286b6854f02ac1534a2f84aa03da381c6bb0d191b56381819f025e2eac5d98451071a16440cf8703007614e40558b910d0a1d8c39a8d5f1c76380c5d28bbb176e0d0c6e484451ae6337404d468582ca0cf434286d5032e0de41478453021916462c88b88854f0a9c086470397562ecc5178acf0e062ef42ff8bbe8e071c0c2284b03821a1c4600b809e8e070e3422a8e0f0daa1d8c381847b08621c42517cbab0b222e24581845117422ecc1c68e0d177a2b3c6ec8bbb1c76098c21887390e861ac438382b902be11fa385c54d0ada142237ac0351abe348427146539b2e15722c8c19f03522e421f0c4bd0b21067e5178451033e0e645d943698e3a1dac37a419f945e37c45c4804d08a237c45c4853b06d20d146bc8bb3145e067c567845f0e162e941f0873b0e32194c6ff8dfc8e1711446ff8dec833f28bc5d98d79033e114c71e86550d761c2c71087109be3392c0cf44e3867614446f943699af2114c5d98a2f08a215645d583b7067a14e402783790db61b5438c87630e76193c71d8e3d17762b3c6ed8d5f0a162e941a1804906d1067e6bc8b91145e2e846f884e3009a2e240b68557044e042c0cf44e3974237c41a28bb3145e048c2288d7909c6117c2308bbd0a6e37b45d283e10e761c643298dfc87c30124228855d1c06142c2878bb7177611141b58d7307c11cf60b681c689c72e846f88bb3145e))) (q (q (ReplayFast.packedGroup 6 0x3abe2f684629d4314a401f83ab1d4139ee0608e7a9d5b0f6465b4e91808e3a42567cdeb0e762b3a755c0491bc50a0614080f89d530d0c1a283b49d4f14a47504ea58a6e1572751c18704153a861f383669d3f048c02d43a18c8213a20bac1750d0237ac53c439f87420e7c0e24e9d862e0a641918e9b8d521b0274cc57109353a5e25d8071093534462528cec81df03bc6884e9582120082749c41d08913a46140852c9d1f0d0c1a383f69d1b12841ea4e8b894a05541814e89880a191c3804e87894a055418186ef099d3a162618e83894a055418186ef09a13a06331872683e702340a541ef83e60b6c0f74303860601ec09e4e7f82aa1ef273ec41707f539ee25485c50c3a365420d8469086d39e606f82889cef13f42e9452d8a5a062a73ac5ed0c4539ce0708d669ca70c447294b1d894234a458e4e718836199231fc63f0c3539be07084489cdb18a43124ce3896e338a735c62d058d39a634b821a9ccf01cc0a14e65839e1c8a731c5c504d9398671a84df1cbf12d420946919c7a088434b86909cbb0b5431783329c8b0b547224e5b84720cba72cc4b71caf18b426d42c786120b1c199473387021ccc1544e2f9c5e1db272ac5930cd5394e06f8142993f088464f84089b2302dc6c84081860602042e286770ee638ea728c4ad0c35393e1848332827f345409f4e4b8c560cda724c2ed05d60664119861f0551391618683329c7f1a5c1104e3d839e07c271dc583095a187271ac62909b538c62568b1c8dcf192c37343d5877a0f52717c6f7086d38ae31c86b48e870b543a14e298602171430c4e2382e638862bb82129c2f193430c463f8c7e1dc2709c3211c1b193430d4e0b8afa185a703c61b1c0b1aec1e74dff8b8a33626fec24119b30c0466c86189bf71d9c69a84089beb12dc0a346f98cee1be26f9ccf10c2937c62aa81c89bbf05ec1424dcf8e9216aa6c9c30b046e0cd26c8c5bd050d35f61de840898f713bc63d4d7785aa0cda694c7710de2132a68dc55306f533b605e813a99b3346c1364caf85de0832656c0ed028d32ae3178ca4992b32541e8408185fa129c04080c5027d329625984da993f1a7c37946698cd2049264ac6e10ce51aee35d87708cd319bc3344c7b89fa1622628c4b702910e9e1d38730984b150c0ca4ab39a5234e2064c0ad04a5008e01180c91565008e66c802297bb042c5dd4a79800e016a064c0c91b2229e25e2c6310d3208823b5c4330ed52dee20486470d192bde29d855c945f14ec6af471989ee385a345c51f145d16d62da82528a5f14bc025836a86ff15cc0f14023819229e46ef8ced1956032453c802307323292011cc25019229e4011804d1c822f72011cd9319da32ac0118bc50a260dfc6568535019229e402d85579bd6382a011c68b15ee010c0b5837f004632541a28ced1956032453c8069004235f438c805b0c9e1b1c08485568e33032453c804d17ba042469d468b80461a2c64a4557813e34f410b855716f51a2e021834502d601a401080ad013e30946e78e2c86ff008c64a80c914f200ac63d8029178a14bc64f839d06fd008e38c8023008a010c0208c7b178a2bdc0648a79009e1a2c6f58d7700b51a2e6768cab195e3094288868b0d0235c40b18c5103ca0cb411e81a7042e2dee65f8bdc8e33032453c8069193e2dec014802b004e2f1463d8af707d21c646d14b7b96f601a465280c914f2013c08f805b0c9e027c5de8bdd044e3092676cced184937be29283a906fd1d6e024875a86ff01141bf4ded87aa1b843464d738a4a35ca6eac2611ba933b60648a7919da377e6c88ab29bb3147c1a84dd58a3a05da6e4c3c30ae936760bb86af8d5e0ad26c9c0c914f2329408f8b7a99db06f46288d93195a06ac5ee853d019229e402681b7178a33b40ca82171b7533b60648a7900521a2c6f5805b070a33b469b8c9499db032453c8ced0716011463d4d93819229e408e8b7a9b2302845bd4d7d819229e46bbc119194935ce1cf836699db032453c8385071633b26b8c03504be05da271c4e30e6d35b61878d049aa300dc28f8d5104be1b4c3208176819303246124d51885e0d4a688c5d1089933b664f8c7b0a4a0dfa66ec53b0d0b35fc289875289c735a40bb40c9837e32ac2718c7b01920e4c65240c98d0a138c63d81b5178a06fc6558d11156600bc28981bb18a2032401d8c9f15ee35fc3408d6b06a21b3e1e584128d0b138c63d838500c20322271c1b5178a06fc655851309c606a45ee86cf070a018c1d08c9519da014439a8bbd002e1a12367c03f00ca1b3c0978af68d9f06ec62881bf195632940da8bc509c635fc6b4873719da0e3464f8c950826356c1f283db1ae1032606481bf195503260648ca489c714ec0d48bdc819335446888ab30062337408780a91ada2bdc271842f0d9e199c064813916f535b60978cdd80ca06fc0d48cab17ba354429d801719da1cd45de8cdd1929354664f81a9037606d45e2851317ba31446a883a500c632546b0c0510d093546289853b00ca04bc57b87531afd34466888c9e9a47037c1888d17897a051a688c06903522f7429d8d11070a33741d58c9518f62ef439a8ace9a2300e429d806508260fa46528c7b025e0e0c57b4d098456027a676c1b5178a144c2ae4cdd874a327a66cccd91849336e33c817699b308ac6dd4a2f806e0d4c0bb8429145d) (ReplayFast.packedGroup 6 0x3b4a7b9c1890ac6173c7824f7185f61f6c2588ccc9ecf167c2d08f3b0c3e3d9a7b7c49d19993d9e2c98f671ede158c7b54f6f9ed63db62e7860e9ed70c3c3b48d07049614227b4c4a913ed3d9e17d866b10e93d9616683589ec70c142588f091a2a186a1eac6e107a93d8625e814a9ebf039c78047058e0a051c1f080d700413d767a2803f1a7a0eda324c6490d893d6e4fb8e3112e9078e1e183c503c53d660a38f5902912e966838ba505e13d5618c8f549eb3010404b4f579a020c9a7aac317130d3d4e284801b013d3d4612582f09dfb3bf41454f4f85e2341c0ee85089e730c3c79c4f4d8c4617b45814f4b802e04327a4c57d16f93d1e25e814907de2c9a7a2cd3d07613d0e2be8b669e83105460b4f3f847a2cd279ec623088a189279dc41516d93ce61068f3784e20bc279ac57f165933a62548ce89e5f03b40a54f2d864e1afc795ccc91e4b0bec7284ef99ca2238a305c5a10a110d6630583589dcf12ec77344838b2616aa1acc9b106b2120c4bf857713622cbc36187491e49157e03f83d4890715dc17d8f2d137a157c4ac8cf5122a3be42ea85ed0bde270c4d38317064a1af435f86c10df63324004861b0c2e120424184a90b7a27041ab844d016e038446382b108ba04941b680530ace0ed277cc55f0aee0bec7958ef90a42162c2cf86268abf3cb44de857705f6208441285850b0e3894795861b0c2e3be424e84a90b7a157c4e0850906ae107c2234f2b8ede1d2478f4ef98c2e16f43074c6d8b063be21acc9b105f63cac4bf8b2f0d7e332472889bd06b2256479a8cf512290d664d882fb1e5625fc59786bf199239444de866f104220946618915096204ec22885bd0ace184c307861f18da0d6471281dd1b9131b62de80b7089a270421984310b3a31b2795c9b105f63cb44de8f2f12b215fc67a89151e563cd625e89590afe26c417d8821104a186c30b84a90b7a27041ab844d088e12641ff80871a853cbe79689bd05f63cbc35f8cc905f63cb44de8f2f0d861d2435f866f03b23c74410882519862454258813b08a2186c05b85bd0c1a3ccc2fe8e250c3e0d6422689c1086610c463485a518d93cce30785591e3616aa306c6130c1a158c7124f318b7a3c02797c821104a0c9418b89a70bde188c11a8e491a0a041c04e808f00413cb617d857d1ca23cae3b787730e92192c1928317134e17bc78f4f29862e340a793c451016e16f42264f2399aa391a305c2ab13620c9c36187490c1615dc7914f258b3a16a2791cf1f0bfe1894781c5930b51182e4d882ab064e1b0c3a4860b0bfe3c0c4ac8f218afe3c7e2d48f1b8b26189a781c2d713623c6c4bf83190c1617fc30282fb05560c9c35f8cc91ca226f433786bd0d2e231c31385931e3e24542588ee302763c0c4e04f1f8626024411081cd0c4206cc10945dd8bba1b343584f1b8c1618242ff8605070a208c40f8235165a2cc45958b330af615e429b8ef30b5e3312310c31301220842305c60b1dfe2562305c60b12fe26c415583270d7a3c5c4d383170d4a1a5c31286230b26175414e82e50441182e4d882ab064e1af417d86bf199239444de86c30e9219bc31081d91e3a3c6c30546218ab218042d585930c413c6e4108825093a12f425c86230c3224544e08e25027610cc218835918e5182e0ec8f1d104220946618915026a12c409e813b08a201cc05b85bd0c1617b471289c306b2131478d4f1d8b3e372278dc44d07fe27041dd8e709e3308d459a4f178bde188a78ac2fb1c621c8c3b982e11e27192c1924f1185560c9a656c31119593c3e2be8cf11ca13c3618780ed0122052a728c57d1ca13c2e0c181ca9e1312c41814f078b260872782c3590a613c0e05b8f0186ae113277fc57f16f93bf6177821284eb09d41094efb8ace184a2f8c57f184d17a62f485f10a113be603f81f09def1a5c35e4ef58622051a74fc04d1d3d05d6017817497230e4c5c843e1801e0f8276dc4bb1db533ce2608cf29de7143c7524ebf8a3a3afa73dc3011cf53bc620e8e6e9a2305446884ced85fe33b253cc02514f1377e1878dde88030e64200429f81620a7a0ebc16703ad3bb611a8eec9d9f0c1c7674dd9806e3762612c051184938a62548e289c2b0e5470a476b806a1daa71dc3051c7532b625d8cac9b0333fc6c04eef861a0ca25d0c52b17411d961d687648a33012c28c470b8c4a1c2c3114eed8b42066c68c4eeb82961d6c73e4ee989421342773c147029201a46a14ee581d6052a6c8c307096219bc664813b1b221142771c4a9017e0c1c09d4ee185ee0c7a76fcb3515fa2c8c2fb86030a3e1a2c5998b2b1dbb1cdc7524ecb895e3b2a76dc0ed0ba2112a768c2491da13b6626084a5099d3b5e0ae846d09a533ce2328cf29dab0bbc1758ed382f60832768c069004132be18782cd02f632bc6ef4ecf896204f2766cdc91c493b2e03e813c9c4b17ac7124ec985ba1a32763c4c508363a2674484589d8b00a4289872c997f013465f468b9a6635a43454ba180922e82761c0370a3e0d4a760c0ab025e043275fc26702ed3af61f3858e9a57147c01b8d2a9d7700dc28f8d849a570d446958d849d4f0ea47534d718a3e35c275cc51106a13ade1ce8eb49a6334c430d4eb587ce0fd2719c54f0b45081610283ef013118f631e8e32888b15342d14281888a0a02759c4b1060e186a758c6950d85)) (q (ReplayFast.packedGroup 6 0x39c1444f6b8b42167c7b541838b9e060c1444fb5831a164c11149ff93fe18c21f6c3ed1d953ece03d8a809f6306041414faf83020a227d6ccf70bad35b60ea8597044115562c985d50c4d0a36167828d1ada037c065c0cb00ba04ca146c1010aaa0bec7d680cf062e0c9435f866f19923c242bf87db0fae186c30b84a90b7a24ec07e828d0bad3eb66b6855505f61fd43f8896111f60c5c25883250d7e19bc664813b08a202dc2de828903023eae07e85d6819f33d449040cb9a4636e47294003819e000c0654fa9892a12641ff4fa782e23dc27d1ce53010a022c7c080209adb0954057830f1ada037c7b084191f462c9a7d2c0730c363dde68a8ece9adb15546b68101062e076418782fb1066248441b84b11eee1da42c985a10b3e092c66685090aee0624115820c9adb0bec19286bf199215547d18d6d1ca224e467e8b269adb332433784b11d9e186c03985771ad93e8e11a85549f433324337874508a202dc2de8f7a9f3f0c3c0c485cf0509192632480a68aab155411e82551f3b02bc7b64f9b929633d44834ecd9d9a189a7ccc57f039e07b27b6c417164d155608085549ec302447b04f3b9eaa0bec79d83248aab15545dd85931eaa0bec19286c30cbe1d2405385ab00a615647b64f9786de2d4a79dc6bf19920bec79d8f7a8aab189c31285550bfa17dc2f6817b038e3b041444ef78632088c77b8b2e9f270c3c1788283030e367a7c8c1890b9e0a227b2c94b1e12241a79fcf3f12c13d8e1b784049bd310746f443f38962186a1acc0af06b23d941f9896b1f26164c2bf83051ec619ac7c84f939f26189a7caccc90c353e4e1f9896b0afe18942fb8f6312560c4406f8d231cf2050c0218db89f2324ac69189e69f1f15642d54f8184921da27b7c4b1060e3d9c09d43f38202214c42b8f6f0ed2092c7bb85a10b3e14243b585a110a6215c3b4824b0b3e142430f83f29eef1da412486250c4e17dc2eb8f75830e038c1444f6f9eea2eec2b38f6e9eeb189431385fd0aaa3dbe0318f6d82f6071a35dce310d7609da0f9c0e903e53d9e68a84509eb736ec7294f3f9e122482782c9211d96275276fc08b004139a610c86b29be30c6459781cf1cd21af2546c2f10eab01bc04f455f81ae03a401043d580fa0f521f6cd01064909de25685830abd02be0578f6506b209dc31286270bfa2a3411e83ed00c637c21f6c625151a08f431385ed0bfa17bc17d8f55064a1afc66485551ece070c0c183ed0eaa33dc71283c31f190fb617d8e510b1e0fb44b8857f17d13aa624d8e19878a027a546c6270bee05ec54682889c2f15540e34ce5897233da546c5ef0bfa17b42aa8ec1038d0fae2bb85870b0a0faa306ccc307d909de05782770a9713ac546427786b23d9405782770c3e152c306856705f63d5419286bf19923dbc307475585f6127430d857f1ee62c82306c23d070a0a3c12382a902da15442b3860d0ea91ff617d87fd0ee6192c597894b1e2a265a3aacb3116662cac2d785370eaa3bca3fece5112e233a47ad460d85f6172c7b787730c962cbc4a587fd19ea142448385731c31152e30f854b0ace0bec2c98f55064a1af469a86bf1992183c2de8ce50c31152e1878247055205ec6ef85670506172c3068ea9035204bc2a5460d8aa205b42bac5090adb0774178454b8156159c1c281cb00c20bc46cf83431dbd13d60e682f084ef3e0413b43f38b9e18321f8c5871e090fb617d8ef90562275213bcf3f0ace188c2a586130bda15341878d0705f616f42e882770a121ff467b8b2f093a385a13bc30f0ada07742b882f11eea092413b84270426126c1f983ed1e8902be7b683591eca02bc31343eb8c36389424e8cf6815f18942f785eb0bfa17dc7bc84f507e2060c057828887bb0bbc1768284815f13cc2788d3d0aea163c2948f45076a0f741f58061093602bc2eb457583063c1420a8ec1076d0fc631284f51ece17ac2fe8f7907e2018c75485750b1e34f42b7c3b707ce0ed21f8c5ef1ef20fc400f810c87e317bc2f585fd1ef238942ba858f0ade0fc22bace2503c217ac2fe85f71ef237242ba8f750932125c7bb80db08950fc67c683eb07e23d127c6cdb702193dbe2de85d11edd3e2e03181c69f0b092c2dd4f6f8c2e18642bf84a912e93db61ac8f651ede187c7c2876b8ac63db231ec63d0ed53e1e01381170e593e161ac8f651ede187c2cf85a109ea3e147c38f898ace183a7c3c2fb0b7a172c7c3857f0c2e3d9c3b985090c9620dc18b83249f0f1fc43fa85089f0b187c1238f8383320aa27b7c54b0b3e16842c984f51ede3e062b18f7f8b9e184a7b9c961056222aa7b7c2fb1ece14243fa8cf70afe3dba7b3c7f11a0e33d418887d69da715fc4b844f59ece13d418786251da6161c2c28f790c4e341c2fe85eb1c4a0d0c67b83eb1e893b4e7b98ed30c493cee2de85d10c321144254893a9da7076478e8f79061e189c68385fd0bd638941a18cfd1e8913d67b38ed309ea13ac29485211ef210547a244f59ece3b4c2c484f50ade3cea7bec4ad096224e279dcf3b1ef2189c2fb85fd082a3d147ba843d1ef705ec1444f798bda189a769c2351da53dde31385fd0bd617b47128575078e10547ae80209eeb10547a28f5d06d53dc612480209ecf164c2d0859f1ece3dd42bb85871ed633dc25e8f709eeb08ac7694dcf9b9e1b0a769c1d9061e) (ReplayFast.packedGroup 6 0x3d1e25c8357088d370e083802080870104021828886630b341984d7b897235ea3fec7fd11f601f44b8437f80de0dfa3fec07b1b8507ce25e831103e503a618880e91f611c8e7b9896a8be30bdc19243318be204b47a383310622341c6568fbd039e1c8c7d287050ffa279a7dec12d12d60a34096825512d622ac0578b2f12da1b0c02c8ede9f6b00240944705995a0c4425e8d230e093d1e1988311025a252c2bf8cad0be208f44c78b2d1e8e1ff22f8c62b0be121c6438887500413e9667b84bd10e93ce62e884bb1e7117c67d2812d1f6a0a3411e86250c4615342f88bef1e2e3dca7dac12d1f4a1894311854d047a25ac2f8ce1d0be13ebe12382f09f4b0cc418883329e7303b46674d4b9a96070a0f1c1e305e137c601d80f2866304b419888fb120e3ce4495828d047a2c847df8df1031a33827c9c565038d1c4e0718fae86630cc47d284b10e260cc418e828d025a08f45908fa506320be47b983250d7a1a5c2f78ce11f6a189a198c12d0662123a715c191031e38aa198c331195f18ac78b433199ea3e4c657862b060e04b44558309066239d438b89771f720a2405b87450ce200247de812700a601640e3856712d93ef62378efb12d93ee60db86129f4b04b47cd4f93825a33ec247ccf512d5116e2628d350df61024247845a99f718ac1634caf9e7232bc4958907063204b47dc88fb0b7a15fc192864d0c2d32be79c85bd025a32bc67d8f9312d53e8632683249f270be418c83251f0b19342284f6b8b3a190a7b3c4b907ed3d961828e3b1bba31b279cc3091f2518d631a805a9dab19cc34a871499f73d9c78440cf819e2582657c9071ece3d9233ac1350ce9179e7aa83248b630b346ef44238956108a2bac4ab05f2108e05f813a87d7105459343dd860e3b2a15bc3070e89092e21185e70b963e12096c24b07ba04b41188c1c825b0adc096824b0b62214c42b87690aea0fac49543dd849607642d88d1907ba04b415b885310ae0c3c7b58f811e72062429085d7041600e40e24c1d8c4a17fc31343dd849607642d88d19025a0adc4298857061e02747b58f810312175c106820b0082149c1ee45b1846a092a15bc2c9056e092e166824a8aeb0bbc1248c1c8a470c3c074808b02850fae0bd830f060e0fac6ef82830b7a02dc2288d150e890fae258830705de3b5467d85771f490f761878289050e061c7b8424b825a092c1ee830f025a0cbc429885707d50f7638b830f065e214c42b817b03860f744e482470552377c2a385b10a4615d21f7c03900c90f760bd81c30ace2c845878b27052a106459985f9195e0f741f78cfa84970b341254f0d89763c327c9c62b066519a618386690e893da670e8db09da30c3c0c380e90505092e125812d0476214c42b83eb0e2d338612386638bde0aa2125c12d0476214c42b83eb025a08ec42b817b061e3f0c3318f5b1da224ac1778eeb0cba1d1c05380a500a601cc0e38ce10ab2092a331c12d047605ec18788d91ed23ef431385931f26198a7cfc567038d198e09680a70cba198c775874f125616a4661857d13cd3e4e0298059038e159c4f04f698c4617b477cc17b061e09c2775c3071f413b7e32f80a69da30c3c1788f9301c6367a6c1c0110219307667d80851dbd306e60e8c190b4a306a430c3850ab90fae1238ddf061e3e7c2e583ea8c1b00ec14443eb8ada14242f4819d055104b618e812c832710c430c412d859a0a3412a80af025a07640c9830f02f608d41068cfb0122022c6c185210b1213fc2808ed10ed1092e2bb85ac825b064c187828d04aa02bc0bd812d048e0aec6ef8283016e03b417d824b0eda1dcc004864b165e22e44c9899900b211d4093424b8b7a186430b849d095a12a42bb89f701223baa096c28d05f6064c7aa812d064a1afc6648e510c1904b609682cd164104b61668f5505f60c7c36080090d7e332435e86a502f60a3412a80af03260c3c77c8f69025a014c02c886110ca39444f7871705e202440e3824b19c215942b085850a1104b60bd8f691df20fac0964f69861e07dc0fc83dd1e5e16f430c8e51093a12a477589f687d70c3c68383eb05e104b618789cf1ca227547b084bd1e1a02dc09689d687d705ec1f581bf1496180c14480b702490fae11f83eb1f92183c2de85d10c3239447b44fc98baa0a721f5c30f1ec2024413c8ce107d6183a77ccef9012212f478688e70952186c30c85770b7a0f74670412d88ea04b27e2c08b04153cbe25d8f2e9e770c5c158832284371a9434b821b05ca0a62138cfc30219064e79d819304e20af47e2427183ca095459a87690c1217fc302827304e22cac5948b3316622aec57e850f086216bc01981791f8f36642e34fc59e763e04146810d09cf08ac7bc41939e76339c79d8f81051a085c08684531ef217b45ee822b16662c3c590829509ce15043af870303253cee166817b051a0c3c6838fc31e76091c2f782f11f3e377c1418627055207742e885cb0aa2142400a80f29e770c3c0bd828d1f863d547e0810d0bda3cea7e1c24901560a0a79dcf3b0c4d3f06193832505f23efa79dc28d0d7e3cec7df82f91f413efe44d82b112413cee36080090d7e0a3412a82fb015e3e8436a8f3b113624cc59c80b702520e3c0924fbd8bda17dc086824905093eee17d86188beb17d431343039d960c0c4b84fb985f20bdc47d4fb78ba2)))) (q (q (ReplayFast.packedGroup 6 0xe848128ced200e3ed412088b91fe612e418d86bd0d7e1acc66481cd1daa35e417843a185fe19b4338866f0cee1a5c35186bf0ee63fcc82283f308a219d405e8cb10482170c2e0866904d2263c42888550052087c2bc8d8503220e827f7c2ff026a17542f6810d01620bc42b68e09039a07e48248fee83ef4024067862305fe04d40839043039a07e40ee81f71fde19bc65e86bf208a09041748317208d3fbe80f82ff026a3b2c3a280b71fde3d5419286bd0d7e1acc6649004a09319b43378cbd0d4a1afc82282410dea0ba4823c31b131d41164c38b2f1391410e31185e505e202c41294ab7a012041c55b897f13620c1c18c80af064a26dc361865f0202410611388c6956f040425880cf201217bc313859305820a3c08387a506061afc7f98fdb056633b44f386770ee62ada7f9c8b9165e236255bc2ff07e611442bb857b04c6098455b809f1b62003c0da81a1036e378c5088ab9158629f400381971fe62afa55bc1fd011e378c55b47a589620bfc59f904119da22e446c87a50f520c645978ef70d7a1afc2a08697199235b41f984510af617762e085dca0830bfc336866f0cee1a5c35f8773064e0fcc228898f10a221542bd85790b82087c2a085dca07f0d5c20b503d855e0a7281dc221193e1a642468630a07312e424d83e3089d40de2bb820e99cb33944404fdb860e3f6a81ac2f1041609340be80f09cc7023c1054d2585fe3f9c6928e629b8f19d46e35033849e0aa22ddc23503323462212c4250b753a761208e9ca063245403e89bca05f3b3c48a502d85ae0702270c4e103813a761568e9c833707640cd82310a1216146e4502b802e004404a50298416402c0e050278776126a66cc5c50952030466c500785fe3b2c80388e29f6b0bfc7da8744a04b0bfc80388ce87db0be41f64ed58e8a114405b8ed4a047030449d50218602394280fcfe71a2a38a280ec107125626c44f3901b85fe3f6a80cccb91d95405e1598e4d19d940560be901380ba072a808c91512560acc44d500f82d605b40e146ab85ca08fc355500d82fa023c107500b80720252804cda7019d401e05e8744a00b096c228500386160cd2800c5770b51198633083269fff0b041544ffd855a2c827f9c385082d14b60e1852d03913f8611586249fa70b5c5904fb98b3a10227dac0bd018a239a770c56703913b562de8cce960f3ed4338473392c20ab44b54675855e0acc4e44303860e3fca067c675060624ac47d857f0e660c0458380cf04820ab47eb83170d7a1b0c35287490b52164c7e48626960f0c0c39982c10bde189c080892b11360acc590848f845608f2181c733160e3b5418384b1026a041c18a848f019e0c5c19382410d7a1afc6ff86b30cde332477081cd0e8a0c0c22884b905e202dc2de844b1f37108420f82529dab123c15680ce961b0bc41bfc22f06fd2c1e080848f0e663f8433786bf064e0acc7e94675995e19d2296c03d0a591aae15486a7831a087233ac2d31ff619d4315896112960c6c083895911f63b5419b86250c46175435386ab0cee1dcc22885bd04c23ee458646ab85fe1d1405b825f196604cc4b686d5036a06fc5808b05071a2c1a353c31b020e256412082ff053a1a9c355866f0cbe1d1405b81331e7f014c0534ed5820e256412088fb11563f84157866d0d4a3f2431146758e6618ac1828ffb05a63b541208675120e073c18d857f0c4a164c11086990d26332431889ff1f32121c130861c8ceb090433a8f9a9dab261c4908f3f039e01ec76a4ffb8472392e1698e4a9ff308e419b4ff78172030c31943d587aa1dba7fac24f0b923682111c0bd0cd1087e11182e1043d35367e784991a993fce3378cc90e8a098c2284ff18bfa17dc712853186be14c27f7c85710a6279c4f58e2506be17340964e63818a398a7f6c5cd0b920a327f0c4b11fc13fae13384509fd317343094fdd817a33b433686710cee1acc3518773039a3f727f3c2ff0956031409d4ee192ea27ac7708f089fcb37240564e238602185c711826a9fc7183c2c98f8e815b1794712825306be02b42264dff896203146ff4d13860e12c43378cc91a253f866768f0911553f7e01d80f09fbb09a430d81730aee08327edc3dd1a2a3942689cecf1a26186a7dfc25b00e615dc35981cd04213e5e07e82528ceb073c1828f09063619d2399c107122a33d44ac47238b9a1422305c019002602521acc3490686111a198c2f703d90a362cf860a8493360c04b41f185ee07c2083c2cd020d089e02c80a6825b12e41ff8499089d041e19882551fb6092408380af082e2c9c1138ce0820f04b41248331020e3f6c123885710a61c8c07485d6825b0924123810b1fb604b412a896b12ee02bc20b87331f2e25b2124cfdb06620a341ac8fbf06223f74112822b05e23de4124810c9f7f0d647ed828d04aa1c8c05784171f7e2cea391ccf512550d667ed828d025a09544b58723015e105c59d428d84aa040c146835913da278420b8d5b1f2d3f767ed8b2106221aec7ee8d071fbe0ac441b870513a93f7e3d5870511c53f7642b88530e0a279a72dc3091cb53f6e1848e5b06613f66247892a9dc334047704fbf99ea3efa7ebc317063d3f5623789ec9fa722ac67a889a9fa310747e7c3571a7d3f3635d89e69f97105c1b78bfc9f8718942fb86269f7b149c2c54fb182de05b41194f73883a) (q (ReplayFast.packedGroup 6 0x2ccc5938b31161e15e42bd8541082e170414a875706ae2c842298e1b0899082642b8853040627244d882350c4e30747bc8d19041223641538dc7017a2af2104c2d7046a189c2fe809d202a067a101c235033216ec2f782c11ffe392412786c9051908060678f19015907e671c849903b902b60fc80cf201202b41048107122a241c4958b2f0d7e3324714893b0d7a1a5c18c87d90faa0bcc72889391ada0804101871712422c3c156867503222c847e986090c0a226c5958b291662170c2e087290eae1cd42378ea4840704041609011164108061008203013e086603881dc8413188c2ea892b120e0c64083891505e63c5c33a892083f3033c05682f32012041c0fc897f136202bc59789b70d7e1b0c3378cc90cbe1d2476583f3137a15dc05382e900a6040438b8821104a0bb416b851483f3086408081f9019e02b4179900905ae08247aa83250d7e19bc6648303164207ec1d0caff043b3fac3a2420985ae040438b885710a627247ed89e7043a3f4c1048b0f052a2cca10ed01f13d63f6c4f3898f0202272418d824110a6215c42a885105ae1c5c09a82ed05e607ec101821d0c4e164c3388bc51d9e1d140e98077016e19cc099876f0437197c79f4219815a0bac80485dd019e0bcc80481e504323d547e086bf0cde33248128ecf1d3a01d403b816509621d141f98451202e02e42bd85790b8222e43d48e2a843304d44c789c911b212c4120831b1b8e33b433683a10d66086410d45dd851e17bc16086270552164c0c685dd0f4a3bdc15988b88bbb263c10f87a506061a6228ac515039207ec0e345158ab215942d585931d99090e181865c84130bb430f85eb0bfa352c0bf82091d99087630f8dc91fe107e659a80ad0c4a164c1799009020e07e44bf89b1063202bc19289b70d7e1b0c664865f0e9216ac22882e90ab216f416b861283f302b41799009043a07e480e421d8c46175478b8f550cea41147a686bf05ae0c0c5a041f9815a033c10182012012041c78b8f4d0c46179431280fd013e111400783c509da07744f585d301f217140628ac683bb12e41ff903f07f902b680481dd015a24ac4838107122a0bd418c83250d7e33240fc8e51127107e608389151256241c17a8319064a1afc6648e2912761af434b81f920222c8460e82c10bb907e6083891512560b5c0808ffd124107762f382f9015a033c08381dd03f208747ed8996843b0c6417c86ab064907762f380ad019e08740838677134e25fc18c8d0705f204d419286bd0d7e1a5c3378cc9205e11441f9807300ea01dc28a85770422083c0e681dd02fe1acc12282431046207c4128e250af2189c7158f068cef041c4bf8319020e209468382f9064a1afc3378cc9205e0fcc03985770422083c0ed817d1b8508762f382f9015a033c33b8f55043a261c15686ab1fad08762f38677015a0be47aa83250d7e19bc35e810706063f4c10e46ab8d7e332433786bd026a3b3c3a284511f7e0fca10ec6970e2e04d48128fb5161e0904734821c8cef179c0568677020222e4159825a8cef0be418c83250d7e0404181810b16420a7c5464669817a03c455d45e7a01202b40678107136219a44e4898f06361c5c33b86ab13fe0aac181865d0e8e3cfc0e485fd0c06189c2c985e693ff041c4d8898f13920c6c7e986ab8962272412082ff026a371c7ee88d88cef19a43128593131e272418d81071362090417f8135178a07348214669820e26c44c782c10bde096c31383030b261a6410f818d02020df446c8dbb017a40d455d425b85822c820fcd031203226f20fbc5ef0c4d02b60679009020e07dc3ed8915120e24ac17d8319064a1af435f86970d4a33247148e51127624e40fc892104b602b431385dd8b26087625c8221039a0bc47cd8ea883f3041c16085ef0202241c49582fb06320c9435e86970c4e164c355828f0d7e332435089150fb21f548088b3f13fe07340ea8ef70a8236ec71185c30bb907de0679009020e2adc38b81f712fe26c44d38307063602bc7ed8325136e26f435f86c30cde332432f8749205e1d141f9845100ea01dc2de81f9043a189c2c985ab0ab20ba416b860e85d3041c820421d8af215ec4d38823103e209430f80ad0bfa270405d84310b7e38ac5ec85a517b507e618381071362269c4bf831b064a1afc66483f30af215ec35e86971046207c09a86250b26410c0e686b3043a09141218e2a815b341c2fb80ad05e215b40fc81f51fe102b625c8f9b015a0f0c24d425b8c46175437a41f7819e402455b82ff026a041c0fb866905ae0ba431385930ce23b3c3a2807300ea01dc33b8f55064a1af435f8cc907e611442bb85bd04b61acc0e68213036e183a33bc6270b260b5c17f8717026a263c428885513920c6c12086730ece1dbc3598749039a179c17887110b6919ce05c82ff07e611442bd85790b7a170413182671c56183c0db8b868ce319cc33b87490ee611442de85e785ae3e3c30742e9a03e0bfc08385d50c3e17dc1748ecb0e8a02dc33885e71eaa0bfc33ac3250d7a1a9437a45e79a0e215c4f585e713cd19c66838107106e275c78285e7889a38e41af8f9b0ada3892174d01f05fe19bc33b8cbd0d7e1dcc82283f3048215dc17485e7131d0ba609a8d07020e2cbc18d885713d60ba47ed81cd13ce3f94178466989620bfc09a9009019e07947f786270b26) (ReplayFast.packedGroup 6 0x11cc4684ea988ee11c446a4e4985f239224f8c46d08ee11cc4f84e779c9e217c232885a9cd30bec7ca4e63859e3eda727c46b08e221ea724ce4d0279388e38e84d08f1f1e3c1b24e098d7e0c82672cc1314a233945374dc98932125c2254dc789a636b61ec83269a9705ac6a545c982be1722021c0431b4536861888f2e9b0b0f3442c4d7980b204aa1cbc39718c935de2af814698d30be409e4c13982631a41c58c849a9705bc1064d1998262944672c38914b9304e1c8839718b12f6e2928e1097b32f6446a846d13d12f66239846511ad128625284a1093e24d23c7c04b0f1d28ee51d8b26970f0c447d38287050a05ac2af4aff897a0fda39ec16b0e792a4e0b58a9295df057c0aa892295570e043134a9b861e3d3a549c16d038129ae63f8c9907222992523c52906c517ce2f9903284f709ec79b4a098982133a3c7c30f008a012477e474586221cce6838f7105e11c8e32683268d570bec7d08fba8d231bc4269439b88ee01641cd46758c920c9a22bc4c108ad177618289428b93056c3c745278b921c8a1f9c0f515750a9e183866f19923b3c1f98073206d04fe09f82a6854b149c73b8588845f12ec778417f89760522056c0ad0c4a164c0bf82a70bba3c5c5dd82a50cea05fc15282d717de02b431282a71e2e2eec3118291045e0c4c35585651a3e1ccc61342a582fe02b478b82a483070b340c142a59cea04340558f41097a05141528f8c8ceb394c188869100d2341c0cf422f8c4a0bc4117875487bf05f47e242a587be305a0bfc17f0c4a164c05682a502021a6c7f08717062619d42ee8744906f022c06e81428bbb3e942ee88568e8b3f8431286230e8a291c14842a5815a0a9433a86a99e2e39d40864675862602c40558e0902850a960bf869a85230a9414842c5862e19d20bfc0ad061a0ccc162813f8c460c3419982a30c4a0a44178837f1c12050c73a8e1a815b1aa40568837151e282407d81010c4a2eec311813f05ae179453581c1039205fc2b3828d082e36ec51dca93147529ae056883701f61aa40318417182d1aa67f0813f0d52291e31186250a9a0c3c0bd8f688d5320dc05680fb05ae282407e81010c4a2eec311813f0d520a44704874503f62bbc0e385670bf2105c0008a4704c22aac0508a6a948f2a6c0508a4695df02b441b86250c4603ec504813f02022eec07e82910e8a07ec35482d700c604bc20b800118922bb612f8aee951f1f5c0a988528e8b0b5c683856d05e21d1471281f500ba3e4a504c7db02a6215a41bc335027d1ff6007809e8f4b0ed420b47458bae1112355c2d70a5a184a354c91502a626c234dcfe104790a4605885b6827f04fc35580ad0c46189408080fd06fe1a6c16586a9052225ac0a988fa8d5302b407e81010c4a2eec7f086910d52054c3ed87d70bad1aa642b88530bad1a46165818100ba0702148c57f060a18945dd8593047a1a44495890712423d540e78a0917de2f341488bc48d23054c03d89c90d22263a34dc315182516de2db8252827f1aac163813f12b224542bf83050c4a01ec2c9810105a2269c19b823912fe1a460e7831b0d2118767f08d76827f04fc31186ab05a20cdc11c86250a9a03f416385e5013e36ec222800f00e213b430e8e1d03ba066c3fe84151551187647d85d301f225d477d80c50b8a105c576413f8d5615fc168833704720b1c31186250baa164c080861d0a9a04fa30ec57f0602241c49081cf063609043a28221090e1a6434d869319921aa47cc861d04c20a7209fc301096201ec04f85a31c3a36ec00784ed153a062c547826104be04fc127474586362bfa355c6ab063a03ec05646ab8d5603ec7ec46ab815a1e9442888370d561d147f08dac8d570c1431285930c4617540e78f170d56090418d8bc5044204d434d889b0d5240f257fc1cf04820bf45e2466d897a037433647338afe066c3998d2312b12ade349871493ff0bec1568e290c9a362a19ac30b04760cd2428c2c51c9d20de463814d12291e96455814d11f51d16483814d11711aae490814d119d19de1898f608ce707742de84991c7119c625d831301163b922d3c0bd204509b617a826c8a7b14ec29e85a68cdb02340a245e785ea0bdc4ac45dd85f619aa298c2fb0c350ba637d8458854f0c3419a424f86021872104c2af04d9080e6648e5084031a4c318825903d9066e2be8ed2819f0acc7ab8cec815f090418b8fd71d360a6a056c0cf201202b41008209046a3e7405680cf2012080405782310c3e164c10481070336093c80f85310405093e17d8201015a033c11a87d50fb224841568e9d164e2ccc1938b21082e150436186090c0a0e143a48b2b16623bcc2d485c30b821cdc2bc872a840708c430f8593046a12c480f8b0f02ca080c15582d70c0a0c9c35f866f200e33b47da90250f52093a101cb21055a0c0c41989d70e8e3fb4799419b813a0b04080819b002a1f6c3d58de3017a0acc55e419b858208d47248d0703b2370c101817d205102be10482fb046a3bb43138fc31ef216ec7d88d190bca34f40c680af05d2407c74e883713ae3f6c4ea82a7033502be08380af13863f2c4db453199ca14567ed887485d33a744904209820e26c44958fdb203e279c4f5885310ae24ac776823503b208242cf861f1fda0a9c2848da105d609442eb817d1cc50a9e0bf85650b0e14c2127c301199a))) (q (q (ReplayFast.packedGroup 6 0x33da31ec40f09fe13c42c4857d18aa2df22f0c63d18aa0d142f08a768c7b2ac41a28b61070e2dda018c63d06860d145a180310bc22d241c68b468c7b00c42f0863d070e0e245b7463d80620d142f08b5707262d522f0c3450bc218f45b08603023a18245ae8b5f16aa2ce42d78395143a06e4580826114f518f62f083870c7a2dda366ccd51ba918f62f0838707160474301860914422dcc5ba8b3d0a7e06e40d88b05162e00dc02882951e4637522f0c34506862d445a18603023a18245a68b4f168e2cdc2d7853f071e286c0d88b1100a20a5472386890d9a178228ac515068a0d0c527838714b514561ca8a9e886730fc15b4031806210cc1fc8881203e309a1fccaa707f210cc3ce8cf70c7a2b0428a463d96c6135c5bb45159fb621a2219ca55086600c428a443386860d2469f8c2906b10dde1a283491d5d00c62588cb7182e2f443ce833906861c6c38e8d350cde332421982b71d9e114475980b700e600c42de85770d961b4c096877719ea15e403a84c30fda0ddc2e08efd102d0dde28d863d0e523fdc2cc83770815305e3ce8c170e3a19bc6648ecf079a3aca60bc4b1196d2f462588c170f3a0d0c38e843317a221a260bc345069213442608eaf10d91e7655883070962007c00a834300361e7460b8bd10e3a32dc43883bd1d9601f464a4c178f3a31cc5588c4d11011e766398ab1154e12c41a4879d08a21dc465e86f1056e02dc7e78cb711011e761a18b51156231cc2de8359110212c465b871d0cde0adc60b834506860d243ce811b08da21ec59b85ff08c51e7663985bd06b22a9c641879c86b312e41ac4c83868a0d0c2b38063076931ce55884b1203e309c26184d10e3a19bc66482b708a210c460b4c4d90d20c1c2588a171ca215f42458e04956331345588c5589ae33da626c34316890fe620783f8986b130c26743f9896a0fe2613c10710492f463378cc91e4e0ada553cc3510ca12c45e8885b184e2a9c79b4c3f9a2a3aca613c343168e30fc38e866f1992309c7678eb30972361261fcc3509a621925e8cc3510ca0d0c5e88b4708661c7426944338cde332415b843308a12f4661a8bd110c930d671a84b510b2295442d84ff09e20d0c2c4857d16e22b045a54a5586860d242598a55089230a62de80b71edd29561a1834914a9309e1a183490cde332415b8451016e16f42274c1786862d1a5e8c42908e639dc081879287f30d1c1a18e8f07f215dc0398bc39eee3aca560c42d085e3dba558c34316a12a9e664866f0686114415b85bd016e10c4226885a953f0d141a1838f18ad000e09c8113000529ee28e80371b32283a324c3050afe128c30d4517846e1922018c517006129de5b18b65071a2d4a1a9c03706a5298e1838d031d6529660288e0e946b085c65f4a27958237e2018c031144d28c60278027022e016a32dc6670cb50a06286872c8097012c1404a27879a0d42163c0f3058e03e250bc57d0abd283e216851b0b8d178622a853f0bc11d7625c875d089d108e05f8b0708451da60a98eca8dff0c142bf855e8c930c2c6894601817e054415b86ef1e5d151e28f8d8c82f300cc28e817887030c3c3b4856d0b450ae630086ff14c504762fe811d070a0ae45fd81bf0c020e0463142b98bfa047415c8385072a0e1c1c08a63037e292a15cc3850572180478242b9837e307a08ec11d0bfa0ae452c81bf182d0ae61c28380823b358c6f785fd023a06fc54c811d037e151c2fe82b9183e048459a42b9823a06e40df85fd057200bc5cf42b98aca0e1408e803f1c2237bc75081b9037e17f42fc85470c9230a410782611baa19fc58d82b9184e07ac59a80651cc639cc0a988ec8c9306e40df85fd173d047608e85fd1bde19242fe8a0f071e02845b04a0f81422dda324cab1071e2a9a08ec11d0bfa17e453d85650a8e2a7c6f7838514ee283c51a8a63148206dc51882610a3a00bc0bb86790cfe1b1c3338b1b184a0ae4324805706ce10a40248a17000604e4513464987b6192450b8049176310f470846498862000c09c8649165d1ab63568590823b17f408e8546953f06c40d58a9e823b047453b8121144d0476091811d16ed2a7e5208c0b071e307a53dcca914f60e3c64b4a5994da32741c78c82946328c45e1838f1761292e60f8c0b070e2fea37fcc63072a323a300c60114ee0e2c6394601870e0e3c52c45478c0217f42a38c3f1495151e2fe86010a8e2d040508a9f1bde31222a3c6010bfa151c5f746558dfe11722a3c5fd0c0230d462685f918aa366c5258e150da61954015854703562f44026805b023e2d026cdc5fd0c0230fe0df8bee8a87150c6cd45478c0217f461a8c4d0a8e0e1461f4d999b3205da7a6c36f14b9291661c8c2d072a29127a0c03702f13cfe3378f378e3a32da797c4651db13c7625a8e349e3312d426d4c3f870e356461f4a558966111a516ca5504c2290a515ca2b070e28b224bc499092e111a783c4b9088d36366c683549e0b0e046474d8185ea15fc6c04efd861e05ec77e4ef78556183a778c2fb0afe38342f84eed8b521d243904ee5855a0c82717ce290b8a38ba769c2ff02753b36325832699c30af46704ebf85ae3bea737c4bb1cdd1c4e165871283c3078478e4d3189463df2688c0331d7d109617f8d1084a30944212463f85f618fa2afc4a31a610a2e188855f1f4e0a2a754cea913ba) (ReplayFast.packedGroup 6 0x13c1c786d88f5f14dc1c147ab842e2d6a3c9ccbf1b2e3bca1a9c0371a6635a41a985c502ed084601d812f00c9083600a8211041a01a46aa477985de0bb4141477797b21dda2f9c0150be60a323bbc9eb13da11a446c463d8bc2132a2e4c5591ded13fe17a82b30645025626184a309a1005604a801489e30c2c11d8d0a86ef130c37f401f8472007a1b8c2c91cb50d1e6948648868712a420d80c11c5d0cbe661841485730c64192411d9dda134a00fc30d065d005600a801f0572047431586a8823b172408e837719ee0ae41a1863d068d0d0e08e82b9098e13fc27883710b1210541a1877710b213e62be8c9a868713e41a185671e89172615c85c88eef1e4c236885e85730ae408e8c8302be055441e86e90f89080e10186be837b06f4312470d8982285a37cc31716311ba63158e44868f131c1a346d38dd2132a1ecc3d90645113e377842486e312f467b43598972113a00ac0150d0e215a00ac359002a05643d54345882e30da018cfe70df210da00dc253161900561b887f509fe13c400f80150036162c018857f068a21c2018c0310fb60f2c7d2437180621f6c27f84f1198616241b886cd882a2d9a067c14f019d1a1e31580ac87a739442be876f0dc20f4a33dc30119fe38a22b4cd010275140e2618b1c87f30b347bd43498dde134a1a3c7930f8a21940a8803085730d1c04a82b910ae128c1fc8343069200c43e08e6f108e38a43b886f1196e215a15ccc8307f2095404a811d09e2140c43282b91dde216c2e985c516e6040c73b42b9823a0ae21fcc11d19060ae408e8347190620f44058eef01be348c42d811d10b213fc27883430b1215f45a587af16e10d1e2b482fb012a0d1c1a183f9104a128c01883770f6a207426084d10e3a332430d8577142e15fc40887e1097a02441ff43f99906025408e83430692219401883770f8a39bc25183f910b6178638e8cc91c5115a62b48031023a320c3e24569859e00541a48edb0bc215a42de8e791a46394c0bd8db88bc3095404a8c268ad30ddc08e84a31f761dc43788c8307f3217c73b8a0886b304746418864837b17f431340958e823c7427f84f10b120d6400a86d3003602540de8413075e31542b483f9147e028454a43f980360fe22b4c01b165a0fe67f0809e86b306f420983af0da6047462a83f90afa0d621fcc015003602541fc801b013e3f8454c43f98036028404f8fe114810d661fc87ca868b025c03f8a84857300c43e241bd823a06f415c883d0bc2054c3bb41bd857213fc2788345002a0d0c00d83b1081e16241ac88410afa33dc62a84b7012a06f43e04359881e0bec2f0815319ee315425b87cb0613395431242b985a613c4281862f09b60ccc25983090ba6184a0dec07d156906966018b8f03d62a4208ec1a5037a0d6415c8343023a06fc5f941bd8cf606941c983870ad204741c28345037e06f4640467b8ad206941c38385068a06f45fe4569834a04741a28343149606fc2b48387071a31e22b4c3450686318c1c98c928a2b12dc26d42b9868a0d0c62b838d18cd06961a1811d05720d640d281bf1819141e2fb862486b30e141ac42b9868a0ae463f43598a0e007c00a801b082e104c04f84b51f590ae61a28385191e06f662a8416834b31941c48c98823b0d0c1a281bd0a8e04742b481a5037a0d141a18c39071630c208ec1a506860d140de854705720e2c08e8c7106b206ac0db8bd5174e387c01486871ad2375440b8c6e86b306940de82b907160d0c5fa411d837a0d0c1a2811d0a8d0ae61a18345037a151c08e8343068a06f42a381a50572205c64542b9868a069464681bd06863164015854717fe06ac0db8bd7175a1b3470f41a586860d140de85470a2a13fc278838f072a19ec52282b9023a180c6308c5f034a0ddc43483590b120dc462e41a58b5e0e541c78345068611ac238870d17a606945d180290a3a37541308fc68cf70d0c1a281bd0a8e15a630482b88a8f304c1c78399072a316a28dc387071a294a19cc0370a8d06f61a28343067206f468c881714dd06f619c81bd06860d141c38393102e297a1b8c57d10e90ce60de851509fe13c41a2833908a60dc41c3846b10d20d6443a85890afa29821b8c3451e9a0ce60de8515068a220452e8a730a361fb4436888710f610ac26183710a2a221c24f877906860d1468c8a6f13fa0ce415c811d0cf618ac53a871b0e3a213c2d787570cca332417d85690c3521b61a2834908c622041a183451a32047453747ed89e222041a183451a3229bc27f834906b21624538886d0fd922060de851509fe13c41a28387110221a41ac85890fda2982440c345037a0e1c1c98a5f069221b608e846290d3393c44384671101205e30182b88fdb15f443641bd868628dc1a18a1b068629441a28a4d071a294c0db8a2b035628cc0de8a4302420ae408e860314ae28b4356c2950d591f461c98a5e8a2b1f4428a8343068a1fb23e8c343068a1f443f6cc5505711f465328345068631941c58c7e8f5f10bc562463d8c7a00c42f087db093a141c27f84f909e2140c20a8f530972130c65b87d10dfe1c743d78cc91c5233f43da479d9dbe1c8231ec0310bc21f6c24e834506860ecc10dccb704361c822f0c03109fe13c42f0863d096a12dc2c48f430f9518f626c85e18c7a178401887778da61f1231ec031081e18f43e586d3896e)) (q (ReplayFast.packedGroup 6 0x3b62101c2f904063f5a2c4c4a509821342217c0f3085e055c2c488130e7a1c243c18cb50c0219bc40c86bf1962042c400473d8202200418b815705f20c9436286f11e5e040c40c458982ae407c2c484a502ae1c243cc8cb5149619bc18b871d105a133408588768b13055c80f82d70b120ab439e458982ae407c17c85891fae1cf6080882c8b13055c17c816b07421afa217c28501e6208443e8153203d0f360a980f285070c3c14142858a0a298427984fb02e2210407984b10a02004c00c858b0126054c314862509e6004c00c8e35096a36bc684872516462cb454083cd0fd10a0e0b8816b050a30a414140f3885e1df40b6815901e61f5c2c487270c9632c419387b7056633843d940f3885e1cf43be850109e605b453080f3061e162c5378ce10c521edc1588c528e7b1df40ac82ab064e1b1437885890fae174e1668a608b13056404a442f82021edc2e987dd0f9a0bec56e87d714c20b3c314850109e605b4009816b09b612d46d787c70b1215f47878bdf194e31f45e38559145e10bc1a6873d0e6e1f1457c4add82021edc2e987dd0f9a12a418b82fb02be2b4675683248fbb175418b82fb02d6398c3d982ad04820c8435e86a50539174e08087b70ba605ac7318a610fae0bec18b87b3055a0c8425186c50de2057c65b47ad855a19ea2e9c7cd095204043db831702e205ac2e985bd0b8a1ecc1678285061e1eb431186290fae057c77845d38f9a12a408087b705f618643b9864b0c460c5c31487d702be0c9204bc4f3002605ac04b810f05ae403c54985670ba609547318e110fba2a7e09782889457004c00c80930f6e29c47d987e28fbb05b40b586030bf22f345cf8bef18562fec14a851f006e36722e9c09705ae403c53087dd1492174a3eec5fd1455174e04b82d7152604bc530809705ae05ac2e9864d0fba2b041568a9e9583057c41047dd8a0213cc2c5816b17d62b445c58be904ce1f72558c7b302ae2082538c1530f6d29263018a2b966a057c056409789c20b3404b47a78c0618148074097812e392c538478794261df40ab87a68c9b2bf45988b3316522aec28e85af0862099c7e38d10873f05ac5688beb16422e2c5f3811504ce1e0a1a9ca2d0f0e2a1204bc097059a138204bc16d002600740b580970c9a138459a8b0f16622bf42ff86090a3a2ccc0e28b2b00ca0e14779873706a62c8c1cf8d6116491ebe2518eac8f0f28ac540464d94c2181e0ac860685bf193416f8cd88d17090466c460782be1e9a2e9c16d02e23ffa04bc4e109e614142e985bd14c2004c00c82ab058218142fd860714921a2c04b8d67016e2cd43c38da88d170e14009801d02d60d5c3d78c2b17f62e7c610851f0d163b723c3c15d0f061e1c2518dfc954f128c7dd4a9b9f0a0c8a526c2f91c9a15d23d7cadd183e308461587af17f5216623988588e1329343848798949b293454d8812953f1f8c28084f302d6162c2bf8c23172e09845f44a45948a200441382b30f0d295e0b7817106160bc2524c16d002605ac30382d714ad28562e28af28e131c243c14a13942605740a887bc94271f5c0a788528e1303143be41118222045408f8121142504460888a4902262852088c70902222b82305c50109e605bc0b5860b0b12084a54dc0bd0f992a663b787730d2a192c0f882e1064129863148a6094ef29ec53b878a94f705640a687bc94c3298400e86a894ef054c3be4a5184be29421d0c66f19920c0c1d04a738a0213cc66183130b12352a530ca6114e628dc16b82351526018c53ac6291cc129ce4368a71862a341a530c2d709e61414317874314c206fc3098ca50ba529be2bf87ac94c30b5c317813309b6004c00e84b3096e03e252fc4b31c691fde18b83190fed13860b6801302d613848074a5d8c5239d252bc065038929561208d2494a70b047c4464d9c52193427f4a5184c23dba526c0bf01821eca525c2ff029e405a522ca45055e0ab43c54a458f060ac440240f3802600740b8816b050a0a0c2e880f29487103c26f4a41881e373251fc0130032024c68b80968d5f097c6bf811b0d5d1f762bf87dc946f006404f46638582198a519c0631f3d198e0b681710cc528b65968a2b83d62bf2504c241207927f602e817d0381145e28b871c910f029c74084d09103146c526487b9f62175a43acb07056d21c6262836f081521b6314851490d311b426748658982216200fc2d3003d005e00b8846899b11b476c443785f63834192436988ca106c2668369086d217e3168622889719bc6648ed4888f112c755844690b7053c17a84b1202d12ae3378cc9056e33bc30c403189560314018404180d2010400a45b38b6610fc2e94859893e133a00ac01519a1215e00a8faa909f00546bb4847802a2e1a145c0150515210600a8a9a907b00547d34733802a1cca3a2c0150e89149e00a8526904b00546e1419f802a067a146c0150519207600a8fec8e0b005438245d7802a175a40bc0151749204600a8fa29017005477347f5802a38922f4c0150bd11c2e00a870a8fdb005474a40d5802a03523f0c0151a85155e00a8d9e8a1300542844021802a0082271c53b009a144c01487e11c8e155c02d82af09c62bda2abc5130aad1f8629d85130ca51f6e66f88d1029a248a3e5c4a91c5d0d9601f83648f8b02ac097803b0d151f061568fd68f6b15fc2be89528db3) (ReplayFast.packedGroup 6 0x33343b787710b261d243788f790b5a212c2ac84c10dfe132c6d5846b183a3e2c41c41419a0e0bcc33181a70afe050418b883302be130c2af41418afe341c0b7801900261d14331821709f605b40b0814102be181c560877b1066040c16b822b055a34f462785951b022f3c61e8599085e1c0c612414185e605ac5848a03064a10dc35f84a31992208430b820104ce079c56281411509069e3f887e30946057c39e4175834212dc0b6801302d6006453082cd0622211c0ba8f590c06071c52080648343065c00980190126068431487090cc6069c0d5c7e519ea1ef20d3c2fb01e612c467a87f10e7a1f8a0d0c1a705f60a140d041a789e614042c587e50f7a15fc03d8ab4834313cc280858b015a1c243318b7d151215fc53786c50fc9065e00c8239013d05d618880df147e394a0b1c4bb0fc2333a091c09d1049012e0e4803d038500a60258b7900522d3c091839316e9048e0b181230052012c1da819682472ccc0258b79024614cc29d8535163e2dfc1148ab2824700a45a7804b16f214443298b7500962de40148b4f02c628940158a2717022ccc0d081ab150e29e4087812302322cfc564817504fe069c0558b1f197e391c10b828f013e386c007845f01ee3a5c6f141ab9666058c512804b16f239046dd8a35163d06860148b4f00962b3c5bc4197832e2dac0258b7900522d3c0b18a2500561cdc69986cf1d71065e0148b4f00962de42888ddb0aba2d7c0258b790a7620620bac04d0d09058e0258b79166600a45a787c516e9012e0b1804b036e06ac58f8029169e00ac502851f02ea065c328864f1a6635a43638d871bb23b0c75d8177094e095c12e8b6b1ac62d7c61285910a86073c149841b098a0ef45df419783562c7c0148b4f02ea00ac12c417580522d3c1ca8b7480972cfc3048b828053012c5bc802902c728940df8b32809700a4512819707562daa014c17500522de4025852500922dac1d483db1761012e0ba802916f21494024836707522daa014c02903422c7a014c04b03fe06cc32786c7197e085c3288d69009600a40b18b3303ca2e0c196823c836701340cb838502ea06cc58585130052016c0878b6b073a2d7c0558d60836706cc025c197070a2cfc2718b331616012c39a8a8703fa14645b583e90a5e32b404c404b8a76065c1c281751bd61cec3ba8b8101562e847488cc300951cd6012838504b33a7c5ba41a1966609645af8b75105a048c76281a116150996012828084b3065c1ce8b6a832f065c155855902ea1d6c3074197967e065c0ffcb0b036706cc5994197967e065c58f81a71665065e59f81ff02ea1d6c5c0850f140a14ec59981bb144a00a40268af7032e1cdc39a8d690d8e058c0bb819504b2099465d41ff966606ec512839916e905d659981ff167e20a40ba8b79166607fc59f881316ea203451283991592144c4188bb5163d20c659981ff105b069c59f48138a761a160d38b1e83ff07fc5af817516f22dd44068a2507322ccc56488131616138c34286af163e14d41478b7f045234e2409c17516f22dd44068a2503fe2d7c1cc8b331592068458f853b080237ac39d8e0300463adc5b541ff95922dd44068a25023205d45bc8399004e2ccc29c8813167e28c4342864f0e5a2c2c363850d004607fc0d08b1f184a16746df8b7e902705d45bc8ac916ea20345128b33102620a60d98b0a90270464762480d96ea204c585880d166605d45bc8ac9035206ec58f8cdd167d20666a78b1e901b05d45bc838d16be2dac75087e9101a008a409c1b5166505d60ba81b7961606dc5994175959205d458f81ab83562cca0bac17516be358c5b54175966606fc512803316d637bc543881302ea0e3c5ba4175809a016c0ba864f00462ef40078ea6902704645ba480d8b4a2dfa3e2c1bb036a06a459f8b0b163e35445178ac90f8a1cda391c5651fd108be20e8e27045d1bbe18287230c35146e21286ef099902be17a80ae899b05442664017871e146a008c011002d15d60a785749013147c7a0476985f21da20bcc26702f120063148f168fd30e9436a420185fa08023eec1651c5502be15680ae843b0bfc10e42499e9609223c7ca470f1d1f5e188884e858b0bd416247cd85ea3a723e3c4c51ec51ede1828c6c8f670c147cc47a18c5639d23cccdbb1ce51e5621084488f230c6424084850812327c37982db1e250f661ec84ce8f0f39a435f47838ba6214a334c7bd100a004c00e86690f151df63c38a130f1509b6156824104d91b1625286c50e7b0c5c5684709951e057c73f46c58f6e01ec3f14601862e0404419458985fe3b2a225c82706361fe2191c0f30f79080e101880485531f940b582a70e3a0aa442584cd0c021e2c41c82d700c62a4a154c16b054e1c7435f8307026e0c8c1558283201e080c156844b0c020aa4418444b8552159c414442f8b86170427442a9803a004c08080f10216080c21780f305f205b40b885ef0c460aa41558605089a3b343b98727064e1afc33784250f42394476c879508d60d5c3c84203885e0a14079816d02e22ac4410820308961c9c32585ef1e220aa2225c20302021e0c266810b1031080e17c831d10020c5c1018a45064a1b1437881030b122062101c317094a0be454d8fd714c639242de86bf0d8a15dc039866f0de232d405b8203101a12e409683570896202440c860188d6))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac2c6440d8bda128c3138593098610322ebc4890bae128c30382fb06820cfc17487270c960c9417184c31771100e38d8d350805175e303834910e6221408388230bda12f41a486270bae21fc20e84631d32126c009c54f03860f1400946078692057c0ac888502061ea2201c33d067e130c201460182be3c522f4c33d067e100a230c71b1a6a0cf419f84c3080910d61a487d9086a128c26183490fb20d0419f86650e36132a21ac2970fa60d243ec833d091a121c21a86270b26103619e833f0da6103221ac46114150a5e1a482970fb213041a0833d067e3a22174c15f09a50a5e1748435052d162e2f483d0852f0a5c3748601098217cc19d833f0b1620fc2658b1d0e3a1f9c36883131cce0f422c5c4c106820cfc2c546018dd20d24439848910a90f5e19d833f07ae14c22f4c34900e601fc0a583130fe5162e0af858a852f037c070829710ce175c407429781be03841a482970bd221fa14bc4c106920a5c20a8a0c8be70d2425184ad10e517a62eb882288830cec19f8440886b0ba421a84cf8cda17a221ac5f3098212f421a8d230cda205418084cf0c022112267c4a306820cfc0af8bb905c61a0a21ac5f3098212f46618d230cda10d42eb8601100d10d62518341067e057c267843517721c9c3ef82e30c9617c2300c5b11a5917ce1a48d230cda208c2eb887f0bd316c473945d7895210d22d8c087033d0ba61a482e90f52128c1a487a9067a0d042d885d508ae191438f84c1099516c61a487a909820d0419e833f08b21c0432386270b261032174c2e90982128c0ad8341067e162e5008bb8899f128c26742e98b160d243ec887f069216c442a81590692095c18987f3195a208c2d8885505660d0419e857f064e1bbc35e848105d1174e0498d668b630c3412b458d90a204fa2c5c33d067e3b1a14bc4ad052d0f4e1e9868c8abb0f0c00e4533896a395a14bc341067a0a5a293c6d51555142604b801906c211221a4c34914e910d619d83411c52171421a45058826373223dcf8d1e9611ea280c03f00c913ee17c901689e70bec6d9414f829e29321a4c3490e82103c1a0833f09e60bec43687c9026a12c40a98a5d100221ac4158493898a0c5c789849289e712241a444e3896e13861898d4709bb01040a3448985f612b424444a786b63a4a244c33b067e15f47034297852e1bf422c44419c62160c1ebc76f0dc20f5a1a4c4411b6a12243df832d069220fa244c4411b99112e25b84dc8883103c22086370b2618b4207833d067e112c72c87c9026a12c420386eb0cde0a5c262886b020632943cb8867029a3b8a225c6370b260cec19e833f095a15f42038dc5079d110619d833d067e20fc256857d079e1b7c69a8405098a297442643d38c8e100a1e6c4ad073f15f421b4349860e0cec03e83d2865b12d46a443238f923d1c3e742a98632057c261879115f632dc16d8e3f0e350a9e1ed84411aa50a5e19f83410c750a4e183855e851b11cc71487cb0ee21224378885885170bec7948fba850b143c7c3428385ee0c8213fcee308e60d220bfc107136d03c600c80f101ee02140bf425d84ba09fc44980c511b509fe05e80c1125d097648688bf017e26ca12ccfc702ed058e28785c68027004c0b141238026048a020c0130081095e009880a841b004c1064243802617ca00ac013002908a600988568407004c3eb41e780260a2a0e1c0130a4d06ae0098824833f004c0cf417580260a320b8c013103905be009870482db004c2eb4161802620420abc0130fe9050600985e881e7004c38540d580261fb204bc01301a9024e00987e08043004c2c6401d8026142200cc0210027004c04b80928027024c079814114e605843f2801d0ff2073c18281410a0213cc009816f0032198c3a28157104e20142c582410afe19245038d8e803b0504009801d10f605ae2c9864281e7024c079814114c2174c67184e081e705844298097828229cc04b40938282392c0b680f30282024c59a814102e21e9c2d88096812703cc0498141002600740b580f102ea1e9c3318a45073e17fc326417582822cd20b6c7bd01e6024c0a0850109e605ac0b687bd028205d4334416d8fca162c2bf8a2d1785024e04981e70f7a024c0798a610ba60a0c0d5409381e6024c0a0832302da214c67a8103055105b60a0816d02d60b5c0e180f302e2025c57e8b2114922cc46ef8261040503ce1e680f302c3050472540f3828205b40b58a7b1cfe1e2c42980f3038607045308a9f0c0617e431140f39cfe1e0a049c14101e6392c0b08093020229da049c1411c9613cc009801902ae3ec411487e50f7a024c68f807b0afe2a52114c31714e105860a0866302c20c5c51541618282392c00980190fca1ef40498fb282af1fdc22540f394ae055c52b80f302c20504009801d06361fe443d814102da2cd4587861f052e00a20b0c663104d055e07981611cfe214a079c31d01e60a14114877d02ae1802114c14101e60c7427d84f30a0a05c40b582a715fa1afc420832714a2080a0ffc4b1019d07f62518ccc83cf29846718284836f0bec6e841ab850a06aa0d9c6750486029a0d3c4a30c7906861878fae832f0c2c72e4175859a0a0a0a0c141046a28da0b0ca61061e3c7430541418282065c34d41418342065c11e84f30a02162c0b6816b02ea341c17981410fca214c2bf84a30c92) (q (ReplayFast.packedGroup 6 0xcf619e8686889f053467a4349803e24f219ec349067a113c2c68898889f130c244433d8b1a369c6a0862b0c4a05d42b284c3067a056c25186ff09a223e4227895689270c146e844898946055467a84d10a2e22a222ece8512e511061dd843580e607721e9c15b09863a1404a871b1fb616741498d350aee10241dd83d2869316341a4858d1132055467a8da711510ffe04a871b0d2e087a1a4c15b0c56189468685eb195e35041a0834919ea3f6c2228e1d0ae20f4c18583d78ada1c44129434982b60d221e9c15b12de025438e866f1d9e3b8c03981dd12e50d2626186ff1b4e23e21a0c62b10a10cfe1808a16867b0b247bf433b8f5e2cba194c06903550a5e2918e5300d2067a145c5c51b0109b60ab862684d719bc76780731df907a63488770828b18a459a40ed86322bea075c5bd1df9021e2a98d3c80db130c50b4041808201b42528135098610d4020815500db0d24036885500820c1c258813506820cfc0a980870c4e17b42f78885092620d2043c59306920104036885502a6041c41184b1026a0d0419e833f019e1ea40818885098a0f4a036c3490f42221431586230baa131402084b1026a0d0419e833f0ca901061a4806d01d621fc3ec8041010e1d840a1887306261fcc03f80ec810f02dc1a4806d010e2154075887f0fb212a42eb882301be0512043c06d069203ac43f8297010e1ea423487a11109021e1a4806d0dd21f62020c041010d05160f487a8810f0d2403680eb10fe1f64254814510e612f404680871dea208c2eb80c104d50516036834900e603ac43f80ed028a1fca135c19f0f5107a61a4806d01d621fc0ac8107104609ac16f4145869201b43ec808501160a5c06a819f110a11a43d440ed89521102075c34900da1f6425d80eb0ec621540768159028a051c3d48073062603f43f9822f10e617cc1eb40ed869201b43ec84bb01d61d8c42a80ed0f520ca41898e7301fa1fcc78a822f10e503b61a4806d020e208c3ec84bb01d61d8c42a829703d22214136846f10c603b41a48319062e1fec41a85ef082a189c0b88f0081db01b41a48297020e208c0f4888508de218c3ec84bb01d61d8c42a82b309fe1afc36880ed0cee3c043f985bd1b0107a61a4806d0fb212ec075876310aa0acc1808ccf021616f441a8241051632c418b81e884db0d24036810710460acc14b888508de218c180826d091221ca136c0eb00da0d243ec86771f9e0d5c7808d4d0fe612647b385bd00e615dc54c8d8881db0d2403687d906760cfc43985f30b1503ae020834900da1f6425d80eb1a5a2152075c34900da1f6407580d901da0c640b687fa81db0d2403687d901c21ea40768823056602dc22e88730b061fec1ff8885021620d40ac8b2f0d7e1a8413685bd1ee6218c02c867487ff0d24036845d10e6160c3fd87d901c21ea425d829708de218c1ff83c501250ffe1ab83ff0aee05642ce8791086d160e1a4806d0fb203ac230c0d902d911761a4806d0fb212ec22e858319821fca22ec4ad069201b43ec80ed104603843d481590f0e13fa036c4a300d90c8e67c826c85e717447af406d89860bcc0368341067a0cfc23085b10bd21bb437986470c8a192c34f8ec906461ec430387bf1b16040c3e981010f72087c14a845c8c0f130c179806d06820cf408187d308ba17262ea8d0c8647130c23085b10bd21bac3238341067e3b24664806d052e0bcc08187d308d61f0c23287cf0c3239442de87c906463c0421080e502d916c6036859302be1efc253c62b0c4911862308cb685e701b414b877f08da1f4c25187a10bda1efc0ae86270b260bca117c087011a006209fc4bb01aa024c253406d852e08bc036813f0b6211cc23687a110f116c63cd87a108ca1e8a09fc06d027e1e343cd84650f46042c3c4831709121e5c0b787ad0f0904fe251847308da211443c815d021620bc18b84891de2219c66187ea80db32b4036862b027d01b62d885c908ee11b40ae883b00da21322e4c15f0f1916c62518341067e17243c685b104ae1e8c18984c10f023bc42bf82e30c7d172665684a308da095c18985b1109a206c3f782b30b6715fc37745b180da13262f6841d0893149c23144038e3a1c843938cc90e92192c7dd85ab064e16f42e442f3880632da117c22f02be0a5c11782f308923bbc739883f07a319b42d842f3899216ca117c2970c0e08bc17985bd0c16128c19d833f1a8a3bbc73980730c761dbc37083d08c772a9c71d87e687af160c1eb42f3845e182c77783291bd20bcc244870d1099182e37484891089181e14b842908920a5c244822e8baf0cec1a085c51c52365421c422f845e11242518341067e175c4338cc30fd6040c43c84c10c921d9c33282e31de1175e251833b068211c4232810310ba21ac691881b0b8a38a43b686f7087202dc2e6c2d71965112608186e9089108be6a28eef1ce6173441f87e7045e213426086fe8b9b130c251832905e60d0419f8afb09a20b8c5db45b3894615f419d8341067e0f3c370876f1d92186a224c84d08ca211221ac341067e199438d809480db32b420e84bb086a333c22481450b9a0d6c2d9806d01a910d620e80eb1d2e0352135c34905660ab43d48101106907a635f84870be618c43508cc90cee09ac30b81e90fe510366dd8d2e852f10d414b83490bae103444287a110a91036206884d0b1b) (ReplayFast.packedGroup 6 0x38a40fc89e884db07641878f511f2205d413641fb800e27944f68fdb1252020420a84c30c9a285c0b08301135d03ae2488bc4800f03ac0fd800683af075c31044458aee07720fdc081001f0b5467d862b0dd2343431280fd1c86111404f8dbb09da15c400781dd01f232cc7088e7c800f27b404080eb131a193c49484a3000e32da0fac1f503f60bc2135c17b038e180c144400787fa01d403b8cf512d22634424810f0e3a1c843378cc90cbe1d2415b84511d66029c05b85bd0aee15e4003826b135e18ec05c80410c6a166c2ad85aa8c9f330c0ff463f8c7e01fc03e88f88c7f25bc03d893681d7020431f80ea8c9b163c2708b668c8f13dc27e86458b46189a31fc48d09eb163c36684e18afa15fc4b7448d89e20202075c9ed131a27947328fdb12d224a41898d45020227a44e3829706360b644d78593060238a41208627142e1dcc148848d09ea1ae2040c01101d6020431f8153113213844708cc3067a22a231fc0eb002202042f988b7165e1afc337831909c2238431f88a9039e3c2444c816f118a15fc100463f89c223846618899165e1afc66484510b7a3acc2bb866f056e02dc767807500e61b0c3a4865f0d7a1a5c18c879f1ada167410f85ab014e14ec0268efd118a18f631d804089c318f40a98899096e1aec27088a88c7b3c5445484e31fb62262174c2e90b5117ce31481448b8f37247c645838b8e13ee3a885f281d7004407580810c5205640a2442f8ada24da0a2cfe1166903ae075808100220c740a240eb81d60204008842f09f60cb44c844fb80b205644008985056219d2217ccc3085e18a419686250c4611142c284b10632056459786ab0d7e1b0c2de866f0cbe31a415b8073016e3bf40ac831909f6089c4da442f82b22cbc361865f014e01642c14041808210ba31ac0410c6918ee0208ff68c7301043ee4633808218ca006c04100191886020868e8c17010435a460780821caa274c04109d117ce02086b08bd3010439445b1808218e22c5c0410ead03ae040831d002203ac0a2c23d02b20512075c15901d616c47ed8319165e1af435f86c30b3a1a5c352866f0cbe088405382b7100218a431182e5022e3f244e9456d85f60c22075c0eb120a24dc1e9c59d05b103ae25b83131b760522040c01101d6235c29980eb11c20f4c46b8011003e226431788511b2632ac46288a9010223921e9c0eb0022235c29988b711c20b642c9863681d70f4c075856d002205342c545d79fb6274a2d8cfdb1329162e3178851194a03d456580bd017e26fa127c4a90b8a093a2c1c32d126115b600886370c5a217c2c9864311f20c2c80183331a120a8c7a54535926e18dc316859305b224146c986bb11f10b662be866b0b520b6c16c8cd28a27073c3db40eb80220f4c494814d01d6113c4b48517135e407c3148ca513d103ae494851313ca12d40a684b10c521894311854d088a38742b8872512d20ff403980ea87fb32e476740eb87fa103c4ef8059014e19743378cc919da0adc22889af016e03aa289c14d1fb50ffe1828ce887a7004472c84e312d20cf632182e98b2639b20ffcf6b12d1004619e801111d227b40ac810713860ba41e981ff12790f4e02089ed02b2041c4e182b305f6220c16f832713f61af435f86c30d4a33243a48e5113f20f3c4bb857f1b1216a42e085c30b2616542cc86270eae17bc4ec831714110f3e33884610ced0ba6008833d11d20ba44cd4201999214c41008d8885d301044f682fb02b20c6408389c305660c7c36187490d7a1a5c441859d09aa16a43c88675043e35b428686ab00b214ec57b85c119890b7617d8319063e1afc778857f039e3604100c4870401004619e83d30022235c17d815f0aa622dc26186ff142e157c45488e10aee07ce0ec83fe836f0c5c4c2401185ba0044036c15b09463bc42d981b70c9215fc17082b30ede1dc434a87490de207c419885ad05d201e428981770a6a11dc3a9401185ba0f4c0ad83cf05f6128c03681f312de130c04a8afb0e3a1c9c18b8cc90c96257c55383270b7a0acc008895683e7056c03684a305f607cc661815b0a8626ea0f9cce703e61cf44e9406d85f601b21e7c3cf0aa625222a1c09508570acc6d643cf879e330c2a98994879f0bec0ad84a30afa333421b859306320c5c31385ef13090b761e9833d05b90f0618d8a0885bb056c26183c10ada25a40ec80950e361c743688cc905ba26bc180854285bb130c25181f313ca15f450b83bd1d1a18541e782dd00e619946d0842b13d107ce7c081f302d9150e2af8a170aee27941ffc2350c4100460f982bd002205b21e0c4c302b604dc4c680950e361c8469a865f0ada0294053802500b216741ff8d7d0812102c2a183c10dae195c041456d82b60dda2a9c59d05510f4e19e80fb07a6235c44c8cf511520cec45b8517118a0254244c71d0e4e0c0c76643d3867a03ec1e984890aa6025438e87210e4e19bc32f864b014e0c9c08b8cb48aa7113c04a89690e3a19bc21289af0a2f3e04673810c8913128c49482fb0986025437f8afb0e4e23e418b864b123e0c9c67382b312250f4e19e80fb0912145c2a983d31d0a252228bc44f0a2e25a2244c4a31252241417d84888aa7027c0378f4b0342025438e87270cde192c2128b2f12f9145e04f806f1e96025438e866f084a06844d744ff9b061cca244c4c301d9))) (q (q (ReplayFast.packedGroup 6 0x128c0fd810b0e2e1ff404d82cd043609aa045c08b0366061c2f681b3061e021426384150551022e081808f036607ec04581871d510cbe17d8a168553189c3fe83c9097e124424d845f0ace0ec2139c3630a561e3a0a3c5d1083a38e4783870704e610f2047c1b3011e0aa4077c41d1f0205b40a3835b01dd0aa60d9808f030f174420e830f0bda189c231854f151a36ec70e82751df9023e04784a503f632dc38e866f18d201cc15481d903660c3c1ea818709ce082a154c1fb011e042c2528cb70e4e192c38e866f05f217b408186270b260cbc2ba832505520d7618b88ae865f0c9415483171305023e0d9830f06ba076419781fb094632dc38e8cc907aa061c04782130aee14c21aec08503f6042c2518cb70e4e192c2a988ff020632c4445432f810a12840fd8cb70e3634d426181b3010a131c20a835d04963de41188175162a142c2e78165065e2da21aeccb70e3634d426185ed0c4e154c2c98d7d120506ce0d9841907ba0d740fd8449094a32dc38e866f0b123b4c21280b71fa2040c4694449836610641ee835d010a07ec26184a3012a0c0438e8cc90c3216f47b98a17124910660fd835d07ba10642528cb70e3a19bc7f384250206235220cc1fb010a0d741ee89270807127c2f08cb687bb0d74042890b094a07ec26184d10e3a19bc0d98403077e0f744d5440386ba26b41ae81fb010a242c25284c309a21c74337890b02063b8c45e43bf9ee630a47e8435d894607ec65b85ed0c4e164c201432f88a617b431380290b2616bc204840b077e14fc2c54279894a127c4934273878a035212ec41716c506ce26481fb098e105c0d981031d522d8a0d9c4c7082e02140fd85ed0c4e1b5408180f516a62afc12e8b6308e211dc1c788c30366225a0a3c5ed0891022e263808a81ef0ab452a40f183b20bc206cc4c31af9022e20c8b62810b0c4c04584bb0ce20364070835d010a052a06cc4bb1e7219c418980f701b203c207bc313028d022e08185ed0c4e03dc04586d5092903de189808b028617b431384c709ea153c19781090626330c07b8ba11aa601246b9860f04e60e0207bc5ed0212159c1dc803b0aae03dc13e82f104f2183a27ac08b092b125423144ed8a8a071a1e4c57100e20f2224ac495198109d6177827489c3161c2c2801c894f076411a820a89230dac29785291b61022e042808a851b0304146408b811603521efc1d9046a0f7a0e0c2c103810f7e18983de88630bd43e041d3810a074a217c9e31c5226aa1eac10902d90d7607f801883ff155c17841fb821607ec1898cc303fe076404e80d50116148c0a1804704260bc463d80c883ff1e840ff4333808e084a13bc5931ef108de157868a83ff040c0ad815f116207ec66188d30bda189c2c982d883f7369c0818da483a7022c00c40d7857605ec1238faf0ef23b440ed80d70031063e2cd822881030bfc09e400f896a126a003c007010212d472b800e8103003c003818f0c5e020416a813706660c2c04c863f0b1e138455a418f800e003c2998e590a69003e0408007031e003a0dbc307096215f41ea8e50831f18a431186250b3e055c2b28229010e29d41ae805f0769003e0078007031e20040db862905f638d4652849d096a074c0a98309126d074e17d83250ada2ddc355842f0d7e27d433784310275063e003800f12520c1c3148e35096a0c244f2400f90da001e0c78687031e0c740038155001e020411b81ff11f2124c2c984a6831f074c0b0818f010207ec0a98229127a166c33689770d7627e20fdc1fb062e04044ec41fb83f624f4258810713860bec19286ab086e407c1f686bf0b7a15dc4fd89f90cde3b3c15b826d80e602dc0fc41fb820e270c17d8101045227642cd866d062e0ab44bb89f9063e1b9c13b41d3810204040c7822902c2057c0e984f50cda13b4248831704d9074e080822902be166c276831703f6074a0b0c18f01020584003426d9d0a257a0fdc4a30202247c2618cb705261c7439385770cde192c0f082b7064e02dc155830304da26920e9c5d7123d063e2ad81fb0102266c0c78153127a074c7b5897683a7266c17d8cc31b6627e20c7c10113b20c6444182fb020e0f3459789c313f21af435f87cd055a0b144ff86970cde15040c785d513f635b431384cf0b2624f41108a9b056e074c31e455b83f60204080855b036f0c640db459b862620da2adc15f09db0bec3d7832482c327b40aa892902c225a435d89e5091b19b4114416193da130c2518cc302c235144f28415135e27a42be8301034e17146668df308e2164c2ac89df0452189c2f58f5c801f001c0fd800f133607fc49e848d1a1e25da1d0cceb1bba1c52007c08102aa07fc24688f902aa2414732800f126d0d26323825283ff1ba404041fb800e27b44c68155125207fc66183d313c9001e00381fb01020e8411b897719ea0d2222ec5b10c150e86040823709ea0f4425182d5196e1c743378cc909220c1c7458ecf056e3acc2288073016e15dc2de8cfb12ae407c1d0845d0a3204b2248c4c30dfe23e21e8c3d11a5d08de18582371a1507ee0fd800713da12441bb8968892327b42518081198624a424882cf135e130c65b901f05261c744f485770cde332476782b708a201cc05b86728923330c49489ed0946130c65b82930e3a15dc3378cc903c23b3c15b845100e602dc2de826d135e) (ReplayFast.packedGroup 6 0x175e0f4888884f30d0413c45b78882102222dc45b0e3509e615e82cd0eaa027c38887fd00e209e4003810d034233847d785ef03ee08f40c68d3b0622164c10f8da50d3a00a459286f108aa134a13cc08501b235ec11e816f04f2369404d8b21157616dc08d81170b1116de1d888a2824f11b4147871719e6049c2ea805309db13b431345b588ca3a1a140c0a50b3a221c20580770b560a042d445b18de21b9466384ca8b131e7461a4573910e1086205872d0b550f661bb889c82bb05741ec40db8ba2108406d8e3889e7109c81384f289ef1ff46dc42bd82be0af222fc0fd020612f4267809f067701c424d842709ee13f42f28644857b0af419d845f04d6154c58c8317020225e222fc2bd0676154c1bb893e86770cec080829705f6128c13584c11626134407683170e3a23fc3378cc9196a2a9c05b85bd07f10efe18b835d894a0be4589433b82020cec081800709822c6437f831712810af60af82bd0aa622b41df889d04d612841ae8b18877f128c77886ff062e1304457810b000d0af62a983bf04d602141ec846d1dae371c38e8721055633243a48aa70b7a0af44bc85ef1fc607da15ec2bd1df10efe2a9806d063a131c49f83bf0622117c00883d9128233840fb85731f5d117e0858f391282117c4a343bf847a076c26388eb164e05444a383bf002211b459443bf877e105a2b9c573033a168a1ecc4c1062e0bec25182b107b1142625c85088abb38742758d1e87f70fec6b2835f0ab9080610086be8b0f022c5324585862a0bc2045c08b0a15158e5338a6b071a296a2adc04906cd14fe29b85af0a7e3bca2a8cfd513c115166c18de28a7f2ecc2ed453586c206aa234c41d088d00760a0801c884711a4211447b85ee11ea298c2fb055a080470444af82fa02a400c437d839a1a9c1be44ad895a384a0eac0d3026505a62fe8e1681a7034c071801882cf0c1c12080b90b82098c2e186310532075431c40af82ce05a4359401f803e02bc65584af11be217c3168e59112a0d0446080f50b8a031427c8fe11b260cdc2c788a50bf615fc57a44af8afa396431786a9205613e46c9858f095d14be2628b7a895f0fb455a433d86020c1c44642e9877a13cc3b340af803e02bc19e82e911a6054c271889485d3007c19e82e90c5229742718ca5000e224446a8135095e01f42be841b077a13146f642e985d2007a296c3bd098a37ea27cc80114ba2c0a279c4c51ce10cf600f833d09f2234a19ec2e9067a2292174c2fb1ca21dbc3a4857d05d111ee71e8eb103fd007e471847b036e226c1e9801f117111ee47180af0a5a13cc07d88d901e202c40b682fb0cd611ec29185930b6e189a279c8d9117213cc471452d91561aec47145298f42001a0a0c1990582050481940318b8a00c2255c3070955142e6338c99072a299a27acce50a8e220219ac89111aa031445e40af815e18ac05680af066a163c27a862f1dfe229227ac0af066a163c3178f4887db01fc03e8888866b18bc19a40af89ea02bc47183ed08f70bec33585ef1e350fb6256857d119e0c5c21b40af89ea20041f685f3015e22942c7823d1e6904f61898256815f17cc45a82fb119a0c5c19286bf199219bc31486230baa11ec44a84b1027604f47598451016e01cc03b80750aee15ec2bc85bd1dfa230405780b90b8218e223dc6290c4a297425b847a81e30c4c07843ed90023c5428583ed1141142e17d8e510ee232f42be84ad09c610dc18b8769111d13d646c88d309ea13ec27188a289f71aec46944f98d76228a224c30f089113d67ed889089cf15fc47a44c9894614c222ec45d121e030449a445d817a02fc4dc437386e60dd422e44bf846a0faa250c5ef0c4e33842a882470701076e0ad80d903b6001a24ac5d10c251246260886888e70364239800708da131c2c7841509f1058e28784fb02c511ce0ad826b03b7131c20a846d16c506860ed81a11e950f6623683d888e30bbc1768286889305ec25342bd848e0af46ef42bb848e0aec07481aa87bf0f7c09140d981b21e8422488d3010a22940af837688930364224815d010a0bec085847105621ebc7eb447180da256a22fc2b108e6371a224c7a101b202140ad8418884b3cfc212414f862e053a20cc37712c90f764528e831129036606c83dd0d7602143d083f087bb131c20a808507b90fc60af88a281b3056c7bc85930986036477443ed862e0f321eec58f1e850f260cc81c687631674249436982aa22321a1c155111107a60f4864881b31c6c69a80d884ff01f403f88ea81af0c4c06b415182a209fa16fc2b305bd086e260821a82f304440bc408f85fe023a13ac30f04e90aa6232886484fb05547ed427388d20d0a135c085000d086e24f83688427054c1f64209817e26b20ffc2f71b1507ee302852c836716dc0ff418982662e841da41878a1a35820bccde51422286408d8a20828f16d42db860e810b369c04240ef89c2084a047c241017a0822045c3990726293a042ce750116021407781b2811702140ec81b303f60794229824b1ef217b40ba81890b9e022c2b1876b00520fc4263841500022da45b2827d0b5e14dc55f85db02f219043af408b836602147bc824b02ea173c0c4830f03f6131c20b80010d9217b412a81e504e600a45b48b450b5e202433f8751141e2d8a042c08b011e040c042408f828e06ca042c0850366)) (q (ReplayFast.packedGroup 6 0x92c4b381030436001a125c62b0c39086e2608203828a1bfa0f3c103000e130407181450202079c74183bf12b9079e37f88f681c7040c0a282030436001c26082a90e361c7437d866f1fce038c0f3421b828a00f410d800704631784154421b922613042d84203893e051400384c108ca0aa438e866f04063f9c17c8e87007a04044a6820b862e2c4a101c145000e0aa438e8cc91c52051400382a90e4e192c01e88ed0be20c5c080890883cf00f400385b5129d07561bb896683673f9c337871d093e32da0d1c37f0e32094c2c241a188ca0ef4265871b1a6a1bec204855519e505162518155028a23dc0c1862b0c4a164c0bc4145820606840818007028a040c00384c1007a069c0c041a188ca001a0c0c15f1215051626084cb0e361bec071c5c919e5006e38c801a81b711940d3403d830200f40a280db03b60fc40af84fa81b705bc6d240d788d6035a01ec2cf04aa004408e822901c60a2401e80da83271c4c114418382aa057c493418184aa0dc40084179860a372a0a2c255008600420a1c96708ca25a2094c3070cde33240c9813a8087010c167811d013a034c1448471025206e430786130c3e068c0da82328253010c16780da823b172c09440db813a075204dc4bd07c2080a021c2550022026c08e80db046a0364673830f03b2174404e804304f6082c0a1867103cd050e6c18da2808702740218671108d010e18781d900863a8c18781d9013a1cca00bcce509ea151c00b87d0823b036c06c80070982060c656809a81b70954008809b023a036c0b6411d8ba21c1a04dc09b01b2051412a8011023a0c3c0a141298b9e04a208ec09b098e10540ed8179098606cc0d0831109460474268871d0e4e0bec664864b064a186c18b8faf030106860ed81a08367130c2c6818383b6128c268871d0da20f741f6857d1d1905e62618255002205140ef81d90136076c06c82cd0472001c25184d10e3a1c9c66481790c960aec08e82fb0c360c9418b81818afa23320bcc2550022076417682ef02f2086a094c12902ea18920a2c09b098e0faa04dc09b04aa0514008417988da06ca04dc2550022026c670823103ed026e16682550022131c04d85fd0ace15940de80290a4e105c118817516762d8c58a8b53049627c4356409b84aa00440b7812905020274263809b04563de431380070322360c00a81830512055c0da81e102f215bc0d9825c813709540088129013a05bc04d818104ea05b400a883d05120a1c0d182ed0466187c128817483030954008816f0136072c0e4818104620f54313819102ae09dc0f04281810a145a094c5cf0b9617dc0944277898e15bc7b6409b859a060c785803b013509d60c0860c843736442eb41b388ca176c44b41a181320f741f68a82828702741128faf09fd04a60ba8626824f159c0e5411d8dfe228a073c465083602ec2df83730c66115c2ec84e881af128c1a3401181ae004415e80e712f613c415e801101ae039c49f811d1d0a23f208ec011057a035c073827712f5039e67d80e713123d6c13e890081cf33ec1678d231202055425280e704d6130416d40e79d0a250a06bc01101ce22b40ad80d70b1a23f410f8cf5127d039e1a080d780220af44bd80d7116211cc4c440d79162039c003846d0982056c269871d01ae24047438943061e12840d08d83107a0b346c840d78e3e002438d86fb1162001c23684c102b61bfc4a1867701223c3406b80b71316260410d85bd02520aac6ef817b024e09d2073c0851ef2250c2ee85931ba1004608e801101ce0af4064826b02860c2c08080fd0eaa1ff417881b30691050e087890b098212940aa84d10e421d2432f871b1a6a0a02064c59b062603f40808dbb0aae06cc0a182f10c4e1c640644285850a16aa08ec011057a039c1b483d10206001c263862b1a1a18942ea854d0b2636ec04f85a30aba0f1c17981dd02390bce26084a305e6119422d84ca87a3253c742890a86d3004407382bd0dd20ec44a742798b72094a13bc3d10b1e1ed426384151b762d9c55484e5014204bc534411d823a23b4732890e823b0554544807d00f6254a008c0e7057a004408e821f1179047600880e7023a087e1858caf1a8218ac0c3c3d71e79047600880e7057a09dc13c826b1216133439087490cbe1c6c69a869708da130411387110b3a102c08e85ab030e087a13bc2770b1a22f213bccc303b5004607382bd04ee09e41b4827704f2131c0088453098211b420c862b1a1a18942ea859307f116c637f88ec8833253c743890a802300443d0894f19ea242a1fcc3f9113e3a1444643f984f2131c008846d0946116c24842778b1a22f44a78de702b6128c37f857f0982333413b89ae87370dbc1cd4369913e33d444642f392223a144aa429786de31fa13cc15b06d106460438b890c4d039e13c8cfb05e60af413c819101ce17441fc41918206001c1678101052e128c260819108ca249c0aa82db9dd6388a0c8c4a30322055461a8eeb0e39064625184c10f76249c48b859d0636132c2d8871b0ee21a743a68d35043e35b411085a90b56102c438819105b614346ed86190e6e16fc30342f384f233ec13c82bd0206001c260810f1eb617cc0aa860b1d0a1194235827d12ce258c17984188c1717cc2528589186a0ff4149859d004a1c6c390857b1a6a1d2421045f3876223c22edccf5114d) (ReplayFast.packedGroup 6 0x4c05c818711220bfc25284c70e4a0a9c451807300fa09ac46984c11c3200c4222855e817302e406b84a5003609ac260827a81af035c080801b04d6128c17a84c100260cfc58984d1062e03840ea891a81af006c13584a305ea13040098b1301da0c5c08088fe8173061c0d380d7003609ac260833f028602e40eac08703cd02e60d38187003609ac1188301094613040428843012a157c38d871d0af615e469a866f19920c0c76980810c32030c05c80750b820dcc20581910b26169460e81bd1875050e00d81a7030e09ac11884a30982131c20a89e309a2021c38e866f19923b4c10e80b7000211342e683f481af0c042518143003609ac26084c703aa12e406b41d5803609ac260833f03aa26220a1c01b04d613040a181d5812a16742af871b0e420ff4443857b1a6a1d2403b8420834f061c00d826b0462004c18084a30982131c493833f0abe134449285770e3a036466486190b7a03940cf4157894609ea06cc0690431035e65b855f0e3a15dc33784ab0102126421a401381ae057c06b8543034e12ec0ab80070bda036420e8d7b1ef23a64009846282af13040d3824b02ae035c25182f5067e1bfc58980ed114a0c5c44e81751141069e1258157034e001c7bc85930926100c45341a7898208c437f88a682eb021c26385ef03ee2eac2c9817506be09f42bb85210b521d3c3258f110c1d055e0d3826b0982092c06b82f5098e128c14481d50122134438e87271992192c30c861b057216f42bb81dd05520f0c1af835707b6055c31381f30b4622cc2a7827683ab09ac14484a309820bd426887270c960ae413c8431067e0f7c46641a7849609ac26082311986076c19f88de827f0ddc45140d7830e04fc06b80851ef2164c00d815b0c860fc206bc13f030e001c12581a704ae0c4c0ea815b07e23dac06b88b111a2021c04e80931e01069e00384c1098e1ddc0ad81a683ab076c27d83f0834f069c46a413f84de17b47bc80d903aa35ec1e285df027e1b520eac26f0496061c04281d509463de42c98179051a228a137c2db030e001c260824b098e087c13783cf06021bfc04a855f11461c842bb86dd04fa0d2c1ab839b12c509f604382a9011a11841ac8f010932105c57f426f830e001c260824b043e0b6c25d826f0dfe128c04a88a312860aec38d872112c634d432f874904f909be0c380070982092c10f82db098e0244251830109a2157c38d871d0aee34d466481dd0c320eec1e185bd05520d7c0ab86270b2609ba13ec35704f90b6e00381870982092c10f8cc304620752125c2550036063c064421f83b60cfc46940d981b2021400d41e9807a0ddc44f41879ff614a410f801102b6128c0ed840d049611b428d84910e361a940f481871b4e23aa0c3c40d0c563c5c68685d51a820f040c388ee84fb1674052826f0b5201cc1dd85771f52126a0c3c30b030d087e13e801104aa087a0b3c31b02cd0a16142840a84fb163413e801b05b6055444542db84fa006c1d8834284fb163416d8011003600f419e83771112407c453801b04fa229426384c3012a16740fe871b07fa15dc69a85b685b7006c1ec42bd859e3dd40b642bb80b211dc2c442a9892e0772153ccb901010a5e2ea8a0881d703ac81d4209866a0824060c0bd0182249a018c453098e1ddc46a8011083600c2144c42b1dad0a1e25c85c68503122465b427b8912134213cc33f1169050e008901f131503fe20e80ff0285038638e87271992192c0ef80e084ef11ac14b4129896204a2137c4c30811038e16080e2813732b404d414189de050212ec15f1b8d0966251801e84a300444bf40b5816a09e2125c2550021076e08781da84170f9415342038a3a09620efc2f503bd035e26080d681b7130c06d41e38646077e18b8ee482e30bec2518b1281c717bc7c140e19c522472050c2e1066101ae21c8d2b04dd006e00d80e10ffa004403580e30206040401e84c7082a3bbc04c82d50c562db45568723189202840c58a6d00023b0457640e18496006e07180e10f3200f418a806b01c2131c20a858f047a1c440b88101003505c60de8c1081c3038c0ef80e1045239cc022817083bf01ac263841501c6027404b81df045200fc0b8c44d010f021c0b8862683bf038c04e809700d604cc60e848f013228ea079c90d1d162542035c06b01c6131c07e8143083e126416a862b04961c8c0798dbb03b901ae07184cf020601aa043c1710a0d01ae043806b007a0c541488a8c810f01ac043803d062a038c26384b901fa0a440a185e305e212640ef8097033e0d8422685f91f7a07741fb80390f4901ae071803d098e080c31383150aba1c6403581011f2d01ae17881e300d60772101c62701c605c40f3c0e50451050e25c849b078a1422072c0e506c21132071c20301c6040c12981e70202001c26084a30b1a09dc128820b02860972105c301041509de4e886f913c5080e0f380e304a600f4101425d8a06259a0f3c25d0206079a12ec0e30206001c23284c1093e131c129858d082a132c38d86fb19e61754313822b093e119426084cb0e3a332401e81a1085e057c5934253891a117a128c6bb12b9050e35d814284370c3468e420392aa1aec4dc41e78986001c23281a70021038e07184c1028b040c00340e3828a038c10d801103ce080c4b388f705aa18ac2528b410606388a10dc1e701c6)))) (q (q (ReplayFast.packedGroup 6 0x3ec0748311035601bc7d7427b81ce34c41cf4097812e032213cc2fb1c2509de1d7841284df0eb401f8e108497046c125426b88de35e2008c0110b4d09760088550803f004400f417f802205fa12cc0110db1066e008819a820f0044083425380223d52125c011172108c600888aa843f004445c421d802221ba10dc01108f10866008847c841f004423f420d8022261a103c011124107f600889a683e700444ea41e98022273a0f3c0111391078e00889f283c300444fb41db8022239a0e0c01113ad06ce00889ea834f00444cc41a3802224f20d0c01111b1063e00889e6830f00444f041838022207a0c0c01112b105d600889bc82e300444634169802227020afc0111361057600888e882b7004446741578022226a0aac01111b905460088960828700444b8413f802225aa09dc01112e904b600888fa822f004449540f3802224ca076c0110fa9039e008893881c3004448a40dd802224ea06dc011132d035e008890681a300444c740cb802227ba064c011136d02e60088992815b00444b6406980d208d40cc82c10ace012c0914069820208d40348413015a019451d40ad8b7601a411a817d041e06646e085210582012a034c3df046a06640568207038201a480540ad846a16ec0cc81d900d240ac6d1900b041a05f46e08521038901c60088103061e05ec16581011cc603f405680710e262a7c11487171b6205a42764071861e05ec2de811d0b9617dc04f8db1084e189c03885770936164c24e85a91996185204bc0111266407c4f94095802225ac4f38e65131d022e2c3808b072e142a042c0110bcd017e021814480b70bd40f1404380b60b3c06f8043031e032a02dc043091a0b5c02d85050086021402f8228810b010c09980dd01a205b2040c3170515016e02d80430022063c24689590d7626f202dc0430436040402d8043091a0044021818f0b1e066c20a80810d7627541568643188a164c60e40818022066c180896112e20ab418b84ac80b7016c021848d00db00447e6896a80b7063c021c86d0086016c7ad825080b73d6c021801104a603244de8e6512b1010e02d84530085016e008805b04aa03244a5806d133239cc26784f680db00442e284a904a6265c7b28e3b05ce0ba202dc06d0632094c080805b13fe077c35e86970d4a1bd42ea86270b26375c16c801113ee35144b8406d8022094c37483d313cd016e00883d313a9010e07e84b71b76027c739833a807b0e1402d4031802202b200dc1990ace071c03081aa80273dbc2de84468023004c018801b007a00447c08ce702da021408682cf023a3dd200dc15f0026061c021806d0036056c45e406d8026004466180850626063c0ed80070986095c12c88c10342230a021c155030100c601880430026025425180810062025c00d81e900da23b40a884c3196e25540b888870e3a021c18b80590cde253407985ef14a5025e009809509460204018826b0982025c268871d0e4219bc32f80b908da027417d855f02ba15dc12e80a7022e04ec06b89088173004c04a84a304d6130404084d10e4e192c39087490e3a3324337871b1a6a2a9c05c888d196a0d7418b8327110e22ec0fb8593050902e60408013012a128c13584c109a21c746648aa70b7a0bec2af85790af615dc393864b0e421d24337871b0df6025c2638b19064e0c5c155810112121ffc7678cb500e601dc03a80b7017207e44d140b98b7a119420d85bf01760dcc22b85d51e65025e13584c100260254251808103b632dc38d871d0e4234d4337874905f6285c2af890f0af62c64767831700ee26840fb85930ae502560408013030e025c00d8de703d2025400384a300da130c58983170216253204ac0970036004c0408095006212f40f48ed70e4e192c0c38de71e761c74664871b0982114c19282e30946132437f8577129a07840ba80e30282255412684f2812f0204018801304d6130466181db031e0cbc460409583b6006c44f86011181020600981870062131c04084c3012a0ddc38d871d129e34d437d866f199209ac04b890b05263b3c22882b70aee15ec2bc807300ee01d42de80b7017208240ee812d07760d5c3e389a8817302dc2de81870026200c2638101133a02e40fc89ac8173130c232841b01ce0dd422c40978026061c018808106ee330c4a740818026061c0ed89ab117a3f6c00d818f121500c600880138026061c018810f010236942a140818026061c018810f1b4a128c2128013030e00c40ed80810602043c6d2825509860ddc146855f11e2249c2bb84b9010e08d4806816d0166111a040c013030e00c40878da503b6095470c80810a3602f4003826b1af608f41f940818026061c018810f1b4a0c041468081124d00c6009818700623694018815f006205540098031030e0c040818007098e036c0c18191010202741148087012e0394226841506b609dc5774081898e240404f8dbb0b3a0f4c03881fd088a2492018c08109460a04018408181720204009809d094600c417a84c306ee2bec19f855f11120c5c44a8577111e035e0fb81ab04564032040c031002609540c3808101ae001c1358f79021604240d140d78982055a040c0310172004c2a9888a806302e400981871122129417f8031013a06cc261809511aa157c09f821f0e3a021c2bb80850cde3b4c04080b700e604b429a82868063) (q (ReplayFast.packedGroup 6 0x16a04cc34d00b5023618c843680f315fc0ff405b80b602640468fdb00f1016e02d809713b63c740c34099812e016c0c3862900b6025c0c3808d00f212c409a86250b263c7426d89db096627741de80ad0132277a056c41b0a5d026604b808d035d025e1428246811b163402d81871cda016c04685930c86330c4b1408d811a016c2c68186811b0234317805b13b6016c27186bb12c50236209844a80fb38647c6405b94ea016c0a9809900be01e202dc08d00fa05fc18e8107012e017c0aa82df03c60bd479d86c100121b0c3a48291015a0b143e685d50c4e03cc2c9805b024a1e4c2d540ad811a01f418b83cd019605fc18e8107012e017c0aa82f51e761b0c3a486bf0d42090414882dd015a0c4c33b8091016e09a42ce80eb0b5205cc0e68e20811b025c062831d020e017c148817f064e1af435f86c31a6a33243a490210bde032c0468ff5032d023618e817f020e025c02f8291064e1afc66490210196024404680ad05ba048c05c4197882e07dc0858593000e16a4262857707f607742d083bb1f7202e2079c17f063a041c04b805f05220c9c35f8cc92042032c34980b70cee02b42bf8d890b7a099c20b81ef000201cc28c875c818b025c02f815502fe0b7c0f14097812e0c5c18c807d012a02e204bc17f00f212c417a8107079a025c0658437064a12e42bb86bf095619bc24c84351d9d02660ac8154802300440ab8171018a076a008c011044a038203cc079124603cc0db8079124603cc0cb89310132224c1398cab125d06de135890c835f040c3ed419794ba03ca03cc0991126065c17d80f3100218a4736807d0c46153418b8f3b0562175435e86bf058a1a943498cc9121a0a74172823f048a01e41c088f280f315fc2d981f11b120cc425480790405065e18e87db013303cc04c8f1d1259026631480990ada248a04cca5f125e02643b786951cba1d0c185812d0a2608e204ccf250afa248c1278e6b121901f60f481af138a14cc0d789c503d206dc2c68919029a232c0cb81af138a163448c89cb0afa01f42c7809908262aa20dbc1af138a06dc2c68918836f06bc4e281e904d632ac4cf901f139906be17d81e90c5206bc18489ca835f3c740f440c981920a842f68bbb0c4d032669d80c883270b44195829f045903260d781ad076e064c150818d05560b5c16682d3036e07a40aa80c9030e090417a831705323a6c14341b7977639b20c9c1af035a0a2a010ccd70a56008421f83c306cd064606c809e82c306644fe8122823b04740c9412787de1cfa078c0f102be0be407040f185ea0bfc08b40e5883a17b430784631aea1132058c56102fa071a04accaf05b6042c0038453032207dc2f7822b164a00a422a8b288127025409f8093022e01ac0788cc10162074a049c095027e04dc04981071f02047415e80fa8127025409f81b7031e04dc0af80930442021c0ea81a1017a10cc2bb8235201a378c7808417157d024e049810302c2017c08b815f012a06dc0808229027e063c0f3824101ca06cc6ff841b018a0aac3e5823500ba05f42338127030d039604380e48127057c0d080fb04ae042c0b08273036604f4049425783420a9c12b831305c3025409f42db820203ea0bdc107044101ae035817b097a01b4167c18f02be0c04167406d831e01b429183d307aa03420bdc17b05b3040c07d417b820e0b6a035c16100d6057c04a817b027d01ae16c805f022e040404a81e700d606dc0c7406b84820c0424e83cb097206cc06285c51c52106c3b687cb0d461bdc233806a85b7045c7ed82210972063a16cc1a104e606cc25d84b9022e03ec138cfdb031d05ee187817b059a01c40d0806f04e10b3e2f68f1b0cd50b2e2c084e6858f06047188174857715fc0c042098b1e066c62240c18412030448542b982b219d203fc07f08b90aa615882b303f90a9e0af81b3046e079a149c2b30cf640840f0429182aa032415981868357087c0d581a6844b02fc0b4407f80fa01fc096409b820e056407d809b003d08860af8117203e06ca100c2f902a615a415c41e58ace0d5c1da401b8582006a04ac09501a705ac0fb409581a606840f281e7089e045c04a81b3046e057c04d806c812b12ec04980951c3235ec7c64093813a174c049806d010e08bc059903881a705ac08180070402034407e816d008600c431380d3052207942fe85ff0bd6179418a881705e20614112901281a7189c04e80070086045c03d803101a6088432e80a300a617fc0994221800e010c3a581168403167408081e70636073c08180070086045c03d8221156e1a620ffc319039e08040ff428d9e4a039a145c56314d60e641c78c8085133a64719426b8c5e2142096c289025a09ac31b859314ba0d04655832d11f223b447b88f5060217142968e0a851304b413582859b6a397c71a426b91e20a144448159025a2974314880111f218944778593056232c4360800905f619ac47a832d04d623ca143c3170562056418f4285825a040c47c86291c6a189425a859311ea0ef426284091e561baa140c3ff02d109fe6788eb2847308e4123c62b006108e6123823b04721634475862f036e3c644a2427d94fe2a7408d8aae848f18bc11d8239195616346dd87110ffa0b1c1238f190b1d091e2bf8b7d156a2be413f81391e32240a0d5c20d046e0942074ccc301f501be123810f020e) (ReplayFast.packedGroup 6 0x7c018862b034204640b784bd002207dc6c1810d1e963e3404080150f2a0f8c0754119848e03ea072cf1d003d012e11a82c101ca0664091900d00961584270411583fe07a40a081b717fd032606c8b2480ab018c75f82d70c2204140c440518172079c157815e809f0364003404d943a04fc50d4045808a2a8c0a08aa4808b05e40db8aa08087010c003403d808a0fa46d1402b805605e409f8c768057328c0a08c70804f18a4311402583fa407c0e0400180a228a45c9811f00a228a40008b8f004e2e4c0158b8d00b60ecc0128b9504b2007c5ce840f043100065c98051145200ac5c6805b004a2e541d18000805700945ca805114522e4c0158025172a0ea4000402b82f634dc5c7402580560154026873b004a00f2026c02b009a01445148b9302120154430850d172e0f9c000404d80a228a45c981090ab214e429d8b8f170a0e74064402580a228a40128a8b07d2000201ec6e31bd601445148b93021201345c2811503ba00f42298d3b009e2e3a08ac051038e28a2026c05114522e4c084804d023e00f2015c055079601445148b9302122e3408c802b0a22357c69081d280ab2e4c08a8b8d02320e0c56680510ab2072c0288a2900aa2e4a08cc55900a228a45c98109076a14dc0828b9c822b01445148b93021204545d08acd0232007c0138b8f073a0002064c0c90395045602885591736143c0e58115171e01445148b9302120e740648b850a76218439d8deb08022b3402ac13100a904560288a291726009c02ac11f003d0146000821317260ebc1d283ab172a2e3c5c680511716092c566805508aa04546e98b9c80ab2e4c10983af172a0eac5c683a5171e14e46af8213172601445c587391aba08940ee405180aa2b3410d811504260e945c781ad170a01441d78b950a72070c36d873b07562e346af8b92822b114c76040558426018c02a840f003e2e4c08a8afc8437084c1d28b8f04360a3c1d78b950a7206b45c280510eb2070a02ac21300620ebc5ca83ab171a14441d28b8f172606b45c280550bfe2e7210dcb9308aa0a8c5ce42139726084c5c78179172a2e7c10d86091715086e5c98213171e05e45ca8b9f0bfa2e740d88b85052a16445c98213171e05e45ca813f171a2e7c2fe8b9d08aa033c21486891aba086c112c12115f9084e6ac80010fd22e645c98549172a06dc5c68ea10b4a2e5a0e3cb93023f047c57e4027972605ec00081c7171a0ea402981cb009e2e545c98213021e04c45668027007a37ac39d870f0bf62e6a109c10f04262e4a0e3c10f1726084c1b6805306960ed40878b930bf22e6c2168e151a4e071a10cc5fd0061084e12c8b9c841f03645fe420984122d5c5b7813f169108261048179036e2d0a104cb5502822d1a101cbc1175e04fc5d441ff97ee300409f8c1883d32fd40bc8bf083c72f2c09f8bc883bb0e1410c41d3870a0d420e3c385041d070e1c2837880b70e5402d41b78726016a0d7c46f00b5065e233805a830f0e4402d417b871e016a0bcc38d00b505961c5805a82830e2402d413f870e016a084c39900b503fe6ab8d3c80ab0e3402a40c181820cd207ac2d71465039627e8140819f1494137408b862e14c2036c731011500a6292855a802329740084013801a34c40674011802600442f6841d08c600c4036845302063de408585930daa02e41c280e50c0a3dcc00f841502b20c9c36187490b562da429f802881cb01b400881030026042c05c85ed083a118c7bc86d50a9e00c407a80e51f9e070c30184150ae2310c56f8c47188210fc29b8383185d03d620e84630a9e03d40e184431d3103d67c486d481ab102c24584068023004c73a8f7900da1e84081810b0172004406a801f082a056415c8b271676014c11586090116152c3fe836a802301b40818013021602e47bc8bdd1cea1e842f6845305b203d40088029064e2ae455e8abb0d7a05942a086090c0a08ac34b8ac3158e094c0d5850f0b5e35b42c540d582122f741f08cc3045e035424787610076011c51d84171dc218240e240f3803e02e415980691bce19ac0ba401380da1e84009805f034203cc15381b3059e17d42548593198605e409f40f38f4201ac2f6841d01e63de4049828880271e8408b82d9002605ec07f827080271e8416c806d04421e84036815f022e068405e82d9083a01ac0094081817205c411881db0102056a05cc2a9017101b652e87a100da061c0838ef5097a01ac0ac805f003d037e208820880db29743d0806d02de061a036c0df14ba1e8400f8187020e056403640df8f42297406f818785b2041a0bfcdcf165d055623a805a826f02ac3178567026e04bc169858d1fbe12546f84137826e05541da80ad081e2e820aac62f020a184416a82c90b1a32ac07a41378c5e184c16a82bf0592163407a8545096611a202cc05900b50496438805a81e710742ef849a8117022c1dc805a81b30dbc02d40559d4a380452c400d848e0534083815f026e03c40c180f304260c940ba86bf0d8619bc32f87490aea05a411380a5014e016c03d807500ee01541ab8181001a094404f859d20020362006c09d046a2c8c1a783390d962bf4257800c81e7041c0af8137062e0c640fe809504a1030608780c0817f02f405f895481d71d846c180148197041c0b780fa818b360c03240b982b60ab40b840ad876e0a2c02d4017802e))) (q (q (ReplayFast.packedGroup 6 0x1b040048041013a024435f86a1010a043c00687170076023c33b8079047a159c0d581fb1e01023e087802f01423cc404740798062003438b8677047a159c0fd8f0100f201a201dc253020e007401d82dd0cee054204ec06f020e091c02883270d7e02446648085013a011c10e80db062e1f3401d829301d212ec0a18313029601cc330409d80de041c12380511e5902460378107048e01440488011021e0034581409180de041c19380b90d7e332404682c700de041c05c8011000e0c9c04681810d82002402086bf1992021414080871e010236042806f0cee12fa028c10f001a0142042c011001a043c5ac406f829a00bc2c6814d005e0564170831301a901a60c08237027501562b38054808f00340f9401d801a083200dcad5027e2b4a006ccaf001a01a4023809300360f7c6568101010e17bc0fb82c114a6164c07980de8037011c034810103ee16842cf80e3003a0bac126801a808f0034034813d001a01a43fe8cad02020b8411e81f7002a0b042a5855d02b2062c6dd835316420acc0c0403b805e216c05c400d801a0b040858007020232bc00a815900de0382006c00d020232bc083803b01260f7c0cc8085058200440fb80e3002a090c003859305d60934335801b0336078473d817480370b042b284bd0246027411781850296006c6fb83c8807700340468313195e041c08080150022001c0fb82c10bde164c070803b056605a41288b2f09520bec33583190d7a10dc0ba8697008d00ee657810702020054008800701c207dc2c985ef001a0b040468313064e1af435f8697199200ec0b482511e4a12a418c8175086e011e1be8677012215dc1998dbc807732bc0838101002a004400380e1064e07dc2c985ef001a023435f8cc90d7a1a5c16083131e4a09cc0f081a70cee024418c8dbd06fa011c01d80b11ade03ba070c1b304e6057a046c107195e0b840808015011a0acc11e825a811b05a415d825109520232058c2c1033a02c2006c101195e003206ec0d91909035e06c8bfe80930f6c024843d17b503562c6806b0292163403584dc81a705340ac89248197017411440a581a6032c052817918b9034e6358ca10282321a02dcbfb181604fc60f404d809a28845a3816516a90136026805b02f62d0a01bc03706a902fe5f08be3027e2f9a05ec0bd18ca293c0bd8c56817b02f402d816518fd02f652d813f14c902960658c74813f0b2c0964095817e04b2045ca2102f22872034c101001b01a407d80150bde00bc00680bd06063dbc32e85bd14a601640534069811603c401780fb0216001c03481a102be108c80d80bd0366063c0fb887504462e2412e805303c901a619386bf0cde0adc00a80bd001900be0528095013e081c069802f025a091c08b806901ae0c6413d40a5848e027c10380d3020e038408b82b30202055a04ac247013e081c069810701c2045c04a80d7063219ec06e810b0cea014c0fb82c10b262e240bf81e5030e0d1204fc0d3048e045c08380e10022027c06b84310d7e33241568317051e0a3433d80dd010e075425c8f8d0932111a04fc217051e029404f80111e9502960878247022e034c08380e108621b0c3a4865f0d7a34d42ce84d5014e02942d4826501a9034e123811701f6034c07280e105b2040410381df0d7a1a9437a85d50c4e2e243fe824701c20b640d184c501fa040410380d301ae045c0ef86bd1a6a16746be812501ce173403181e501f1039612380fb005e01c409640d3805e04b403880d3040e091c08b80e1055a09040788317005e04b411a83210d7a1a94114817d00ba0a640c6902c81a700bc09682c3046a0582045c2db020d01060d78059025500be01780d3040d00be1238117005e0ac4156815701c20474072402f8afe091c08b831705ee0a0c13c86bf0952332430b802f048e045c18b82830d861d247818247022e0c5c14186c30e9216a41238117062e0a0c36187490d7a1a9407686270baa16542cc829b0b5a09041228162805f091c08b82f70afe0c5c14186bf1992185c36187490d7a34d413c8481090a03b429e80e9005e074404580410e063094202408b805e074417280ed048e045c2bf831705061b0c3a4853d05ee1afc66486170d7a1a9413c84a90116160c2d7829c8117143c2d6402f81da091c08b857f062e0a0c36187490a7a0bdc35f8cc90c2e1a4c35e82790952121c24281f101161acc0f6802f048a147407585950b0503ae29e86b70bd2336a074c57f062e0a0c36187490a7a0bdc35f8cc90c2e1a4c13c8487090a1af423d8079039e1ecc01786b30a3a09140bb86790bd2165c2b540e59ed6035a065c1b7027e324205cc00d01c1028612380fb044202e405080cb01ba07040b4831710b5032e16f81fd029e0382050c15702b6076c07b81708137290c01840819e3200c2025c3db08790056072801f010200c431580cb02e2005407481a10022001c0ec804b046a056c05c80ff062e19d433d805303b6079420b820e810313e400f821f0022057426280150062167431581a101d2026c59783190f2205c435e86c3086e1aac69a865f0aee171420480a50882076a00ac01501ca08c200ac0e5002a041c0b880310afe18ac0d080810b2616a42bf82fd0e8e1d3c3498cc90c963624192832704c20282040c0310c56068400a810702e207dc313815b0baa0b1200ac16b01ca) (ReplayFast.packedGroup 6 0x5c00c82d3059a0b04209805107b60f9c006800f062a40346db816c801f0b34169823506290036209801707b6003c716800c801f02d4007400d802e00f401184a7014e3af400640239d6a341428c40218a4e002c16b81bb00ca00fc08a401985ae0232009c14d124d002e30480b900d1001e040801e800b0fa403e80770622012c1054003822a005c0dd80a30422001c00180dd004e045400180c3000e065c06c8c5b000a080c28f8d710d0235ac3678036800b06d400b40038042005c08a8005016206dc0bc8003036a2e8a001c0270026001c0cb8017022a35fc12f80330d5e19fc1478667019a02a406282090006011401c80cb003208f40448412800b00840098017022a009c011804f18b200b45d68d7f04be19e433e867f0d8e19643338b1b005e2f5c29d8209000a323c02283ef0086081405282b50b4a0a54644861f0055001601a81390006031c04c8005001606543d58082805f04540d48016805b02ec00b4021802e04540dd80210145008e572814115d1004e00b811500e200540dd80a300260086104801b8242044c05b40138422005a000c0630002006c08180070046356c00981031ab6001c06b80010206356c08a83db07d23a8401f800700a20b5c097819702f22f8c56a8c03152202f400780b30032019c010802d08761cba016c2d70002183a010c0210a9a3012010c3cb0042301c131857f0059008e16b8001025e0254057401b85ae000409781030826303460780af02f200fc1b38bfd09d60dea000c14501a2114c1d380c908a60e9c06880d7025e0b5c00d81b900021d941e580cf0852149401f807508a60e9c02e807b033e3a841f485fd00ce00bc0118be31522069402d4023885211540118bed152e07ac02dc25f0059006e0688453074e035c0688453074e006c5f8845517f217f402d401b81a204fc22983a7025e006c16b80bf021e06c40f181b90002097c6b8867f16360ad414a8c0b0bfa3022068c453074e0ebc6068bfd08aa01a42fe8c14815f30345f98c0f17ca092c56b407180e202bc03180db082502be16a804101a2035408180ae81a30b5406840d585aa035406dc04101010356038841304ee03460508132817b2c940bc8b2a8117022c5118b6f02f62d5a016c02d0272000c32d80828063163c13e803b006229f204fc211013d02be30886131a36034400b406d80da02f204ac09500e60d9204ac05100b901260ac80c0806315fc04a4023804608540184029809200a2015c02b191900360068c1a814f07140e582c117750036053817b0019029e51c81791479028e05780a68117022c084818716a9015e02b836306ca13ac6ac80ac804f028c01340d18eb604ca061c0b115e102be0578c4b027e30ca05dc1b5022902be1b68141015d029e0538c3a8173017c0288412814f30b40db8c388147028c0538c66816f2ba4572814115e102c6058813f036e2baa058cae702f22b8a057cc3102f230b2053c13f1901028e0138179036e315a013cc6518fe050464c4009804e0022050c1370011027e0938008813b1d04004409394be0022048ce6d0011023e4368008811b13e4004400f801e0022043c32d0011021628a800880fb3144004407b994a002203cce35001101de39f800880eb36bc00440739bc20022038cdb5001101be259800880d718a4004406989be002202fc4db0011017626c800880a7135c0044051896a0022023cb53027e2d12020c62f001100ee0a6809e80631154003402f95b22b6c22a8ad4804b00241898df4802f0ed400b401d9a8e0022009c0d9180100360848c008013091c009800901260342004c031042e003438b801305c2007412a80090342017c078802f0022001c01d86eb01fa009416b80f50ace051c0fa4031842e003438b8013003a095400481a100be00bc0788031007733247148e511d6606cc0c78577032100c6009800903420b5c008865d0e8e00c40e48559090606f2018c00d002600240d0805f005e014c03180a7014604e4760841715ad00760098009003a091c0d0807105c100962ce8124803b004c004803102be05c42788181057600740178d0f19d601ec081825104721dbc1d086950e9207340f785a902e609fc2c982290ab208cc02e819303950076009858d02bd004e0048011000e00540068043005e0be40a981070026060c0fe83171fb612c419286ab086e05d435e86bf0b7a15dc2bd85790df619bc15b8ecf016e01cc03b807503f205a420d81290b7e02ec262837308b1004e0088009002a010c0178153020e003400980251fb612c402381d504a600743558437040216f4131857704da1982009c01100120054021802f000e0be40a982ad1fae1afc664866f0d7a1a9418b813508a23acc67a82b71d9e02bc2bc80750186170c2e0824105f20c5c09a86310dea059c2ec81d6801300441238009001a079c03781070126034418d815f021e01ac180801300fa063a009d0210cd61d9c2c986a5052e189a004c085048e01bc0838011000e014419386bf0d8633243a480910076003416f8069010e0024780804100f2004c0174041a04207ca004c3270d8200240204079810e01bc19386c100121b0c3a480850022001c1628041011a1754780819b1e3d01a6006806f020e043c050800d00de041c0e082c5011a17547908068807700c4008800700de041c1238051064e)) (q (ReplayFast.packedGroup 4 0x272003c00700a2021c02f809f00ca37dc01f801502b205340048603089a09d400580491216055450a40098422019401f801b0145000e0038413003e01840018009011e053406986bb0259002600f814d02b2001c00e80d3002615f40b68449012601ac04880ab01823bec71b8af8800700441948249021a3b04012902a800300240318001020600840df802b00050026007810f004e008a002c00d05ae023c0028087003e05340ac80070012034c2ff82a300261aec03d8017025a002c00c82371f02242a010c10500110036006810f00520084046400d801a003c00a402980d62cd2007c06b001d00861158090801b001400680150206356c014807900a201bc010841306ca011a014c1031ab6008c099808b009a0144014805c801b043c006802b8826009e0288078801b0164002800d1bee287a011c01f0826040c039805700d900865bb805316c5006603586a8802f23240a6891680270f4c480400785a6010403d80411ff2004c00b80410c26025c04d8007010a0d0419b8dbb054a08ec018807f159600ec57c40178142025a009c567012d001e0208071000d003e04d8054801b2d8c55f811b1675000e05680950005002e0ac8012800b002c2938005015a0b5c2808026800b0b5c293800b004200342098005002d0036293800b0042) (ReplayFast.packedGroup 0 0x340028001002a000c08880ab0031000e01080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26772 : (runProg 6 (evenMask 217) (s26772,get4 s26772 0) p26772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s26772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1135,(R (R Z6321 u80 80) u108 108),Z1135,Z1135⟩,⟨Z1976,(R Z7654 u24 24),Z1976,Z1976⟩,(R u124 Z3087 124)⟩,⟨⟨Z267,Z4656,Z267,Z267⟩,⟨Z1353,(R (R Z6934 u24 24) u80 80),Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R Z7770 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3495⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z5104,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z7402 u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2517 113),Z3721⟩,⟨⟨(R u84 Z923 84),Z5521,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1815 u67 67),(R Z7486 u80 80),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u56 Z2750 56),Z4063⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4450,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1172 u7 7) u24 24),(R (R Z6786 u80 80) u108 108),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨(R u109 Z2116 109),(R (R Z7677 u24 24) u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R u8 Z364 8),Z4954,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u75 Z1394 75),Z6992,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u45 Z2331 45),(R Z7818 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩,⟨⟨Z584,Z5133,Z584,Z584⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7423 u24 24) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2549 113),Z3761⟩,⟨⟨(R u84 Z1016 84),Z5589,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1848,(R Z7514 u40 40),Z1848,Z1848⟩,(R u127 Z2831 127),Z4098⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4520,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R (R Z6828 u24 24) u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R (R Z7705 u40 40) u108 108),Z2180,Z2180⟩,Z3328⟩,⟨⟨Z475,Z4982,Z475,Z475⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7195 u80 80) u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u45 Z2383 45),Z3616⟩,⟨⟨Z714,Z5419,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7443 u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2590 49),Z3806⟩,⟨⟨(R u84 Z1036 84),Z5633,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7546 u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u62 Z2953 62),Z4148⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4570,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1322,Z6851,Z1322,Z1322⟩,⟨(R u75 Z2235 75),Z7739,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3397⟩,⟨⟨Z498,Z5023,Z498,Z498⟩,⟨(R u29 Z1474 29),(R Z7241 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2490 49),Z3672⟩,⟨⟨Z830,Z5449,Z830,Z830⟩,⟨Z1756,(R (R Z7460 u64 64) u80 80),Z1756,Z1756⟩,(R u124 (R u84 Z2663 84) 124),Z3861⟩,⟨⟨(R u93 Z1083 93),Z5712,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R Z7633 u24 24),Z1956,Z1956⟩,(R Z3023 u60 60),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,(R (R Z6489 u24 24) u64 64),Z1139,Z1139⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u40 40),(R Z7658 u24 24),(R (R u39 (R Z2001 u7 7) 39) u40 40),(R (R u39 (R Z2001 u7 7) 39) u40 40)⟩,(R u124 Z3096 124)⟩,⟨⟨Z283,Z4906,Z283,Z283⟩,⟨Z1357,(R (R Z6945 u64 64) u80 80),Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R Z7778 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3503⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z5115,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨(R u93 Z1527 93),(R Z7406 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2521 113),Z3730⟩,⟨⟨Z927,Z5533,Z927,Z927⟩,⟨Z1821,(R Z7493 u40 40),Z1821,Z1821⟩,(R (R Z2781 u120 120) u126 126),Z4075⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4474,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R Z6794 u24 24),Z1181,Z1181⟩,⟨Z2136,(R (R Z7686 u24 24) u64 64),Z2136,Z2136⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z406,Z4960,Z406,Z406⟩,⟨(R Z1408 u95 95),(R Z7011 u40 40),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7831 u64 64) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3575⟩,⟨⟨(R Z588 u11 11),Z5142,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R (R Z7427 u24 24) u80 80) u108 108),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u113 Z2554 113),Z3765⟩,⟨⟨(R u84 Z1021 84),Z5598,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1856,Z7525,Z1856,Z1856⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z4103⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4529,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R Z6832 u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),(R (R Z7711 u40 40) u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3337⟩,⟨⟨Z481,Z4991,Z481,Z481⟩,⟨(R u124 Z1452 124),(R Z7200 u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,Z2442,Z3620⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5425,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7447 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2604 113),Z3829⟩,⟨⟨(R u84 Z1040 84),Z5658,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1920 u103 103),(R Z7568 u24 24),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2975 124),Z4155⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4596,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1328,(R Z6858 u40 40),Z1328,Z1328⟩,⟨Z2246,(R Z7748 u108 108),Z2246,Z2246⟩,Z3433⟩,⟨⟨Z502,Z5042,Z502,Z502⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7258 u108 108),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2505 49),Z3680⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5458,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1762,(R (R Z7465 u40 40) u80 80),Z1762,Z1762⟩,(R u49 Z2687 49),Z3874⟩,⟨⟨Z1102,Z5732,Z1102,Z1102⟩,⟨Z1963,(R Z7638 u24 24),Z1963,Z1963⟩,(R u124 Z3029 124),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,(R Z6749 u80 80),Z1145,Z1145⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7662 u24 24) u40 40),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z293,Z4910,Z293,Z293⟩,⟨Z1362,(R Z6973 u24 24),Z1362,Z1362⟩,⟨(R u45 Z2310 45),Z7782,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3527⟩,⟨⟨Z576,Z5120,Z576,Z576⟩,⟨(R u93 Z1532 93),(R Z7413 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2525 49),Z3737⟩,⟨⟨Z954,Z5545,Z954,Z954⟩,⟨Z1828,(R (R Z7504 u24 24) u40 40),Z1828,Z1828⟩,(R (R Z2786 u120 120) u126 126),Z4082⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1193 71),(R Z6805 u64 64),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2152,(R Z7690 u108 108),Z2152,Z2152⟩,Z3317⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4968,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1419,(R (R Z7021 u64 64) u108 108),Z1419,Z1419⟩,(R u62 (R u45 Z2339 45) 62),Z3585⟩,⟨⟨(R u75 Z594 75),Z5151,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R Z1654 u95 95),(R (R Z7431 u24 24) u80 80),(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z2574,Z3773⟩,⟨⟨(R u84 Z1025 84),Z5603,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1865 u108 108),(R Z7538 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2921 113),Z4135⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4533,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R Z6841 u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),Z7725,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3352⟩,⟨⟨Z486,Z5002,Z486,Z486⟩,⟨(R u84 Z1456 84),(R Z7227 u24 24),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R Z2459 u40 40) u64 64),Z3639⟩,⟨⟨Z790,Z5433,Z790,Z790⟩,⟨Z1735,(R (R Z7452 u64 64) u80 80),Z1735,Z1735⟩,(R u113 Z2614 113),Z3847⟩,⟨⟨(R u29 Z1051 29),Z5673,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1946 u40 40),(R Z7587 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u124 Z2988 124),Z4164⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4602,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1335,(R Z6864 u108 108),Z1335,Z1335⟩,⟨Z2253,(R Z7752 u108 108),Z2253,Z2253⟩,Z3454⟩,⟨⟨Z506,Z5091,Z506,Z506⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z7272 u108 108),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,(R u113 Z2509 113),Z3686⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5476,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1771 39),(R (R Z7469 u80 80) u108 108),(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R u113 Z2719 113),Z3878⟩,⟨⟨(R Z1119 u24 24),Z5768,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,(R Z7643 u24 24),Z1967,Z1967⟩,(R u124 Z3034 124),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R Z6782 u80 80),Z1161,Z1161⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7667 u24 24) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R Z297 u72 72),Z4915,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1381 u11 11),(R (R Z6981 u24 24) u64 64),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u109 Z2322 109),(R (R Z7797 u40 40) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3538⟩,⟨⟨Z580,Z5128,Z580,Z580⟩,⟨(R u29 Z1555 29),(R Z7417 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2529 49),Z3756⟩,⟨⟨(R u84 Z967 84),Z5567,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1838,(R Z7508 u24 24),Z1838,Z1838⟩,(R u56 (R u39 Z2793 39) 56),Z4094⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1232 84),(R Z6820 u24 24),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2161,(R Z7698 u108 108),Z2161,Z2161⟩,Z3324⟩,⟨⟨Z465,Z4974,Z465,Z465⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z7189 u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 Z2360 109),Z3596⟩,⟨⟨Z682,Z5160,Z682,Z682⟩,⟨Z1659,(R Z7435 u80 80),Z1659,Z1659⟩,(R u49 Z2578 49),Z3797⟩,⟨⟨(R u84 Z1031 84),Z5618,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1870 u108 108),(R Z7542 u40 40),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2939 113),Z4143⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4556,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1316,(R Z6847 u64 64),Z1316,Z1316⟩,⟨(R Z2211 u11 11),(R Z7734 u108 108),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3375⟩,⟨⟨Z492,Z5007,Z492,Z492⟩,⟨(R u29 Z1468 29),(R (R Z7231 u24 24) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2483 u80 80) u108 108) u111 111),Z3647⟩,⟨⟨(R u8 Z794 8),Z5438,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1750,(R Z7456 u80 80),Z1750,Z1750⟩,Z2628,Z3854⟩,⟨⟨(R u93 Z1070 93),Z5693,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1950 u40 40),(R Z7612 u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3019,Z4171⟩⟩,⟨⟨⟨(R u8 Z259 8),Z4651,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1343,Z6876,Z1343,Z1343⟩,⟨(R Z2265 u60 60),(R Z7758 u64 64),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3488⟩,⟨⟨Z510,Z5096,Z510,Z510⟩,⟨(R u29 Z1503 29),(R Z7286 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2513 113),Z3715⟩,⟨⟨Z908,Z5509,Z908,Z908⟩,⟨Z1789,(R Z7477 u80 80),Z1789,Z1789⟩,(R u62 (R u56 Z2736 56) 62),Z3950⟩,⟨⟨Z1125,Z5802,Z1125,Z1125⟩,⟨Z1972,(R Z7650 u24 24),Z1972,Z1972⟩,(R u124 Z3080 124),Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4425,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1136,(R Z6329 u80 80),Z1136,Z1136⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7655 u24 24),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u124 Z3089 124)⟩,⟨⟨Z272,Z4673,Z272,Z272⟩,⟨Z1354,(R (R Z6938 u40 40) u80 80),Z1354,Z1354⟩,⟨(R u45 Z2298 45),(R (R Z7775 u40 40) u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3496⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z5106,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R u29 Z1508 29),(R (R Z7403 u40 40) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2518 113),Z3725⟩,⟨⟨(R u84 Z924 84),Z5525,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z7488 u64 64) u80 80),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u62 Z2754 62),Z4070⟩⟩,⟨⟨⟨Z35,Z4451,Z35,Z35⟩,⟨(R (R Z1173 u7 7) u24 24),(R Z6787 u80 80),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u109 Z2121 109),(R Z7679 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),Z4955,(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40)⟩,⟨(R u75 Z1396 75),(R Z6994 u108 108),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7821 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3566⟩,⟨⟨Z585,Z5138,Z585,Z585⟩,⟨(R Z1629 u64 64),(R (R Z7424 u24 24) u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2550 113),Z3762⟩,⟨⟨(R u84 Z1018 84),Z5591,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1850,Z7522,Z1850,Z1850⟩,(R (R Z2836 u103 103) u120 120),Z4099⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4525,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1266 29),Z6829,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2181,(R Z7706 u40 40),Z2181,Z2181⟩,Z3331⟩,⟨⟨Z476,Z4984,Z476,Z476⟩,⟨(R u124 Z1449 124),(R Z7196 u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 (R u39 Z2384 39) 45),Z3617⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5420,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7444 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49),Z3823⟩,⟨⟨(R u84 Z1037 84),Z5638,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1905 109),(R (R Z7551 u64 64) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z2964 62),Z4151⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4571,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1323,(R Z6855 u64 64),Z1323,Z1323⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7740 u64 64),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3399⟩,⟨⟨Z499,Z5024,Z499,Z499⟩,⟨(R u29 Z1475 29),Z7248,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2492 49),Z3675⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5454,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R (R (R Z7461 u40 40) u80 80) u108 108),Z1759,Z1759⟩,(R u124 Z2668 124),Z3866⟩,⟨⟨Z1091,Z5718,Z1091,Z1091⟩,⟨Z1957,(R Z7634 u24 24),Z1957,Z1957⟩,(R (R Z3024 u60 60) u63 63),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4432,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1142,(R Z6573 u108 108),Z1142,Z1142⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u40 40),(R (R Z7659 u24 24) u64 64),(R (R u39 (R Z2002 u7 7) 39) u40 40),(R (R u39 (R Z2002 u7 7) 39) u40 40)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z290,Z4907,Z290,Z290⟩,⟨Z1358,(R Z6947 u24 24),Z1358,Z1358⟩,⟨(R u45 Z2303 45),(R Z7779 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z5116,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u93 Z1528 93),(R Z7409 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2522,Z3732⟩,⟨⟨Z934,Z5535,Z934,Z934⟩,⟨Z1822,(R Z7501 u24 24),Z1822,Z1822⟩,(R (R Z2782 u120 120) u126 126),Z4078⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4479,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1184 71),Z6796,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2144,(R (R Z7687 u24 24) u64 64),Z2144,Z2144⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4961,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1413,(R Z7013 u40 40),Z1413,Z1413⟩,⟨(R u45 Z2336 45),Z7835,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3577⟩,⟨⟨(R Z590 u11 11),Z5143,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1645,(R (R Z7428 u24 24) u80 80),Z1645,Z1645⟩,(R u113 Z2556 113),Z3767⟩,⟨⟨(R u84 Z1022 84),Z5599,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1857,(R Z7531 u40 40),Z1857,Z1857⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),Z4104⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R Z6838 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),(R Z7712 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3339⟩,⟨⟨Z482,Z4992,Z482,Z482⟩,⟨(R u84 Z1453 84),(R (R Z7201 u64 64) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R Z2456 u40 40) u64 64),Z3632⟩,⟨⟨(R Z722 u77 77),Z5426,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1712,(R Z7448 u80 80),Z1712,Z1712⟩,(R u113 Z2605 113),Z3830⟩,⟨⟨(R u84 Z1041 84),Z5663,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1924,(R Z7569 u24 24),Z1924,Z1924⟩,(R u124 Z2976 124),Z4156⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4599,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R Z6860 u40 40),Z1329,Z1329⟩,⟨Z2247,(R Z7749 u108 108),Z2247,Z2247⟩,Z3434⟩,⟨⟨Z503,Z5088,Z503,Z503⟩,⟨(R u93 Z1485 93),Z7259,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2506 113),Z3682⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5459,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,(R (R Z7466 u40 40) u80 80),Z1763,Z1763⟩,(R Z2705 u61 61),Z3875⟩,⟨⟨Z1114,Z5733,Z1114,Z1114⟩,⟨Z1964,(R Z7640 u24 24),Z1964,Z1964⟩,(R u127 (R u124 Z3030 124) 127),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4442,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,Z6753,Z1146,Z1146⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7663 u24 24) u40 40),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R Z294 u72 72),Z4911,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1365,(R (R Z6974 u24 24) u40 40),Z1365,Z1365⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7786 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3528⟩,⟨⟨Z577,Z5121,Z577,Z577⟩,⟨(R u93 Z1534 93),(R Z7414 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2526 49),Z3738⟩,⟨⟨(R Z958 u20 20),Z5546,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1832,(R (R Z7505 u24 24) u108 108),Z1832,Z1832⟩,Z2787,Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4494,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u95 95),Z6808,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2156,Z7691,Z2156,Z2156⟩,Z3318⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4969,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1425,Z7029,Z1425,Z1425⟩,(R u109 Z2356 109),Z3589⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5152,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z7432 u24 24) u80 80),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,Z2575,Z3774⟩,⟨⟨(R u84 Z1026 84),Z5610,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1866 u108 108),(R (R Z7539 u40 40) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2927 113),Z4138⟩⟩,⟨⟨⟨Z141,Z4534,Z141,Z141⟩,⟨Z1304,Z6842,Z1304,Z1304⟩,⟨Z2189,(R Z7726 u64 64),Z2189,Z2189⟩,Z3357⟩,⟨⟨Z488,Z5003,Z488,Z488⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z7228 u24 24),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R (R Z2460 u40 40) u64 64),Z3641⟩,⟨⟨(R u8 Z791 8),Z5434,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1736,(R (R Z7453 u40 40) u80 80),Z1736,Z1736⟩,(R u113 Z2615 113),Z3848⟩,⟨⟨(R u29 Z1056 29),Z5674,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1947 u40 40),Z7588,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R Z2997 u126 126),Z4167⟩⟩,⟨⟨⟨Z247,Z4603,Z247,Z247⟩,⟨Z1336,(R Z6866 u108 108),Z1336,Z1336⟩,⟨Z2255,(R (R Z7753 u64 64) u108 108),Z2255,Z2255⟩,Z3455⟩,⟨⟨Z507,Z5092,Z507,Z507⟩,⟨Z1500,(R Z7275 u108 108),Z1500,Z1500⟩,(R u113 Z2510 113),Z3688⟩,⟨⟨Z883,Z5488,Z883,Z883⟩,⟨(R u39 Z1782 39),(R (R Z7471 u80 80) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2720 113),Z3879⟩,⟨⟨(R Z1121 u24 24),Z5769,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1968,(R (R Z7644 u24 24) u40 40),Z1968,Z1968⟩,(R u127 Z3038 127),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4447,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1169 u7 7) u24 24),(R Z6783 u80 80),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z7668 u24 24) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z299 u72 72),Z4916,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1382,(R Z6984 u40 40),Z1382,Z1382⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R Z7798 u40 40) u108 108),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3539⟩,⟨⟨Z581,Z5129,Z581,Z581⟩,⟨(R u29 Z1564 29),(R Z7418 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2530 49),Z3758⟩,⟨⟨(R u84 Z969 84),Z5572,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1840 u40 40),(R Z7509 u24 24),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u56 Z2794 56),Z4095⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4515,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1238 84),(R (R Z6821 u24 24) u40 40),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2170,Z7699,Z2170,Z2170⟩,Z3325⟩,⟨⟨Z466,Z4979,Z466,Z466⟩,⟨(R u84 Z1441 84),(R (R Z7190 u24 24) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2362 109),Z3613⟩,⟨⟨Z694,Z5173,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7436 u40 40) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2579 49),Z3799⟩,⟨⟨(R u84 Z1032 84),Z5619,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1871,(R Z7543 u40 40),Z1871,Z1871⟩,(R Z2942 u125 125),Z4145⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4564,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1317,(R Z6848 u40 40),Z1317,Z1317⟩,⟨(R Z2212 u11 11),Z7735,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3376⟩,⟨⟨Z495,Z5014,Z495,Z495⟩,⟨(R u29 Z1470 29),(R Z7236 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3649⟩,⟨⟨(R u8 Z795 8),Z5445,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1753,(R Z7457 u80 80),Z1753,Z1753⟩,(R u56 Z2634 56),Z3855⟩,⟨⟨(R u93 Z1076 93),Z5708,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1951,(R Z7614 u108 108),Z1951,Z1951⟩,(R (R Z3020 u60 60) u63 63),Z4172⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4652,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1344,(R Z6882 u64 64),Z1344,Z1344⟩,⟨(R Z2266 u60 60),Z7761,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3489⟩,⟨⟨Z511,Z5097,Z511,Z511⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z7398 u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2514 113),Z3716⟩,⟨⟨(R u84 Z920 84),Z5510,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1812 u103 103),(R Z7481 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u62 (R u56 Z2745 56) 62),Z3955⟩,⟨⟨Z1132,Z5838,Z1132,Z1132⟩,⟨Z1973,(R (R Z7651 u24 24) u64 64),Z1973,Z1973⟩,(R u124 Z3082 124),Z4403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4426,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,(R Z6341 u80 80),Z1137,Z1137⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u40 40),(R Z7656 u24 24),(R (R u39 (R Z1999 u7 7) 39) u40 40),(R (R u39 (R Z1999 u7 7) 39) u40 40)⟩,(R u124 Z3091 124)⟩,⟨⟨Z281,Z4675,Z281,Z281⟩,⟨Z1355,(R Z6941 u80 80),Z1355,Z1355⟩,⟨(R u45 Z2299 45),(R Z7776 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3498⟩,⟨⟨(R u75 Z548 75),Z5109,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7404 u80 80) u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2519 113),Z3726⟩,⟨⟨(R u84 Z925 84),Z5526,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1818,(R Z7489 u24 24),Z1818,Z1818⟩,Z2770,Z4071⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1177 71),(R Z6791 u80 80),(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u109 Z2128 109),(R Z7680 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u24 24) u40 40),Z4957,(R (R (R u8 (R Z377 u7 7) 8) u24 24) u40 40),(R (R (R u8 (R Z377 u7 7) 8) u24 24) u40 40)⟩,⟨(R u75 Z1402 75),(R Z7002 u108 108),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u45 Z2333 45),(R Z7825 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3572⟩,⟨⟨(R Z586 u11 11),Z5139,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z7425 u24 24) u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2551 113),Z3763⟩,⟨⟨(R u84 Z1019 84),Z5592,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1851,(R Z7523 u40 40),Z1851,Z1851⟩,(R u56 Z2841 56),Z4101⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4527,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1267 29),Z6830,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,(R Z7707 u40 40),Z2182,Z2182⟩,Z3333⟩,⟨⟨Z478,Z4985,Z478,Z478⟩,⟨(R u84 Z1450 84),(R Z7197 u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 (R u39 Z2393 39) 45),Z3618⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5422,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7445 u40 40) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2602 113),Z3826⟩,⟨⟨(R u84 Z1038 84),Z5653,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1906 109),Z7559,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u62 Z2965 62),Z4152⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4572,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1325,(R (R Z6856 u40 40) u108 108),Z1325,Z1325⟩,⟨Z2243,(R (R Z7741 u40 40) u108 108),Z2243,Z2243⟩,Z3413⟩,⟨⟨Z500,Z5036,Z500,Z500⟩,⟨(R u29 Z1477 29),(R Z7250 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2494 49),Z3677⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5455,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,(R (R Z7462 u40 40) u80 80),Z1760,Z1760⟩,(R u124 (R u84 Z2669 84) 124),Z3868⟩,⟨⟨Z1095,Z5719,Z1095,Z1095⟩,⟨Z1961,(R (R Z7635 u24 24) u40 40),Z1961,Z1961⟩,(R u127 (R u124 Z3026 124) 127),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,(R (R Z6601 u40 40) u108 108),Z1143,Z1143⟩,⟨(R u39 (R Z2003 u7 7) 39),(R (R (R Z7660 u24 24) u40 40) u108 108),(R u39 (R Z2003 u7 7) 39),(R u39 (R Z2003 u7 7) 39)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z291,Z4908,Z291,Z291⟩,⟨Z1359,(R Z6951 u40 40),Z1359,Z1359⟩,⟨(R u45 Z2305 45),(R Z7780 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3506⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5117,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u93 Z1529 93),(R (R Z7410 u64 64) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2523 49),Z3733⟩,⟨⟨Z936,Z5536,Z936,Z936⟩,⟨Z1826,(R Z7502 u24 24),Z1826,Z1826⟩,(R Z2783 u120 120),Z4079⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4486,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1186 71),Z6797,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2150,Z7688,Z2150,Z2150⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z440 65),Z4966,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R (R Z7015 u40 40) u64 64),Z1414,Z1414⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7844,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3581⟩,⟨⟨Z591,Z5148,Z591,Z591⟩,⟨Z1650,(R (R Z7429 u24 24) u80 80),Z1650,Z1650⟩,(R u113 Z2557 113),Z3769⟩,⟨⟨(R u84 Z1023 84),Z5601,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1860,(R Z7532 u108 108),Z1860,Z1860⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z4130⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z6839,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R (R Z7717 u64 64) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3341⟩,⟨⟨Z483,Z4993,Z483,Z483⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z7203 u24 24),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R Z2457 u40 40),Z3633⟩,⟨⟨(R u8 Z788 8),Z5431,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1723,(R Z7450 u80 80),Z1723,Z1723⟩,(R u113 Z2612 113),Z3831⟩,⟨⟨Z1042,Z5665,Z1042,Z1042⟩,⟨Z1943,(R (R Z7577 u24 24) u64 64),Z1943,Z1943⟩,(R u124 Z2986 124),Z4162⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4600,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R (R Z6862 u40 40) u64 64),Z1330,Z1330⟩,⟨Z2249,(R Z7750 u108 108),Z2249,Z2249⟩,Z3451⟩,⟨⟨Z504,Z5089,Z504,Z504⟩,⟨(R u93 Z1486 93),(R Z7269 u40 40),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2507 113),Z3683⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5468,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R (R (R Z7467 u40 40) u64 64) u80 80),Z1765,Z1765⟩,(R u113 Z2708 113),Z3876⟩,⟨⟨(R Z1117 u24 24),Z5738,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1965,(R Z7641 u24 24),Z1965,Z1965⟩,(R u127 (R u124 Z3031 124) 127),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1147,(R Z6757 u108 108),Z1147,Z1147⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7665 u24 24) u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R Z295 u72 72),Z4912,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1369,(R Z6977 u24 24),Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z7789,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3531⟩,⟨⟨Z578,Z5122,Z578,Z578⟩,⟨(R Z1552 u126 126),(R (R Z7415 u40 40) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2527 49),Z3739⟩,⟨⟨(R Z959 u20 20),Z5553,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,(R Z7506 u24 24),Z1833,Z1833⟩,(R u56 (R u39 Z2790 39) 56),Z4086⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1228 84),(R Z6817 u64 64),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2157,(R Z7696 u64 64),Z2157,Z2157⟩,Z3319⟩,⟨⟨(R u65 Z452 65),Z4970,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z7030 u64 64),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2357 109),Z3591⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5158,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R (R Z7433 u24 24) u64 64) u80 80),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,(R u49 Z2576 49),Z3793⟩,⟨⟨(R u84 Z1027 84),Z5611,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1868 u108 108),(R Z7540 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2928 113),Z4140⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4535,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1307,Z6845,Z1307,Z1307⟩,⟨Z2197,(R Z7731 u64 64),Z2197,Z2197⟩,Z3359⟩,⟨⟨Z489,Z5005,Z489,Z489⟩,⟨(R u124 Z1458 124),(R Z7229 u24 24),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R Z2461 u40 40) u64 64),Z3642⟩,⟨⟨(R u8 Z792 8),Z5436,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1737,(R (R Z7454 u80 80) u108 108),Z1737,Z1737⟩,(R u113 Z2616 113),Z3850⟩,⟨⟨(R u29 Z1057 29),Z5675,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1948 u40 40),(R Z7590 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2999,Z4169⟩⟩,⟨⟨⟨(R u8 Z249 8),Z4604,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1341,(R Z6867 u108 108),Z1341,Z1341⟩,⟨Z2257,Z7754,Z2257,Z2257⟩,Z3456⟩,⟨⟨Z508,Z5093,Z508,Z508⟩,⟨(R u29 Z1501 29),Z7284,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2511 113),Z3708⟩,⟨⟨(R Z906 u20 20),Z5489,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u39 Z1783 39),(R (R Z7472 u80 80) u108 108),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R Z2731 u125 125),Z3881⟩,⟨⟨Z1122,Z5796,Z1122,Z1122⟩,⟨Z1969,(R (R Z7645 u24 24) u108 108),Z1969,Z1969⟩,(R u127 Z3044 127),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1170 u24 24),(R Z6784 u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z7669 u24 24) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z4952,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨(R Z1383 u11 11),Z6987,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2329,(R (R (R Z7802 u40 40) u64 64) u108 108),Z2329,Z2329⟩,Z3542⟩,⟨⟨Z582,Z5131,Z582,Z582⟩,⟨Z1606,(R Z7419 u80 80),Z1606,Z1606⟩,(R u49 Z2531 49),Z3759⟩,⟨⟨(R u84 Z971 84),Z5587,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1845,(R Z7510 u24 24),Z1845,Z1845⟩,(R u56 (R u39 Z2797 39) 56),Z4096⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4516,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6823 u24 24),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2171,Z7700,Z2171,Z2171⟩,Z3326⟩,⟨⟨Z471,Z4980,Z471,Z471⟩,⟨(R u124 Z1443 124),(R Z7191 u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2364 109),Z3614⟩,⟨⟨Z695,Z5178,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7437 u80 80) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2588 49),Z3800⟩,⟨⟨(R u84 Z1033 84),Z5620,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7544 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2946,Z4146⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4567,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1318,(R Z6849 u108 108),Z1318,Z1318⟩,⟨(R Z2215 u11 11),Z7736,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3393⟩,⟨⟨Z496,Z5016,Z496,Z496⟩,⟨(R u29 Z1471 29),(R (R Z7237 u24 24) u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2485 u80 80) u111 111),Z3656⟩,⟨⟨Z796,Z5447,Z796,Z796⟩,⟨Z1754,(R Z7458 u80 80),Z1754,Z1754⟩,(R (R Z2652 u20 20) u60 60),Z3856⟩,⟨⟨(R u93 Z1077 93),Z5710,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1953,Z7625,Z1953,Z1953⟩,(R (R Z3021 u60 60) u63 63),Z4318⟩⟩,⟨⟨⟨(R u8 Z262 8),Z4654,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1345,(R Z6902 u80 80),Z1345,Z1345⟩,⟨(R Z2267 u60 60),(R Z7762 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3491⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z5102,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨(R u29 Z1505 29),(R (R Z7399 u24 24) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2515 113),Z3718⟩,⟨⟨(R u84 Z921 84),Z5515,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z7482 u64 64) u80 80),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u62 (R u56 Z2748 56) 62),Z4050⟩,⟨⟨Z1133,(R Z6001 u108 108),Z1133,Z1133⟩,⟨Z1974,(R (R Z7652 u24 24) u40 40),Z1974,Z1974⟩,(R u124 Z3083 124),Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4427,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1138,(R Z6473 u24 24),Z1138,Z1138⟩,⟨(R (R u39 (R Z2000 u7 7) 39) u40 40),(R Z7657 u24 24),(R (R u39 (R Z2000 u7 7) 39) u40 40),(R (R u39 (R Z2000 u7 7) 39) u40 40)⟩,(R u124 Z3093 124)⟩,⟨⟨Z282,Z4676,Z282,Z282⟩,⟨Z1356,(R Z6944 u80 80),Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R Z7777 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3500⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z5110,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z7405 u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2520 113),Z3729⟩,⟨⟨Z926,Z5527,Z926,Z926⟩,⟨Z1820,Z7490,Z1820,Z1820⟩,Z2779,Z4074⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1180 71),(R (R Z6792 u64 64) u80 80),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2133,(R (R Z7681 u24 24) u64 64),Z2133,Z2133⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u24 24) u40 40),Z4959,(R (R (R u8 (R Z378 u7 7) 8) u24 24) u40 40),(R (R (R u8 (R Z378 u7 7) 8) u24 24) u40 40)⟩,⟨(R u75 Z1406 75),(R Z7008 u64 64),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u45 Z2334 45),(R (R Z7826 u64 64) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3574⟩,⟨⟨(R Z587 u11 11),Z5141,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R (R Z7426 u24 24) u40 40) u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u113 Z2553 113),Z3764⟩,⟨⟨(R u84 Z1020 84),Z5593,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1854,(R Z7524 u108 108),Z1854,Z1854⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4102⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z6831 u40 40),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z7710 u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3335⟩,⟨⟨Z480,Z4986,Z480,Z480⟩,⟨Z1451,(R Z7199 u80 80),Z1451,Z1451⟩,Z2435,Z3619⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5424,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7446 u80 80) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2603 113),Z3827⟩,⟨⟨(R u84 Z1039 84),Z5657,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1917 109),(R Z7560 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2970 u60 60),Z4154⟩⟩,⟨⟨⟨Z194,Z4595,Z194,Z194⟩,⟨Z1327,(R Z6857 u40 40),Z1327,Z1327⟩,⟨Z2244,(R Z7742 u40 40),Z2244,Z2244⟩,Z3417⟩,⟨⟨Z501,Z5037,Z501,Z501⟩,⟨(R u29 Z1480 29),Z7251,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u49 Z2496 49),Z3679⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5457,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,(R (R Z7463 u40 40) u80 80),Z1761,Z1761⟩,(R u124 (R u84 Z2674 84) 124),Z3873⟩,⟨⟨Z1101,Z5720,Z1101,Z1101⟩,⟨Z1962,(R (R Z7636 u24 24) u108 108),Z1962,Z1962⟩,(R u124 Z3028 124),Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4435,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,(R Z6730 u64 64),Z1144,Z1144⟩,⟨Z2067,(R (R Z7661 u24 24) u40 40),Z2067,Z2067⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z292,Z4909,Z292,Z292⟩,⟨Z1360,Z6954,Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R (R Z7781 u64 64) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3521⟩,⟨⟨Z565,Z5118,Z565,Z565⟩,⟨(R u93 Z1531 93),(R (R Z7411 u24 24) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2524 49),Z3735⟩,⟨⟨Z953,Z5537,Z953,Z953⟩,⟨Z1827,(R Z7503 u24 24),Z1827,Z1827⟩,(R (R Z2784 u120 120) u126 126),Z4080⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4487,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1190 71),(R Z6798 u40 40),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2151,(R Z7689 u40 40),Z2151,Z2151⟩,(R u124 Z3309 124)⟩,⟨⟨(R u65 Z441 65),Z4967,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1416,(R Z7017 u108 108),Z1416,Z1416⟩,⟨(R u45 Z2338 45),(R Z7848 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3582⟩,⟨⟨(R u75 Z593 75),Z5150,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R (R Z1653 u80 80) u95 95),(R (R Z7430 u24 24) u80 80),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,(R u113 Z2558 113),Z3771⟩,⟨⟨(R u84 Z1024 84),Z5602,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1863,Z7533,Z1863,Z1863⟩,(R u49 Z2895 49),Z4132⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4532,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),(R Z6840 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z7723,Z2187,Z2187⟩,Z3351⟩,⟨⟨Z485,Z4997,Z485,Z485⟩,⟨(R u124 Z1455 124),(R Z7207 u40 40),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R Z2458 u64 64),Z3637⟩,⟨⟨Z789,Z5432,Z789,Z789⟩,⟨Z1734,(R Z7451 u80 80),Z1734,Z1734⟩,(R u113 Z2613 113),Z3832⟩,⟨⟨(R u29 Z1044 29),Z5667,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u40 40),Z7583,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u124 Z2987 124),Z4163⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4601,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1332,(R Z6863 u108 108),Z1332,Z1332⟩,⟨Z2251,(R Z7751 u108 108),Z2251,Z2251⟩,Z3452⟩,⟨⟨Z505,Z5090,Z505,Z505⟩,⟨(R u93 Z1493 93),(R (R Z7271 u40 40) u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2508 113),Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5475,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1770 39),(R (R Z7468 u80 80) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2713 113),Z3877⟩,⟨⟨(R Z1118 u24 24),Z5756,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1966,(R (R Z7642 u24 24) u64 64),Z1966,Z1966⟩,(R u127 (R u124 Z3032 124) 127),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4444,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z6763 u64 64),Z1148,Z1148⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z7666 u24 24) u40 40) u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z296 u72 72),Z4914,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1378,(R Z6980 u24 24),Z1378,Z1378⟩,⟨(R u109 Z2315 109),(R Z7795 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536⟩,⟨⟨Z579,Z5127,Z579,Z579⟩,⟨(R u29 Z1554 29),(R (R Z7416 u80 80) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2528 49),Z3741⟩,⟨⟨(R Z960 u20 20),Z5554,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,(R Z7507 u24 24),Z1834,Z1834⟩,(R u56 Z2791 56),Z4087⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,(R Z6819 u24 24),Z1229,Z1229⟩,⟨Z2159,(R Z7697 u40 40),Z2159,Z2159⟩,Z3320⟩,⟨⟨Z459,Z4973,Z459,Z459⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z7188 u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 Z2359 109),Z3595⟩,⟨⟨Z671,Z5159,Z671,Z671⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z7434 u80 80),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,(R u49 Z2577 49),Z3794⟩,⟨⟨(R u84 Z1028 84),Z5612,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1869 u108 108),(R Z7541 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2934 113),Z4142⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4536,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1309,Z6846,Z1309,Z1309⟩,⟨Z2210,(R Z7733 u40 40),Z2210,Z2210⟩,Z3373⟩,⟨⟨Z491,Z5006,Z491,Z491⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z7230 u24 24) u40 40),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,Z2475,Z3644⟩,⟨⟨Z793,Z5437,Z793,Z793⟩,⟨Z1749,(R Z7455 u80 80),Z1749,Z1749⟩,(R u113 Z2617 113),Z3852⟩,⟨⟨Z1065,Z5688,Z1065,Z1065⟩,⟨Z1949,(R Z7598 u108 108),Z1949,Z1949⟩,Z3015,Z4170⟩⟩,⟨⟨⟨(R u8 Z258 8),Z4650,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1342,(R (R Z6868 u64 64) u108 108),Z1342,Z1342⟩,⟨Z2260,Z7757,Z2260,Z2260⟩,Z3458⟩,⟨⟨Z509,Z5095,Z509,Z509⟩,⟨(R u29 Z1502 29),Z7285,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2512 113),Z3710⟩,⟨⟨(R Z907 u20 20),Z5494,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1784 39),(R (R (R Z7473 u64 64) u80 80) u108 108),(R u39 Z1784 39),(R u39 Z1784 39)⟩,Z2734,Z3946⟩,⟨⟨Z1124,Z5797,Z1124,Z1124⟩,⟨Z1971,(R Z7646 u24 24),Z1971,Z1971⟩,(R u124 Z3079 124),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4449,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1171 u7 7) u24 24),(R (R Z6785 u40 40) u80 80),(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R (R u71 (R Z349 u67 67) 71) u72 72) u103 103),Z4953,(R (R (R u71 (R Z349 u67 67) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u67 67) 71) u72 72) u103 103)⟩,⟨(R u75 Z1389 75),(R Z6991 u64 64),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u45 Z2330 45),(R Z7810 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3543⟩,⟨⟨Z583,Z5132,Z583,Z583⟩,⟨(R Z1627 u24 24),(R Z7421 u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u49 Z2532 49),Z3760⟩,⟨⟨(R Z988 u67 67),Z5588,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1847,(R (R Z7511 u24 24) u64 64),Z1847,Z1847⟩,(R u127 Z2828 127),Z4097⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4519,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,(R Z6824 u24 24),Z1254,Z1254⟩,⟨Z2179,(R Z7704 u64 64),Z2179,Z2179⟩,Z3327⟩,⟨⟨Z472,Z4981,Z472,Z472⟩,⟨(R u124 Z1446 124),(R (R Z7194 u40 40) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R Z2381 u126 126),Z3615⟩,⟨⟨Z696,Z5418,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7442 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2589 49),Z3803⟩,⟨⟨(R u84 Z1034 84),Z5632,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7545 u40 40) u64 64),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u62 Z2952 62),Z4147⟩⟩,⟨⟨⟨Z182,Z4568,Z182,Z182⟩,⟨Z1321,Z6850,Z1321,Z1321⟩,⟨(R u75 Z2230 75),Z7738,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3395⟩,⟨⟨Z497,Z5022,Z497,Z497⟩,⟨(R u29 Z1473 29),(R Z7240 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R (R Z2486 u80 80) u108 108) u111 111),Z3671⟩,⟨⟨(R u8 Z797 8),Z5448,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1755,(R Z7459 u80 80),Z1755,Z1755⟩,(R u124 Z2662 124),Z3857⟩,⟨⟨(R u93 Z1082 93),Z5711,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1954,(R Z7626 u64 64),Z1954,Z1954⟩,(R (R Z3022 u60 60) u63 63),Z4319⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4655,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1349,Z6912,Z1349,Z1349⟩,⟨(R Z2268 u60 60),(R (R Z7769 u40 40) u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3493⟩,⟨⟨(R u75 Z542 75),Z5103,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u29 Z1506 29),(R Z7400 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2516 113),Z3719⟩,⟨⟨(R u84 Z922 84),Z5516,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7484 u80 80),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u62 (R u56 Z2749 56) 62),Z4051⟩,⟨⟨Z1134,(R Z6305 u80 80),Z1134,Z1134⟩,⟨Z1975,(R (R Z7653 u24 24) u108 108),Z1975,Z1975⟩,(R u124 Z3085 124),Z4421⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26772 ok26772)
