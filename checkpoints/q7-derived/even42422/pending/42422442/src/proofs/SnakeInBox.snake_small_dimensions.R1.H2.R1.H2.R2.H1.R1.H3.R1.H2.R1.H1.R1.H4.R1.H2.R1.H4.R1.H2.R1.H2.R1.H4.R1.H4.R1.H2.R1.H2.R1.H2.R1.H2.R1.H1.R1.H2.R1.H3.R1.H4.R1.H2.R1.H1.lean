import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s36354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8560036937906308562980) (lf 57349)) (node (lf 828746454143238280) (lf 963880277192015939) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543145) (lf 7895981169550786134046) (lf 4362543145) (lf 4362543145)) (node (lf 15101305037) (lf 1098969578946330662) (lf 15101305037) (lf 15101305037))) (node (node (lf 13745036271623) (lf 3506557) (lf 1153030369411907652) (lf 13745036271623)) (node (lf 100617059377319) (lf 6641602564839673528336) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 1008898681950863400) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 7305649318299359805448) (lf 7449927719) (lf 7449927719))) (node (node (lf 7526974222789667537028) (lf 783712100156727324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7315234829) (lf 7895918115857467949080) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906183) (lf 7379517383576880857140) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443662515) (lf 127552879132686) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 810742495423397932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 6715371533333206204444) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 882790748511567884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3449251) (lf 101166076067876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3391821) (lf 1108004266595762212) (lf 1335443)) (node (lf 846763051944411276) (lf 1008923977362178134) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 833265998702641304) (lf 8264952079822667284510) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248821469) (lf 1071965573368102982) (lf 17248821469) (lf 17248821469))) (node (node (lf 84122371432581) (lf 783715955024183312) (lf 1098997069622706246) (lf 84122371432581)) (node (lf 57727112241189) (lf 6715425569931664982032) (lf 57727112241189) (lf 57727112241189)) (node (lf 1597507) (lf 8264952087519248678956) (lf 1597507) (lf 1597507)) (node (lf 860261) (lf 1153029265873731592) (lf 860261) (lf 860261))) (node (node (lf 87420906365067) (lf 89620667334684) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154436111) (lf 774702704428941336) (lf 3154436111) (lf 3154436111)) (node (lf 1679563) (lf 1008905279020630068) (lf 1679563) (lf 1679563)) (node (lf 134706416615604) (lf 1153029266276384782) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650343447) (lf 1008900880973979692) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 6715398554930970476572) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1071941932995690510) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 134151559610406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 1153029267886997542) (lf 11074084997)) (node (lf 319523) (lf 6346382602065745772560) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 8265060166213724373022) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 5460875831733246869512) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 963877532305375248) (lf 1108016364713328750) (lf 5033287691)) (node (lf 57728185999369) (lf 7896071233846752313360) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026932878649893058) (lf 918828887621337132) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943787) (lf 9076870015751124008968) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 819744752982736926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154485289) (lf 7896017195049270280216) (lf 3154485289) (lf 3154485289)) (node (lf 13758931085) (lf 8265042170506912530496) (lf 13758931085) (lf 13758931085)) (node (lf 7986815033) (lf 14496727060) (lf 7986815033) (lf 7986815033))) (node (node (lf 118207768879239) (lf 864790088998453300) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 819740899725983772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687688) (lf 1071941933532561430) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178789) (lf 134153572876356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 1153029269094957112) (lf 4764852231)) (node (lf 125905692598437) (lf 7379409277394614468624) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 7895990182247599030312) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 8707538817509052563464) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 878307490654584856) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400875) (lf 6715317487938654404632) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 8264961095818015064110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307430383788) (lf 17181016076) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12013723795) (lf 878296496611885096) (lf 12013723795) (lf 12013723795)) (node (lf 4362412049) (lf 1008889885857841176) (lf 4362412049) (lf 4362412049)) (node (lf 1679561) (lf 698136016694919176) (lf 1679561) (lf 1679561)) (node (lf 140753999085758) (lf 91269531746326) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 31337759301653) (lf 1008913531129298998) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 6346436652957855711262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587)) (node (lf 3506485) (lf 134155988795496) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 8560118002699601379364) (lf 1106053)) (node (lf 972878684850651272) (lf 112161125466188) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719541) (lf 7084333437505344225310) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 1044936279022436408) (lf 6510338135) (lf 6510338135))) (node (node (lf 40134926082057) (lf 123158389325859) (lf 1098997069488488516) (lf 40134926082057)) (node (lf 127004935774343) (lf 7527046280379342618640) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564847) (lf 7084333445201925619756) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 9002749773083725561864) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980976582788) (lf 810737553593761820) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739125925) (lf 6715371531134182948888) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 7379562419573154644020) (lf 15638012101) (lf 15638012101)) (node (lf 1108019665060905138) (lf 135249460641806) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 86321931657349) (lf 864785690951942188) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 7895963154052764991516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 1062934733606715404) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3383707) (lf 127554355527716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3375445) (lf 9003074047650059616292) (lf 872488965)) (node (lf 8117414155484147122316) (lf 6346364587667236257808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 7896026205547059920926) (lf 499739) (lf 499739)) (node (lf 843843) (lf 135254427000950) (lf 843843) (lf 843843))) (node (node (lf 92919001391241) (lf 864780748316999696) (lf 9003074066341757288518) (lf 92919001391241)) (node (lf 31338833174537) (lf 810727103401459728) (lf 31338833174537) (lf 31338833174537)) (node (lf 680003) (lf 819749695819005996) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 9002902895471056437256) (lf 7047028777) (lf 7047028777))) (node (node (lf 96216999387271) (lf 963856087936163868) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 864791189650931766) (lf 1663115) (lf 1663115)) (node (lf 7986896951) (lf 1153030365788028942) (lf 7986896951) (lf 7986896951))) (node (node (lf 47830836371475) (lf 819750800632234030) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 783712102706954268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 828747553519894548) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375385) (lf 108863999754296) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 1153030367398641702) (lf 13221601413)) (node (lf 1368227) (lf 7084252365015470014480) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 6641602578033813061672) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 7305550239107557474312) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 702645109250031640) (lf 140753998905462) (lf 11476787339)) (node (lf 101716168335497) (lf 8265042144118633463824) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026932878448541828) (lf 8265105209906579554348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693645) (lf 81373255860236) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973577) (lf 878307491057238046) (lf 1140973577) (lf 1140973577)) (node (lf 4362461225) (lf 819738700702728216) (lf 4362461225) (lf 4362461225)) (node (lf 130305886822541) (lf 963875879145603136) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716105818168) (lf 134150351650836) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 118209782145171) (lf 918841538447507508) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669491) (lf 7527136358968959959068) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866572952) (lf 13153894427) (lf 123159866572952) (lf 123159866572952)) (node (lf 3309861) (lf 127556637229126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 1044953873154637880) (lf 9597689991)) (node (lf 125906229502117) (lf 8264852992934283558928) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 7896017203845363302440) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 89620398899224) (lf 112711552835723) (lf 112711552835723)) (node (lf 15772000427) (lf 702645110390882328) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7896071250339426730030) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958119) (lf 1153052355886694412) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 878300894658461736) (lf 1220629) (lf 1220629)) (node (lf 11215908652483279650832) (lf 6420178592157042720796) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1646737) (lf 882790748243132424) (lf 1646737) (lf 1646737)) (node (lf 17248821441) (lf 127553416003606) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428896601853558792) (lf 918839882200645667) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655861) (lf 7379454321087469649950) (lf 3825655861) (lf 3825655861)) (node (lf 120960373571738) (lf 118758262923300) (lf 120960373571738) (lf 120960373571738)) (node (lf 3424567) (lf 135255768875116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 972886382169604132) (lf 1597573)) (node (lf 1302683) (lf 1008918477656555596) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 7895990176750040891422) (lf 106115288719513) (lf 106115288719513)) (node (lf 193520556818524) (lf 1044942876092203076) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 79791760605869319544422404) (lf 734172510832263184) (lf 1153049061109858372) (lf 79791760605869319544422404)) (node (lf 8486322024707362447522) (lf 6641611572038928285712) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 7895990184446622285868) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 7305658325498614562824) (lf 16577847527) (lf 16577847527))) (node (node (lf 17043571204103) (lf 819740898585133084) (lf 17043571204103) (lf 17043571204103)) (node (lf 846771849111306380) (lf 756688305919426584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 8265006135112823734324) (lf 128106595131529) (lf 128106595131529)) (node (lf 958565) (lf 1153011674090078222) (lf 958565) (lf 958565))) (node (node (lf 6641530511650192507012) (lf 918828892922937388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025331) (lf 6715389547731715719196) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 10403037198) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 17181212708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 972878685722312742) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 7084234350616960499728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11584834534455200006170) (lf 864777995511398430) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 1071984265065775208) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 900799095143686160) (lf 1153056757825585222) (lf 6198790635083801870468)) (node (lf 2751766537) (lf 7379517363785671557136) (lf 2751766537) (lf 2751766537)) (node (lf 1728707) (lf 7527136367765052981292) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 1062968268442927112) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745239183) (lf 756694358199435294) (lf 11745239183) (lf 11745239183)) (node (lf 131404458746023) (lf 783709903683698712) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880279) (lf 9003074035555431710734) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 900827139535339566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 1062934734143586324) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3391773) (lf 134152767569976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 1108004266729979942) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 7895909104260166680592) (lf 29140078370853) (lf 29140078370853)) (node (lf 532541) (lf 7895981175048344272936) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 1152999579059339272) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 878296495538143256) (lf 1153052362329145452) (lf 24740957921293)) (node (lf 128105521160357) (lf 963849490866536464) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027664485213765386246) (lf 810743596075876398) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315497005) (lf 101164465455116) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 918821190502998046) (lf 9731956877) (lf 9731956877)) (node (lf 532527) (lf 7896071238244798824472) (lf 532527) (lf 532527)) (node (lf 1958091) (lf 8265060189303468556360) (lf 1958091) (lf 1958091)) (node (lf 208914994790460) (lf 972886381095862292) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782145159) (lf 963869287243235380) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 900805693018800156) (lf 135801968418967) (lf 135801968418967)) (node (lf 761883) (lf 1769499) (lf 761883) (lf 761883)) (node (lf 3227943) (lf 15571026024) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3539321) (lf 1108004267937939512) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 6715371526736136437776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 127552476479496) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 1008913529116033048) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 1477237857281671176) (lf 8265042160611307880494) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449976937) (lf 7305586271203111387150) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509587) (lf 918826688060915747) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 7379409283991684235292) (lf 12148170899) (lf 12148170899)) (node (lf 15101173905) (lf 1062934733338279944) (lf 15101173905) (lf 15101173905)) (node (lf 3195139) (lf 972878684648570902) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 105558753960000) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 8264898036627138740254) (lf 31339772715033) (lf 31339772715033)) (node (lf 794717) (lf 1098968479434702884) (lf 794717) (lf 794717)) (node (lf 3391803) (lf 17181818990) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 9076689887159191650340) (lf 1597575)) (node (lf 10478164980977407000588) (lf 117653516222531) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716973658265) (lf 7379508364282998194206) (lf 101716973658265) (lf 101716973658265)) (node (lf 23623114846) (lf 1107993270875504708) (lf 23623114846) (lf 23623114846))) (node (node (lf 92918464454791) (lf 756694357259911184) (lf 1153052359644790852) (lf 92918464454791)) (node (lf 1384489) (lf 7527055287578597376016) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 7379508371979579588652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1153012773199069192) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 878307490923020316) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 918833285667848244) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852433461) (lf 1153012773601722382) (lf 7852433461) (lf 7852433461))) (node (node (lf 810733704834072708) (lf 107213927120940) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447573) (lf 774704903452196892) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 891797947900542990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 14496874534) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 972885282792177702) (lf 4630683653)) (node (lf 87421510402190) (lf 7895891089861657165840) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548443) (lf 900806792530427934) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 1099008061853302892) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 79170474893328) (lf 140753059381352) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 8264961079325340647440) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 878296495940796446) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 7084360455804573614104) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124504285601153036) (lf 8265105215404137693238) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577650871) (lf 1153056754067488782) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421443301511) (lf 1008913530592428078) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 8264952078723155656732) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 738675561106538518) (lf 123709622509769) (lf 123709622509769)) (node (lf 3359007) (lf 14497120324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 1153051258119880742) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 6420178585559972954128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 7084333443002902364200) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 7305577260705321746440) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 810737553325326360) (lf 1153056760912593012) (lf 42334217805837)) (node (lf 1044936279962468516) (lf 6198808653873847435288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430052551) (lf 7379517380278345973806) (lf 14430052551) (lf 14430052551)) (node (lf 130307833233580) (lf 127552744914956) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 368681) (lf 918817892505059352) (lf 368681) (lf 368681)) (node (lf 1958031) (lf 1008918473160163404) (lf 1958031) (lf 1958031)) (node (lf 17249001711) (lf 1108004265522020372) (lf 17249001711) (lf 17249001711))) (node (node (lf 7896026202252887867526) (lf 878307492667850806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7896125283639350624284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 15838961772) (lf 679963) (lf 679963)) (node (lf 3244337) (lf 16510550134) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 1153052358839484472) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 756683907872915472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 135249057988616) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 756694358065217564) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 7084261376612771282968) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 963865983540953134) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317522370664) (lf 101164599672846) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 46732801155093) (lf 1008913530189774888) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308920467) (lf 8264852999531353325596) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 1098997066401480726) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 918844280247222339) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 7084324430306089467934) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 118758397141030) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 6789149506826970382372) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 9002758795676143108132) (lf 90117)) (node (lf 972861642219094152) (lf 963880284506996808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543129) (lf 8264916051025648255006) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 140748629696550) (lf 15101304989) (lf 15101304989))) (node (node (lf 22541666230281) (lf 3539325) (lf 1044953873959944260) (lf 22541666230281)) (node (lf 96218610196615) (lf 6715389541134645952528) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 8265105207707556298792) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 972867688592605192) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046280383705464964) (lf 783715955829489692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 7527091336166825705524) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880275) (lf 129751902421006) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 819749701120606252) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 7084306414808068325404) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 891797947766325260) (lf 64327135043605) (lf 64327135043605)) (node (lf 3482023) (lf 107763145932836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3440973) (lf 140751985213476) (lf 1597587)) (node (lf 990878240020267148) (lf 5756068777307456864272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495894168) (lf 7084369466302363254814) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 17248821465) (lf 1098987171132375110) (lf 17248821465) (lf 17248821465))) (node (node (lf 92919001325701) (lf 878297594512916496) (lf 1108004268877463622) (lf 92919001325701)) (node (lf 3825541159) (lf 7084360451406527102992) (lf 3825541159) (lf 3825541159)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 860233) (lf 972886380290555912) (lf 860233) (lf 860233))) (node (node (lf 96216999387275) (lf 85767544659996) (lf 96216999387275) (lf 96216999387275)) (node (lf 7449468967) (lf 7895981166252251250712) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 8265105214304626065460) (lf 15772262603) (lf 15772262603)) (node (lf 134706416615604) (lf 972886380693209102) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836387863) (lf 1008913530458210348) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859460757) (lf 7084333436405832597532) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 1098963530759962638) (lf 119311441649815) (lf 119311441649815)) (node (lf 3457297) (lf 135251071254566) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 972886382303821862) (lf 13221568645)) (node (lf 352291) (lf 6420169578360718196752) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 1008893184392724510) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 5534662808028219293704) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 1008885487811190800) (lf 140753462034542) (lf 9597722763)) (node (lf 101716168335525) (lf 8265006115321614434320) (lf 101716168335525) (lf 101716168335525)) (node (lf 918844288368394372) (lf 7896125292435443646508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071986469458493610) (lf 1153052355618258952) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 819741998096760862) (lf 1187857) (lf 1187857)) (node (lf 4362461229) (lf 8264952076524132401176) (lf 4362461229) (lf 4362461229)) (node (lf 15906611405) (lf 918839882737614912) (lf 15906611405) (lf 15906611405)) (node (lf 7852597305) (lf 127553281785876) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782161559) (lf 900818886352863267) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 7896026204447548293148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687640) (lf 11007123492) (lf 123159866687640) (lf 123159866687640)) (node (lf 3195173) (lf 135253084520516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3211639) (lf 972886383511781432) (lf 2617434119)) (node (lf 99517145063557) (lf 7526983229984559317008) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 8264925063722461151272) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 8781325793804024987656) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 900803493190197272) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154485291) (lf 7084252369413516525592) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 7379562416274619760686) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 9002749775282748817420) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 14161207443) (lf 14161207443)) (node (lf 532521) (lf 8265105198911463276568) (lf 532521) (lf 532521)) (node (lf 1843405) (lf 10402988040) (lf 1843405) (lf 1843405)) (node (lf 17181884606) (lf 107762206408726) (lf 17181884606) (lf 17181884606))) (node (node (lf 31337759301641) (lf 900825483422728227) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 6420223629252828135454) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715)) (node (lf 3522869) (lf 135255500439656) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1153022670682914852) (lf 1138821)) (node (lf 237595) (lf 112155823800387) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 7379481342685233922078) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 891820483057057819) (lf 6510338079) (lf 6510338079))) (node (node (lf 79790579942186610048679940) (lf 684626310546522128) (lf 1108004268743245892) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 774698306382430224) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564831) (lf 7379481350381815316524) (lf 1564831) (lf 1564831)) (node (lf 16577798375) (lf 1153011673687425032) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 810733699330375708) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 7084306412609045069848) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 7527136372163099492404) (lf 13490495625) (lf 13490495625)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 900814488306475052) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 8264898035527627112476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308434414017740820) (lf 1071941932861472780) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 129753378816036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1153051257985663012) (lf 1409359877)) (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 843811) (lf 17181638683) (lf 843811) (lf 843811))) (node (node (lf 110511187435657) (lf 864770297789153296) (lf 1153051260267364422) (lf 110511187435657)) (node (lf 57728185999399) (lf 7896017190651223769104) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 7896026213243641315372) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 9076689871766028861448) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956871) (lf 963877533110681628) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 7896071254737473241142) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 1071975468100337678) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650327047) (lf 864786796906020910) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 882790749048438804) (lf 135804116164759) (lf 135804116164759)) (node (lf 3408153) (lf 14497022008) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 1062968270456193062) (lf 11074183301)) (node (lf 1400995) (lf 7379400270195359711248) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 7084324435803647606824) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 972855593964519432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 878287699444989976) (lf 1153051262549065832) (lf 7453250302387237781643)) (node (lf 128105521160359) (lf 918813494458548240) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 6715425586424339398702) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 82472767504396) (lf 893005) (lf 893005))) (node (node (lf 1140957193) (lf 900806791725080606) (lf 1140957193) (lf 1140957193)) (node (lf 3154452497) (lf 8264961083723387158552) (lf 3154452497) (lf 3154452497)) (node (lf 130306960629901) (lf 1008911876090396736) (lf 130306960629901) (lf 130306960629901)) (node (lf 206716105719864) (lf 135249863294996) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 100615985488007) (lf 98966985932852) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 864776895999770652) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 13154607172) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 1062968271664152632) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 6346436645261274316816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 8264952085320225423400) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 107761266884616) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720901) (lf 83568521404440) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452171) (lf 7895909108658213191704) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 819747494782369827) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 6641539521041959993372) (lf 1466419) (lf 1466419)) (node (lf 1843345) (lf 891797947497889800) (lf 1843345) (lf 1843345)) (node (lf 17248813248) (lf 134150485868566) (lf 17248813248) (lf 17248813248))) (node (node (lf 1261038683667218440) (lf 918839882200670272) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35737953558569) (lf 7527028273677414498334) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1044925283906158628) (lf 1810525) (lf 1810525)) (node (lf 3522871) (lf 17181802604) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 8707755005684329529380) (lf 1138823)) (node (lf 1269907) (lf 1008918473160097859) (lf 1269907) (lf 1269907)) (node (lf 101717107875993) (lf 8264925058224903012382) (lf 101717107875993) (lf 101717107875993)) (node (lf 193520556818524) (lf 1062957274601717828) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 79791760605869320014209030) (lf 702640711203520528) (lf 9003074065242245660740) (lf 79791760605869320014209030)) (node (lf 8486285992611741450374) (lf 6715398548333900709904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 8264925065921484406828) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 972868788104249352) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 878301993364799516) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 8264898033328603856920) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638143177) (lf 900818887158333492) (lf 15638143177) (lf 15638143177)) (node (lf 958549) (lf 7231871352502177021966) (lf 958549) (lf 958549))) (node (node (lf 702645114753925252) (lf 918841537910636588) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 99517816152213) (lf 7084324429206577840156) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672326) (lf 738675560569667598) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 8560118003799113007142) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 7379382255796850196496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 7896071241543333707806) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1099005862830047336) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 900827137522073616) (lf 1062977069904658536) (lf 7379382255801213173892)) (node (lf 7046766629) (lf 7527091316375616405520) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 864785692092792876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1049465172316979368) (lf 1071975467697684488) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 878294296917508126) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 7896125297933001785398) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880247) (lf 1153051256509267982) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421443301523) (lf 918841538044854318) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7527082315773431414812) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 1071941933398343700) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3440925) (lf 135252279214136) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3539297) (lf 140751985229862) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 8264843985735028801552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 8264916056523206393896) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143965709) (lf 783709901133471768) (lf 1153055660864077932) (lf 42333143965709)) (node (lf 128104447385737) (lf 1008885487811330064) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 7896017207143898185774) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307900154029) (lf 107761535320076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956873) (lf 918841536971112478) (lf 9731956873) (lf 9731956873)) (node (lf 385041) (lf 8265006119719660945432) (lf 385041) (lf 385041)) (node (lf 1663119) (lf 1008916274136907848) (lf 1663119) (lf 1663119)) (node (lf 208914994659388) (lf 8707754996888236507156) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6715326495144419672198) (lf 1008905283517022260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 7896107269240841109532) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 1769627) (lf 778323) (lf 778323)) (node (lf 3309863) (lf 15839461484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 1153049060304551992) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 7084306408210998558736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 7527136365566029725736) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 129751499767816) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479126669) (lf 734173611149213724) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 6420178589958019465240) (lf 3020251173) (lf 3020251173)) (node (lf 13490512069) (lf 918829987132964910) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 1153003977508569102) (lf 909421) (lf 909421))) (node (node (lf 15944596496389) (lf 918826693899681832) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308936883) (lf 7526983236581629083676) (lf 16308936883) (lf 16308936883)) (node (lf 15101141137) (lf 1071941932593037320) (lf 15101141137) (lf 15101141137)) (node (lf 3219847) (lf 1153030366324899862) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 963875879145463872) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655849) (lf 6420241643651337650206) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 828753601303609382) (lf 6510321693) (lf 6510321693)) (node (lf 3522875) (lf 135256305746036) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1153030367264423972) (lf 1204363)) (node (lf 10478164998020038606868) (lf 123156241842260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288604825) (lf 7527082316872943042590) (lf 106115288604825) (lf 106115288604825)) (node (lf 23623114844) (lf 118760544624710) (lf 23623114844) (lf 23623114844))) (node (node (lf 110510650499207) (lf 878294295977984016) (lf 1044953874094161990) (lf 110510650499207)) (node (lf 2751782949) (lf 783705505637187600) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 7527082324569524437036) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 900805692213452828) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1062952877763625100) (lf 7084324427007554584600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262138234951729288) (lf 7896125296833490157620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443654372) (lf 972878684111699982) (lf 16443654372) (lf 16443654372))) (node (node (lf 810733705035423876) (lf 963864884028997667) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 118757658837006) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293453) (lf 127554489745446) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 8707745999584586399782) (lf 4630814725)) (node (lf 104464276209814) (lf 8264825971336519286800) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564851) (lf 8265042151815214858270) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 140753461534830) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 107212048072720) (lf 1071986468182671468) (lf 7379454317793767399556)) (node (lf 3825541129) (lf 7379562399781945344016) (lf 3825541129) (lf 3825541129)) (node (lf 97926681115941660810297348) (lf 900814489111822380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 9003074032256896827400) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 878297595452440606) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664260750) (lf 7379508360984463310872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124504285601103884) (lf 7527172407557188288576) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1112522164304265398) (lf 91269397528596) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985504407) (lf 819754099167117364) (lf 100615985504407) (lf 100615985504407)) (node (lf 93694038668630720082395158) (lf 7084369465202851627036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509721) (lf 882790749182656534) (lf 123709622509721) (lf 123709622509721)) (node (lf 3408159) (lf 127556503011396) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 1153052357631524902) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 6641539514444890226704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499757) (lf 7379481348182792060968) (lf 499757) (lf 499757)) (node (lf 7852564517) (lf 8707529810309797806088) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 878300893584719896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 6346382606463792283672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118210990497927) (lf 7527091332868290822190) (lf 118210990497927) (lf 118210990497927)) (node (lf 1067481769849749676) (lf 129751768203276) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 1008893184392585246) (lf 10134659219) (lf 10134659219)) (node (lf 4362444817) (lf 7896125281440327368728) (lf 4362444817) (lf 4362444817)) (node (lf 13624729743) (lf 8265105227498765598796) (lf 13624729743) (lf 13624729743)) (node (lf 17249001663) (lf 9003056024455457079316) (lf 17249001663) (lf 17249001663))) (node (node (lf 7896026205551489900678) (lf 918834384642424867) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 8265060165114212745244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 15973179502) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375413) (lf 2097368) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 1153055657374416952) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 7895963147455695224848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 7896107275837910876200) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 17180983304) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 878294296783290396) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964965) (lf 7379409281792660979736) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270279) (lf 1008901980485746734) (lf 14564270279) (lf 14564270279)) (node (lf 7986896979) (lf 107761669537806) (lf 7986896979) (lf 7986896979))) (node (node (lf 46731190509573) (lf 783720904101576748) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 6346436651858344083484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718232147) (lf 10403020812) (lf 7718232147) (lf 7718232147)) (node (lf 3326211) (lf 140751985098774) (lf 3326211) (lf 3326211))) (node (node (lf 119307280490633) (lf 918844288233209928) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639465) (lf 7379472335485979164702) (lf 3825639465) (lf 3825639465)) (node (lf 761933) (lf 1044926383417786406) (lf 761933) (lf 761933)) (node (lf 3440961) (lf 7231871364596804927524) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 1153012775078117412) (lf 90119)) (node (lf 972878684850667668) (lf 1008916274136809507) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825541145) (lf 6641611579735509680158) (lf 3825541145) (lf 3825541145)) (node (lf 14832738461) (lf 882806692436803640) (lf 14832738461) (lf 14832738461))) (node (node (lf 40133852274697) (lf 3383707) (lf 1062968272469459012) (lf 40133852274697)) (node (lf 127005338443943) (lf 7084324422609508073488) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564855) (lf 6641611587432091074604) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 8560027915313891016712) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980976582794) (lf 783712101566103580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238057828838834188) (lf 6346436649659320827928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 7896026217641687826484) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 864785690750451747) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 7379454319987958022172) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 118757658820620) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3514795) (lf 108862657576996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 9003056033251550101540) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 5829855753602429288464) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 7527091324072197799966) (lf 516157) (lf 516157)) (node (lf 140752589652184) (lf 127557845606504) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110511187370117) (lf 810727102260609040) (lf 140751985492038) (lf 110511187370117)) (node (lf 2751782921) (lf 7379508356586416799760) (lf 2751782921) (lf 2751782921)) (node (lf 581699) (lf 7379517379178834346028) (lf 581699) (lf 581699)) (node (lf 860201) (lf 8707754990291166740488) (lf 860201) (lf 860201))) (node (node (lf 9731956875) (lf 107212853379100) (lf 9731956875) (lf 9731956875)) (node (lf 7449468943) (lf 8264916047727113371672) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 7379562420672666271798) (lf 13758980235) (lf 13758980235)) (node (lf 16443539636) (lf 8707754993589701623822) (lf 16443539636) (lf 16443539636))) (node (node (lf 47832447000599) (lf 810743593928343587) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 7379481341585722294300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 10403086356) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277077) (lf 17181229094) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 8707755006783841157158) (lf 10000375941)) (node (lf 417827) (lf 6641530507245635469328) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 8265105202209998159902) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 78074452492296) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 1108019663248212084) (lf 11476770955)) (node (lf 92919941079177) (lf 900799095949033488) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1153055654153191432) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 878301993499017246) (lf 9346855575561) (lf 9346855575561)) (node (lf 3154485265) (lf 7084369463003828371480) (lf 3154485265) (lf 3154485265)) (node (lf 14832738445) (lf 7896125303430559924288) (lf 14832738445) (lf 14832738445)) (node (lf 206716105818216) (lf 129752305074196) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 100615985488019) (lf 900827139937992756) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 8264961085922410414108) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374549144) (lf 11141341222) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227941) (lf 17181474884) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 9002902921859335503928) (lf 4764917767)) (node (lf 125906229469349) (lf 711647911599128592) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 7527082322370501181480) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 90169080578056) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 900827138058944536) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 7527136368864564609070) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958123) (lf 140751985016844) (lf 1958123) (lf 1958123))) (node (node (lf 14161436819) (lf 878297596123529256) (lf 14161436819) (lf 14161436819)) (node (lf 335889) (lf 6198817663272125448220) (lf 335889) (lf 335889)) (node (lf 1679505) (lf 738675560167014408) (lf 1679505) (lf 1679505)) (node (lf 17181819070) (lf 108861718052886) (lf 17181819070) (lf 17181819070))) (node (node (lf 31337759285257) (lf 900825483422752832) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 6641584558137745408030) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 3359031) (lf 17181769832) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8781532974780047196196) (lf 1204357)) (node (lf 253979) (lf 112163272949836) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 7527055295275178770462) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760533807327459983364) (lf 684626312694005776) (lf 140751985475652) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 7895981161854204739600) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 6789149491433807593480) (lf 15638257863) (lf 15638257863))) (node (node (lf 17043571204107) (lf 878300893853155356) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812884133) (lf 7379454317788934766616) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 864790090139303988) (lf 128107668906181) (lf 128107668906181)) (node (lf 958579) (lf 7231862345302922264590) (lf 958579) (lf 958579))) (node (node (lf 99516071190661) (lf 900827139401121836) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 6420241642551826022428) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509764628) (lf 1098963530625744908) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3211529) (lf 134151425392676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 1153052357497307172) (lf 2483101701)) (node (lf 10551816850382935736334) (lf 6641512492847125954576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516123) (lf 7379562407478526738462) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 17181638811) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 878307490117713936) (lf 1153052359779008582) (lf 110512261177481)) (node (lf 57727112241161) (lf 8264952072126085890064) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 8264961094718503436332) (lf 1630403) (lf 1630403)) (node (lf 128108541542600) (lf 1153030365385375752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96217938927759) (lf 1008892084880957468) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971431) (lf 7379481339386699038744) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 8265006136212335362102) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986667575) (lf 1098997065864609806) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371463) (lf 878307492130979886) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 891797948303196180) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424537) (lf 127555697705016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 1071975469710950438) (lf 13221666949)) (node (lf 1466531) (lf 7526974222785304559632) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 7379472340983537303592) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 9002650693891923230728) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 711652308504789016) (lf 1153055660595642472) (lf 1155085)) (node (lf 128104447402121) (lf 7896125277042280857616) (lf 128104447402121) (lf 128104447402121)) (node (lf 47833655336967) (lf 7084360467899201519662) (lf 47833655336967) (lf 47833655336967)) (node (lf 892973) (lf 90169349013516) (lf 892973) (lf 892973))) (node (node (lf 1224988445433233416) (lf 900827138461597726) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 385065) (lf 7527136356769936703512) (lf 385065) (lf 385065)) (node (lf 8707854107422429315212) (lf 8265105220901695832128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206715971502136) (lf 17181081620) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118208171532423) (lf 98961684193332) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 7896071240443822080028) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 13288128539) (lf 761939) (lf 761939)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 1071975470918910008) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 6420223621556246741008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 7527091329569755938856) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 108860778528776) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 1008889885857439768) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 1477237857281687620) (lf 900815588623450158) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040911023) (lf 82472901722126) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029715) (lf 878307491728326696) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 6715326497336932417564) (lf 3691421747) (lf 3691421747)) (node (lf 15101173961) (lf 118757658787848) (lf 15101173961) (lf 15101173961)) (node (lf 3162371) (lf 135249997512726) (lf 3162371) (lf 3162371))) (node (node (lf 1261038683667202056) (lf 105558753935395) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 35737953558553) (lf 756691604454309918) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 1062939682415673380) (lf 6510321749) (lf 6510321749)) (node (lf 3211577) (lf 134156391448686) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 8781541981979301953572) (lf 1204359)) (node (lf 1269899) (lf 1008918479804039244) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 6715425577628246376478) (lf 106115288703145) (lf 106115288703145)) (node (lf 193520556818524) (lf 1071964473856475204) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 79791760605869320014209028) (lf 878287698908119056) (lf 1153051260133146692) (lf 79791760605869320014209028)) (node (lf 8486322021408760414342) (lf 7084333429808762830864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 6715425585324827770924) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750411) (lf 864780749122306076) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062944631225090188) (lf 6420241640352802766872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564270217) (lf 7896107282434980642868) (lf 14564270217) (lf 14564270217)) (node (lf 958517) (lf 7305658328797149446158) (lf 958517) (lf 958517))) (node (node (lf 810733705035423890) (lf 94568939421740) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702322573461) (lf 7379472334386467536924) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617996332616565440534) (lf 747682759824424974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3178765) (lf 107763280150566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 1153022670817132582) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 7526956208386795044880) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1108013062084804712) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 918813493921603600) (lf 1099005866923688040) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 819734302656217104) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336097181701) (lf 7896071249239915102252) (lf 42336097181701) (lf 42336097181701)) (node (lf 128108541313192) (lf 140751984984072) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10671480971) (lf 774708756708950046) (lf 10671480971) (lf 10671480971)) (node (lf 855780147877691534) (lf 8264925054926368129048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249052438445024641036) (lf 8265060179407863906358) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781975) (lf 1153052356020912142) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834835) (lf 963865983540813870) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 810733700471226396) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270018969750) (lf 1098963531162615828) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490077) (lf 17181376568) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1153049059096592422) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 6198817656675055681552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 6641611585233067819048) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 6051198663690790535176) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 783715955561054232) (lf 1153055660998295662) (lf 42334217707533)) (node (lf 128105521160329) (lf 8265105194513416765456) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 108861046964236) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731940489) (lf 89620801552414) (lf 9731940489) (lf 9731940489)) (node (lf 4362444841) (lf 900803493995544600) (lf 4362444841) (lf 4362444841)) (node (lf 1958087) (lf 8265105225299742343240) (lf 1958087) (lf 1958087)) (node (lf 208914457788476) (lf 1062968269248233492) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7895918115861830975622) (lf 1008905279020490804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 8265042150715703230492) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 15570526312) (lf 778315) (lf 778315)) (node (lf 3326247) (lf 15973679214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 9003074058645175894072) (lf 13355835527)) (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 864783493069537320) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 130851011411976) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 711654507528044572) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020251149) (lf 6641539518842936737816) (lf 3020251149) (lf 3020251149)) (node (lf 119310502125765) (lf 7896125293534955274286) (lf 119310502125765) (lf 119310502125765)) (node (lf 909417) (lf 90169483231246) (lf 909417) (lf 909417))) (node (node (lf 29139004497941) (lf 918841537642201128) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 711654508668895260) (lf 12282388627) (lf 12282388627)) (node (lf 123158994157712) (lf 140747891343368) (lf 123158994157712) (lf 123158994157712)) (node (lf 3227907) (lf 1062968269382451222) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 1008911876090257472) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655833) (lf 6641602572536254922782) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 882796796832153638) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 17181868148) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1062968270321975332) (lf 1335435)) (node (lf 10478164998020038606860) (lf 123151745450051) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495992488) (lf 810734799982854174) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305049) (lf 1044943975603830854) (lf 15101305049) (lf 15101305049))) (node (node (lf 92919001325703) (lf 774708755769425936) (lf 1062968272603676742) (lf 92919001325703)) (node (lf 31338833174565) (lf 7895990169053459496976) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 810742496564248620) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 1153022668803866632) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 900827138327379996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 7379472332187444281368) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 134706416615604) (lf 1153022669206519822) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 963864884029186092) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 8264916049926136627228) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 1044920335231418382) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 129753513033766) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 8781532975879558823974) (lf 9463472261)) (node (lf 104464276209806) (lf 5829873768000938803216) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564843) (lf 918821191039942686) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 963849490866135056) (lf 1099008065946943596) (lf 1138699)) (node (lf 7046897705) (lf 7527136352371890192400) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115943859833552900) (lf 7896107278036934131756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 1153051256106614792) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 810737553727979550) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 7527082313574408159256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980293) (lf 900825484228100160) (lf 13758980293) (lf 13758980293)) (node (lf 7986913385) (lf 107762072190996) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171548823) (lf 864790088797028387) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 7379517370382741323804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441666201) (lf 891797948437413910) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440927) (lf 129755526299716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1153055656166457382) (lf 1543626759)) (node (lf 99517413531813) (lf 6715326490739862650896) (lf 99517413531813) (lf 99517413531813)) (node (lf 499741) (lf 7527055300772736909352) (lf 499741) (lf 499741)) (node (lf 6778560549) (lf 8781316786604770230280) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 864774695634100248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279962468488) (lf 6420169582758764707864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503909063) (lf 819750795330633774) (lf 15503909063) (lf 15503909063)) (node (lf 130307833036972) (lf 134149814779916) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 8265060162915189489688) (lf 532525) (lf 532525)) (node (lf 16040648847) (lf 1008923970718318676) (lf 16040648847) (lf 16040648847)) (node (lf 17248936127) (lf 1153055654958497812) (lf 17248936127) (lf 17248936127))) (node (node (lf 1253401) (lf 100066497560630) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1008892084881096732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643)) (node (lf 3391797) (lf 129757942218856) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 1153056756886061112) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 8264898028930557345808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 8265042157312772997160) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 6125057697579801018376) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020201997) (lf 7526983234382605828120) (lf 3020201997) (lf 3020201997)) (node (lf 15638012103) (lf 8265105211006091182126) (lf 15638012103) (lf 15638012103)) (node (lf 16577896691) (lf 108861181181966) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 878297596391964716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 6420223628153316507676) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 3350935) (lf 1153052356557783062) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 109956800512067) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639449) (lf 7527046288075924013086) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 1062940781927301158) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 972878685588095012) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 1008916280780783688) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 94298575369917379513745432) (lf 6715398556030482104350) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123160135041180) (lf 891813891691561016) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 40134926016521) (lf 107214463729699) (lf 1071975471724216388) (lf 40134926016521)) (node (lf 100616656707719) (lf 7379472327789397770256) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 6715398563727063498796) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 8781388844198808289288) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980775231620) (lf 878297595318222876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 6420223625954293252120) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 8264961099116549947444) (lf 14564270277) (lf 14564270277)) (node (lf 16309182643) (lf 134149948997646) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 864785697394393132) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 7527028272577902870556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544200348022960848916) (lf 1044920335097200652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3547567) (lf 14496858148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3490125) (lf 1153049058962374692) (lf 1089541)) (node (lf 990895282651873420) (lf 6198790635077291409424) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 819741999237611550) (lf 499763) (lf 499763)) (node (lf 843877) (lf 130856380489838) (lf 843877) (lf 843877))) (node (node (lf 110512261111941) (lf 819744752043212816) (lf 9003056051943247773766) (lf 110512261111941)) (node (lf 7046766631) (lf 7527082309176361648144) (lf 7046766631) (lf 7046766631)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 7047028777) (lf 8781541966586139164680) (lf 7047028777) (lf 7047028777))) (node (node (lf 87420906365063) (lf 963859940924637212) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 6641611576436974796824) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 7527136373262611120182) (lf 1925323) (lf 1925323)) (node (lf 2023543) (lf 9076689875064563744782) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 810743601377476654) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 738675560972320788) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162391) (lf 107764488110136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 8781541983078813581350) (lf 11074117765)) (node (lf 1351843) (lf 6715317483540607893520) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 6420241649148895789096) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990851) (lf 6051171642093026263048) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 734172511369134104) (lf 140753864687732) (lf 13624254603)) (node (lf 128104447402149) (lf 7896107262643771342864) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 1008900880974118956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 78074720927756) (lf 893035) (lf 893035))) (node (node (lf 1140973581) (lf 864777994370547742) (lf 1140973581) (lf 1140973581)) (node (lf 385069) (lf 7527091320773662916632) (lf 385069) (lf 385069)) (node (lf 15906480269) (lf 8265060184905422045248) (lf 15906480269) (lf 15906480269)) (node (lf 1693418338862825528) (lf 130851816718356) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118208171532435) (lf 918833290969448500) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 7379562406379015110684) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 12349300792) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260709) (lf 14497136710) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 1153030368606601272) (lf 4765048839)) (node (lf 99517413499013) (lf 7895918111459421437968) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 810740297540993064) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 918817891968114712) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611234443) (lf 7526974227183351070744) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 864786791604420654) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 1153051256375050252) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 810740302842593320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532497) (lf 6346391615862070296604) (lf 532497) (lf 532497)) (node (lf 1843401) (lf 747682759421771784) (lf 1843401) (lf 1843401)) (node (lf 16510730430) (lf 14496743446) (lf 16510730430) (lf 16510730430))) (node (node (lf 1261038683667218452) (lf 900827140743299136) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339772813337) (lf 7084306415907579953182) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (node (lf 3408183) (lf 134156257230956) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1153029267752779812) (lf 1335429)) (node (lf 1286299) (lf 963882476215304259) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 783713202218582046) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843297) (lf 118760410406980) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 878285499884830736) (lf 9003056050843736145988) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 8264916043329066860560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 783720898799976492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 7231871349203642138632) (lf 15638257831) (lf 15638257831))) (node (node (lf 25839664226315) (lf 819744752848519196) (lf 25839664226315) (lf 25839664226315)) (node (lf 130303739076749) (lf 7527028270378879615000) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 7896071253637961613364) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852679253) (lf 7305649321597894688782) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516339626117) (lf 918828887084204067) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 6641602571436743295004) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 698140415144149006) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 135250937036836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 1153055656032239652) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 6715299469142098378768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 7527136360068471586846) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 1062977065811017832) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 900809545336029200) (lf 1153055658313941062) (lf 110512261243017)) (node (lf 3825541157) (lf 7084369458605781860368) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 7379562415175108132908) (lf 1663171) (lf 1663171)) (node (lf 128108541542568) (lf 1044953869933412360) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10671497359) (lf 1008913529384468508) (lf 10671497359) (lf 10671497359)) (node (lf 131403384971407) (lf 7527055291976643887128) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 7527172402059630149686) (lf 42336231399437) (lf 42336231399437)) (node (lf 13798700558169410289718) (lf 1108004265119367182) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 900815587817930787) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068102) (lf 1044920335634071572) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3375389) (lf 129754720993336) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 1098997067475222566) (lf 13221798021)) (node (lf 1351717) (lf 702640712344371216) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 7527046293573482151976) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 9076437670186895654920) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559947) (lf 774708756306296856) (lf 1153056760107286632) (lf 15944059559947)) (node (lf 101716168319113) (lf 8265060158517142978576) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 7527082325669036064814) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315497005) (lf 91268860657676) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724190736521) (lf 918821190502735902) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362461201) (lf 864774696976515096) (lf 4362461201) (lf 4362461201)) (node (lf 1663175) (lf 7896125307828606435400) (lf 1663175) (lf 1663175)) (node (lf 208914994790492) (lf 9002839851673342902292) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 118209782210711) (lf 107214463991860) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 8265006121918684200988) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 13288824902) (lf 761931) (lf 761931)) (node (lf 3211559) (lf 17181491270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 1098997068683182136) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 6641584550441164013584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 7896026211044618059816) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 14496628744) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 1008889885857701912) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 6198817661073102192664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477220814650114056) (lf 7896107279136445759534) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1958063) (lf 7231799294908138962958) (lf 1958063) (lf 1958063))) (node (node (lf 29139004465171) (lf 900827139132686376) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 7084261378811794538524) (lf 12282405043) (lf 12282405043)) (node (lf 13758963857) (lf 1044920334828765192) (lf 13758963857) (lf 13758963857)) (node (lf 3187075) (lf 17181098006) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 105564055699520) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543159) (lf 7895963155152276619294) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1071946881670430756) (lf 6510321741) (lf 6510321741)) (node (lf 3359035) (lf 135255903092846) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 9002902910864219226148) (lf 1335431)) (node (lf 1286173) (lf 117658683621460) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 7084360459103108497438) (lf 106115288703129) (lf 106115288703129)) (node (lf 193520556818524) (lf 1098986071620747332) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 84122371432583) (lf 878288798419763216) (lf 9003083072441500418116) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 7379481334988652527632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 7084360466799689891884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 9002758780282980319240) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750407) (lf 864776894858919964) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877763674252) (lf 6641602569237720039448) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638012041) (lf 8265042163909842763828) (lf 15638012041) (lf 15638012041)) (node (lf 7852433461) (lf 972868788506902542) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 94563637682220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 7527046286976412385308) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 882790748645785614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 108862791794726) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 7305793449980110340134) (lf 2483200005)) (node (lf 855771350710796430) (lf 684626313834856464) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 7527172388865490616350) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 1071986464089030764) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 918841536031588368) (lf 1108013066178445416) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 7896026197850478526480) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042086981) (lf 8265006130714777223212) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108407095464) (lf 9003056017858387312648) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11745222795) (lf 774706001822973982) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 6715425574329711493144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124496039062568972) (lf 1008906378532257846) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781943) (lf 1153055654555844622) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879251) (lf 1008901984982138926) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 7896017197248293535772) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 10403102742) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522845) (lf 108864805060676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 8781713119864653971494) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 6346391609265000529936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499765) (lf 6715398561528040243240) (lf 499765) (lf 499765)) (node (lf 7315693605) (lf 6124985639985762959368) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932933) (lf 810731499300347928) (lf 1153056760509939822) (lf 42333143932933)) (node (lf 828755251310133384) (lf 5829873772398985314328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504384708614) (lf 7084369475098456277038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307833233612) (lf 14496661516) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 79724123619464) (lf 86867056287774) (lf 79724123619464) (lf 79724123619464)) (node (lf 3020234769) (lf 8265042148516679974936) (lf 3020234769) (lf 3020234769)) (node (lf 1630351) (lf 963882476215369804) (lf 1630351) (lf 1630351)) (node (lf 1711431637323710524) (lf 1098997066267262996) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7896026205551489900690) (lf 1008913530995081268) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 918820091528314908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 15838576667) (lf 680011) (lf 680011)) (node (lf 3457325) (lf 16376332404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 1153051259327840312) (lf 11208417415)) (node (lf 30239724216359) (lf 7527028265980833103888) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 7896071247040891846696) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 134149546344456) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 878288799225069596) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234859) (lf 6715326495137909162008) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147973) (lf 8265060175009817395246) (lf 128106595147973) (lf 128106595147973)) (node (lf 893033) (lf 91268994875406) (lf 893033) (lf 893033))) (node (node (lf 46731190542357) (lf 107213658685480) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 7895918118056491204636) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 698136016963354636) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 1071975468637208598) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007063) (lf 1008913531800387648) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542169) (lf 6715389548831227346974) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 891803996086911014) (lf 761941) (lf 761941)) (node (lf 3375425) (lf 17181884534) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 1098997067341004836) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 123158389325908) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992472) (lf 7896017198347805163550) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345474265) (lf 1062958374113345606) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187370119) (lf 878296495001272336) (lf 1071975471858434118) (lf 110511187370119)) (node (lf 22542605918217) (lf 8264925050528321617936) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 7896017206044386557996) (lf 140750441906360) (lf 140750441906360)) (node (lf 860263) (lf 972885280778911752) (lf 860263) (lf 860263))) (node (node (lf 9961448981879765196806) (lf 918820090991370268) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3154468903) (lf 7527046284777389129752) (lf 3154468903) (lf 3154468903)) (node (lf 7181279307) (lf 963869282075836468) (lf 7181279307) (lf 7181279307)) (node (lf 16443654324) (lf 9002893891570336563214) (lf 16443654324) (lf 16443654324))) (node (node (lf 17044108140563) (lf 1008900885470511148) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 6641611578635998052380) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 1062934733740933134) (lf 135804250415315) (lf 135804250415315)) (node (lf 3211535) (lf 130853024677926) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 9076680881059448520742) (lf 10000343173)) (node (lf 303139) (lf 6198808649475800924176) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 7896125284738862252062) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 8707493781512778776584) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 963849490866397200) (lf 140753327816812) (lf 1006739467)) (node (lf 7046766601) (lf 864770298930003984) (lf 7046766601) (lf 7046766601)) (node (lf 125907571875973) (lf 8265042159511796252716) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726059) (lf 9003083039456151584776) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745353871) (lf 810734798842003486) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 810731501447970840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480325) (lf 7896107289032050409536) (lf 15906480325) (lf 15906480325)) (node (lf 7986913337) (lf 108861583835156) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615582834823) (lf 864790095440904244) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622395033) (lf 1044920335768289302) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522847) (lf 130855037943876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 972885284000137272) (lf 2617368583)) (node (lf 95119098552453) (lf 7084261372214724771856) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 783718699776720936) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 6124994647185017716744) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720907) (lf 864774695835664408) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936279962452104) (lf 6641530511643681980440) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430036103) (lf 7896026214343152943150) (lf 14430036103) (lf 14430036103)) (node (lf 1067481769849749676) (lf 135249326424076) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 368657) (lf 963853888913047576) (lf 368657) (lf 368657)) (node (lf 130855441318030) (lf 698134917183275016) (lf 130855441318030) (lf 130855441318030)) (node (lf 17181884654) (lf 90170020102166) (lf 17181884654) (lf 17181884654))) (node (node (lf 13745439023113) (lf 100061195821110) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8265105201110486532124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 2097307) (lf 1810635) (lf 1810635)) (node (lf 3424565) (lf 130857453863016) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3473789) (lf 972886384317087812) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 6420241635954756255760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 8265060171711282511912) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 6789140484234552836104) (lf 7449927751) (lf 7449927751))) (node (node (lf 6346382602072256233604) (lf 878296495806578716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7315234853) (lf 711652309645639704) (lf 7315234853) (lf 7315234853)) (node (lf 13490512009) (lf 7084369478396991160372) (lf 13490512009) (lf 13490512009)) (node (lf 16443662547) (lf 14496677902) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801122309) (lf 810742501865848876) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638464533) (lf 6641584557038233780252) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 747682759690207244) (lf 14430134419) (lf 14430134419)) (node (lf 3416479) (lf 91270471270436) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007049) (lf 109964249694280) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953443865) (lf 774706002963824670) (lf 35737953443865) (lf 35737953443865)) (node (lf 761885) (lf 1071947981182058534) (lf 761885) (lf 761885)) (node (lf 3522881) (lf 972868789983297572) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499e0269266a4d30904343827ea4cf14342635265864209f2931c3b124c3163c39d525f8fea205c901525d891614ea92dd1611021493e92787d4a4b31cec34891a6a4af21143e95255864609f2929c6d924a3190438d524f8fea205c26951df895a13e48ef524d8dfa19b4325524b8b9213642e150f9895643e2924c6830b2213523c8c8450f210f7e34b806f09c10f761ee843b07bd491e01e814f2441491633086b2a36708fc8d9524388fe44ca432c7d10f4321943d052418b46138291fc00d0012074a91ec00903a90ebe16a851901710eae1d78435075548ee26c85aea2bf01ec8af5169891245a291cc5090cc61ab291bc4850ec5076e7d581e51e81075e0ed801503ad1c967fa8f91070a3d3238fc247008e09aa370c7250c661c7a36ec01b01ce4402318c6e10c621b7291ac5150c491f5e43087d6a467030c07f5231826a009214bc483090e0a5a917caf915ea0f9457b522d89020f5a915c649004948a60ad81d484af08fc019830304ad489e108847d21d208ec912c15b032d488e0618140a443030c081521f8dfa1c820b1c21102c617a290ec24924371a6414b521988f645ba90bc437087a126a3f9c43110021fca3f4c86d0fd14856255866d0991484e189831b05ce040211ec4870479089e1078226a423030c080520f842a083c080520d84960b9c012520b8d06016c26991e9012547ae02d91eaa41343a420d8190a40f0ed413f480f88f612523b7c78b0ede203c2695205802e192a901c68709a7129426944c189561302838d0c50e8641c2900c4a500ce13528ffc05900ce3aa28fec36f088d41a639f9068a3f710e42228310a3f3092434a864aa3ef1f343c551f585921a540368292a3e701a48d851f18e2a1c4c55451ef811e1f0e3e191ed90ea1e323ecc8650fb147ae25284d3011e47a640788730f15479e1728334a3cb16148f1c87d105b21b441651e18956143c8efc043098d477632587030bd1476e307876aa3b3093c18851d7847e00cc328825aa3ab143435651d38d121aba8e8c7010e35473e4248614a39b113c24751cb90fa21ae3a487818f0221aa8e4c5f10e9d21e63a688690eff1dfc43c874e8973128c25c44cf894a133a8e3c873101d47168e28f9b05363e228e2c2b3054e3dfa8e1c36518c5470611f8256a37f01ac05951bd947228bc0d78a24a377115c3a851b98d121ab28dbc7990f8946d637f85e8a3670dfc328803704b146c617280c9028146be0ad81928213122c3b24105820a002c08450fb890643ea8d6c7390ec546ae1068475034208c23fec45b0da21d522e7c84f10a21ff229dc211047514de29b85cf0a7546a62f68610a34f1da48d2c47f0ec9468e306820d034608bc24fc597033720e43de4195832a00340cd449d848e0104337839d059e09c205dc49f0866127205cc0bb001202e28d0c04d09851dce2bf85570b611dc600387730ee1467e2d585e88f5b21b43d6519d89121d9a8cdc663098146663288256a30712b48c151978aaa3c123b0c4850ec10cae064832b028146561bb8446a3270dbc1ec5191809a065a8c7c15b03b146362558247009e00928c5c54f0b5217a28c4cda10bd1461e338804f0989202e422880aa30b21d43e151838b4613ec270518182ba111a3e5c5a10e751df63be87ca81970854065517f84be00928b8c5570aaa0cea3c3c7bf0c2e1e1c42947b9a2e21ee28bec2970d2a1a643b3517b8d320a528bcc249052d45de0b081d2a2eb056c0e947b58c061ed28b9c6ef027e0cea8b8c885108d45be172833aa2db456c30b516b883644da11ec211027e08f28abc20f22ad45a63778764a2cf092434d8296a2cb118c24d5155900e1e66432879890b7083c8aa4809830220243d2c85b0f49458e37e871a8fc71e1c3f1516190ea20128afc69b052920d64428834a2bb1ec4424515ba1e221228acc835110a21da41dc851107520e63c08838a2af18148aac463044d454e40588450f914546230912aa1c71814871514f8fbe21b43d9514d85ca44628a5c36706a22a5a8a4c71508ae1d4a8a3c6bb0db145163ef886d10f9450e1728336a2831a2c356513f85ca1b5413083128d6f3f443a18faa8d6b1ad431786b6a27b0c44223824f06d60e1a89dc7851101217e06686c522551e0e3c1885ea22311648885139a1e2448a89bc4610929448e22a9122a26b106c24a5133882e439a898c441067d44be07c8226a25b092c1268446a2570b9418b51298386080a893c73d1fa14496101838f040d1e263c487e5077d448e2ff91218e2a1d4a88fc46d21fd4476882848ea2371fe43d8c87b0f61446612e84650621058e0b1823a8fbb21ec3ee5117895e12c42f448af916622bc01251158af21622889c5790b2d44462ff86cd0ea9443e1b7910d85ca1194223510b841617fc10d510982d2079a883c35d06ce2a1a882d0f10ff1440e233818b04494406113822308ce065a87fc36d077d43f62ff8752a1f708440dd823aa1f319b426350f78f821f3643987cc8fff1e1c3ff50f582b60092879c211047943c643d8878a1df1fdc876c8850f7143ae0668316a1d31054873c45f092943962328312a1c7083c07e87b588d2089a3c2c7850f6943863208639042208ec0de81bb0e7508961078224a1bf082c2f9844f04354376106860b08e208c230dc0af0411186630d85cb0c31436e36184450bd1) (ReplayFast.packedGroup 6 0x9c29a8c68110c14d2e1c0934aa69f1984356534d8cba12e29a5c65b04b1148e29186c2a6930dbc1ed47a58f4a06029a3c68104f94d1628986b48a031a3428086b2a6871a3c35953418d360a4a8f4d1e901194cfe3b687958f2a037299ec1f5237d4cee02f9330a673163c2e0533780660bf48e0533580720dfc12c533380c60ecc13f5331817e051c8ea532f8cde09c2996c46522554cae0db8166a6530a9c1908c5aa64f199413751df8cc6477a992c0670d0e4952991d2dd0f814c860208314a63f0a541498271221e09ba98ec67104e14c6e2308495263310f418b53178086130a3e3c04104d51e963d287c6a62b062c233860504494c4e2a084c2a62315042ba517b807645ec12c530f8cf60ab413e530d8ed612443b351998d0e019c1919198a6170ccc34a9178872b056c1ca9228a6130ccc897530788221252982c30b0d7e4bc2981c52b0dad4c0623c8496a5ff18543bb8848a4ff0184939832524fd4bf61b783a4a5f71a6414952f9865a111a97bc2ed0c954bd631c86d6a5e71b04978c0c505dd4bbe1518850a5db11fc24d52eb88fa126a8aac655017e00d418080dd22aa12e2974c47d21e54b9e34492e2a5cb181496852e38cbe1aba970c485088d4b7e33484c8878f0f1c0ec52dda38e480a42cc6bb10b14b6e32c84baa5b30c8413e52d7859a02da3bac77502394b56021866309894b4e1b783a6a3ab0c848ea52d188c60892967c47d046d4b361d9925e958f2ac40d78ac6a5970dc40b352c9859a01b405a517da2fa40241538ff88eeb1e843ba525ba4b61352963c06f11094b1602192c38cc64a0a960c483046d4afe29280caa57b379c2f4486580be0c8433d827c8d271a4c270411f80be0c8413e8865023d4aee0309264a333466490152b98cd2131294fc1f50b894a3e06f8024a4cb480c3438321233149368789110a493180c11151d5823a219413e5199902e1f5413e517d857a0a8c800512f8d2a0a4a88fc48b21e5001e3d28006a20307540ec848321e541a634d84e0910b1a34270487b8be6185243ac20f220121ce124917c8d6f1adc7eb486d80aa4a7a430c05924c92166255924c90af1294924485180ce4a3a427c73d20d1211611f91989087198c8ea421b8416086a116c20d045908ce1068232908318148974255847e095212dc23f04b5094e11f825284b308fc12c421d8416087210fc20b043d08661058218897b128c25e480187ca447a11ac20d046908c61068230845f08341174279848209e226ac4a509a909f6120827c84f7090413d44d7894a135a3f5c8010fd51efe40087be8f6f20043db483190a2213a413c85110611fd642888268ef71fd43bd47938fea1e4a3bcc8450ef1205642288148f3721143cd482590c2209240ec86110391e8e43087a2903721b440d47df90da1f7a3bbc87b0eed10c643d8430904321ec41047f1910a1fc23f2c8850fc91e5e43a87968edb21cc3b6462d90b218b241fc8570c59176e42185da8fe320fc2ed47779082176a218c7f10861001e3bb80068eeb1dd4003476d8eda001a3bcc779000d1dee3bd8006a4a7199c92952b78c821b62939c06124e50ebe0ff83aea4d3019c93443df895a0f7a14bc249052d47d612491f484af195c12b520380ce480a8d9c2b72365468625591a0a56b11ec89b519b8956466a8c1c07923050cae039832a8f6b083c3da41678426059a177c24b05dd0a4e1248292852309241484221841e0882111c20f044508a6107822884e7091c1394271848e09c2136c24704d909be123826e851f092414744c38956130a264c4ab0991138625684e086f709341bd458189621602135c24704d508e61088238846f084411b50fd88ba43f2262c4ab09890f5603b83d4a52f1a5c94b51ad890a46b28b3c07b22cd461e2559186a567110421e83d8a563009431e8292a55f06cc01243958242009218dc395088d0c5618a84370635140e28184ad0b420f7a1ccc6690731443e240910ea2f70df40cb47d58fea1f521eac24907aa45ea956c5e30b6d4aae12483cd0d320a4236ec6050db949be124926ea5532124415c87b10554a9e120832904f912ee25184ba84ff090413f52a5828a023a90dc07704920f5490d52a38cf2134a8afc24922bd4a8609b8024a4ab090492a515f8796457a94fc67b24c94a760a5808ea4df1a64937529b8d761b5a94cc6ef23394a460fc9290a48301e49205297895a01e42d684e0a52b14842f4479d90e61e72949c1fb252300fc05b52678cc6499a263c4ab0092131a3f7c8850fde10c2938c68d24e1499612082a524c9134625284d0a51f0ecc934528d83f64a2e01f80b2a51311fc874525f80ce497c93452878492457a92fd25f0fa94a1633091d2a50712ac263528189a649fe08e87a1102549f634586aea49f1a1c033924ea4f71a3c1668511240d1e9e43987a6a4ef178c2d743998956012493b438f87320e3c22340958482025211dc23b2445490634684ad0a02490293cc63d0c7e009292bd257102949de2a484c4a4e3198c93852758b4e17a2939c67f09a50f4e02d84d2879f0f3c1e9844690ab21d442a862c852b092414a52078cc61aca04ac685240d024e35d86da8003024c0008094a4e313dc356526f879a0a528c7c1f1231d499e2559266a4db1a1c8f55251a4a21b5a8f6c7b10f7520168f68804a4d7090434283b904fd)) (q (ReplayFast.packedGroup 6 0x4b1c3e087cd2982155470f54c18d0e019ca604db18872111418b94bd1bfa362425584ad1c26387c01a868700ce36c46f682fd0cba0a6c8e087c10f9a530696c85591b3d36c66fe84ad1c3e1a1c2558e13006a18d41378273053236c471782d31ae2052c27391ea9b630a646fe84ad1c3e019c34384ab1c2613946d894c1102a134aa60c0670d0e085410887d310ca09f46cf831d1c73054c0a04db18956384c2568e1f09ca1a7414c8dfd00ce00d46b882dd02960e6c1ce808f1b6238e43c6916125b552f62f382130bc208541248025095612b431a854d297a36247098e1f006a53046f6826f05320b141638d711c5e052c27594c38cf247aaa60c4ab1c2600d431a8695041e0bf44c988ff01a652fc71794bb05320ac435885171ae152ee2558e130cba0bf401a84ad1c3e25841668d7109ce52eaa5fc89f095a387c2558e1309ca0acc422898d12c21f2405687911ae2016c04754bd8bc2179c255854d296e17842f384ab0a9a0bfc3658992a977016c9c754b78c6a12aca5b8301132614c46f2826f058e52e637b8e10a96f35f413782c70dee361a4bec213042a25f44bd8024a96b0bfc6be54b3834608ba9bdc69b00f64deaa58c0d9043952be140841305b952b61258249066952ae2f993daa953071c0e68024a94f17242da472985d60cea387c7290e1e1d22a52c483039e14eaa51c483037608daa50c1bd0a75527e24181cb046d52762f99494a93717cca4a915d0c2d52663c38232a92f042c2af52ada55a157aa4ac45901a20872a31c40528c5524e2cf85e8a923137c2af433d8dde0ce619e843d0671517e233945ea91f17bc3fed16d0ff9523614083dca8cb1ce4a32548b85024ace9598336a913199413953f187f24fc2a43c4890ec952169da943ea90743c49e554818c06440aa3fc0f3044551f643b887d0fde1f7c217547b88fe1da4a35423586da08d2a3cc699052151de0668220a8eb17c48a454738afe059aa38c47b226951be01f80b4a8db17742d954118c06118c112847f0ed2504424c546b88be105c24c546980e60a3aa33d43d10f951960e183daa8c71a943a654618a52032aa2fc18b04414fbe0b493eea8bb11ec899545b82ba065aa2cc5fb0ea91c0e3818580a8af117c24c5455a39643f2a25c0cd2895514e03b828ea8a345141c3544f81aa14e2a26c5390baa1842a25c169044151261408336a88f10dc219843505020cdc3ac83d8a88b0db41f48386904f1c548dd47e181e6455a2ecc3890fb61f843f788270bb21622a21c5fb0ff910be21782f3070d51061418024a87f1c4c3a44c3998722dc2a1ec82d0b1104962948124a8770a2c91654398d76199c36b530788f24c1a433c8670e9550de0988334a86b220c9e553d98bfe4f62a19c715281d30e69e58c38a863103c24a542f88d203c411081830312025c054920d27fd509e0769426a85b0b9409886ef09120ceaa15c25d074950a634786aca84f03840124125824a032aa12c25d05ad508e1b783a8a84319a494148338e5a20023f1c7e31065476617091d8a83f0a1c1eb541d86da506e38c93f8a83317dc3a493b50ea5505e9d98532a82b1a943a554138c061ed4112804501ca060c012541183fa1892a07c36d27f1503613a83bca7f3115c9fc423588ea18340d7872d046a0efc3f487bca8171a5414854098c060892a01c4692805501e3db8832a80b1ffc43854038c064eaa9ffc0f127fd500643b9148a7ff088418b831103124fea9fec31127f719ac13853f987121f7c43e8752a7ef11742ff86c50ea94fd60c583a8a7e709741d353c788c24f1a9f8c7170e914fbe38583a8a7db03c411053eb82d208929f4c5bb0c494f9e2dd84df038216d29f2c7130e2a344a9f1d0fd0e262d529f0c5f722914f7e1cf86e0a77b121c9de53dd819a47629edc17504354f661b684570e2a45240ba914507114f5e8789148a7ab0eb49e9c44106254f4624a843d06254f3e23f876909354f362fb87130ea54f2e38990fca79320b42c253c788f6126a9e2c47b06754f0e30192d0a78306941df53bf86da1fba10fc17d043d4ef609690f2a777106c05d53b98ed24ede23f9164a76b1e0443e53b38fea22029d8d1230e2a4ebe43e87810e994eb643f88250a714eae0788226a7531ec43d553a78cd24e9618893a385d21b5a9d0c6670e3a4e7e32086d6a73b11e420490e6a737012c135539985020cd2136c66504d9216e301885aa72f180c11352c78cba4cda282c505258d424e330866321254e5602a814901154e4e0f293350f86000287ac07121e94e46343827ca71f4cdc0a591eea71b05741bd538b80e64c2a9c4c02d029647bc9b85387829600029c2c6650d5d4b6e2c192daa707050c8f5530980e64c229c0c78b0f9a21b29bfc04704dd0dfe1bf8252a623141c988535380964d4a8bdc65d22f54df627186aca6f719c4027931ea6f301dc1e58294a6ef20dc2c953758092130a9b9c14923d54be627a84c286630cc497c53718ca24cda9b7c671009e13229b6c02923d54dae36082eea6d300bc04852a580520154952536782b60e6c0cb53658a0e4a0a8afc2c322bd4d8e338804f25054d862a7859d8b3a17a2989c04926251e963d28258a6bf13cc263535d8cc61424263535b809a43e29acc02f23d54d5e295919aa6ab13dc941455b8ab617a292ac68124a94d4e16886650736) (q (ReplayFast.packedGroup 6 0x49fe05f814724fd49e60309280a48b0acc9b852398aaa3832915c53f0125481e35d91f8a3d312ac256851aa2ab084c10781929c7347a442b4e378a7e13022d1c2130422168c0ea4e2f84ce0c4270fc213042a191c9154e198cd2141c262c53f0989381627192829be3084c10a92789bd3197c28986ac9bc749a43e9881509ad36d6331850d268536a63e1808a93670f6c8bc489f857e530a002c0051bb1210e02b81df011500160028dd2901702fc0a380dc800b10e42228317113e26cc0028d631016010c6e585e10bce010c2a6803f00820c0429888430a6217842f3854d0872110c28a8555197236b42728daf0d124d3c1d68db49b4f0b549a248438a2a155465c88431b1b373c2728dd49087010401f8d8d0d12210c9224d8d841e2e5c21c8443075a37a464d4843841e2e5c01f80410872110c05182d5163e0e940ba8c9a9017357c0218041007e52d437b8d8710161a2428b934e901735e46be8d810872110c6c640059af626cc44f80051016210c37b85591b39210e02d84a502960c0401380bf0dee210c708804f009a37ac6d7823f0562095c3e087c50f921db43cc879101b605ac04548438296139c70f480b8aaa1bdc70e40059b4e0ac432b93370f921e444d9889f004e1554002938f254a016c2ac8d98800b10e400282b10cae4cdc3e087cd0d120c0422283171016139c42192391c1d210e3448da91086385a6d4c05b05621a246d493450596210c6fa868725b215646cb4da98bc210e412785e708860e9c6d483810d96326c421854c9b53210c702480b8562195c99b87c91016009c7118e1b108638342988713097900161588657266e1f143cc868902960c0401386611b520374002937d271d36a60138da90a124d5a6d8c689247136a629886610cae1a2435682b109c613f49c7805b1c19369e4d9814b0602227c0138439088a0c5c2f382130bc208546d38db10532378c8c6804b0cca098c168854d1b6a36a42988e051bea36ac0f2805901161e2c3e68095243e38626d4c20f172e326c6d48de982fa33026d4cc9b087e110c6d4871d07d21bf41ec8ca69b6b17842f3854d041e1b2c64d8b9719821c640be8db49bc70c040138439088a0c5c6f080591bd237c46f186890bce178471792390a9938be3898cc09bd30a640a586611bc61a2491c86ad1bca138c32a84b9100a023a6f1c6891bd136c66d3814b060201fc4d98439088a0c5c6d88d6514d61a242f385e10d96313c2a6856f240d36c671789b29b4f26cc44f8439088a0c5c6f18da71b6238be33291d29b631a24149831d05760f8c0a583010872110c6d8878f250a1f641d3836907f231226d3cde313661a240a58301113e009c16385591b2602fc6d3878d0f2e03746f4c531247237926d3c0550576009c0478da72729378e6f482c70596378a6f4c9b30d124e146f44e1f8a6245526f4d3451bd136366c683ad0b060e1464e4dfd8082370a6f6c3cb247d36c60a580270bce17842f28db1011e016c02b92bd1b7249046f44db18296009c2f385e10bca369c9ca808b1b26016c2ab92bc9b4f07940f18da71bd236e402692411bca139c6f34d9f8c1652626c4c215042238e26b8c16b0ef126ce3798dda913f10e42228317042608546d8889f048e4634a6280251ae226cc18094b8936717842f3854d088a083c21f8d891c6e367c19b8dfd064626cc06c89069b3f0b1c37a8e2e9ae3376421c8445062e17842f382150426227c8c6854d048e00941278db1087e52dc19b94cb2991227e6d88439088a0c5c109843f042a52f4a5a8e1f1b3e0cec19b8249004a227ca5c84ab0a62372a44fd4b5041e23fc6c48ded01a6035c44f94bf1c5e054ca5d82b11ae1367ea5a8213042a08444be94c9299638dc6f68323064a00cc6fe8d9f0492050401281430c7a52fc1498e2f053252eaa65c97d1c3e14c4a6585e7042608549938249004a5336256855ea997084c10a8211028215a4a6680250c6e1314a6554cd8956532e3798e14a9933624a5cc6f31b1552d6a5c94b51b1152f66d88439088a0c5c2f38213087e178410a854d09560094124833724ca4c9c4be94b929923622a5cc2fd060237b2993d327064a0c846ff53278bce17842f28d9506464622932c215042215940a04db18872111418b85e7042610fc2f08215297a36c42ac8335264e52e4123918d298a00942a684ad299635fc6bb8d811b06017c93284e509ce361c1698d5ea9970c04a65897ca97310fc21c8445062e52f42ac83351b62179c10985e1042a532418094b912fa0094255854d2997387c2988df50642365aa64cd7f1aee35f419082ff12f952e621f8439088a0c5ca5e8559066a36c4180897d299252e42b28353113952e6107830111fa18dc70f853101a622742b484c529715326180897d0c7e18dc1a9889d298f15a43565327a97a4c9c180834d12f95316109821529894c9e14c8d7f05360a9c6be93271b0d531613782470c6a0092a60c471091d387e10982151322264c0124d659aca0a6c1588d669acb37841528d649c27384c15982a71bc1384e6f5829b1bf536c621c8445062e52f410982151bfa36c401282471bda0a6ca608e130aaa387c3438d89048e37b417e895f041e23f40198637298a264426280d309c622748f580ad1ae153166c482471bda0bf42b28559113a051c6cf54c19bfa091c6f6829b1b12) (ReplayFast.packedGroup 6 0x14bc3f848998cbe1ac2443c0931af6051c0a58d9100d2358a049c09329a2001404984c51132111421c843f110e25cc188826104be0974369824705a60b3c6f88e1f0c9612b46b5849529a6084c10a88af138a279c6e380a907ee23926b5c0050126131444c8439088a25cc188825f1be209841238e1f110e1b4c32584ad059e0b4c21f849529a60d9c4f34973800a024c2628899042610fc10a8973048e19ac02082c505a609cc01284ad1ad643a4a6989e706b626326b5c4ad098a084c10a8d6b29a622ba6b5c445087e054c6c8833521d2534c6e28321247125ce0028093098a372c0498005098a226414c88871af635ac2958445087e00d46e182fd258e1f143cc880b12e535ae2958dc31b9600ec32e94c5258d25ce6c88d890ab2155c19b82cd1b1925be24a9280910f001421c84450126221c0208d6a910f084c10a88870c6a18dc0124887800a024c2628899088a084c21c821512de0094321888705a64992443c215042625bc0128643000a1b6c6bd8215042625bc01284ad000a024c26288990532179c2228439087e0c4416282cf12e6221c7068df50cf2019ca6484c51bea15649988d9692e712b46fd8e1d0d0e019c4b98559266236724b9c4ad0bce111421f94c8910f12b4222843f12e60cdc6c49327136213944434973895a111421f8559066a25cc2728df71b3219ec99d4dfd80be47524b9c439087e26c41a8849513cd25be00284450872091c3229264898b19a4021850b09892266a658093088a10e421f896f048e09241888e1312be226417e89731b12156419b4973849235fc21f94ad1aee0c844b14899841e23e41238d7d01b203444b98565113125bea6a8439088a024c4b780410622533ca658dfd1af6372c17e8dd30a2a31346c6855529af1bd46ed54d5812625bc02094cf0566370a4b7d4cf042a084c012896f0c6a024ca6882a705660af405b8df11b8637146e38271081a0a524b7c4ad2996024ca68896f29a736346e554d18a2a374aa67cdd52997024c00285e7088a10fc32f85170d621a24347868d29930cdc6c4855ea98b454c25c54bf808253129becd8705fa37aa6c0d37d1b0152f66e182af1b8d4af62f385e10bca360c17e92bca97736741908dfaa97337841908d92a6fb0bf46f2526d888a10fc10a82110282157419b526586221b6a915cda906fd45c6152926c9c13106416b4d738cbe46e26b6c68f0d5d35ae18886309ac3023c8fb92549abf055c53643d38426083c025839b03fa06420b8c2bb1c11024e0b88dd5012600142228213087210fc10a865f24560c4412383d31abe35cc6b692651ad61abc12f82c7004a359c19b832326fa49fc4d891831ac135b66f8825f268a35b21e9c3d30126179c8b8868d0abd45c61e98445012610e49158311000a197c9329170a96f35fc6ff8df724fe3652932c2470426085425684fd004a097c35843d3887211149158311000a197c1e984e30d6a097c8dbcdf10d594636014802f1b010f4e2ab8215042610e4222922b06224634002865f0126372c6e78d7b005e016c0a583d3102e1e4c04782a5057637146e3868f236d0f4e6ed85571b9e19fc1e9522b8126001491585610cbe111421f926528520cda9c3cdcb09ce373a9abc439087e1252932c093000a48ac2b0865f24ca45c434686aca6170b449a25281a5020d44942c34715094a0653f835d152948e6645835d19c548ae3188004a36f0b2c3575183842a08442b48140a2e3179c2af4e298c721ab2451d1b701b9227e87b827c8127001444f80931145370670d84e71c1d22b601680291af9024e32f80930d12158435648a382e2375244fc1711baa37040b8800508721114188866b113e228c2aa8689000a19ac6f486891b0a386c714802902961a0c8f582990d5d228e3448dc1000a10e422283110cd608541098247087e1abc35682d1058e097c01285590ad24a0419a88a30eb20d4424b88ac9b8305c40028dc11add38de16386ae9b8335b43448de8913f0854109918d09c6155444f91b91add227e271889f09ce46e470e489f89c646e47084171800a11141098439042a05c444f8d69231a0c449154d698aaa35a427584e9247135a66b584e51ad1227e0b884e3000a227c27586f51c2a36ce3348e36913f1bd46b945a38dea38520b8cd63057e4c2c44f8029029605c42d194c3110d168e0b88d632616227c10a8213048e12b4012804b02960afc222843f0aae45c42d1878b0f9a1e9c71384fb0dea368402a886d1bfe1a6c83491830b1e06c66d08db31b8221b40ac81df1bfe06c41d891789c4f1bd47134d8f80aa015c6cd91831b1d168e0149387254a023c0ee8d9b00ae168c6c748878dea38820b8cd632616227c0a58029042a084c8c680050cd6091c15f820f0d764a1491c84a30c9e15642aa8d99017e0154952878d0f1645843cb87cd0f3a12ec25c886d023a14ac6fb831d0db61a5414982f104be097406d8025033236b40b8817d110e1dc2942cd632616227c0a59284913f0854109918d1b021bd46c5802f113d4c2e6b186f5261635f46c5802d113f15546c19357113d4dc66c0922b8cd248aa9abc55925014c2e37a8d63057e00a40a5930b0aaa376a9a1c5071c6d4c2ea6182bf0d3a179c2f085e5257a4e2437a805900aa015c7108df71b3236f4984930b07960b7a942c029113d4a060a4814b1aed)))) (q (q (ReplayFast.packedGroup 6 0x4d7a279d3270c51014e6ec8547011a0024029807b00ea483c0a184f3011e37d49c08d968363000404d808d1bb2083c10a81b10ede002402980750a8e15549a0810702860bc4187808f1c3652e4314476f800215540d880010136023434d93270ede0154314879d8292023a314c78b0f9a4c3c314469b82a249b20d8c001036215540a4876e83630234000809b0f3a1e2c3e687a70aaa12b470f8047008a01fc222843f10860cec6b5916705be0f2c34d8d8f00f61bd471381b109f6163c834484382161dba3cec69b011e01546c7855d0edf1bd42f385e10bca155c8c4454982f2096208ccde51b5619ac6e3830f04e60e6c16e400181363764a6b8001004e00bc0168119088715246e54119841e0854083830f25be3792000cdd9000204640a193408233000408c808d1bb2083c10a8547268205440838d9905e20c3c02a8de7011e1f0c42243d38a921322000cdd90d760f4c2a3800087a7011c004808d05e203b41e99185108a370a1e9c3d310224a8c6e743d3842a084402d805900aa37dc6cc8333028100060238045009202341078211020a050c1e9878d011e000402d805900ae07747068dad1bce37dc6de864f272637b470343d3811a37648c283d31b56379432882590db60e143338e1687a745846ec81191b5a4b6c71186670db5046604694c28137024c08c807307a618a40468093023201cc1e98dd901363634221876f00521bd46c5476f8126014c443808d011e1e2c3e6930f0646023433d888723d63882221c09300a6221c6c38dfb1c6200a46b043d38ab2046208dc02922e1046604d809300a60064443808d1bb2046433584431c3a36646c180bf00521dbc952878d0f161e5c3e6879d10ca37dc03b8dbd023604741928e210d7647e442182870d76014c2f283d30dae16dc2b28561158d210e6ec866b01261aec004888704de0bc498180dc8edf138c27581711c19110e0498053110e023442184e90cf24db433c84e9011a35dc3b7844290af193c25c48438126014c0048887011a37646c38d9d0052210c047878b0f9a215c6df80771bf62166343886090af37646ce8d8701260024421927f1c621aec4438053011a00a4047878b0f3a471c05f81190cd6026c00c807f033a215c03e8e3523f20f4e35d86d70ac21ccc3988565158e046a08cc09b0126014c443808d1bb2111421f821123f622b46c6808f0f1a1e2c8c291c710b212941e9831d066a0a2c19d8077050604646f58d871b3a36fc11f938f05fa02fc3b8862717c206a426a4119894a221c0498053011a22b4047878b0f3a471c8fd867909aa21b46c98d7d1b7202fc08c81a9035e25ac3b6486d910e024c029808d0cf237649c4935926e1216670e92bd108a379a1e9c3d3110e02344568dd901363634a61809300fe0b6c1448077110e014c04688ad1bb2026c6c6808f0f16471c3c69185002e37ac6c38d9d1b7e4b1c9c7927f10ae384432d8e311c6a2164719484389d2139c7128e191c21204e6c992731bdd0f4e03f8887011a357c8fd888700fe055c1e9462b8e7216da1e9c34714d5026e03f809300f6026c16d843f00ea111419a8053001202346ec855509e60f4c6fd8de11afe18ac6fa44f389e650821e9c09300a60f4c7188def1b163854315c4eb27110f4e45691fb0126014c44392550fa61e44047862b0652311c6c084eb26f9026e049807500f601e4029888700fe026c16e8555011a0f4c4098da10dea3672409c4430f161f34314886d26a238c2314cdfb0dea37fa1e9c08d1bb2138c0b8918d0c5618a42758d891bea36ec1e9886d1b561f4c3c888428c5318ac8c68d871b7e37eca5d80bf0c5118ae6ce84eb1b2d18a63148e250f160f4c4218dae88874a946bd4181a2da1d520b8c53f230d026e049807500f6023404d8555264d026e21f809300ea111403d8335110e01fc6af408d9bb20a6404d94bf12e652f46e3809300f60a6404d94bf297a371c049897300e652fc2f3855f0d76026c14c84430bca25cc34a817126f20afc1588e1d1b3a36fc6f584a500b605243358dc70126361c00c8009005202fc8fc827104de0e6c1ce82f11b5e1c240ef815925560c7408e879f0f421e5c3b888130f1e202c31584d3011a14ac70884e3230d05c615f81708137026c14c865f24f9026ea64868f0d120a6432f809b1ac6060431c8df30d6a4c342b686d69be7026c6b194c90d1e37ca0c0c2a50301532614c92e29b8f011c6e35155809a4552a62c73907c152fe04d8d62a97b370c15c8dd4a95b19a42605265838608126e3c66b061e09ba04dcdc71b8a01b404d829901264994a5e4dc781360a8c6e3409b813607fc6e953418a8e483a998c14f0125499618794be8137026c6fcc009007a024a04dcdf902aa024c04d806d05321ad44e24df9853202e405885150a2e01b46fc82a71c491e9632d83850f4914061688500a3ef0a9419081e307664e548fb8278a4732a0406c8aa6a3df111421c820f042a040408280470625134e27384d2a3ab055401e80b49c3f084c10a824900f6009270dc65d0076384e8f791c09c1f01340cc462984821e743e6827d04f2046431481a70ed9380e2ff845d0ea937ce1528e029be343bc2474d8d812600246ea84eb09d2383470c8e1a9b1313ac7074d6b80f64d024e2cdd5054e37124b9c2a5057e37ea0c0c2bb1be5001e0038180915f) (ReplayFast.packedGroup 6 0x1c6c1d454bb830e063c01254b988060fbc5a554b787de31c2a59c441066d52c623884031be23622a32cdef03160e94337871aa8b310042018b12a85f11bc2388c12a82752a429d53f590e601cc87953f3834a079a97bc441086e111497b53ef96c606bc58153db888210dc1d34133826600929e9c4af299934e65a58d39034630aa9d5c3730e11267e4cf89a30c954e663668cc4a72717ec2ff8bdaa723122409f916ea71f149c361538986e200929c0ccb7068a33aa9bec60504514dc638583aca3131cdc8c4536d830e00929a6c337269a0cea9a1c2252686089a97bd12d25ee111a9afc34f06b6324a994c46f26514d6613a83c0a6ab43c46be535180e649ba9a6c07305294d0e0228102a683089c112804524414cd663c834b19d54cc67cd8fa30e7a3e82994c46d19c14c9e244916ea61f0dcc2235303835e08b296dc6330c5e1cea96cce1b07594b56223912d05d2192a960c07710e54af61348314a54b006c0ec527d86c20d3c631527386ce1dac8b4926d86a633aa928c6cb1fd548b606482eea40b099c18a51fb871a111a8fcc48b0ecd47de232860501fa08a48dbc39b06294636375864aa3131ccc325517b85d2148a8a9c46d2239424e3ff848ea0e30d3c66a50698c1a08ca71bc46901fa0c5a71ac1a1045938ce24184469c6306bc713c60d0461389636594589c4717fca4a4e21a22217fc89d94949c3f1b347f54e1d86de37aa70dc4410631386623382249c2f097416f4e1585ca0c4a708c2b1271d38366ca942e9c0f01648fb4dff8bda1622217c453085d37ee15993888dbb002c36e4df78c12444a1c2c65b0709134e02d84d29beb1214a324df38c1a52ca6f7c46727e937b622a93da9bd711949f9437f806e0dfa1e3c161078d379e02f92d89b5f11646d74d7b88ba35ea54bc06f152d379601d934c9bc3019c9c84ddb8cbe424a6e7c03925b5371623493aa90cb0a9c4324dc1a0e21cf43a0906e9083083c4204be18cd62f826dfc4ad1c3d36f628892d480f701ec8344dbb88fa52826dcc4890dd60a148a14daf8bfa52c26d6c5f308aa18548ae94aa9b5711742ff87b121e2086c9f790fc9b4317dc0bb845d04353676140922c9ad317f46b44d9b890e04fc11b4d998d2e169c2704d9788d2504a6cac0f128bd364e3b591689b23083c8874d8f8c1221ea6c6c1cf2581127e24f82309b1710f42198312800f02fc01880069b1318340d182309b0f04bc8794d8589024e626c1c48b0ec53606220843504ba0c4a6bfc46527a60e9a6bec451279935ee2ff821c9af31c541c34d5f88fe12246af4d7780e648726b9c605044d35a6069821c9ac317bc30b4d5f9abe0d441a98aba9abf452c6714be1808e0c3c13943c38cce481a1e0c3c308560f0214bc2970a752b1e02c930e952f13fc8ea496fa30a45ea4b5c03b0cba12ea456c66326a9204e035815b03de076208cc213042a04623d3c66724a10e161c282588cd319a49a1476f88360b5a313c069266100060008dd2888719743b74001888600040378df90126189c6ec462981ea1b5a1e9c1a11b6d026e05980b503fe0b62000c0011ac637e43d3862901363764222843f098a189c1e9809300da01a419a881300d23642409c06d29a63714994832101322a5a3d3c09b1ba91dbe01d87a68c531454221409b8002026c28c8d628137376432f94291bb235cc0468445087e0cdc04d844300d24c9c314876f1026026435a4813910e111421c8a7f14da0b4c188476f910e10e421f82f10d6a026416a896e8c53376404d80090886189e0aa9340888700046b141b1807619748e0409b9bb21dbc6ec865f236d00066ec8629013606c4000869b270d0f4e0a19341110d026e6ec80010cbe0f4c346809a87a7373c0008627005200ac1e9918d1af2499c6c243d39bb200043148627005a00bc32f844307a63792221cdd90c52189c017820f042a0c3c22181068c4f016c3148001011a376410782150c4e22b434d854726820544083814305e20c3c047878b238e204c70d8d9724e63852456c6271bb2000432f86bb0a8e1b5a436c0192409189e6ec8001115a189c32f86bb1087158436b462780b60234443808f0f16471c3e68dd90002197c421886d0d1e47ac313867f1b164e3c71b8812915b37640008d7300b60234443808f0f161f3432f8843285221b626594b7264e4e42421c05b110e023c3c587cd012601cc6ed92551b891e9e25c915323811a6e28494208c53374c6ec80010c521a3c6f446298f4e06c400480931bb2000404686290012024c0248df51bee139c0138dff0d3619fc9b98d948f4f06c40048093009200040468dd904ea01643d38dc110861a6c993886d0f161f3492a827d0d0e3882436c027011e05246cd4843801218a404947a784ea06c46ec80010edf00242f38de90d12157c34dc445087e0cdc0498215042205440a046298cbe1aec36b80fb0db106c6000868d036237622d1c65d266913f627e8a2d02ee291227ec17d02f2288a279c68d0363197c04dc4fd0d59000603f8dd90136000427183991baa13ac6b485a28233091c0238024800300046ea40538cd201241e94001813601fc6ec8001095a014c013802f005a00ac70f86290231014e0008555013600040d884ad00a6387c02485a280a7026c00081b100a602346ec86291bea1a6c02c8d97029213cc04746298cd2)) (q (ReplayFast.packedGroup 6 0x1ce494c55ff8346079aa82c4852a09125e23c840f092d57f60be8717071152ce1f78d06a91b0a046c28339065b11041964e239c460d7c5ce4d9d845e0674a468d9d0eb252ca711ce232386328489188810f0a576c66355fb88ea1f9487683bb045a09d40858334a6db4db43d955f9a2721fe4afbc3f9091d577622e95dca6d70dd46ce432f865e4daaaf4c40f017521ae43e83fd10d5388e71187b71106448caf455f587fa0fa45a547898f1221daaf9c36d0e2a05d41c455f1a38631ac89188810f0a576c64055eb862219acaf555ef85160cd2af6c66504e157ae0208270abd3470c5dc8e211941579e33086af0c761c72af2c6650629578e3db95e19106448aaefd5cb224557763d890f122160e0c87e55db88aa17e40be821aa83717fc0be941aabb31fe4aebc46d091d217e22e85ff0f6243c442f552985ca54a2aeacd692ba744ec7124e3188ea38c2a66c715299954a6aaf95288f5f11742ff87af10ee217e6bd885f0ea94c76027931caba3198438e55cf85c21fbaae6c47b092d572e44087851bd9572600680150161571e2ff93f89d1b17fc22e8e8d1af5571618b8313008f011c9975565aaca3eb2ae1c047008a0e928b9c48722e5547eadb951f020557062af84d90ae91af635e855eab7f00240c955bb8752012c1d355b78026002408155b5803e004407f55a5890e126aa5cd4b92b6d4dfe233937eab2f569402083a4aa5753dc3a2537f83164dfca2f51c3a38654aaac0c6a52b6a4f328e1d581082a470cacb5581ab7654ae3b591692b0152e6a5c952aab7b48fc8df55bbab02439e24490e6ab73198438d863b0d5d56dea5c8d2cab6b1c4c9d755b3827e366c37792992a96158494b55b185d6039c95f42fb85f61d42ad7c5470c6131160d281a1188956b632086390e7556ae3d687bc90e3199c36c47eb8fd621c2ad4c6990e750cb63ac832cab4f0a0416c55a5874a507c1375441a5420cd4a309440865b0cb41ec518d8dce4632ad1c65f0d5e568631c86d8ab3f072c0e28024ab3b0414a30559b8dda566603b8334ab2f0d941af8c528ddb1bb419d55959ce2399c1508e64a6d703249b553c18e5a4f02ac9c57f0bd153ee233818f29f5539688b94e4a6db1eb40f346dd88ce083c302931510821b749b655918e4e1d129b6d36d1c31563e385958d82d24452508ca11142a0092ac5c20f222e181450a537fa83e4dfc1d2558990ee4f32a0fc3a50cde0ea29c0c483283d38ce1b78e32a6bf4d7c9c0558788b64f32ac2c5f70e9d175e2c285d70a65560e16c82df00da45e2ac0c35323860d7c64954f9831a53e2abfc07103a555f603480b0aaf7441487e551586de5452abcc177286955de20281eaaab311fc24a55418e5a15e40d78596a99b53347114e9588fa44ca746c7b72a810ade7468e7d056e3a52a99d5332ab239a2abac40311e1551e3449546a237446c24755738e5a127e2bc860d093d4ea69d481ecaacf17e4ab35571a4460024908556f86ce0d9463c556d837208e2ab5c4d90b6155a62fc844f2acf05dc10d556585423e4aa2cc06900da0cd2376c6ed052a0cd2a1dc1bf28754cd6a2c8c79080a2d4a93ed27d2669558e0088023032555863b287630dca4622aaec0e5019535a622e8d68aab30afc1529032a387470c23f9272a90f117488551c3a3861bbc8e195590ed6521aaacd1c32ab2102420a955d05ca557e37792990d324d32aaed5292385556e74c82a71d71556695a91c2aaaf0dbc1eb51c3a38649ca9b8c45d26e155064418756a387550420a83532385555629d807121e5554e232818f01ee0882aa7c0b12a9e00fc11055519022461412d554f807a02c2aa6c5df0abd552e290855eaa93474c35795478d161d9aaa2c441062155061b39540aa8700f4059554188ca1254936553f8cbe198496c553da81651e43b3543588ba442c3db9434aa7701a405a953980160502a9bc5170d6954d691f806b016154cea9982ab055239c2a99cf9b0582399aa98cfd31faa1bc47e843938726111aa8cc2772a314e3e29d938f21e554be2328267031e0e92a96c06b03b154ae1fa8b52aa531bbc8a15527807a0c42a92c47f0931548e223952180e246c26bfc2691afd547e00681d8aa3b11f424a551b80da0a52a8cc3f31f25507e0e5941e9c53197c71486d6a21b121c886551781ee0c42a8ac1cf07b5544e0d083beaa2301dc956550fa8f2459c14780770b69543623683ed091d4dc688590fd02d24dc29fac48b27e9542e1b8815b0749542622083acaa0f11443a955058e721d9a70dc4651c360e92a81c25d06294e3e0d9923085db0bb49c755018d461d32361c5270dca1b0aa7fc48b0ab243caa7ed299269a1a6419b54fb84c60e92a7cc263075553de3939298a9eb033410e54f3889e35a244fc063113d53c60fb853aa9df070426d85b4a9db12cc29b54eb849a4e22a74d13b1af54e463779390a9cf0ba422352af83724abaa72d23121e54df607e937ca9c708e4918c13b2461538612e82d8a9bf17fc3aa54dd88ee08ca950c13d2541536e1098371221953662ff845d299a086aa6bc76b0ebd04e63b58d82826704e409954d584ce06341d554198e265062a68c24f0749533e089847720d1533689d90fca96f1004a5b54cb978a35a469a54c9a446002491054c39bde0e9412e82690e3618ec39983d907b652fe03b8292a97b) (q (ReplayFast.packedGroup 6 0x555ab40c0d3172559f62f89506acdb119c1079389a25a4e2422354e188325382b28c32506423e7ab25d6512c95597e238967cac97597cb25966d1895597e6448c5906ae2a52826c32506424132b28d65f2ca159fe31d862f0e35382612e8e089ae703cc6b9567d88a2123ab37cbff2cde59ee6be8451223959e6b3c8bf3069e295ab3cc34306b62962b3bc467041e1904916930eaceb182ca47567388da0ef2b38c4771b3d254e4a99443127159ae305966aacdf0fbc5fb566d86820d14539566b88ea5262b34c60b08e25262b33c5e30abd59961ff83ed14e1598e1d486fd297959864188618aca3594453f835514d9597e1ad834f06c2311ab2ec3ef145d596e04284eea97b507ca5e56598c12164ab2bc3f5155d595622d8c88a54b004c952565388b6312ab28c343069229aab27c1bd271e5936323863d0e75592e1a58341150931d69e68c74a2b345646fb5605815215640ab55e9802a00240cc432788ee083419354df8906361a9fdc12f223d1ea623f96050f5245a49fd94df0f5245a41a693faaa2711dc6c454df86b2324a9fdcc53068e318a976c31700964fea926c0770b611eae20880ba8f5311fc8b287a907c602ea3d4d64d2b964eec23f87630e4e45a49768c21168633545dc8477249a341c0d08d2102ee079c3d487ab0fca1ec41df84272acd4f6622e87b121e235eca6f80cd228949368d684971a4611846c48ca1249a1eea976d64d2b964eec23f876322d257a4b2587272c0e4bb4230951319c22eb49ec8b34aa2711dcb278aed178a2e74a65836d2a261f9ab27c3472c062c92b26d16906662a7c23f9605068e2a3ab25cb7916064f6461555c78e2a571aae5c47d1b0d0c9e87687e50fde08b419383baa76f0a04a1b513d8bfe572c8884d398e3e4e6c11043c5888e0f1419a4333866645a49db913c988b311469c47bd88ea1ef2b24c3f503d5515e23f9456ac8f19bc38e56458dc23fd4b1bc7152c6d0cae19583ceac87118ca92486d881e10541bd47af8f5e21b4325553980d254e4059564180ee45e29f7d6332afd311662293eeac7f197c16c551784be545ab1dc0f72c370624110556f883e3ed2711c3d12c350cce19982991c4655baae4c1f30a75388e2918e22aa5b5724a9640b1808202c2b1cc5bd2ad558ce00d80150281477688b91dc90db21b400f8140ac4f15548d2561f86f6111ab0ec2d905ae02bc356561b82c25862131c41904c6028c16b56198e0a0deab06c13d0671087e22a85f9043d581e105820d16f1578630281892bc14dae0da936aa8b7516c1125457882a515aafdc1c100d2081a9bec46926f957e60d095faab5756ac11655f588fa14eaaf9c1752c31539636694e4abe3112c1c455e181f2088aaefc1bb0409560e9f08cc6aadb11443aa5529a46255b401246978d2e47723f4c17922291ef63de87e92995544e171845308614bae23192eaa9cb1c543a854cb86da0f9ca89475788ae1d5aa06c62f0cd6560a9eec66f2b054e6636593989af3083c8968605108214840b194e486670ccc3b58d78a77f1bbcb15526d84be58ca6bcd1691af146ee22a95f8863f3e8418f8430a27b0d9c936507182fa3d226bcc3331af22eb41a78bce9af335e48e190711af20d3cb0e4d798666470cb0d47f3849e35e23d7c01d002e05023a4c72d0e91148e23f96048667388c3f9847f277e0ccca948e230fe64efc1998b8b0bfe470c635847f2bbd0cce23f846123864f741998bb9178a2de438a836d07d211d4a0684570fb621dc1c3961f23750cce9ee847f08c2470c29189d713a6308468387af2c6a43b468e8e31227e348c94c86ef0e62486419991428a474f7423f846105ca148c89e540d8fca4a643778727281a450a89ec4550e2a448c4408785299635ec066888707d244f2291d13f1b720b948e1912311021e146bd80cd110e44ac188912d088e1b4c12f96270a46192a9eec47f2c0d4efe71193910fe71fccaf88b8a8fe7388cb1d87f306a62eb289ec457227a0c5c3ef86c510fa46ea3f9d63908ba1fcc1058461277e304c670871522460db423a83e910ee21f444087ef0fbe1e1417093dca77f585422e820b08fe1184af18d7b019a221c38a912310ee21f43ef8d3708e60db41f487ef05c244f28a7c24f228b1b1418a510b88e64efa3f9c461226a470c3f9960d16851fce23091352c7e17fc3f98b352be6453c6f647f388c211fc10895f5228a0b8422a820b2bc6442c239836d0fe657828a2c4550e2a448c8a2913cac7f0334b1ed5e31af557ceafa8455166a57cc670563b88fe581c7115639a3860d4c66a56378e263482b1ac45d2ba958ce07d8310ac631c1c2bf837aa7bb35ec9ee8386ac5f0f94aeb54b3ac5e52cc688562f87f20fa4696562d86da0e1ab15c2810902450a27fc4ff016551062ff96128a4758a4a20433385ca0a14199864b0da6148ab14c379088d589e323802306f5589600d800d0201588e00d8100ac431c642fb817927f1582e063960aac3f1b141278e14a21711548858b4aa86311e4a18561dac2a33eab0dcd112c2a352ab0cc17917b9585e22b8e24ac2b576c89d93e0ac270fdc88d8decac23091c12482d8abbf584420895df1625584689b8e22ac1f097c07d8314ac1b55e4690560b84be0402b04c03d020144d623e9134ac0f1184a18510b82ea442ab02c4610935580e2ff95deac03) (ReplayFast.packedGroup 6 0x3b56b9c974109c612b400c80111f9213ac3278e6d1f8e5d147d481ff016602dc0aa815305320b3c1648ed51dfa3e147cb886521ee4cdaba2c6350c8e1c6cb9c84ad2e823f243a18fcaae8743dc9a5574189c618f431a86aca27744eca43573f86de1194a1556bbad7636ba218c243048a10c2b7cc4772df15cf62ff94171c055ce642197392e775c9cb9d86211fb55cee6e991169b97117c459c36f081236aa421c8431b96158445948439086186442487b121e235ec2988e029b971864421884913fe2832421c8b31b9615a44214dcb9b965ce46bd97358f6222de42486189087372cb9c88b31086158445b845d0bfe5bfc71286cb0baa505ab8fc7132dc5210e066884301a65c7a421c8b30c8618d4421571f916615846e597392e3e085c303571f895e12ac2a697352cc359844404dcbae3e12ac3108dcb222d5ce645985692e615cde0b49486ae6b4f2c506573388be126ab98d72d2e5f585450f572d918a470c4eb572b8e26283289dd13b1c055ca630593fb129927fe3d890f1290e160c87e48b3916618d432389ff0e361c4c7eb49fb8e1605a4a6c48b3916627ecb928a072e4f188c6ef9728ae4b1174b91c619109223968788e2491675c8cb92894d04225ca450386090c32280c42495b30aca1ec44d888b3290e0d3c4ff817713ce36ec47257258c16158c5035723ae465c9cb949725140d5ca630e9116ae4f5c9450386231bbd5c962ff86152dc621243d894870b0627fab91d723140e188cb8f5723adc61c4c4ff57218d8a0334a74d4e91c055c7e2558fc4a53b160c25e46db8c5e18e436d4805876a0c8c13d4145828a022a02bc0571009384e02d802d1c25201601681e3056a024225cc059253a201425c4e3980ae38e2b8ecf87056239bab8dce6f2e33052477f465588b61b342f887548973195425c537b8cae4deab8bc6a50d4631f225dc03b09754dee17f82af238136fe0278dbf26f55c562869362a23b117488e8e02ae2707fc05b44b9806a12e2b88c3b10b1e204ab87c05b00560794048570d8a2a07ec05b570b8d121ac2b84c05703c64da29b3c04b26cd1a5e2568696897314c425c536989d64da2b83c6870536379c87b81b0ae0b0bfc8e0570380da010416280b4ae0318742ce546b832651ac0cc56ff8d960602b7ec46304415bee344869505b50ae6aca82b9055a3dfa9b6c17726da559ab7cc11329315bde22d86cd0301526630585f1293139fe2408e7eadeb0fbcaeb56f382ee521c8ae8d8ea3ab14548ea4047873a011a3e8cde710161e643e856f180d202ca94ec029054a4a72b77c059054a023a900c68724015bb601d825aab7f0054adf56eb81ea0c52a09c47d28255ba60d096e788ea3a12b72c60304514b66232825d25b15b8e2ff861122b643f2b70d48723da08c2b6fcded23da3622b6ec6a507e61d32b6dd1cb2a0d14b638985fb0af218248d48847109220ac87885850ea61d3c214852d0fe15b66230930690df123c2e78618907720ec43755f7889657daaa0c6090c29519e9f0871928cd53e63069540a60711d4981536b88264daaa55c41929f14e4e2f89392870b00dc1c246e788aa52aa176c6e705d95b5e22280010d8a10e418b53ff88d24ffa1cac071072906062f88180ada3119ca5d94eb075958a622796d09e57084cb144d7f8cc235fa78bd04d1e2e0c8c79556d588b61d4a804c26720114ac612492b0ada736bc65156d1a2360872995c18526555b3e3898924ad9b044cb3856bba276510ab4cc4711b11537603b9228a1d736ac6bd844121d5473623891cc9d8f5a6452c44e18226537203cc07909c13916009800901fd38f671e8e4502963b1ab46ca730806289a841c3d50b5d3abeb4684c29d3f420c74f96bb1d5d5b2e22c821aad9310ec21983a6ad8f062c1045277a4ee157ab62c01b001a040ab61c15f03255af612396bc9c67084471956c1a9760892b5fcdab10915ae6227821ca1075ae484184e721355af61258312ad77139475156b989d213ac83f56b78bde17b467956b5a4420882995c57f26555aceb598b93069e2e32b59c35b068a2e8ab58d44314ad5abe8c384c1234219b41d556ad8cc219941d3568d809e5a32b55c7810e955aa62f785ed14195a9e2f985ed149d5a9623394eb07520e9c12394ba9fff3ffc749829b1d053ffe15882a51ffd5a8e90d85aead430674742565388ee3a12b27c48b2c9e14ea14bc69924360a5a9eac24727a9593e24591f9294243ecb29964ead3f2fe46d78b6e81df03bc012569d86de5a6e24283d6a6570dc499547878c161e1c1175699952638c454e5697ab860402b4ac00b00120502b49d1f909164a5c29d56538c9218fc39d52d588ca4b5263ad65318e95a466be8cf2a7ab092416b52e188ca4f528fdcfd10cf23f1a819c371075940260c68050a003182c8b64e3d8292051c71e4ff9a3de024a74dc06f008202d2742c60b0f0e08c273fd1890ecd0e5e1cb91fa856f0dbc97042ab84060e6c10342a19d0a0aac73f82a105720ada155ce8505820aac15b4e7f9cfe0ab47fc4e859d0a3a6c14e82b5056d3a6e819829f1d353a16804900105523a12b47c18d030a48c2b46c4650092013496c568b888210dc1d6568989c218ec2c0566bacd62abab43cb6717fe55e457855098cca1984909831506260114a8456858e2647220dec1bd0b7a16c2b41c07100e6))))) (q (q (q (ReplayFast.packedGroup 6 0x25741b3836306ba23144bc899f025a0a048f3417f82fe38e40bf88f102d218d43238a070c0a562c50f817913ae5cb4233871b0e261b7a734d10529811b7e3218635044203c4a4686df1fcd281e0b4817f11e2287c0bc8a069c734b344974a2188124c02503ce1913ad1ace22f96c68a6f122ca5041bd8c0a51fa0ddce250d9621fc412853682ff422c7ac89f7037a05a40bf86b30402067471c8a070b7a288450f8e6907de27840dd895d08e2183411893550f7539a60bf8a1f0c6a191c2558fa70b061c6c7d84e398d6612b425584e31cd20fbc4f081c30b811ace31e8635015602a450389790d661aa42008fac8e433edc2c88fc282ff06f40ff863d0c6a12b4255817f13ae10644bc87212e56281a390c63d02fe275c20c8019081a0a544f08979037a07fc32385bd14421cec3968fa3054a39e20bfc1bd03fe07dc845814303ba18d425680190022191c1be8fc109c6577c50f872108261c5c0bf8e771f963dac4bc82711c723e347f9829f24de3e827e0c1ff1f82281ab95c6b30d523eec7e490c589ce39c27e0c37d0c6a191c7e0508b837a18d4323908b03fe5cb41be90c50826577c5038fc1943e1c8438b84ad095639dc7e08fcaabbf27841be863d0c6a191c2de8a210e76287c390872d0e2e3fca862cf59118a27dc1b08978a1175cb47ac89f707f20df431a86470e3a1c547d84fc189ce3f02734ce691f4e139c7d45003a0060a947444f599eb224bc0b48a1f02fa275c20b845f0c8e52f421d84949f2b105c05d4f5982d25bf47ac8333118a03c49dd89a306b225e27acc16908c60894302890d2b165bf40668a1f1eb2281c25985370aea2094078887f2886268a7acc16908c6202411241bd82d225dc50381bd1f2a23147ac80af06ca25e27acc63d0c6a12b4255851b1eb208227cac63d0c6a12b425580ab218a146c7acc41b0d5d06f64fb81bd12ba3d6450f821708a235f444187ff29820f8c1fc8f949eb324bc0b48a1f02fa422a0dec1690c6a191c0de972f13ee105c38e972b143d06f625684b112ee281c0de81690c6a191caef8a1f0e363d62b97c3e302d2287c25684b112ee281c0de8a210c6a191c3898d7d0e3621f43c08f59287e06ec85085911ef15cae2088dbb1eb1422e4bb8a0721165cb4862c0ab0411422e4eb8977140e18f431a84ad09561064b9680ab0d5e146a7acc9e10c7a191c2558a210e761cb48628f590b06422ab82cd811bd55b3e3898a1ead8f0dbc20483a8abbb1144a86556386de102423c83d6a91b1b444d1546b895a3f3cba084e51fc94cf612e83aaa59b287c0bb88f09257232c49581a311ed249601a8924a51b0eb40fe83a6a4b739ec14f8fa49f2b5cec4eb8f95125d3e5e42490f127c13e561be973b12ee281cb9680ab2d8d246601a89189e7b12bc2588f3c9f0b11fca35416f841e05ba7c1cdd9222d3d0e87186d89e7b08442f449938d961b344c94ed5a2f20b6a746c47b23cd35c630186248caf195cb824a1185fa3a32506c2ff036127fe17f970692ef25dcba08fd092ef25dc27284ab1f71273eb6490e893931214a464977895a3f1a486c6cb1429236e25684b10b5d23467dc8fc709ce39ba444c5591d65202e9668fb290131e64b9d80350c8618d4323876b0e3611fc40489250c0a1b5c50686cb1fce1c5428989cf1fba1a943a18977082a3eba404c6470c6a1c6c2f5973b0c8620242c785c31016181436b87132e76008c00c8011003e3f9c3658a112a82212487893e122662722405d73b006a24bcaa0884921e24f84899890c9013191c31a871b2e7600d425684ab1012181cb67852b101520263218635095a12ac30286d710121c4c405cfc11f96138c28a85131cee3f84017805b0cf2496c42b48098d961c4c7f347998f3218d4323871a8f33190c31a87990c0a1b5c7e98fd7100f1b2cb954799ae76158430344a1890e43ca0b7c603222d00d6b9d8034816f18842f44035ae72138c25684ab2e8200d47db8fbb09d239ac7dc8799100e186442487b121e2521c87e8e030e1602dc0ff87431f4d02de362803102d2033425584ad1f6e128400c8011016602dc0a98efb0602018405f880b10121de40b7816b11b64b644684809848208fc40448078f3200d425584ad1f6e5ce4ba08fbb1f7213a473584e30942006400888892e5e5cb40a98efb00c202fc40380b711e2202c4ff8f3d006235c24ffd739095600d42568fb72e823eec2748e6b1f725cbcb968807042e558a405c7d30f92219492288099f2a0b147c14807895607fc0548fa7057a25e23ccc035095612b47db97392e823eec7dc84e91cd6138c00c80111af63b4c3d887b702aa2124441928d0166186487e8f3d03fe5cb41c18fa6806b5ce4ba084e300323b5427384e51fa239c477e8fad006a03340aa8d7b251a1ec43db8f431092220c30c90fd07065cb201ad7391daa1394ba084e31fa2139c7388efd1f5a00640088ed9006a3e143cc928d267a02cc7a18f6903ba056440388490c325cc2403c9ff2bba20247cb4799ae725d0476a84e51db2190c31a879905e20c0436c8fdc8f335ce476a84e52e82139c73881531e023b647c2803500460064008801f10161e644038f97109218642b28a109f2f43c44ff90fd0cb212f27c2c6430c6a14ac29886d71fb93bf600c801103fe02cc05b815502a60b3c1648ed91e023e247cd82fd2e0d) (ReplayFast.packedGroup 6 0x7c871889480335cec00f854b0032438c0028575234a202479e40198a9625d4002801f12a60b9490c847b041e118431e80230032191c94c8447222e0cac1bd8df71b020a522a5c005133211fc10891f91e7a152c1a98a1e9bef190c31a85430dad152e00f8461000a18f401180190022191c90c82e512a6111c1e7837b052a44646c0854b2421266600f800512ea48644a992b5253226649a84a218e4e264a44dc479113526c62049192933311ec00f8461092a00144a982e50046191c43682cb1362111a4c9c47f0ecd263600f8461000a18f44c6847b05ca51c43cc934c931b007c31e80192db245e24bac6430c7a18d432387af12cb00149e9495388f6450a194cfa31fde0ca4784491381e20c4247fc0351225226e2049348803f007cb9d890d02fe186442490f1113626344cc871312ca472244dd73b02fe0abe30c82a1909243c432a4273a4b63e42137d17d055e559200fc2732e7605fc49c889b041e007cb2189a312ee445a00fd73b02fe09cc49c889b04de18f431a82a10d5e004400f8411253259344d181030aea5bf42de81f923d1226e47b860b006a3e82137c63d0c6a0a84357801104de09cc0118019003e4ac48e2889a854309cc321863d0c6a191c15088ff08c624e43d789a3000a12b400f954d268524e600280112c9d23fe15088fe920f17c48b6914891ff09cc44a8035120e0d1447f4895806a2252150c41b08f6225c01a8273112a0d7c47f42738542106c054863d0c6a004423f90e904e6531c16f42a1854200148d2493382620ce2150c5692e7605fc150898d2e525bda150c6350c7a1ac432186d9000a0a843f088fb0d4e3f7c3798fdc85435cec0bf96a92b960a8444088310c2e182c49c835912650a864c980012e76572c0bf86350c7a1ac44a9860b12ea004431a826f000a190c2568023003212bc323801f08fe44cc2af815302620bbc95882a10822124cb0f49ad83fe07cc2da496d88c64c1a4b2c561132524967a186d6923b17dc2bc817928cd210e241853a8f33104495a461f88be2882255d027054e4012221d7350dcd05be17f8442820f1cb46fb400590861e64008801f000a05bc25580ff0ae2041a002c84302fe2494002896d1086187a46dc8db123a433c39f9072923b1cf43a1907c91b741ec86c87412199187e4d189931fd500164b6891d10861e64002861f0ed5001600c8011003e445c10788db020e001246dc20f12ca236c4d6496d908625b24d6c9e706ba26324b6c6430c6a1b6248ec91d1c7226b4421856512d938e62b589ad8f32247442195b5095605fc492c5f1124a186442490f1006a1c4cb6a88fe8957187432186350db212bc25591170a9a264c6ec496d8c8618d436c860713263e0a4b2c011095e12ac00f854d0ade03fa4b0c41b112d226e4b0889b068a259248ec20f08fe118c00f864310861bbc177844702de1e644b6891d0b9125b610789a302de445c2b4896c92eb2584a478974923b008c323930722660dea421c843123a11fc0b784690f3226b40788569044217240fe8896935b210c0b789a3041e445c4b6c96d12ef20242ba496d9346201e32186350dae191c38d8feb100e3fd248ec84302de1e643b589a3123a15d428986430c6a1b5c7f589698dee3f9248ec9a302de05fcb5486ef0ed611a43cc863d0c6a006400880f10ad21ab42e485c11b2a46b4b02822122f2107413881692e1a0a844b688f112d1210ea7f8f590ad225dc0bf863d0c6a1ab47ac8799095a006425888430c32211c87686ef1c7217042e487590b6e18ac0ce81f703ea45e44d6953305ba24ca421c4ad0956118423f849510861a8c7dd8fc91dfa4312421c843123923ee01a88fa936326c40004f598dde00d448383531129280e23093ce93631bdc6ea4977ae4e1e6246dc63d0c6a12b425586ad29a5230622c83010439225e23184948f331bbc4bb84ad1ba63f1c88b8559223e3bfc7ed875911b63f6444b87991361225eb9d817f0c32211c8768977118225342b48353112d2306b9d817f12ee182c23b8113046216445018569118138e67ac85691c713eb62288e249f4f5a6487794c0935b182c86e823108ee26b249dc93b06a22522465c03511953e86b7b88fe9eb312aca358fc49c73279c1a889b0943f00d44834a15aace05dc9d44a07904a2132486c4e31219173e2e7848e8c5712b425881c30c5527de2e18fda91ef00d447b49e1a7ae21224ebd661229126e6817829b20b9268e1078605222d267e23b96de92f31c5483d47b98f7218624aec5f90e2e4452497d5db280e1622486c5c912ed23c61fc871508a245249fc88830856424a462c023002211a407886df832e08820bfc17f0c8618f431a8647006a24bc36f845108ae116c4fb89d72e5a267c3f080f10dae24347a291b726351b7e01a892f0c8618d446286df0fc21b5c48686350c8e1c6cb678fe68dbf27dc01a892f0c8e23c44eb846712ba220c3ff96f50dbe27841f1957506de51924aed3cd143d23c64fb88c5006a24bc321863d0c6a191c1fc86df0ff243c4478899f01e212bc2558715229238943a885eb142a1b142a648f193ee0fe436f87f921e25392462d72d118a268c1be86430c6a191c38e86d90d9a1c547f348c5ae5a0df401a892f0c8618d4323871d0e2a438c36b890d1fcd1b7e321863d0c6a191c1a896f5091e53044dc89e108d6)) (q (ReplayFast.packedGroup 6 0x25fca1582ff1f2125fe123902f12fe3d7224dc26f093525fe17f942684df0e04125824d04de111c1378495048e09246b2820f0c6e003c01086491b860bfc4af90e90ede4824a15871d11c3509c7a4426f8926117c1248649048e238413795d1048e09241bb872491c3124c9ea86cd12bd1c967c49002870300048968381053218fc31b8249048e1abc8e2438188c6117c31b8649048e52341c088f912ce257c38e871514210e06231845f0c6e003c01086490702124c90487250e3a52a21c0c6450492003c1258649048e0074b088edb2ba2238407f814f1f5e3e2c7ce8fe7066a3c0c1c08321134d1c96231845f001e008424992090e4a4e244bf4a1194223e32392c6370c921c741238724a91b118c22f8249001e0084123948d12fe257c47e82d70ede4824a4b88cea91b118c22f86370492003c0108649048e523416b849324121c74a549389a71253a2a54c2470e4a2422a4bc6450c6e05d436c8f44a91b118c22f844911f2259c2ff948d0f6e220c38a8756a91b17fc3228637048e087436c938e8edf0924123876e9db719144708649048e3b6c7d78f8b271e57444bf83811fcd3e6e0078017003a083c07f80929f130ac414d8e9691b323640be88c6857305d4490429f857256547cd829f1f1151fe1f2947ea4ef462c93b547fa7b25762a35c5550b69519e9f09465a20a18d2a30c17702f22422a20c4552c250dde38a8376a8571c544bf542792fe233c0ba88fca8271c544b353d38dde0cda9d4c24d1be94e269c48247271f0c0417e8f8aa713191431b86d8a6ab0924126969a9413066410049c7938e1c6450443778e26272a08cc48105ca0cec1078469088e0dd41bb811901ca03dc01253518146097c16b534da0d61cfc85e53438d9a1b2c54449458676251419a5327a50e254a980d1c315914bde8e18a7c85b30b64137895ea5ab004c0048100a1ff06bc1f4872d08ea43fa6f8cdf104614b363058daca56317dc3bb52af8dde0cea950c1a31d094a3e0978238a4f3121c0968236a4df042c87a525b890e433a90cc6ef243148f623d90e8a46317247ed520d824200128dbc4630c064e5c8db8224a40f18248d451eb8e2e16228f4c7350e62192a8f3c0cd223146deafa8fc125d1467630584e0a31b11f46bc411985ca04628c4c2e522de046619a912b02320c4209bc2e501ca04dca30517f8ab204228bec471080659ea88bc76908fe1d8a87ac6ef264d43be5038532a1b3112ca2050cfa1e6001429d50cd880611447d3508ba236559a83ec71507f25b6a497c5f902fa24ba24fc1a3093d41ce37486e50c950c26184830d088d409e052809f00493f7e152925481bb0c0406e4fc181860114002479da1e610cc113454980be495225dc03722c246142a484ba828b01543ce402980aa00a40a24fa1a93210940c04007a90e001c6bd41638916058a7c1c451279a201688295dc8cfb19f415188049eb30adc39d4005800a43d273fc0051cfd3d0e00294129e7b0014b604efd800a5a9271cc0052da1383600292d49bef0014a754de3800a5a3a6cbc00527113606002966c943f0014a5d49e7800a567a4ecc0052a51268e00292ae93330014a71498d800a463236ec0050db925de002938e92eb0014ab0496f800a4a824b2c005246104ce0028132929b001497b4949800a46224a2c005240d0f0e00283c2927700146cb4939800a52a2495c005284d24660028e0c872b00141ca490d800a4832325c0050c950096002802491ff17dca3348fb82b607bc01f896e91ef1b343658c9a91c3197c36c48cb8d1e0b34a8d48c5816600fc11448bb8c46172244ac68700ce378a447c1552a85190e01f806b03de02ca1fbc3f71f4d18ae0bb82188963001418b8313018645fa257c035062512b6002848105ca0dbc88794db042a5b5cae180252d0657ba138c441086e0e92077c00501c603ba0bfc00501d64a3a08cc0050cd6481a01ac0050232024a001d279000647aa00fc00d2479006600c8e71054a3e6a00cc2bf054e399a008c18b2855001600c973b002200143b5803480335cec0bf8271000a12b42578019003e525cb34401f803e12c42de862b2e7605fc3218271002200144a689450d460fbc30c884b0f021d2c393919d127512c600f862b2e7605fc3218271095a12c42d785b10e4e067400c888f128a11b41f78619108e214c3f287ff077e109c247488fae7605fc138880988e23a12403c5f10c2d1bc62c88fc68c8f113cb7a46439272007a31ec12d2945152e416882284e309c4b9d801113461dac403401f803e152a138c0111231007e00882710c32211c876860f003e252430588e12356276424280050ed61d92138c36704e2223c201860f0022001445d845128321c9ca6b463588960fdc247427184e2152eb9d817e84e3183c48685692e5200444f3860f0c7a18d435680050ed63fc47f284510de2060200fc005003e042201ac7650ebe1214b264023890a1d9200fc76b00230064008802280335cec2f8817e802311fc00f801908c2190c31e8635002212544c6913308361abc13891c511f603c43f086d70629008e23f80230a9600d447b454b803e0064321863501e21f8444b88c52dfa1b5c8db4035ae7605fc23f8023000a232cb748965021600d43b3873911fd00d63c380351255008eae58019ae7600144cc8019021225dc79e40198032) (q (ReplayFast.packedGroup 6 0x3f6442283af1f66258c3e79185266e195c0d8934b1dbe3fa41788ff30a8e1b6c9a74963a4aa379c7f785591e11236613f84e3258a026a405c5591fdd09fe04d868700ce0a6c12789631cf2211428b827f1f8613149ae8fe9062a3b7c46c8257150e1f043e6835304f909fe04d89631cf2145c42284cb0536202c13f8fb305aa07cc05c4963805a258c76f814b22e1258e016809b05364d747e1865d25ba1f044018657238237947f482f10a5618c204dcfe30136258c991924481373f8c343829b049e09d427184e909ca39e47e18fd9108a258c021809b248a01a43e08f090f9a379a4b1cfe31dbe258c27184e526263f0a4b1c0670536258c73c92dd12cf00b4328878b0f82023c1af91c092c7194414d92dd0f82200c37b8fe9098a3f0c01d81b112d60964178871711f7494c7f948458d0e0a6c0aa81531dbe3c2417e80331bce1f44b8387cf0a563f0c8c28dbd108a3f8a13fc27f1e96168c3e08fd9238e48042c7929e84ff1a1c03388fb0f9e204413f97112401202e7e6880b075e3f62405cf6d0536202a4afc557067125762f88715239645221cec39d265d2556006800903b1253631185130b8d24f69f08b74926b084c49596d692630fe424d49278d9653a2490d19523110cb6242832c922b36549ff476f88ea1dba1fbc44b07ed18ae2fc862a922705f44ae490f84224432484c03925390b061609708920701647ef48fd88f226c247cc1f126cd23ce32e96ec91d310f44a648e18da645ea1e2c4810789233e952951e918f1224aaf48a7a95a3aba450c4671e7918de22994e48c53197ca0645cf87ea4f021c0c3f527e50dde0198e1085b3197c6bf424d88ea532a125c48512e906468f48762829f14ec906911e802f173c30a400f802e053c007401d803a3cd4190905a829f1184b5e86c50002092c12680ff88fe111a007c0170496091c07f96bd062a439423480cd001e053cb1e8914829f003c066963d070103fe07f80170c6e1b140a78351032222820a7c2470496228c3148465001e0d44123824b1146053c1c089b706c6380c4538963110226a43c282d908260dda322c3e3212518de00b88cf0d8a191431b88c70dad233e00b824b048e0c4400b8469122a11944df961513dd231e06680fd29d22452453c44f28fd228e23489128e4712049db40ff8492092c3914017802e092412580ff0e4712249e946298c8a18dc1258247062218a4b5e46498066228c8e0463faca23c141918ef6893717f4b14449385360acc82a43778c7e18dcb0893d5015a1ab218cc3e506da57c215cc489088d06461b38353135500863518190801f26fc0a78381089e0ddc00789d3139617ccb3e8881110620c43ff954123525bd44e8860b1376126c49e400f8042003c0cc814f07020ae4b0a8a1a85730ddc31b86490e4641c41fc85f3089e448c4c1889d11022554236883113ba550424d8a16829f053c1c082b9029e0e0431b800f00421924126824703261c6c1d6846506ba233cabc8994829f0e0424688c70632124c238846d114e380c4408785029e35ea453c6cd11c243ec49a4493a23a0d74365856313210c6646385ff089e092c1238493113a58a488e80cd0d8a1b2c18c84650ac6271a249c471114e124c31f86370492091c1b1893108265872453c46f08da43ec88f89a9025a0d9c45348c787c610041fc835d11e623a44b38465118d23ce4af88e98c7e18dc12482472c390ae61bb82b929b11b662bc892e829f191431b82470db2053c07f93bd271e24d2463c24d048e22461d389fb07490e0644889270702126c474438191f2231c201838111e5224647c88c708a22244a5888f29123122c108863f0c6e192412688911c1a0d7447e4891912223e4463890928ca35f4490489188de240c9de8367112123e647c88e991d2243a4c3c5f70e265b6a474c3ef11d1250644187ff2de923e64a0841306c623e24a0c9412752249a4c1c5f112ff11441fc8e69229125064a090fb11e525064a083e3070311c41c0497d8be259f44bdd15b2a8125069aa819d0c1a11c4228894112120fe46f849418c6e192412389210e3617dc2bc8d7d0e260eac43e8169287923a6236838091c31b344c148d986020bfc766442ba8ce10acb1048d586da5882454c60b23552276abd848e8edf06bcab9471d889e422a24dc483049209340e794c4892711c4236894087a7182c4034381acf6248216cc8d50dce240a15cc2b911b223a215cd4610572272a137c2f90fdd064624794050e95053e0a7836706ba22720a7c8a906be261a07fc0ff12f60d744d540ff868e0d444c3401d864a0c8c78c401788fe09bc0a7846308be005c1c083770c6e192438e800f048e007424d815501fd053e00b838104960934223824705fe370a00bc2d90496005c010824d029e105c9ce845f119e260c2238211126a074c1e9414f85b209bc31b8249001e092c00b8649049a064422380931f361c740a7833512fa50ac70083211b45064631b864908c6124c38e942b03221dbc4af841b11c10646007802103f206423b7c249048e26e216cc26f0c7e18dc3b782d90a2e1ab216cc249048e0b623b7c6cd0701126e18082ff1dc509be1c0826f093602ec231845f0ede25fc31b82490c92091c38e872512be0bfc817497f8492091ca15941305fe3a2c15290048edf18dc00780210c92091c3b792090e3a) (ReplayFast.packedGroup 6 0x26e0668156812300a47f182bf1cf2018602985151fb1014e0148fe300a60ebc7e6405380523f8c33c80031f86014c73c802f00c2458442b852b057e3f647fb8623270615d2030c8110f1a000c7e180531cf200bc0148fe3057e1bd40a28fef1e1215747e6805b0cf23f6426a93690b1e07742e386231fed014e0148fe300a63e8c0278fcd0cf23f6404d809110221bd47f793091fee3c24311806126721352048c0031f863f640298fa300da026c9498f4b012200a47f1864f22c246146e78ff301b63ecc0ff849d161a12ec7c740db80da00a47f18ddd23663e3c020866f2cfe4c7a04dcfd900a63e8c04d81f511763fda04dc0291fc61bdc7f482c91f6601b43a18ff31fee199c37a8fef0c461a541e191470eba1dac38092b5136502460148fe301220acc7c7409180a63e8c03680291fc6010406d8fd880af0dd4a39405380523f8c153804f1f9a014c95d8f0880a700a4029404f8cd200a60148e792a6e00a473c8057009e3e8a014c0571f46000c7e180291f6602442738fcd1fb2026c7c786650a01024602b8fa302e203747b680291f66015c7d1805900063f0c017935305a23d2c0ef82a501221e343c591610f9a373c4818ff31fde011c9738edf09723fa206ec0291f66015c7d1811d01ba3e3c33282d11206474c7f7411d9fb249047e68057249e3e8a014c0571f4601640018fc3005e0aa408e80290fa61e4440a80911fb2078c7b69241049104760018fc3005e015c7d184e71f9a3f6492085571eda381c784402980ae3e8c02c82a9048e00a47e685550239091e0148fcd00ae3e8c2ae89031fdd00a606e8f8f048e015c7d182a900b2000c7e1802f10a237849348f6d063a0ec401488170f260af4048808f1e9607740a1804b02b609fc4b293ee84ff0524784402980ae00a2124d2031f9904767d18fef06524d1a06ec0dd00af000c7e1868f04fe0a6416682c7059639e47c78fb3005e015c27184e71f9a3f6492085571eda3c240f193950f1a46149a5934f1fe5015e15a8f4b00063f0c13f82c71f1e19741668e7905963ecc14c8249058a3f3402d83771dbe015c3c6918505f9015e0018fc3005e051402b811c85fb000c7e1827f058e3e3c32e82cd1cf20b147e6805b06ee3b7c01782cb1f660a649bd81b11fd20bc4ad742c580063f0c13f82cd1cf200bc1658fb3058e3e3c14c82c50f1a46149bd81b126963fa417888fa858b000c7e1827f059a39e40178299028a1b6a15ac0031f8609fc1668e79005e0b2c7d982c71f1e0a640f282b50f921e449ca8f09108a0af6273970e856b0ad42d1427fa68a3f62027c2d302e1000e001804f1fc6499c7ec4257868e4702027c04f0a0e3f620b8c09b1f1d04767b68fc11e11013e001804d2842013a06ec09b1f45036e14c82bd12c500a69018fa28007000c784802900a73f8c37a880a8007036c001850b1cf1000e06d84e300063e3c0148fe300aa37ec06e80531dbd037601486f71fc5036e0018f8f00523f8c06d8e7900aa1bdc7f483991dbe37ec37a84e91fde15547e640db8086037406d8ede81bb0acc3288147017e0bf432486f70a564ae47f440db8732013e37b8fe880073d2c3388003006200ac76f8e790a16131a001c671009e37740018e7901b60b140368dbf263e3f3434a8fef01ba138c93f8edf1b8e1bcc7f440dda30e1594b8140db800639e433880291fc63e8c43287cf0f2e142c2629187098e3fa42958edf028e02fc06e40038ce2013c0148fe31e96052415f80db03ca077c7d98f6d00063e8c43287d30f223814b77400387960b0c8af8077051e0a547e6831d0cea13a400140dba6c6036c7e684f51fb1036e9b184e3057e4e543c591c700aa4a8a014cf4b11b23c240b88fcd00523e8c04d84f71f1d00a68ef8e79029200ac02a88ad09ee01247c78edf05620bf405f8029023a0c746b582cb1f6609fc1bf87c3272900a605f802b0f3e1e843cb91850f1e036c1298175005105c646c8f091e964d742848edf006205c47d18257230e13cc7c7425782e23e8c9ae8edf017e051c28486630a5614fc7f480dd0f361f243798fef2e160a6416382571f1d05c69ae8edf0a12198c343809b1f1e05c48c38fe90a560c043e882992e161bcc7f748d991b23e3cb8a8fd892c75c4c7d944f789ee4d8a46ccf4b01363e8c9ae85571dbe3f34279cfd905fa00dc93d8e790562052c02d8db505963ecc13f922a80a7014c7f4427f83ca3f649338f4a813709fc73c809b1f9a13cc7e191df0cd30ebc7f144f389e6236478444f381363f3414d805f09e615547f792550f9e46141af81b089e700ec13f8e7909e63b7c01e805f01363f3414d855502aa3fbc34092550f9e461432b81b11fd20bc42a38103017a37f2279c05f01363f3414d8669258d09fe13f8fc3005a026c7e684f30db50ebe37a83ae84ff016404d8fcd053609fc7f1896324aa21947f7855d1e11258e01687cf0f9a46144b392450cae138c76f83991fd1236604d88458aae3f3236dc5571e1113ce190809b1f9a0a6c36d86571fd221142798fe2908b016414d84eb158e1f344b344f3813613cc7e646db80b219a63e087cd24aa0eba13fc09b1f9a155c784829b26ba3b7c13f83af8aaa3fba13fc6812675026e04d827f075e39e42738fc31fb236c47f786f30cd23fa21d7c27f09c6026c3438067053623647e1803b0cba)))) (q (q (ReplayFast.packedGroup 6 0x13bc50e481fa7f6224a3e1c7c309de211440f895a908b17dc2c784ef0952129c4d585c3108a3744455c60925fd211627789d509de470c9fd88c2903f182440f91a8905f13bc40589f4903f237c42445f9833a49722ccc2770781152e0bc89b889df20bc2a58567115613bc4948599108913be417854b0ace26442778599a8221712277c82f222e1c9c45585f90ace128c25484a5094e246c2fb8563123e1b2c299898d103e208c38c8835103620b4485859909de161ca3d81df1191211645588450a9635c449448ab91f617e2422c769105f17e44b3856713ca1f444ca88aa8bf3259c2fc89f08eef12a425289a28bf3445c39385f9124617fc23f820b0eee51ec4e6854b143212a425286e10e2a20bc4ab860d134520be2b384a5136643ec85089df29e20fa483247778bf2248c2ff91a70a962864475877712ae20662ac92e88bf3152c2c2c5670ed250442e28d708a9716142a595cb0bf1152e2a58957132216ec4758585094a445c3b491ad0b4a16844ef81a11ec9152e47d854a8bf3152c2fc85fd103226442dd84a3095222e4422888c8bf3152c40c89910b76128c25485f9117224e444645f98a9626442b88a0b0bf2128c25485bb108a239a2a5c819105e152c2b588928a9720642c284a30952129c301885b25a203340b4856b117217d429a854b0b0d22ae25184a512ed20be40c88ab105e207447188b10ad622d2458c5851032159c25184a50fc225dc45848e39032247c2b88892915722ac3e88922915720642c288ab14161f8445c48ab8b0a180c9688169094612a42fb8586903326442dd88ab11c62064505898b11cd20664718585132216ec25184a7137623ac4cc88191042271c491885b019a17ec29a49c78946129c06985fd0a6926ee2fa89bb105e1f424ddc8e30b0a26442dd84a3094e207441289990a6a0334069885b1191238e4558585132216ec2b384a3094e27e447189fd0bea24ec3e8891b105e26ec42d48ab9322159c45589fd0b7623ac4cc881921e21ec44e3892321c60d7c4cb49c793fa1a8c4758085028617fc6f694871af6525487e8e03139a05a406689970e161b1496c80b90d6a39c2455c8fb115626442dd85671192246c4c5c9991032237e41587d1894612a43e848ab8b0a1804968816921c6128c25484a50bee161c417882d103a21f44bb85672b0e262a2c2c967132216ec46f89f112ce159c4f284a3095217dc3898585105e20744cc856b115526464df89670ace26444f249bf8ed23f6a4c8c6a3094612944c849bb904a033429a493d8952129449e49b98e2e162a4b3c56312ce202c50549b7aa8e1ab24d9d11f0aba5a4a0cdc1af1c62066c2ca49b1a3424dd4b72453f88d21ed4072822501ee14fa4d5c4a309524f844d4c71923c9269e7dc93171cdd268e3cd93769333128c252965a920b0d3c4824995905620624c8cfb91fa249c47e3498d894612a425385f50a66152c2c249678946129c4b345098c0611a43da80e5044a03dc245850892ef1a8c27648158946129c40a4975a1e23eb24b3c4510bf6259a4b7c60308d21ed43348224925f1c5c497496b884e173a4b3c6cb282e38924a1c9571afa5854abc8883127e23343ff8647128625961b7840d1be9258e1f7967a929317742d8493d8f3620dc2ca493b8bfe128c2548844927317e442249358f6235a2495c5ff094612a43898584908b1c4c4228da091f717fc25184a92796236638991e48f87183410684a9094e4ac43e148bb8806597a3bbc20d0952129c30687770f8720dc3e148ad8d8a4542450c7f12b11219639c85b490af13647e348518d96380a422d3c90f652056365973c9017128c25487130bee47946be47d18e2617dc2c245dba792176a3e1c4a9094a068c2ca45cd88be47f22c5c58b0b9a16323d0c307072d10ae1fc842a8f3f24f45b5479b894e12a43bb47978902522a0c0c45d03011e3e9f088ff1102174c41891a88f170fbc1fa83e916710a7622891532a0d025614e80948a23010c28892c283270114b1181928eeb127429d475d86fa1c543708fb08e03118c8c646ddae6a368236dd3011a2d1af623482268d7710ec89846978912450a33ac6750d2e2b940be8b548d2f05d40bc8bd08ceb2ec459d81771a2519c635d86bc8cdf055401e806924220ad444742798642017c13c400f801e24d20c8c00f0321053e007814e8cd3003c7e0465d801e409a325c00f20e5192600791e88a7f003c92d4509801e433a08cc00f0231140600791b6895b003c25644b1801e12c20bfc00f02fd03be00780ee800b003c00244f7801e39fa27ac00f1e8513ce00788a089ab003c71c44c7801e4772262c00f1bc512ee0078a1e8973003c34b449d801e279a1e1c00f13b10ebe00789a28733003c4cc4395801e26321bfc00f0db90dde00789768497003c1254329801e25ba17ec00f12c904ce0078132858f003c4a442c5801e24e215ec00f12550ad6007893a8553003c1ca427f801e192a012c00f0049018e031926a8493119c6b94247887e1d920b8c71520e905162f8916d27c1047623282b681bb098470a40db83c639ba048c2832c19014e9439082809f056402e876c8053017405f8774800700a47f180031f86014c272804f1f9901864c9876a80a700a47f186f51fde15640148fe31fb2014c27d8fcd0cf2000c7e180611cf200bc04893731e11) (q (ReplayFast.packedGroup 6 0x1dfc1a887f9153a0d8c3778a7b2c56191c55b488d8706182c56a876922d2223454e477f88ba22f21c1c80b0efe2b541c184ed89da280c5604383901629444618ac108e20d4454e838324de08ca1c1c45d0f7643b43d890f10fee521c6bd90fd1c06123c1c180cd0d8a4cb455548c390161da446193c71539230e4468a50917b43c471284a8911b223440a8a38911b1da440584612776223240ad57915a11dfe3bf8815153a183c6c98815153a202c230885f094d205640a877f94a2202c2f88ad121c61c4c8d48acd10921b2c3bf48b9822a22aa40ac47710160bc445e881521da08cc1188117022a22ac253c849094d22ae3d890f109dd223623f876314f60c7424c92ab1f4a09dc55b8411081228e4b018aaa902b211c43d480b951a202c40a4857908e201a405c80b151a1b344468ad50c16215a446c85b0ed256bc7f54857adee2a3241cc3471519202e546880b102b0d74560480b94a22a344058a8d2d762b34305856315a9202e5288777868e2a743bb8ad50f371da48b44777a222220441884a689df03cc22e85ff290e0874712815900624cfa276c4ed1556520451c8471080659ec56844ed88a20fe4a6087f921e245242fd84a98ac62b32253d1a915a110b6b5f83d2876f08f40dfc3511539049e0bf961a81e720e42548609076e03cc4f98127037d03ce41c84a90c1203cc21684a681e703cc41c84ef076e06fc245859510161ce430c88530ffe191c4ef44a981e61e6c41c44a78eee06fa251c44f2a1906fe07981bf076e251c251894312b1129624287390b29128e07988390be6082c25484a711550ede44680f3107217cc10584a9094e4bfc30484a31b76205450783b70ac22802251c83901e617cc25484a704164bfc304888d037e12944ac83b7129616f442b43b79072128c25286a3076e13b2446c8b9102a223245cc0f3037e2334abc8956911b20e407995cb111a22e44758619255224aa45cc83901e6128c252893b14161864426881d2cb615844fe488d81e622e4abc888c902b205407948bf8e72226a0dfc1bf10711e6e2f9820b0f36473a452c66d0981224e22781af0c1a37c2422c57d275520e62778a1d0e2603cc22e85ff094612a48f293cc905f11c4b3d40f988d203c411440e781ce03e4012482389be16c214ec7150539053e245814e903f0f9414e47f183164caca2f817f0382025c10147d188d24fb229ac70b0d6503ce29a80f28f87104c6fa4777a7f622fa29ac535037e1dda3aec3fd0eb91dde29a877712ae1f44389882d10fa19548e489370d96438c4a847778be2275c24585f10946129c3bb9555139a0dfc50586190d9643ba093c12709de1daa093c4a5024d1dde3e8882b116d049e093925c8bb7122c39c95148b2b1dac3b1453589de14d42fb8a1c8a6b13bc50e84ef0fa21c4c416887d2daa1d3c4d086cb21c6284a216c1bf12b2186442490f10caa0d3c4ce9391136910a62bf81c7030e4b2a1dbc6191036212a079c4ef125a03cc47a81bf8c162292079c81f01e6245c88f813f1209066e22896f481e74ba492e80f3125212942ac89930b4a16b47e341279b0616942d690a481e713bc25484a50f8603cc4968609024e066c48b83b711ea11f492e819d0b2a06fc41b842921e21d4c38a913312150ede079819b122e11fc106812709de24b430487c30952129c0df819d035e244420887770fe21c9c43b93492292242a0dfc0f3024e13bc49686091279066e07984ef125a18241db819b1222049c2428471095212947428615085a067442383e3106a596439381be876f03cc47a80f3024e13bc496848b0c1212a4252842d0c2a0f8c42388352cb21654393819d076e24440dfd34907f2242a093c0f309de24b42f6892281e71f0c0798823024e176c30481bf0946129c41789eb0c22523c4248989104211a4a3b8534905f182425484a5100e10b44238849106a43c4b2c873f2cf9176e09384ef105e2872093c823037e13bc25184a72dfa03342ed8a130a6a13bc0938a1c8bb7208c0df85db0c1212a42538839108a254241cd6fd09461294afa847d21e655540ce81b3018624f401280490aae382a2edc6090bb65bf2411c18b09de230c0c481bf094612a425284a70c124bfc6e88dc925f237322edc4a3094e033444941bf89de17c42fd8a12836b06d40df817e82c7048411c4127904620b43e840f38f8613bc302883901e6440c0de95e10306049c46f895b02c628744ea820d0bb5237e0b488e711bd049e3ce8121824e048401248df8952255c47f893e907320e43e148a5841a238a41cc8df11724c5441c88a491bf23bc46f895721c657844cb835b11f627c246fc8df11de438c98a95e1123620e44e088fb127d246e2f889ab06b6260247dc47d06ed23be47388de833712a4252819a91cf083430488e3894e12a42f892fe91bf13bc98a88c393aa287441cc5f71355058e30284ef0c1a256c88f85212bc2058c17e45db894612a425385f70e32176a3e1c7c309de23bc41c85ed11d520e627788ef0c1220e42fc88c3119920e627788ef0c1212a425285951072212c30848c9824e527a461c4a9094e211610692fe885b12a42538615085a211c21487f08f8721140d1819d0f8649744ab48b58be222c64bd9148885b12a42538017085a4bfa449c611140e14d2422c845094a12a430485951072212c40348458f86) (ReplayFast.packedGroup 6 0x11ec446841b112e2332446c36506be314229ac35306be3242270c9a306fe06fc270835319fa11841b294711905138627089a306fe14d411e945d08c2256a29ac4e113460dfc0df89571246223429a4957931214d61a9836518c113861bf89a3037e138429a896d11f711844ab44e186fe268c42a88fb12da11842708957a8e223d6172895889c30dfc0df90e312f623d43058617108e212487690f109c2255c67c86cb06ca4f843a78c6119a61c2c20d89a0879f0f3c38295a8934706fc6c989969343062c99e44a1890e25bc250499d836614ea4ccc3671969265e1a9836719d126568ce90ed108e182c6b049918c664ada4c6c0430411262e9d095c49313118489a49818ac635124bdc5f70bf6355a4bbc7150e26347a1bbc48b06ee25be234963a92af30fc8ce8cf481cf039c8ab48cd86fe07740df823d119a182c6008e2116ed23362f888cd0c2e255c424845d29361ec4878875309da45244cd94870e16327c0b486b3195611d4b7381a70356001ca4c49678e0617a24adc95b10be22da4adc5f116ee400447349598dde231c4a9483f8ee220fa4abd6f7173525463d890ea92971a941fd874c911b17c44a5860b2df2185c42490f127b20974446494b916e43c49ec912304ba307a4a3d1ed2939250e22d84ec927f11f442a8376925b062c102492397565be45bb4855831203dcb7e476da7b21fe229fc6030a7d03ce3b687c0809f03cc027402981e600a2003c0f3000d1dee079877a8edb03cc3b6483f81e620fa3bcc0f310a918b6079862c8ee303cc3bc43c581e61dc21bfc3c506fd1616238846f1821030e23480c286ff05342c28b510f3616141bf81be8b0b16144968922927b1a8c3a5493b81f60ca2496c14d0ac624b249bc6cb0a7124b64968937127355e46ab4937ac6a06fa496c14d037e1da41a991691755248e2c28bcd2af235222c2c9230b0a0532495c2d50171248e0a68563029a159c49149298e161d3a491cd3f1a8a3524259891f26ea4684924491f9f8a246e3118fb88fab17fc6f6414d8faa05341e2c367037d05360df814d078a246c2f89391196a5bdc32a86cd0baa21fcad98825289e351248dc1bf029a0d4c6744133826656c248bc5292ab9242ea6d910f03b105360a687d5837e35742e1871323861e8e3708fd6829b053411e83c4829b0f140df814d06ff0d4c599414d8be206fc485911f24ba170c30c884921e20534446855923f23f5490d83231f31053630c884d0f46447c085847d2aaa49741bf857509c604d42ac8557097647e47ea8fc72dfa486c33f84cf019a3e6440b814d0faa240a485c1bf12161b7467c891186a606fa485c353175524169878f58917b115cb7f43c5837e0f1445e8d4d069e364c67e48bd878a364c45e48df89da352245ec8df037e2414228834f0c1622f2482c5f12d9a33a246fc1bf18660d3c60843c5837e0f145b191c31a46237c23d83fd120a580c23082e517be083c223836b2c423572482c35f1991238e8e194cd1a45237e0df853586a633f21e2c1bf0a6a238c305890511be4ad487183c516b61b2c7d088c3821648621e2c9050be2083cb7483c506ca230a46fc60b11be17c4482820f0c1611ec44b96e92dee0f1465549058c16241423085f10c2e2124878885f22922edc575939d2dd22f0a482c60b11be17c430596f71736185c423884921da1ec48d58ded19564e7464f48e7a2922eda471c1bf0a6a17c41b28bef0c3248f442493d7183d14d60df85f111ea182c4718535120a239c30b90e3108e33d487696ff2356115c66f939d19a52416b7c81be8a6b238c30585f12df22eac22e8617108e212487687b121e246ac10d8ded21fa337c0b4853519a523d61a98c10917b13b467c43c58c1617c430b884921e2211c87696f708c6102445e82e5078a042c7d082330d8a1b2c2128e370ea61c5468d48efacc6226a475c2811392042c6ce48e78c165be4b7b8c9091c75be459948dfadee2c8a466d6f71801230e2f88c6f07a6105442493d71a0922f664f88918be227841e9488da292334a41cc713275e4f2a410d469051e01dc96747759136537447e44a1894214ec0d981328187180c9cb8225008a120c3ba80c321e52056aa9945f01860eba3ded5532206517c0c585dd01ca0ebc29d843b02ce0f0a3bfc479081e225a1dbc7bd235506fe0df83b6895305e48f5438388ca09741b78890837f0e0c53381bf0a0229443bf8a8d2d7612a23bfca03037f0e0c533847d037e172c2ea8ad50efe294488f87012aaa2b4409a8acd0d9622dc41090f10a724f840668aab09765bf23bfc38314ce1dfc9c895b3151a5aec566477f95aa2a7440a8a39107211743bf972315991dfe1c18a6708fa0ddc07d846115a25854a1a8aab02d2105c13394d51c360e9436a91d08eef118415b8409058e09a49ed41bf8706299c0df8ad50eee1dfc528480ba1e218da3bfc5011582497488f896f06ba2a323bbc777076f2b041c183b714cd1dde3bb81bf14062b523bbc7771519129e2018016837f0e0c53384a715821144b7f8acd2b6606fa253c38314ce122c2538211223e118c380813b026a2b34b7f86cb1ac2115c22d884915562a3487895530976365c8e496fd060e1c2c18592e089db4f348ad91a8894f294425390f127962b421c1c80b0706182c56a877f09da29423bfc3830c162b54405888d1582))) (q (ReplayFast.packedGroup 6 0x370e4399167249936fe7e882a71f3116ce22388a72c3216ca0e9d62303a536d63338caa9b47179433c4da185ca11849fe91509b3b3cac13f41db83b639ba6bfd2e900c935ce02484bf195535c631792f49abb1794453455d8aba4c9a020c2e528b202d402095269a7f3d047eb85831f7133e660796e719b933d622082e72d2d337e109918099574e9418a4c9184ba4f6c88c4c6fa2ce48742da4c61a5aa550a628d16728d2502c14794792a212f7e30c884721da1d5c30591ab19961e3c66e47578eae303a151c2a31d312ede7cc8fc725763bfa546d6332d2a065a4d9c3170cd60c42479d1950da5229eb188446902f009447180ca8eaf30143c78af28cf315f4b1894e704fd1946a28875685832a347f24065961a01943288abf00ca0b045558a488ca301941608acd0c32211c8768651233a2e8c5558ce68ca32dbc5558c308a1b46a48ae8da084ab1d64b334065a3b645a430791db05820d9cb5391ad158e2ec4032810b2cd229944b18a5c80cb019429091db1bbe205c33c82550b3e168439887350bd2552c32586d30a8a4af212ad1db102e01943078ddf0cf2095429084650b2a1d7c21d843d0dd2143494690e50da6150c8da450da65609a4133864b11e615f426f81c10b6d095630785610b91019640b860f136619e41b388170c1e476c3c984e324963f3c0328811230a09548d688a684ab0df4178829904ba3e4412a81b10ca23f142868fe4976311b42378a9296ab0d4454d49f185d209fa453c4231f6a59944f8968c8cdb130433688a6966f19243af4ab78eb22ada586c60f1b252b562e991a895a31b4c95e4acd8c1e2b1e88f876b22fd2b0634685b484a70df4178925d0b4a0b147e3826725ba3e1c3e08252956f23843244aabacc24f2a54ec5f30bda2f2a546c4e51f9d29ee33286ac93af183c4eb4a67832a13f47a64a0f982e30c43c78af8934f139427489a6916f182c30a4679941e0b04b538679116d28e651c8a6709ca4312533cfc909d639b251ccfb71f7613a47354a21828e3c2a50cc4332631283e8ed86e11fea281e1b389f893df084cac948658086013410144d183862192267ccf32c6a2ea2032c58f099e134434180651431275e2e4819509fa3d02479c9d701d2009227ec4fd149e28dc0ba8aa885730b9415c46bd88e257da33cd0f113de47c4a83446b88d2238c486818904510b0630782c121c6283a160ca070c1e288440b85c909c6492c35e82c121c617c4234858f0ed626647b786791f9e01942688811230a28e439888f30c92192c29387650abe11ac528c10b1b3d23ce1be82f10c9a09a47c8825b11e600b47e2850f1cf528e61be860f0ed60bc43af85b70dca1ba42be827f04d23e4498888f31f891af61608a070c1e288487185f108d2163c35e876b133217742ef91ad1ede3f6c33c8ee10b92492c27185b71f9e1cc403284d11022461451c810b2cd259aa51cc37d05e2157c325851304d23f948eb8f909443281c92e4a1facba28c250ec4032cad286e18b831500962432503c8170b4a0b040ce84691436438c2f8860f140e165250dc8170b4a183c09c4a1380e245d2505c60f21c615d2503c46b1d0a266240bc60f0ed63f6a3c9c60f0ae91e2e62f96f917d919e68d68a130a0f141c4fe44d3a292305a160c60f05821dac871860f14150b0616084d28a0f1e2c50342c18c1e1dac7ed85c909c61dac2c7924b0a26141c28a8fcf1fca3f1473d8679099e205c3c987410582286600185a51edd134e1b384d2942f35f46074a13a35a55ba269c4d30dc2183c4fc8a118ed63fd2269c4d321c6183c507c76b141726cc7ed464f84ba4392269c37d0c1e0bc43b591ad1f6a3f6c21185c924961454289850704ba3f3c73d8fe51f8a3e4433c84d3005a193caa84a0788060fe459b4a01a61227924fec78b168a0ff467f49f98e2a1c4c68649f58e262d3a4f9d5dd07ca28b24f8c3eb145d27be55f93e1154527ae37091f1218d279e317868b0992146a4f2c36f07c11b4e36a86d304fd275e4eb802493c357b498e851a93bf0b9418845898e2616224eac0e513a9277628982da93b3464401f851a8f1f05e43c749d7921a4afa4eac0f70589274e2ef80ca93a30b944e847098afa1c222adc55b0b6d27462349516939b599c2d849cb889658ba4e4c8530ffe57da4cbc1c1132d238e07288e2938f11a42ee857f0d7a089407b819689ff01bc27f49c19a864f8468549bb887a555448649b98b7a53ba4dad40b28f2264a4d9c5bd0ae926ae3718a209347260457f49a1aa8e4b8a4ccca63130229924cbc1b7004926062f787130d96472443e887f110220b441288310c2217542e98539289637fa4bdc3fb0d4a4eba48bc90d088d235618883150cbe4e8a214c3e711a90e66214955307320bf40e682c5121a245a008c4690021256e00a8009032d256638b874c8ee31dc43e948e381ee0092466c17903cd223634f862c89c30844205825d06de0adc13893812a5e0b9c0c3802489734b6cad684b886ff06fc1bf84e1119a238c44689578836248e3b480ba91c70d7c4cc48cd89c2280c46684e106fe06fc1b388e312462f34b1a898092470b944b782b5002a0a0c24483290669238e1b3836518ed23364cb81be8a6b0db41f4941a89c30dfc0df89a309c214d423d88cd19920d5c641841b112e238c5ef48cd934606fc1bf84e10a6a) (q (ReplayFast.packedGroup 6 0x9c20d84150237438c4eb401380ca1184a188e05096201942308013059e046c0348a388237004c164886d00ca106c258860f0236136427182990a2a2eda08dd5bd1bfd004e03284b1004e11840098793023601cc1618a388237106c20a8a8d09b2138c248829908c215641298513047655c427e8e531e7e3b2408d8f3a802726643c984e310da019420a841b0922009c230860f09b2095428989bb0586381c009895b051216dc3ac859f13ce040427e8eeb1e7e3b2493f8f468b6f009c03284610b6e17944e38679242613f433389dda3e23d224ddc2550a2613644f882db006a09846e485b70eb2570429386489333019424892c100ca12c420d841510da1e4c26c83e3033a138c0328299004e11849128619176e212c28985a50f5a000c4cc84fd1ca63cfc0f3920a933317c437091f113324cc47e596e724bd21b63078d7300ca106c258923f04be5a54004879309b2095470389dc89635294032847d08c212c424a470984be4fd46f182d6896335fc032847d1ba201942308d7f08fa14ec0e395550e1212c412f8dfd08fa08449fa8793088e0b6c355939f10d91c26032847d0a76071c4dd844105d2105430793f50e1235ce05385748e13097c032847d05b6551c3c986ab0c921c2262ec2bf054a415262bd2571bc1227e75a814b1dc919de92286770646227a56cc9972c712a5e33383ac947346c491183108a471a1c26b44cf88fe0642013c0270517148c032428585ca44fc93682851b3a0ca208cce8d051604621cbc07122ed0a4e000888703a71b148f7402780ca009c074c2e508c2580490c91730dde23d40858953256a48f41618e150d8a17c430c884921e203a46cf84250ea903a68a491c90e263072013c1d300ca118401393071b760a4cb1996950ab203a42b084d90b7a11fc4c991332c320e5c26796390bca229c8f989e12e39133e0e095212306111a1cbcdbb0f150a4e07480270b7a0194230825508fe12540f9971a81f70e5c18840b181624712013c1d301f61564013950528d1009e07d85592a0a019423080272ab1094e7cc8fc723323f52013c1d30842019424883e301f6156407489930e4e009c58886191f32212c15396aa804f03ec2ac8065132603a426c84e3152e374429d8135004e16941298f9881f703a42b084d903a60194230847f092a03ec62892ab273a0f2ca8285b723ea1ba44e38e3d25aa0a4a07dc06508c2074c074856114724ba45888ad9273a1ce491d89c7032a1b8407d8d3f099d2b665888ad904a92c4628a851300312b66a9a8019268a5c6a55bc73911f92a5e0e980e90ac21e2a51cd2e90f15133e2f884cf2d9a2dd4b1a8c3c935b070c67c48a995b24f2c588478bacc217c43c589ad2d9a22a462e49ad97d622a636596848da72f8c4548c568abf197caf241678882059c48645458bba16da07dd36f1ae64b7c90940e981f615642ab806503a63844307847f2a0a264c35a857518a21cc439a8ab700321b4c2f8854501d2383418a8a3904d24c722a2c6b50a761694a98454388fa36eca528421092903ee032846103a603ec05c860f0aea14842a1855f0eb226b4aac45438aea148454b84dd1d361554443831511c21b542a184c7132503ee0e98e3d01d30194230860f0d6a15d429080fb01d215142a089ef004a137c51c8e1b0032314403b8479260e529c1e684949c370d4c62d4e11aa7636ec05c4e0d98b65b345f44e0b8dc21ada703d21d22f21a549564e0580ca380623095589bff02cc03794a70aea1d64aa54dfd84be549a0e9c06508c2074caac4dfb8e2a53626f2c2712231378e01e800904be21cc18a963f1955370e6bd8adc99f3541439c946a94f745245cf425589b216d412a956a93e3136c03e40578392015a3d7c26113e1151e314929a89f70b7453d82d683a7151c032841b0c1e172428984fb0a2a124420a840f08c215840e985590aa633e411d9571110e4c34303949284772a34b1993ef041e271c110823b0b6e01ccb0c87350e620b6ca7382610f5d33e6248853b0b4a47e20e9c0650836183c2a385c90ac2144c27d851509221054207846125d238f467c92d503a6370c95685b70bca229c18382db2df645e26e1d2d5243a1d6416d960b2b8133e671e820f138e03dc4f38307088e33e4aa6945a99f3083c30c884921e215443ac85e90b6e17ac0ce8dc3130233e26eecf07029239da67cc619109243c467c96cd229230726e1d149199e5be460d4a0ba29234624f3c2db13ce5534112895b244a48742db49e78eb25becb2085b68e1309fc370870891a31d642db41d3a47e4b540e9454780ca124420a840f083611842a388d11416155c9f78dc32d2a16d42ee85e30bca229c2b08d7705d247cc4f384c70d56373613082da941723442a38a0b00ca124429d860f0ac215642a9821123f2181c8cf48d18a8e138c14c84d92e360b245db454780ca106c20a8a0b032a124430785750a8e15642ab8dcd1ba254e47a0867511a236cc9b185410629374629d81c705f93736b0786d5156e4c322a3c60f0aea019420a841b2e360b5416786e11b9a151c2a0888f0ce601ac26f8ab70b693736230831506221b542208ab70e12192c4c94dc98afe24344534dc3a7de55aa505c0650836103c20a84911416083c23086e1138e370cab5923b1c46539c22386490d56098416d80a70a164894339830b0441) (ReplayFast.packedGroup 6 0x43c427780290f3a11fc1299475167a43a45ac8b0f0e265b72277d6e904a7182c30a88492ca659c408b811521e219543d8814300521e74307947517be276c681847f09de2efc44b8415134e094a5efc19d0c1e1ce448b9504935f333c6f68ba6805326bc5ef802900261b2c30c884921e247243898c8e97bf00a41a98bde9aef1c4c5ff4bdf80264d0c4d289afacc2510a4d2c0130c32212487891c90e262a2a2d7d22504410e8630589dd235621445d040298ad200a2129c3a106423e62014c9a50f3a183c01495cb04a61ad41448759135e000c231820f08fe155448b923f0b9216bc7e885dd1b8a4b441138741244a4bcc1c78faa935f118c2aa891703a207242e4817f0b5e177411342898d6a17247ea86f51fa1094e129875904a61e743bf847f21d2183c2ac8917258217244d78f9906423bfa129c79d0efe11fc30787670b92094c14491671aee599a129c79d0efe43a430785c904a626be30785c90dc22f7c7eb8715164d1b4e03e82bc8d4f097415e95031b6a3242221c85115b5094e7cc83231fa9047e2f7885114f500a6307879d0b92572c22186b5028617bc01482530eb21ba42ac8555122e52fc0ce96531dfe36fc7cc91fb023d094ea8289b51e2e054c2ab801904a500a635a860f0b92186442490f1108e43b40a189dd135e00a448086d30d4e3f42480c47f0e72541455b840926921e7e37494be8887110c3ce8619109217bc480860f0b9243c49448e370eb2155448b85af033a15f4b29864b0f3e09849ec4e3788fe54143b38fd5064a0c8c77f8d771f3124063ce8619109243c40a189dd251200a630c884921e217bc3ab8a7b12024b340148cd088871e7430785c90c3221242f78443251236bc23b96531b3e067467c8e370eb2245a71bc10b209a459c4e64dafa1e233b6428879e8887186442490f10f6217bc3ce89dd251229ec2218daf1909269630792309203240422189a4935f302c6768ba5135e00a249bc6a3064a1be240bc90d102d138623284e0912711d4449466f8bf624da093c00d024d0f2e337924687430f2ca87439387420e4a496c4171259004620c80108b9b11e42e64e1d8cbe450270dc01306fd24261728d848cb31964484429382860a4a07dd2b505ca11ecb6b846101f52276227889c9be311c46f84e1587ea1d223d2c0370f4912b623284ac9c2711bc2368cda9c2311bc2388c0c9c0b17c47024e0d80262a22703c40308e215762f8855c9c0b114425340178be6113c00b4dc989da350a6bfc6cb2ad935ce22790df03c253023cecd730f3a35fc6e48dff88e2279a6e4c60b2d6e185c42987ff109243c45978451291e1d4c58a870b2cbe0f8c22889832dea10045938b291c3a2c1a6bfc3511ae51e766b9879d1b922bf46bf8c0c9b9335cc22897229aff11bc4f34d738c1e12942f88d730c16185c42390ed1afe37226fec60b0be2185c42390ed1b9221248788b112356378ea218ca29b932d348d58d269aff17c43058617109243c442390ed1afe46ac3658d9da3921c4c6944d7f8c16185c42490f10d9627d48e44d738f3a30bc546c6cb0c32212487891c90e2630c20cfc46527b22a3425840298c1617bc30b88490f62211c876862b2ace035c2128d9f0462067c0144bb7868e2c6a533c34717f1245e2b48555294d1e7630784a5176e4fec009879d122e2ec45334bb786a21e72546c25d08451e762f88a8d19ca4fec0098a9519121e74a4794430da217549d64b11969a523c58d4a8da7f6004c48b928494cf29fc515844d10dd28e606c8a8493e35b4c5dd49eb88ca12c24f3c45110df100c43749dd90a22b724ebc35d1719274e0bb8d0c93771a8c25984f0858b0b1429d45d98e320f9c1b681790bb1269e2b485c8933311a44c08c3092a3119c0c78220922f004c453c36706a60d7c644479d9912035467246eda1e610f44e9879c84a73f1c7e889a704a51576228801683a711ec17288230b62157437640e9914e17a2032c00103a65b5a009c06501d2004a436d0e708121b9620a88f48513459c14485b0896343c42584695a8ea2a422dbd47514b5133e34685ae816302c400c428b9b8242d212ac6e123e23f5a013d0530536408a009c06504aa004c2308027260e26d2013c255099e16f40328027002636ec145847f0ccd133e0328027002609546dd828b08fe118435a84951b7e07fc00c428b88c229e4267828a85771174b7f42a3854640d41528e9c85470aec151428b94f2295451f845d0c1613b212ac25505150f2e6b592ab079616d212ac0130b6e35ac0138065136a541439c8695297e234444d86e1138e095233ccf99054a39ba2dbc06508fe004c01384610a2a16dc05c8b110ccf3e646df829b2a8e4e147c345b780ca11fc2308013004e145400c95470d5e19949a2971c8a2b29e45139579147e133e871898114ed12c69fb89508477067445f411bac32245a009c01300ca4eec03280130236009ca2b8a668237046c032801325d658cc107945708c2125c013847f0ec61d943728d772c321924223826123e60b6c355823a8513459cb51411b80ca004c05d801302360194a2b84d909c6009c178847f0eca1b94267864d04c20a6437091f1205e3cdc8578e1325763b14164905c8237004c032802701764eec20a811b0f2508ee30785c913d5004e00985610475095627e819513b908ee702801300ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16da34ac25d08ca38cc173848506de0844a73826904ce0b1c24e91f9140208e22dbcba3119a2dba1e4d725179901de242846506de083c22382e729ce1024a9787771dfa226c03b919285774e7408cc5ef00520aec1e481190b6e182430a8847109243b441586951b3a2a8a34ac901021604b46f98a0e8b6f00a4687878f1a91046655b8119037e042c3048615108e212487690f11be64e442db43c9857600a41e4862b0bde0bb63048615109243c417643c985761184a16806505724ad41e492988c5750b40df42bb80521a5415d862b0f391b9e1fe8aa28c5712141f1889685771a5415d86e70bde182430a88490f620ff4423882b0c5535de24e925c8dcf0f8c2429136857700a46bb82ba8d2b00a437386950f3936763f48abe8f3b183c4fc85c30f45134e2f786090c2a212487884d3119a22d466646958052239c3ce85ef0c12185442490f108d21a543bf834d0a291e762f786090c2a212c3d6846901e21dfcb7e81692bfe079c0ce925d0eae0d343ce48e78c1e170c37089771fad1b9e01488e71aee1b9c6c2c5ef0c12185442490f1116a214452242edac2e0bb2373c8e70bde182430a88471092572c41587b10dce18ae5d78d0d0b0f082c2bc862b02ee161a373c5ef0c121854424882b0f621b9c5e587e98e2e1fa26bbc1bf2b9630765e696031a1d239e15d88e7116a14b460e48e78bde4a8421288cd0bde182430a884921e21ec453d8ded2ace334215dc61910921ec487882bb183e1b9c5bb42bb8c1617bc15d88e69ae71a444824d0385d627325efc36f081609741d2958f1bd5061e07884692aa608844648187121a38ca143c0f10816097488c827105ce12ec04c8287284922be8f3821c897f069425f4587915e161a146c28d12a52f0e18b831508820b9c12f849d07b52c4623e80f12dfa225caaa8b0fa31e14ea57dd5991215269e2f796e905762f0a4d1c12d2b3649e2466c47725411fd61ae8b1e8d4f11b42388c2488870bac6c240538be25ba469340298052183c6c980218042110c014860f0d4e004c58f96f70c16014c57e46a78042110c4d38b1f00524ef42d58afc897f020c1f881ea888700a411e84bf002600843fa860b097e004c0108619108e43b45878442897f008401486a702ba1fd401480210d4e05743058619097e211c8768443adee110a353c0290262008435392190feb0abc5fe46a7805204c401085f10c16185442490f12dd200a4b008bbf2432444465345ab85420f4a25fc619109243c42f8939d0caa452464d444397fa46ac653425396e637b460d41cd84a62e5a053c3e71199014e6cd960125321bbc09f95c1038e07342d685a50b5615d42938529004a192405380530679029e25f80a70d56146a176c851175d0086014823d05da110c3538af90042004c512835b15e1113622896fe80430bb422186a715f200a4a168af1089a580494c856915ee1c9c57d846d07de0082353c44305da1a9c51296350fe91a9e22182ed134e2bc436786550d4e03643facad708c6268a353c6a71101110e17684430bde182c365948f0c16185c42490f1002647243898b2088870bb422189a70bde182c30b884921e235fc58844438c16269c2f78617109243c42218463291e1fd24d2c19b1631110ea47844285db2f7c1af82ed002626942f78619109243c43658c379aee1d3a5efc9a505da004c30c884921e25ac24d2c9a506be00a417680132c02182c2f78617108e43b48d5884921e21b2c3a7871319512696176860b291e004c9a189a496b35b140cb49cd890247f2176c2ed0c31266623480f12256266436b42ed90a61ffc42387e505da2c3c4e68029026250b494c872716b20cf41f695d704ea109cb394b5986ba2fda4ccc46905ca03c44d9480985ca228a176c2ed139a202430c884921e2510c4cc8bf893e3048c0948024939b17bc3058615109243c42f78d7f161e0bb46fe82ed161e2024014846901e244ac36289218c16211c87691ab109243c46ce49018902083c23482e501e22482404c2ed134e2c3c40486191092214c3d887ff2d3e0d745b3864717ed20262f7860b0c2e182c2f788471092214c87687b10ffe46ac4f8880906ba35cc5c8472385ca1c8a176c901161e00a423d88970c1e0bb420a813125321bbc19e87350ad24a1c9bc85c913990bb60148901161e11ec0ae8631112e1084370813125320cf417686490ad20b0c16582c90ce64dd40ab4b0fac0200a20aec463041e0b9407889db0572228c04496fd02ba097c0cb4ab7a73a1dfc172808893b703c407d49a7a85a00a248bc40921cd2406014942d0c32211c42490ed21e2510ca3a885116ce2e3c30591ab273a2e423fac98116411e764c08bec89df118c2f7847f130213bc1a38bfe89df03c444b96fd184e30741f184ee8d4f17bc41887f5289913be0b494328113118c07888a325da5bf2014c0290112004c27782af191913be014808906a60d1c70642539bda326a044c0892d6e00a43ce95cb011230343058b2f2dd2185466d884921e21954a3a8c8d199e118455b8901081222fc143825d2a161a9a044c5f104a615a4014879d2b962bf43078c370d461864424884b21e21eb43c094750caa306c5fe84ef273a30941fa81e703d61d340b480890e162fac20a933c89df572c57e819d117e30941fa874b0e4e245c4c942538c16185442587811092) (ReplayFast.packedGroup 6 0x1d2a277c6551961134e1b7869508ca1e3a0e6c5f10052029c129842d2a8221243d88ded21e2342cab68451089a1824253846f118226bc9c881cc889b17c401480a704a610b422e860f1b26550442390ed0c1211346178e11094d1136b4c88cd19c910b649c8bd884a717c40538029085a5504424882b21e2094c2268dcb0caa2e5c1d083a90e1605a488a8bd6889b094c2f88029014e10b4aa0884921e21ec4242813b1bda35ec70180cd0d8a23dc2309151135e0d34632840f17860c5c9ec87330e6e1eba129c5f10052029c2168253089a2dcc4668917174d11361b7840908be5afcaa042538be200a4053842d2a82212487887b104a64a844668425135e113410e80cd0caa1d5445681cc889b029c09d442d86fe2f64213860b1b5a346c22f840906de10b2213d5cb187d04ee45a8bb2814f029c09d802927f609041bf413b814e109c2f786090c2a211c8769699109243c4246860f0ed645a409d8a16884f029c24680290c1e1dac8b4858513cd108e4539280854711a407882a2856750b43778a552c56297214bc46d12d65bd211cc48b042208e2120c609089904ee2378e04823f119471940a7823e0acc05381430bde00a430784230c12184c4238835223e08f4318813b24ba1e4c2e1819d09c63f4c2ac855723f23f547e38727052e1ae433f85971f3215ec120920310221b243bc442382860e0208fc11f159a0aca1cfc07f05b9047e1599391014e050c15980290c1e047c88f813b026a49742e187930ab2155c27191f91f8e0a5c7cc9203102245841cf895525b600142648f411f72373c8b18fd6873f138c23083b10efe0e7c92f411f8bde029c0a18e1b0c12184c42490f10f62211c3f282b309a6047c6b496ff0846109421385cf1741134e1a980a6884711842f781431c361824309884921e21a547198409074233d438591450e9d0f2649a88488753118434a840925f90e86230869508124b4a159c0a70566050c1c087570a5a30c21c0c02906fd0ace0a1802906fe0acc3ab86cb0bde1824309884921e2523c61b42bb810655da159c2b308c211fc014860f057643a42e1839f07021e2a1cfc47f0286020c737954f00da199a15dc2b30bde050c70d86090c26212487888470fca0aecb0b96ff084a109c1b285cf17ca1dfc60a42bb8bde050c70d86090c550ace0a18e1b08fe0acc87482ba8703245c47a42bb8bde182430988490f6235a4b7f842506ca4a845b242b3828617bc70d86090c262124878884721da33b4a678df31186047a12ac32f05d9041e23f88eb2b99029e05381068233183c4fb41078052183c31885c30d963f4a058c13105020cf2053c5ef0052046405380b104aa041c1bf8aaf0c1218544238835034a1cb4154d113157d041e232802901e2041c151d25d223e25541548220820f00a427785ef0c121854423883501e2041c99686c512422a32083c7771202069408342558232029c05885ef005209541bf8a490c12363c42388490f6220ac2c3425584aa122c1088029054608e6172812d15f608e2151c25527ea00a42f7860f0ed6360c08495ad25b61a4413f86d7025e1bf43828239033a0f2430486151092212c3d682a304ba5c1497083e322110a8e232842305660ea440982a28567067c5c14255805250b42f784ef0c1216dc30a819f109102c623280290c1e11fc058820f0066095488f955324ba55542e192a5000a242c6c0822127ea0c1c7cc8f8721d20a6c28a42558bde06fc3048615108e43b412a8ec704b71b9487342558c12185442587810f5a211c3f28465119a297423983811c2a1cb41fa874b0b9e05a438586a506d60eb412e8a54806711fc232837d05e200a430789db162203c444b81d721d208842e1839b073e3b5c7c38fd71ece32ac46a80330cb618bc96d8fd104b60a4400182b30f823e643e68062816300a412a82bb272200a412a82bb0bde06fc3048615109243c49fa847f08ca02c420a825d0e12484c31486d70a8e0bb6ad691f881630e8423f82ed2aaa02c21d0c851147d0bb6232954725c6542435742bb8bde06fc3048615109243c43ab885114790956ae5942d04aa17bc3048615109243c41d082bb034a00a430781d71ece15a42e342bb90a22db212ad5cb00520aecb928b76814f04642f7802904aa0bb433686090c2a212c3d684d3155e2a8c0d280a7157d134e2d7942d09a51dde66b88cd184519b617681bf09de16be078846924ba25542d744ef9a5617bcb748c3285db17bc1768c1c84ab0954277866d02ba4e442f786090c2a212487887572c2e296a3abc6090bde18aa336c4ef1b0a4ef42f786090cda18ae95084252dfd13be014862a84ab0464014877711ce13bc30785c304a913be2f786090c2a212c3d6846108fe225c58880f107c608840b495ff09de1d5a3bbc0290232239c6c2802911ce0e84ae5866d8bde182430a8daf10910e862f786090c2a2124878884721da23341d042bb8c16269a08cc60f02320aec8878ddf122e1daa15dc1190bde00a415d87771402182430a88490cda14b455f466d8bde061c07889010af21824014860f0b861dac7158ee5256214bc84685690cd928060df8ce9050e0d3463b47778576046401487770791161e2c38abe920330c44668ce68eef17bc3048615109243c41b784650eee1a543c7879d8a5a2f2a3c7d0f10f624dc23bbc5ef10a2)) (q (ReplayFast.packedGroup 6 0x1f7c0008081166a11fc43b820b08ee023c1a68b12811f118424a83e321d2103c5a18b4b0e2a0db41c391d90fdd020623f8461092a0f8c17282b901f60c441b587f31685014e0188a030c62014c3b48e1f163d014e0188a030c621da492840339956110454b4031806600c41a88d93166900c601980530062023c04094df15f902063fa940315ce17fc4bf8b3d01220202061c159000d0246232885f095a1fe41f1965e811f023c9fd8afc811f1fd4a018ae70bfe2d1c22896f512fe1fe40cf8b3c806300cc0298031011e024406193bd06ba2bc2048d42d06a2537c579408f80a6023c04880c386ba0d4458a409186ba0d8c0588b04811f500ca1684710bf61144712888111060d441b187850ffe2b74583821b091e25fc0b483e32e7e2c9a018c03300a617ec2288e251102220c3c287ff06a200c404796f51651023e9de8af72bae0d741f5922f15e22bbc232825d2806277ca7a8ad68063220c3ff835111021e14228835d06c6597c1f1808f16522c540188b0713962b746e18b270436033412e81691bc9023e44187ff134a114444187ff2cbe22043c2940305ca0fbc2838ae1115e2c22040c351165d014e02983671469014e2288e2511021e141a88053010202440478af3145653cc0618adc81230d9c1ae8a28811f014c1b39391144902061a8808106ba02440478367145502461b38a28811f114471288830ffe1b2c172853f08a20d9c1b18a2f1446289caeb89f323ce53a2040c3671449014e2288e2511061ffc1a8835d2cbe0d9c51483e31456250451784ad07f228b2019cb5300662b8c5a696350ad628c2019c56b169a28c40408b1b0066014c234820f05720dd41b28b0b12122744194408186be28c2019c0330a122be2019ca310066014e1a98b2a80672d1423a8469041e122415c836b00661f9437792990e4e014c1b28b0a80a704dc1728469041e274404883371b2e09d44fe83bc80671b2c2fd887713ea1d3a018cb3528062c52015c0a70276183c0148017029a00ac28a85f12a82212c42987ff2bba1e0470a87131a8500ae226845f08fe183c01480170276029c0158031223e49743c995550b864a944aa800509c636046fb96fd119e0c1c874830b075a3e1ca968fd3242a5c740b78fb88063183c0148017029a029c09d844d006606942f8954110961e043d688470fca00c452684bf0e5a0fd43a58b87078207ac34e841504ea0e7a018c0a70276113400b860f0052053401983f50be2550442490f121fa1c2c70186530d8a1ec4a43816b02d235ec01880cd034a212c3c087ad108e1f9430481eb00a64b649a1872d0e1a1d2ca4d80cf01021b1c1e0867b131e20fa029c5f12a82212c3d681a503d6212487890fd1c06194c3d8948702d635ec0188781108e1f9402984bf019e02044b8877b0d8e1cb4386874b0c5a19ec1e0405394ee1cb4a0a40338be2550442490f10f6218245df8ab3293635eca438e0321fa329c06681690d8a1c2c8a892d919b60d2c636402b8c1e00a400b814d0276029c01585f10c125ba4019402b89c230942f888cd07a61e1c66d8849021643c490c802a806713846128c3d0e5a0fd4889883b287d005e226813b014e00a400b8033011e014c24582a324ba447c9de9555254a25546c0814f84aa0bba029c5f100a5023e6998d451f06355a019c017089a04ec05380290c1e00cc2f885c3084e550442490f1005606947b381d7254a255488f93bd029e04840b082ec805719546534017828604ec053802902e60ab400b83f5034a17c4aa088530ffe212c3c087ad109243c442388350fca18240f381eb0056385414b872d179227a42cd874b0782380c3868711011d005e053813b0be205cc014844d055a014caa0884921e21ec43048d27177e55b420180171c26230411c8ca680a7182402984510d4e129a156cd3317b2351422e846d10dd05ceae585f10052029c09d84272a82212c3c087ad109243c43d88847106a1f94304814309c20c04b74894f16e61174a4387531c061cb41fa81730e1a1c441e0859b0e9607ac047c68700ce13a4156808f0f1a1b1c3bc43018be2550442490f10f6230945df8e03119a35ec3628cdb019a45441808ca6884f34ccb7484268a2b349c1b38ab289df1cb44ae42ed8916084423196fd088e0bbc97982ec89c306940d18c2480a7014c6174253923a2b2a09dc4e10276094c22685f1005214542a3837f2a82212487880a70c1e364cb48834f1afa2b2a270c13b04a611342f880290a2a151c1bf9541109243c40538abd09de13841b28c728a8f4974464911f038a05fc4a881208a2b094c09d820f223e118c226836f081217340648d772b862542226c0290c1e170c05385f10dc23f5c4bb9541109243c43898a0a84a71134129813b041e029c0148515187e30bc2f89541109243c432a835117fa443c60645158c16113405380290a2a17c4950842508e2372228ace071a89113609d8253085b1214204889684a700a4053842d0be2094c95084250899041e2078106889b182427688b51a3110b661f88911a35094e45a8c1a839b07345d9817917ad07360ba81771a3104ee05380290be2094c2169541108e212487690f1039a2f24b4c8b73042204ec32a8351172e443c5d341cd8be200a40538253085a550422681cd10961e0442490f10c1e380c26984ef08061dac6c187270dee) (q (ReplayFast.packedGroup 6 0x339a08cc10902322c9c24e80a7199d134e2308496893b042408c85f10c320abc4248c8521e2438c53d82a1a796334208cc11902120a842698029165e2ccc2f786090c22212487885cf093a27722e7d48f1629134e150870107532b745558b30854300ac22f860f0d8605343048701054217c4aa088471092212c41a87b1105643c43d683a92de6134c6bd94871c0643f406681690d8a1c2c96c865287532ea42bc819f0b2e05a41d48ba08543183c0a685cf14fe5a9c15095408b9f183c0a686090d725bcc2e746c3802646343618a432af22a6a361c61910921ec435c949d0dba323a35cc2af1719046608481b90232004c1578c888d4f2cac0538ce48ca72a6c66e84bf18bd14365cf850d19a1173ea4d8c8e898b13b46734109a7f604240dc85cf098a004c1a98aa3037e262453790fb24ba2a840ce8652898b0424262467fa5b647e233cc70706f517e606980d11935173e08485f906a628b42e78a448bf304240dc8353145a2a8c380844c8b331c4c5da44c586a60d1c54041098916361c084414fa23e122c916832f21c247e2084c14f091644cc33c81b9029e14dc1bf87bd0212292487d8598821314dc3078465091608443b5859502121ba448284410bf2528c20684c52cc517e6245821108ca165408486e9120a110496d9163223e1314b3183ad29e257243d0889e8b332abc55f872d0bf2166233dd3cb1a5119e60a7848b2266108a271c48b08ce43ec271414fa7f6053a329c6a509a916668ac93ca87432e4c5e58bcd0caa456c903414f8c9e0e840a744d58e5a0fcc2cc87eb0e950e86329849d08be386c26a836f08120ea41d081690e16199a26ace1b0ca6127424590e924ba004c9fa952d0c12122c874860f0be2170c30a884921e219e4454449da23e04d424590e92aaa4974009845f0c1e554c25d837f2a9e17c42e185b71b021274b7e860907c618449fa8307109613547ff87810e161d24584465386a6117c329848b1af200aa329d6a71c365504424882b0ca60ea41d081690e1644542698a4e8ca7386cb539541109243c43d88847106a1f94304867b2de6521c6bd90fd1c062ad40b480cd0e161b140d283f50e5a4b642cc86528cf7291c527866d8af2165a333c6090be21854424882b1b564454574465b87e650522cbc1a50e5a165a0a7c64f06a6053c1a38a28829f053c1a3865a829f447c09a848b2aaa117c01084bb0b6e10240a7465b948255e45454653947e5bcc53c464f8846004c08cc60f0231192e951874a8c7b378c69346138caa28a22dbc47d112d00868c6802087874f2c5a441b9a7f616da097c3ef0c25049e0978d87251e10cc0d981b902fe049c37683c282c71f446e2896f0306177c0b1462d89da2ea20a7c48b2aaa49744aa8df7223e119cb3b814f2979176e2458d8d2a0a176c39c81cf13ca102c984462b95a209fa314c4ed19a116de1a883670b6e004c1bf860908a213b454d461b9c362a02309c72d130d173eabc8aa88b6f123421145af8a6e0dfa271c5950ed656b427141198ed604622cdc16926f90f1e022803f02ad053e10883c7029e111a17dc36d08a61fe417d87dd2c59162687f87eb0e91161e474833685f71fdc3fc87ef21e20bea28fc51f1805161611086068af758dc83d442781da481213ac275084d0bde10282010156170217ac2010152565a179c2f505ee0bcc7688faf17c23e021aac3550686318a2a3cc6b06da31c229fc40906de5ab43578d6d0d1623f229cc1a107ea4db228fc25117e1145648987e3090d090e1fc8242896f4fec6104125824a028425b437388820dcc4a244e38422447c2458d83021248b46b9418d85ca063448a434b881a0d2a096c2e50259058e09081630372205a0c6c46912de03c4110818d030627c2270c12b004904966c3928f087a06cc0dc83af057a049225bd28f025e06cc0dc84a7857a055a243c4552bf90bb616f82ed05ad087e10f94071225109e63c834d19d50fae17486c2878320b44898d4a877b106430d412da4f218f4243812d036606e44d182bd03190c06140936b1212104c180439f812e00921a5c36f26fd0c2e3258766860304a4091935100490bbe39694f9106a219a176c68f298d0a8e0be82a285cf12148c993490f3e1d9a156c7e5100106360548156830b06140c6802485471c5c18c42978c92211213ac36306a2318a138c2e7024909561f78892848b15e44974243880231aa11cc243048a1fba0f5c559234d079e56b81af15c106ee22b845d15bd067e2bc858882e715e4450416f84ce00920b5c6a30df10576389958c82770d445db40fbae42193a067c25d223232444fd827081234f2c003408f85c2020623d8131255d014e5718b4f02fa2ce2018c03100a62d740408631164a1b2cb5d8aed288621f43ef887708fe375c231845b092a0d7c1a3835907c628ec59a8b130efe4ef491e8b4b16062d0c1b684750e2a10bc3f7408180a62d740478a3b23862d0cb0b887f104a21f43c087df08ae0204018846105e217ec36588ed08fe1c541b28b13092a1dfc1f18b4b281e0db40b483872dfa03345b081bb0a7212dc0d8851f0e9a1c3c3be888c811f0204018846101e208840b4805302ba2cd45b08b5d0bf611fc44b83e30e260d34589877f21d22d2ca078b428103014c5ae803115da58d451d80812b962c0a040c45d0d9653a4066885110fa) (ReplayFast.packedGroup 6 0x2b8a15fcaf92df228c42f884770c1e2d3c9038e85109606bc3c08b45050e121458585950e261a94ac841ab86a206ac54e88cd16de5bcc61841aba1c600aa09dc0a7002e04240d5818102750a86b7b8b1a830317c446640a7802e042400382bf0792490c150860b08be127429580a70d960604575898116bd127610d85651c350f2600b8007057e0f24921852b014e0d1c59143c98212005c00382bf05420f241a38cc287930dfc0a183c9068e266c02e8b9a87931f841bf42a1879230fc92182a0879324443f08347180203d45bb82f5069a2fba176c2ed149d0afe0039243057d0bb64a18a40857f0afc1768007002e004c2f884770c165b347428615033a212445f90f10caa0f22226c75929210f2651496e915050afe0039243057d0e7e050839e870326d4a8c43058cd2081a15fc007002e042417682be85eb105406742ed8aca00a215fc013057e0abcb4342bf8052004c262834715e22fdc1fa861910961e042b08bff17f61c4ca8042a1814e2c0211dc87710fe1fbc3eb836b29a20c1210dc02b16b5086622e860b1b3e3a1430a915d018506e65428943157d06d623284511092214c32284b0834f2d9c5558bfe829b00ac58040ebacfe4d3a06fc4190152097470b82d905d9001e00b814d0212037c075800706a2182c5e6845d11bd01762f984770c163a146cf861500ba045442490f10371001e00b80eb0212053406f8351002e11dc0da85f31d0a367c2b2805d0c1617cc30a8849005207748788007034e259433d40078be6185442487b12e3e27b400341b9a22222aa0dac4770c1617c46cf8615109a1e0c2b48bc70aca2f24365893682ff0d4400b40d781ae05ec10c40eb8212005c0a680df06a22dbc22e85652e4630ba06fc0df037209246ca802b06a22d4206fc21b01be0d441a38cb481bf182c11d81b52656062ca2f85f101d6037c0bf8997012e1854100885307c609063ff965e8477183c3b5860b036a4cac0c5945f0fe217c407580df02fe16f44cb80970c2a080473d8849083243c463a86b5057e3f9210dc21b06a230ca10dc3510c1e06ac6ca802901e21dac1a68be72232540c21e82e90daa06420dccd95036b092401441ab86a2299a0a6c14d06fd005e0848091180a182c00b8b9f08ba18a200bc0910be2042460281b5037206ac00b8461260e332c23a80f1123229440ab41b981220424602860b037233320d5c091035632120dac091036a321470d821b173e17ccaa0884921e20a8210dc09121c633442968cce8373114431441b5812206ae0848c050c16116c31440bf88ea182c2f886151d0a367c42481ab0f6222ac05f8d7a82330dbc233818b28be06d417a4091802e490c084801701220464228860b08e2215c87690dd046613b42f8820d002e077430a855d10920f8c1f787b121e210c4061967d0e1618b4233818b2846337208cc109002e024430585f10c2a212487881b9031604646738d9526fa386c2968ce4812330242288c0f142e13b444186090ffe3044b7a809081870174061821a829b004c211409192ca301a00bc017164e0424602860b0122334c2f892a1084a18a2048c017164e11340488109180a182c2c785ab190a386c3f0850c8123005c5938109180a37fc66640178212005c11d814d04822b742f9810915e6182c00b845f0c2a212404888b3165102462f9810915e6182c30a884921e21ec446984751d0a367c0d381ab0121090622f87e116622604597423b829a00ac12087e10c16117c2f896e90c2a21241c083c9081212c4316842525423a1411d8baa87933374abc8ba08703182c2f8861510925ba422f849c84831f84120414d829a00ac1c08af3165e18246b085ef108e212487690f11c622ca427189dd0d9624a403b414d829a117c1e48e1b0c1212fc2e78add1b1e5b8c42388490e1643b43d88e31290e2ca40b496c68b9f12fc0a683c90026386c22f81a30b9e11e41b7840921d20f4c424884b0f5a36ac52182bb16f9173e0d1860f03ae3d9c2b085c6897f05341e48e1b0c122bcc52c8b690c325b8c424884b08fe1c2c3d887ad21d2521c5f18169097e1acc60343c988be0f2430584e30be20f4cb748849093b12741b784091b561ae20a6c14d1c364df430485f102d21854423884921da20ac87885cf1c621844327819f1661193e2f892a1084a1d4c38580768c23067c66e45cf833e303a0a6c3c90c160534271d6f7162905361e4860b0c1e17c4b748615093a211c87684c5029a3624212860b0b56173a262c20f0b9a54149799156893b16ac64343c9855e2fca00bc0170c9d09065b49579181d06e65d193cb19cd005e2b280290d4e005c5998241165d0466604860b19ce59542764109a7f604240dc8119079233346dd8cd3098a2e7c2f9954110961e0424e898918aa43ec665872d0cb5131608481b902320f24666893f093b06e40848119079233346dd8cd31522321424e8b9f0be652743d888492a8112760dc810902320f24666846308fa26746428dbb19a6084487d925d029e332c223872d1c460dec36689911fd10f2674a8a9509c62e8c2628ce5093a386c30483c910f5127624e8c8889c7183c29b87bd09c5131674a84c48b9f13b464744c5a62a2e8c22e8a951c42322470d8609098912761af8a94823306e40848119093a572c666449d893a572c353449dab962cac1248ba32af2)))) (q (q (ReplayFast.packedGroup 6 0x23fa093c12701ae4fec17b823d02120d6c1d083c91b762f2c65995e329390f269fd83c5847a0dcc084435b847a0bdc9fd835b15160d0c54d435b86b60d3c64743a195522afc6dd8373916a0dfa17bc2f7047a042418dd5db0f62212456a892e85ef0c6c9fd8dbb05ee08f4b598a4885ef4fec18d8dbb047a5acc17b431b847a04249fd837f1f2e481a176c71705d90bde520834314850bb61f4874885d70fa427742a187d250720dcc36d07d214520d7c36d0a2906a61a889d6834f04c40ab411797fe26045fe4115a3965b5206bc37d05d6029c30481090122038c06b8115034e045c150846f068659e408c966e834f2dd44a18b66822b17c408a81a706fa0bac048847701ae029c30480e30c2a3a1442481af21e206e42c781a88373062c0de81190c7a0d0c1e441a983520d0c1d041a9973235f45c941158be20df407182eb0122029c0d38115081a0dbc06b86092d9a0bb40dc8def0e1625f20d3c1a706fa038c2f882eb012211dc06b80a70c12163c30786151d0a21240ce81af10560bdc0b4818b0352183c1be80a70b1e105c22f889b2ac650c497d8097078a081a0d4c19f1781069e2f8837d01c6105c175809108ee035c05386090b1e183cb668e8505da06740c593152dfa24b4adb842d0b8202bc8ea4115822a17b41e18ab5069e34a208ac4771d0a5b3422181af06862aba06bc37d05d6029c30481090122035c6c7884921e204541a182a1022f490c0714115a7962ffa06bc0d708b20df417585f3014e363c42487b121e223043aa40d786fa0bac0488477034e17cc10b80a701c60dcc7428849035e43c4203831b06de103410b84770be63a140d78373109243c418d81a9033a367c08b811501ad101e10b837d05d6029c2c7837310921ec404884770be63a140ce81a701c6183cb9b82f7882e0bda06bc48507b61c9c0ee835101ad0f162b485c081af085c1b9884b0f02213440e88490f62211c4c28cb301ae159465840d7906a18242bc85930be6035c1e2878d0fda20441a69395080e26ec32541a7842e0df417580a70c12042424981a708b2526c2768a64834f0df41758109034d124e2f9837d05d6029c304809101c611dc249836f081a125c24e8d8f1d0a21240ce87b12d960d0c0b481b908be23ba24ec947299d125e2f9821706e65b3442494831515124e23b85f30926363c7428849035e43c49e58ab4892717ccb66444388ee5b3474281af1505098e43b888121da1e1413140c38f62030a131c231018743b410682330472030a091c41906de0a049b5943b04c60094091844288631064233836f26d60574a1d94fb004910b6b508200879335f465442eb85d6038a08cc40d02310eb62768cb2874f13b45e542198c161854424820d08ba13b4218821887272aac5b343739b1e481c5cc431b99524f2c5c842eba8ba2c32150cc3112862fe214acc3127962dba132d28707260a5212dc36f287606140aec2151a0505361d1831a81c70df403b916923b6038c1be886d00ed04ee071837d00ee00ac06580130c1e04ec88785c31ba5032e24494db08ca03d406596d7057104ee1be80770c1e04ec6c940cb88ca0b9407a80cb02ba0c5c4d98373004904ee071837d04b601da071c13b04ca00ac2f880e30c12550442490f1029a0a841ae8d7f163d0536132802b0be204ec0719541109243c40a6884721da38c49ce8b4728862c620a6cafd28862bc2071c02b005205345ad96751645032e17581230a4a038c065437382520dca1c9c6990b690a268d7942284cb0df403b916906fa01dc3078265247a1daa132c37d00ee1bbc3078561051108a624984aa835b4dbc0d641e798ba556a0d6c04d07590696393945482bb0b942328e2e82770df411e807681fb12ec1104077802e029c09d807702ba042407e842d034a11dc204836f08f2117c30785f11d0a0674ab1889b2cc605a4adf866725f61c2c24b83a72b761d6401a839304ca5b0c16386bf0a4e159430390da834b08a41e440fd88120dbc22f86090c32211c42490ed01fa079c23b81a5299e08c483482f11116288c0d688b883cf36ac56b41a5908e212487690f1299e184a07ec40906de117c30481a5108e2124876882b01fa11dca6782310be228dc0ce819f113605a4b3140fd81fa0f220aec15d00ee04ec22f80a7002e042424e83c908ee17c40f38e85035e2d244c08b46893b01dc09d80a7002e04243f0822908ee079a1e1c7b91c61079e0d285f11d0a21240f381af21e20f0a114c7e10c122b5c22e84ed15fd057608480a700ee005c11481a5108e43b40ae83c995fe14b457e422980ee029c00b81090452183c2c781d70b8617c47b391bd03ce5b345558afe845303f40ae90ed108e0696304880682bb38c48ce8a2e81fb18242f896f70c322bc4424937d1056057457f4077814e04ec00b8109030200ac22f85f12a822124425882b21e21e0432a81a506de10246d5822900ee2dd45ef871328c62d9203bc36f08fe117c2c7820f26fa03f403b94e70eea59fc37e862a84530dbc5ff8b67033e083c302816904520ada0d2c5f12a82211c41a858f0c1e170c01581d70792127461381a51ecd127630485792de6165c5b643c98c1217c4aa08847106a2124878865521c62ffc3368bf6845308a4a5e82bf8c824bc20d5c4ed186104ee0538017021204ec0d5835115f22374b7c82bf00ba) (q (ReplayFast.packedGroup 6 0x598c5278169033d098e003802100260dfc13188b514b6105c2f8954113d62122131c0070042004c1bf809188ee22d404841bb86de0e94a0f825d058e35ac33883ea804306ec084811701ae183c13180210b861b8438a8fd684c706ec08b826315ba2c5471095cb1455098e0dd83a7021106ee08b81bb0962098c2d58b148963045c1578af084c7038c08b80d704c65be451642638c16038c22b96f909da28da0ddc11704c606ec1d44263822e035c18d8af48377045c2f880d70c1611dc0dd83a715be2c5c88884ed04c50e9e08b834715b6585459040e38fc2038a18dcad706362bfa0c0c18114b50bae1c986ba852b1a3c1ee4271ad0232c2111c35306be0d9462341d580d6075210dc71f2736088a029c05313a608660ba8179179506d62b280e3800e00ac01481b50c16086410d80e3117a2d0210cc02b000e038c10c88b51679086600380e3036a182c01588b52dfe11240dd8981167d06d600393fb0056038c57a8029116a2c02096c8b5166502fea7b895c812317cc10c40078ad2045ca168091074e001c08b8271028604b4b6c847f2266185468089c3017d04b6096801702fe278c02e40c381861fe2096c31b130634f2048c007022e0244b6c847f22d604b4605834d17d104b61d385f3022e04b429b82eb11620d3463d4091822e001c1d385f3012204b400b8c19185a029c23781b52a8102460038611185a17bc6054007822e50b400383a70be607740488629074e001c25f8091822e11fc8b59133012204b400b834d17c9024608b846108fe12541f183a70d464ec2003c3a70be60774258837d000e02446c7884921e213bc08b837d025a0e9c10b8351052912c61d381dd02864fec25886130c2a005c4de805c8c2b0e9c25fc5f3097d184e2f9860b0c2a214c3ff86128963186442490f10962448c60b44b1896205fa315c351181d12fe30584be8c5313bc00b4613889e530423883f90431184608b83a7025a12c430c42eb99de0bac66c45ef88de57dc88294748a4b103425643a7874e045c2308525123203c4110885509c3055c0c184e08bb34eec8b2843d1229138607084e08a4b176408b83a72db214945d0834d170211fc8b545258c2618441d381170bde1c54a3a86cb10fa21fc3c08783069a11fc8b585250ad22e122f7c61107d20db430985ef0a560df42ec8117074e5b642308a7b08ae1c5417586cb10ee21f443f8bab0ca21e043c18dbb0a4a093c23f8b69174a45ac106847501562df44da87ef0e4a0b844c54613822e0e9cb6c86130aca2efa309c6130c22045c1d3846106da11cc23f916b08ae1c54a3a82eb10ee21f43ef9445049e0d345c3862901ea0834ae783108c532d946dd8b888c2718442ec8117074e5b645d08ba70e2a51d41f4887d0ade1e04a808ba48c23176408b83a7002e11fc8b59133069a2dfa2ecc117074e5b6447d45d58afe2b621d3c3a7022e174e07884690442060c4b7891901c200940958156874f174c9fd8b6f0c16175422b83a68bab174c08b8baf0aca2f24a16879d014d174e2ea89830ba64fec1a88b688bab05fc2e9d42d022d0f862fb83e084b7103412d45cf87fa25622cbc481256514fe22f853e833f17dc0cf45938bee507210dc029043500862318020852f18cc14b458d8bee1fa208ccd950231138e00b8cd484e30bc408b413b83ba04ea03bc37d00ed029e1be80a682cb059433c409186fa0242070c0e104e100ae0ee802a885b115c2ec43cf93b2065a1c9c441079d04b60968108847f4d347f441278e2a511208bc2af024e045c5ff860b01ae241c64e41458c160e4a08bc117085a0abc08b814501ae08fc27184630bda2a04b66801728e20d946244145822e182c0a284e3047e1f8423182af01ae260464d44e3822e0abc271842d022d138e30580d707275c7c5c742f789c6203a08bc127055e035c5fa823f0726118c17b81168727049c15783928b1338845b542f7828a18142e982f7044915760db81c306f50c16182820889c710dc271453397da26045f545258d461d144d586f88a2b10446fa8435260d143622d9443279a3462277c47704310a860be82a089c704c49e244c588fe258225fc615096344e44244493868e303a11fc49301ae08fc64b8cb3024e2fe4216c60b028908fe249812701ae17c411f86e113f23f5c25885bd085a182c3fe442d885a30b2258c493047e17c409384970ff908fe249823f024e035c6178d0b1a86182c22984ec885b510c43f8825110220c4368842d291e182c61844ab8e2a1b84869449d8e2e0fa42c444978c12182c619449389260d744c180d708a2182c2768c9c89270d7411f812701ae183c5fe8bf50bde124c45a871506fe207c2528bf689270d7411f812717fa17bc06b8bf50926300424b871511e22fec40f8169015616f48948bf6892f049c1ae80d717ea51d443e87810e2a0fe4a80449386ba049c11f8bfd0bde035c5fa860f05d641f41d68bf6888726a4a21442d8bde12cc8d485d50a65101e1b587c2875b1c9c2428594847f049c06b823f055e2fe464b860b08ae0eb211fc36706ba15940938a571516182c23891a901ae272454040f3807208fc07985a287c31c649f091e30b190f26b00837e878b0364541435ba1fe1fac1ad43af890a0f821d0c23d14850d6e1f4872d1279049e29b8127078904ceaf08d9b036604cc1d742f782d2) (ReplayFast.packedGroup 6 0x348463586a5036a341c1f9872d0cb60bbc4348c2121e21284099850d194106d6003846328e231ac35287991942001c69096372b0e21f43c0952a82ff001c08a92731559045600381152c6e0424231947104c634e40bf81b5055e04cc302828d25a205a41ab825a855f001cb1b81b50dc218c49cc902904a20d7c53e428d800e2ae4569849d14d1098e08481150b1e128406b425b800e051464041b5800e115c6298cc712f64f320bfc96d022b364c08440e38ed6038a084c1152772042408a817f290233341b38a9082ff04549dc8353022a52040848aa308a205fc1a18a8082ff0454a4081090c0611a48718225154e47c455481690bf61d4c0a7d1e3033d04560038109022a138c1188a9e822b042408a848b029e44cc1bb81b4829f0454245911f24ba163c107817f08ce4c54a2f88152442053c2ca89052cfe52acb25417f800e04540848aad06ee0d146504115800e04240bf811508fe2b4c4b083651901045600381148463001c8e14115822a470c0ddc00715a506ae0038d4a822b001c08a8d108303001c690417f8212045c0bf8109035625b40c041b5800e32841af8aac8357083c08a846703160dbc15b840d297a1904978945e8303001c65b8345158505fe0848117000e12140bf811512da34420bfc46903160dbc20694c2822b001c08a4117822e001c8e18a690ede2ae208bc0071a0e1dbc6104115869e2ab2084c109022a14041bb8422822b001c08b8cfb0bee1c6408490fb19c20ddc39683e9022a324a0b7d3e115a5045e0ae800702120df410790fb24ba122c0d9811702761c04231816f06ee053c9cc8631088e58643968fe882df001c1a283771959045e00390fb15862ae4396870107d2045ca428ad28277001c939410982fe05bc3018109027618aa0bfc17f02de180c084897f02760d3c2fd8cf306ba438c647417f821205bc3018b550277123409d416f800e04240b78c13069e29a20b7c109000e05bc0bf834f19f505fe2fb897e82df001c2468ad307f212744c383ad15710576003848d0ed60ccc1a88a9e821304249dc815d0212108c0b78ce682bb0d4c0ae416f8c0611a4112816582d205120aec1092772042455f8603027705140b4822508d2108a084c007021233ac6098cfb093a25b46704109800e1c5408483330ed611fc09d8c4327c221f43c0894b12c22fc209dc0070666044c09d41458af223fa09dc76b08fe04ec231837d0b1e083c4b681450c0a455c94a92d102ca060c22382bf0b010516003837d0ed61b8423187152732045c318887710fa3cc4876882d2682532498185eb2dfa563469b413b8e2a438c4b0811710ee21f48768781260625b4003894b18e1045e003914927c217ec6ac4109800e1c545618a6915a612749f08ab910fa11e43c0894b12c229f2083c0070f51038e00383331585029e07a91508123103cad34077841e273202ec215028100ae7d68ab280431bbc24494fc802f1194206815d04b60dbc97e943b02dd004e1948012800f001c0108b0c80274a6437782ea800f01740bf805d002e0424010860f0026001c03b8c17167200ac46696e91a1e129467f402b80ba00842f68d0c8027017400b81090042004c09d8c172df22a8a009c05d002e0424010802b0c12004c22e8091035500ae02e8021014e386c08b8b388027004c02e8017021200840158b6f14922a74b66402b80ba0424871832a8027017400b81090042038c0838e1b00420174084802b0be2550442390ed0026125c0a28c310a5a30ba0a2c4691c36017400b802108ee5be47188d9f04622a8c557810b033a062c242840d2aae06ec9a4410796de29244ca8bc8805700ac2f88af914625b34595402986ce0d7454540138052004c08b4021836a008205fc47f03021bac1464021817e00849c880bf0042004c06bc46125321bbc096895300ca0e4c15c40bf84c6051423180d7017e008419583730be24a641578bf50c160f4c423884b2dd243b43d68c95020e1ce4624837f03460aea0a2c0d7017e0dcc1d28bf5028a32721d2c5ab0b110dce06b8a5b0b562a02195c11701ae2c5c2d58af48637449c00140bf817e098e11e8020817f098c01083fd017d0a1620794472861098e1d28263022e0c6a131c26321c6241c30584b084c7098c142831b80520dca142c3a5022d098e010812d04c60a1456b8a251c422bc2142c60b0be2008494c872712ba0f8c30b884921e25564224912084c70084096811683030b9423091512dae23ca096c2e508c211fc90c92990dde04f44a988e1050a231c27b832b0daa12ba071c0d7022e2c5c1a28a2c80430084015856501c6017408440e380ba005c01081dd00ee0d4c52d81810b56186a02ed66128e9008602e95cb00ba04241d2802080bb0084131805d01c6004c18d812d002d0c6e010805d01c6004c1bf826300ee0c6c0718013074e0dfa02ec2630752098c03b802100ba050c70d831badf222d457a405d84c601dc2f8805d28ea220441888b70635017656f8af511ae01721d3c8b51459098e010800700260dfc3048263074e241c00b43a78be211fc4b083a72d9a438c230834d0a650e9e871800700260dfc2309133116a2aa44c08aa684c700841318017000e0e96009837284c70d4c003802104c628f423b800700260dfc45a8a45082e17c4230847f2a820f0c4248a471d0a20ac1b7819d07b6))) (q (ReplayFast.packedGroup 6 0x1c99a46f9800e52da378c00726511bb60038b028dd7001c59246e5800e2ae236fc007153d1b760038c928daf001c60946d5800e2cd2364c00715851b1e0038ace8d87001c67046bf800e2f1235dc0071a0d1ae60038d348d4f001c6984699800e34b233dc0071aa519e60038d588ce7001c6214671800e2d82336c0071a6d199e0038cfa8cb7001c6644655800e3552329c0071ab5193e0038d4c8c97001c61d4645800e2de231ec007188118b60038c2a8c53001c610461b800e30d230cc00714d1185e0038b528c2b001c6a34613800e3502308c0071941183e0038d1c8c17001c5564609800e2d0a2f9c0071a4517c60038d108bdf001c5b145ed800e2d2a2eac00715d916ce0038b568b57001c5474597800e32b22cac007180516260038cc48af7001c65b4545800e331a299c007162514b60038c828a1b001c63544fb800e318a27bc00718a513be0038bf089db001c63844db800e31e2262c007173912fe0038bce896f001c5ea44b1800e2f6a257c007177112860038bdc893b001c5294497800e320223bc007171511ae0038c7e8863001c53e43fb800e31f21f5c00714750f6e0038cf687af001c5d643d3800e33f21e1c00719d50f060038a04875b001c6a843a9800e2b221d3c0071a2d0e960038cf08727001c65f437790ca130a18dc31b1fad0dce00480150dbd0dc673d81df1e990d5e301910300510d2e32f929a868b12243b1434389f61ad219fc41b002a02740e08a088023050c00d8077083200440c5837f06e2517c4b780e511c6265c04e82008657180c70c4301800e030c5e78d4d057f001c6889123078221f215dc6890b2d0a8e05481552bd5030e1ae82bf01864fec1fc832b2246220c3ff91cd18020aec1fc88830ffe47341a88c1110fa1f7c1518c2906c60c045f7432b97360d44a168baa85df1bc400142eb81561ad215fc0c30ad64fec00383f9057e448c44187ff06a24734601942d18250afe0038b9d17ba04bc1a88363178a2eb41808b8a85770fe489188830ffe47341a88bff285a303a12ad67b17a1030e0618c9f04aa4fec60f425588e2347cb3d835106c60fbc6698c6906023412061c0070ad62ee425b800719420774238860d04aa0d4468384e30602090cb3d84710bfe113c8e68df101861fda157c0072b063282014c2af00ee0dfc2dd801b00510ad624486ef06521ca2014c7a313f21c4c014428b85161c2c4278dc1216d0abe003876b2c890aa60039644853f001c14f8c7c853b001c68887171a950a3600386e10af5074e0e9800726bd090e00382431a220fec63c41d3800e2b0c5478343153d05fe0038aad07f22b0a00dc11510aa01dc1bf846900360b9423d947112da35746d080e5132e074c08a801b08d251c403b837f0b7616f40da401b822a4ee400d415d8e261c54633411b830606dc101401b800e0a3414e815d036a1b84b1b807706fe1ce408a847f2a7a21548718469041e225c1f1817f0236006c2ea417f800e07040bf809f04061c940b48c7f18e231ac2fd940e853b01dc1bf85bd051a06d600386e12c6e06d2146c4c50229098e0e081fb00de1514112425b800e2ab447f8ad282bb001c08a807706fe11fc370963712c225b40da85bd1372057491d41b5800e5c5c35a8fe082ff136c04f89e082df001c5568ab90b262b4a0aec4690bba15fc2358d5c8267001c0b78aac822f06240c18816822b045c172811500ee0dfc2dd82b508d201dc1bf81c1002a083c24481330b65045e08a807706fe16ec15a81170266180c2dd862508d21b843da82b50382438c2b393e7104626c4393875b0e6a1d642f18d5d1b46524498283072bf619cc1f1869d06ce05741a98ccc82bb27e4871874710d243c40bf4133838233e208bc11500ee0dfc30185bb0c4a11a4370822502d20ad40e090e30f6a159c9f38823135a26c4393875b0e6a1d642f18d5d1b46524498283072bf619cc1f1869d022e04cc8f8874710d21f7487883190055045e5518abf0b262aba08acd930276001c0ae8ac28213001c2718cf719c217ec14e4077821208f400381152902470c08a948100ee042408b8431069501de00381152902119c08482e5094201dc8e1811786fa045c0dd41338f6a03345538aa91f5a1b2c43f88250ace53b45524115822a158c09981150212004c8b4862311ee18c47e9417fac2e2702009c01327720452009c11502fe06d408480130c0604bc0a28169044a11a41ae83671505004e0098028836b04540bf8109036a096c11e8c3084b7115c08493cd10fa1e04176823d184506d608481b51a52004c87f8cb310161f9a0dac109093a2abc009835f194505fe0da836702fd06d6084916902fe045487d8603036a30c40a28169044a11a41af8bf8836b05fc08a810900260d7c0da41738c1a08342fb8172836b1c5422b8603196605149e6816910fa08943c08435086e252c625860d02121204140841307ae0f640ce87270eb2444c19f883d02161efc117417f822a04cc0bf81b5246e1c9c1ae8a8b0bee41f20dac115026605fc1ae8109036a096c1b18a6a84b7104ca2341b58c0608940b28a8a82ff042424090fb14be2a1431b83590c1a21dc53988350502104c0bf843507b20f5c393819d055105fe301822502ca2afa099c1150212004e2c7820f08d20ad44b782b9002a004a08ac007022a04240bf846328e2) (q (ReplayFast.packedGroup 6 0x182c37284290375032623e8d870196048438086310a021c340738dbb006211f4aaa92e9294a1b940dd817f07ea1c4c21480c90c165bf420a924703c90326107816902de049c25d9075019205320bfc0e70a02032c09085ab08b61c040dd94a50dca36ec018843107e25602090c12108c611f4065853b13aa0884aaa92e90b6e049c2a141218242118c23e80cb0a7627541108701294a36ec2db922711f2274446a92c105b50486231847d019614ec4ea8221038e55549748dbb007a04840cb90e92a9d039e065850101ce118c23e853b13aa08840a181c71b761c049748dd10732012c2ba85570ab2264c2d288d5079d039e1a980cb1b761c0401892e9294a1404073813509ea00f40bf813f07b61b740b086d10c6207941b2841509f505fe06585010e024ba409a80e71b7600c423e9555294a12ec11e81618d8610a42714127841e12ec064838e81cf140411e8666807b00fc01e96fc8197572c1bf807701ce57d495280cb036a118c38088cf02c20882065c47d08c6125423e853b08c611f4073817f2b960dfc03b90e3006208f428092e90cd201c4968812711c617ac37286df019606ec23982e1060e10b430584151042553c21885c31ffd06d607395cb06fe01dc23e89550a7505feaaa817e81cf11f429d95cb06fe01dc0e281cb2202572c1bf8077038a072c07380310a0206d4b7e88e3248e0a8a0f2cfaf1ce607947a242a38b86076c20480e283e31b2c36341b58396572c1bf80770a0204d425d80e282ff2c3c110416188fa4ba4002853a824f039423e80f7058a050c1bf80770462038e2e187110f45032e23e8463041e14ec0b08446817f19bc9d99616814f0b94230812d01ea0c4412787e10c8a117405386c51c0621f43ef80cb017e18a4093862c819f005c0c880310c2e0fe430482490322185c1fc8609002e00c437e83e30baa033c1ae86ea819f03d406740178322005c0f88616802f038c0da817f04621004394826126d6005c14fc35d0b5505fe09d817e84c30d4436f4235848a06aa0dac709036a1c241f782310dc907c61f583f9046218220dbc36f00ee062c233837f25fa598c0e1926507ba08042de9702836b08c4364419183ba1c1c20183fd0be21bf4242823103221dac3b2876b235a07742e181ab1c5a1c4c86381b5050e119c2bd82b70d9a1b0443890be836b55e425f419188061b220c1c533034613ba0aac4db06ba13da076c6a7288a0e9a02bc231037650d424e404786a20f5a006c057008e174c18080ed001a15a40aa8e171c120b64a144155a85a015c13a40ed80ae02ac05480df8ed6003a028c3f30d31011e0708047073e4cac151404780ae1dac154800d00a2081c02b876b01be011a028c0e1001a265c05080ed0386015c2b28051022f1dac384828c80af3804006c057001a045c054841b060225bc078846909c2088208bc057285a045c95582752db2041ca05930c822f015c0aa8117015606d20aac2e502623a3419a84810839045e08b8274824b143411a84ec822f045c02b8125001a5b642b4801902aa0fea0b3c6cb07b5055629684ef0a1a0d6c27641178ad21ad203ec13104e9015e20b8419285a09d200ac4652a7d00362b280e1001a07040e181f303ee265c0db82bd0ad2055c1308131002a461c12f8c510d6a3a7c00c83fa802b07cc0db81c103e20052028c465084e099c9d39008808f16f4007c6b50e3e3f92006c1550aca0034101800f09be153c2ab8261022e181c4f7400f82aa0034101800f0ad215942d885b50afe46840238051062a054436940519ae2014444c8e9f053d014670e82da808f16c42bf85b5079a011c15e81a72439011e2da83cd0b6217746e285e50bc6080c09595e92922119420c91250662502a006c00f0ad2055407081fd001a098400a812b00fa055c07885650ad2014402b86e1008e1b849a2818280af106420690e505ca3142028cd711bd21e9c0c880478012106419f87111421005615e8025062a36cc028400d8ad215940068015265615fca3980570e921b840b3843b0e8a35c46f488a302a2181c4f7855103060cec76a400f82aa15940238015001e0c3c18681570aa61dcc4f781fd0b09011e0aa8261008e080c15585b1009606642ee8dc484c3137c2ab84a6808f4c2c2b2856902aa0384023800f004a1e9c133825f0305011e2b4812b00fa055c161804703231c7c0c184170ed63f920c1c71f0e223f82007c5650ad2461c0aa80e1001e0af40128157084e012c12f81310aae080c9a286e10e95003e00785650afe06440fe81830c0e16c42a785e8832315fc995800d001e15942b4918702aa51cc0b38203086a10ec1bc83172616054407896470c0e27bc9b085270aa245bc3a5841b04c21dac0c8474b8e221c7c84790a71d6e139c3a347498afe51cc0b384350625055607080ab012e02a41cf929126560552151c5651232181c070839f0afe02844cb815503f616c42a789ee82ab05542bf80a1012e51cc0b3843505460c5a3a3c3a5069a0fea3a2c4352a891cdeb3d84968e6b138c1e186d507ee1b5a003c007285d1cce00395f28a8f001c2a34275800e09d21aac00706a9147e003851e8063001c01846db800e1b6a394c00725ed1c7e00397168e33001c6224333800e0cca388c0072c6d1c3e00396068e1b001c9cc4709800e52ca383c00729711c16003927c8dfb) (ReplayFast.packedGroup 6 0x7a4305839f2c0206fa0f4c175273a1b9202bc49d00ae182cb0a81ba80af05d4372836f0812117c18e805702d2598c1738347054616aa0bac49d058612740ba87b7110607a20bac49d023e186422e8175063a0ec46bd80cd037614e41f5841705ea0e0421842f585ea074e1a385aa82eb05d421881d306b216aa0e9c6df076223d20bac49d023e186436f8175093a0fac91e96030c1505d622e86df08ea082c0ba81d30c160db41f48715224621dc43e88810fde1f7c3c283871af6093c06682f913be16aa0e9d45d0dbd05d6230845f0b56182c099836d07d21c54a3e411f847a127436f81750d9211bc0e985ab05ee113c00b911b002e1b248dd889d290e182c3858169023d074e1788175047a074a17bc1750d921274227801724ba067417b838f07d50bde24e81750dca14dc0df872d002e0bda1cfc24503750e3e9b681ba83d34f2c0dd4175847a1b7c0ba925d033a07a420484150dca10c435284d5071d07a60ba845f2a3905d624e839f07d6182c22a817507fa17fc891871510fa503c3d687df0f024974372838b033a093c4a5874d03d210c434e807f081e0b7a1cfd0fb0dca36ec0df839f1d2a182a1cfc72d07d21c54a2a40918dbe1a74352809108610e6687386de872b16ec1014071a4ba01c488f4391872217c422784ae8723112c22a84be84e31b0c1f484e280bf017c3e68270871f029c0df43798c520324257435b88ea08343f782e12bf10cfe24483950b0d0cee1998313891a1daa17bc2f7037502fe28e80be857b08c415e42f78e265152114c2df28520b5a0f3c79b004f0bdc05d82f725324f1c23d916506764e741e687ab0626079c3e382290d6a146401342f7a5321d6417b83cd12650bde94c875905ed0cee2079431288e02ea139c6e10635079e0f3826d04e50cd60ca86e10e663d22198c5c31ef10cbe36686cb189d0c4e27b853308ee44f4286430d82fa06aa138c681254d0866069827101a22f22029c05304322eba183d635178d0b1e1a9836719cd0b16aa1932085531c541d3429f8b9241ba09ac5e30a4e19242ad40a7a94a04d40538537047a0d4c133c6d502c30584333426189c60d3c2f84181869e0f6a06ac1770301034e06980d5024104d69fd81350d9208f413041358192127429b83eb014e182c0ba94a50dca0db41f395c6814f08c409a95cb014e16ac1a3823d0dbd04d605382a904624fec14f40a7846204d41cc93fb0bb6122c29b83eb0dca127422e83f521d2029c21841358732447c09a93fb0bb6122c29b82a904620fac372849d058a128c133876c8587182c29a81ba857b17c425f86990a6a06aa155c7050d921b7c1a4843085534fec36494a50d3214dc30b82310be210a40d5403388ca0c540198310854f058c29b83008547102cb9f427789da14342a38789224509ae1ea93090ecd084e1ac84fa83cb1b14b7541df858e0f620e5c59d2d11071e7a08e6f03be3d9a0dac47f112d06a603d969c823b243408e4197a9020924018411f8d2a5a2c08f417f8e4e445a0b7c57f032d05ae3b491ac82a3117c9e7414d88ce4e5c195911f0cd24972098c471237504a60aa836306b215ea093c1270af60d4436e4127868e0d741e14125869a0d1c27b4121898a04845b3821109160494afa8769234e445c9748691065e2e640938713171e187c22f945717224e2cad28447120a12645bd8b8d0722169413b904e824f049c2628125222e1c9c5cc85f7287e4ed48a4412782422d9c1fe83e915b643ec5c841259726049c09093fb16cd04862628125024229043b483671725048626281210ae62e52090c125098a1da45c9812115b61a8c5cc8d7d0e2621f43c0874d07f20fbc2008b8f17222dec09181a8824f0d9c5204125898a04945208571172e18c49284125825204941a78b92824b048456d84c5024a2e5ca3d8631171e1b2c25541258ac61312090c4c5024a2e4c3b48121024e29041a98129a2d22e32093cb950d4613148d386e30ed215c45cb86310bf61b2c0b590cb10ba1ad4878945722922e3a090c121024a2e4c4df84c4824304945c984c5222e1c9c3b485b917362e6430681a3222620dc87893cd084a0482092c471080659ec5cc4121893e1dbc3939237172103beb0a854481cf11dc06484ee814f56040dd409382fa199a03ac62f2b410176108805c80e71b345cb404988f6084c03a807301de0ca400086c5088a084c10880091bf2039c0498559008a01248f785572892158cabf80a71ac64e1c2d940ef80e601d41098439042227c40948627012650c402280ef2afe029c018407380e604a40a88092814f36946b181df1b6d01ce109807300ca24ecb6b407380021b14109821500e6009404980e723de158c0934073888a083c23d807300d2391419b8d63110e000436285e70bc24d0c2a68db112e61b3453540359aca0484004803480eb0494053841b00ea049e35a871f1ba9049621c93ce814f11ec21c849480eb10e423d84950262106c20b80010d8a084c10a865d088a10e4107810b01ce009403980750242029c1899233110e52d453540a78836104420b83e30426085432e821104d6278403285bd0b7e029c092837e82433594af689731ade0a9c6b340e780021b1400480930ac247ba065c0cb07d6118c00d85ab0c16115c372836d0192186423a820d06b218dc218887728e21fbc17186de8197))))) (q (q (q (ReplayFast.packedGroup 6 0x158c0134037880a5602013c0bf0162184c01b83a5004e0df436d846301ee03c407080fd0256055c04c874681ef0d1c1c94037817e02c4309802706fa1b6c4ed923d07260d641fd4027817e0e9c0588613075a1b2c413887710fa1f7c1548457006e0ea407d802701da093c40480f681f702c43098463074a11fc24a83e30e8e02c430980c90c961dfc4b0810d0b660db40d08326806f02fc01b8353074900de05f83ad0d96209c05886130192192c1b283fb08ae118c1e0831d01f6043401b94710b6503ee9df835f072503de31886e127ca3f9a05fc0bf0ed203ea05fc0b1017e338c1a980b1017e338c55d9403068e32ba05fc0b1017e15ac55d40bf841e02c469d8111026e11a430187b5044a033407b8115027a0ca4279815f1a1202fc2f44115a1ea0446058835f195d03ee2b586030c4a083c05893b91abe2aec3b2876306ae1bbc2ac85510e4e00c4671911f0bd230b42bb859f0226468c1bf40b181f6452c07d80b105e2441a07dc56b04c502c61b3823d04c603ec0588a6128062fea058c26301f6085c24684710162500c08a8a3308a20444a6086352a1a0f8c55284ad0219044613194030ff243c46be8ac48163098c05887f921e205b207dc135047a17fc0888a8714c20b941b18a7512fe2a9407d9118822308f4088942d17f5044609a8263047a50b4088426b88160e0a131c26b075208c424682710052098c33d86db0bee23c2138c27108de11c41d2823d0c9509c609a826b23761b6a135c26b001a0d741c9426b8b6611449fd864b04d609c418991ac84e316cc08683ed08a2575c3fc90f10aca3eb41d6426ba9621952133d0c721721cf48644263874e19ec0bc85b284ab05a49e18674849b29140698bb2849317e491c4201838e00c20f5c50d08ee1b6424b40d581aa1754304817d0ce1035639980d5095d065e3b4861e826b12dc2b58135178e12dc525879b06a62e920b0c1eb25d104d609a8367149504d60cb810d096e080487d8249026a0582124c4b7032e04341008213aa0a16ec2aa84d08403065c0868ae508060804a528b7108e20952100cae517a643349fd8b70832f11b44b18bd082db3eb41ae9107172a32e41248c9927c232ea058c3512cbe0d8c1ae8c8b189a2e54883816d016204320b6c3e52bba065c64c411182220d743fc90f11f5a158c65c411186ba0d4464582172cbe0fbc08696010222441c0b0c48d01860d741a883631916048c6264135821a04442468115026a030c206852502c20d445d24161821a0e0c1a8836318b504d6086836722960d8c9df8a74822b500ca4081148223044409a836714c104d61ae8bfb06a20d8c605872317d10446088813502c222ec3fb90ed2d322f4ca01835d19790586572940306ba2c7209ac37f026a11447d383f707c60d9c883914b095a2a92088c47108a20d74088837f0c1a04d486c969903463e9c3dd96e107fe1ec487881691af643f47018367019a1c2c3628a87154a4b6453a413586ce28ca088c35d0bfe04440188b1d01ea5b5c1a88b2d221e25fc59d411188e20d7486c81110f761fe4b4c965f06c632f468a83e3070631ea088c45121e23eb42018fa70ac6353a086c111026a04346924135826a34bc35393b914062ef4b5d8ca48223044469286a702c24ee45de416188ba2ac409a95d51a5d04d62b186a682230d9c558410d86ba0d44652942d19b1042610b8675290d03a61be80e701d2043439a83d3094a0422086c0e906fa0434133410981ce0f0c37886c301d21b54b0183d707f21c5422b837d2a1a207c08487f90ba21f7417d83190b361b72086d4a501d21b541e9891d0ccd03a607383c30e2a03a4a83887d0f02043429b90fb07a61b0c1768666821b0df407383c307f21c54074950710ee1f9408686d702220f4c87f86c308261dac146411181ce0f0c07480070dae083438a950710fa1f7c43b810d07f2115c08886dd085e1fbc1b5836d0f861b0a088c00d01ce04ec36f410d81ce0aac08686dd01ce0f0c1be82a70dae03a44bf410d81ce0d541e140ef86be1b72073c0e706fa058407780e781ce1b52077c45707fa580c1eb877f09f6560433340e78092039c10986dc81d317dc333403783420db423a83fd10ee21f487687e50fbe08b412683bb2c5a0e24088810d0e5609f401b816d0ee1039e20d847f112e0f5c02486dd222221f43ef90e909c6039c361827106da121c33340e788fe43a4271841b092a10d444b83d700921b74888887d105a37d41e989130ccd032e06580e708c250c407780e906ca11da077c3650a1903a6b0183650a65039e09080d78c22580c37540cb80920484077861080d3032c02b4049809201a4006836500ad01260f4800d00d2118423f80e704020b9490c812d01ae4a6402496010e620ae41bd855d2c4a26cc303813501d10806034800d00ae047c100961500d2003402b83530ccd080603481e9001a015c1a984e2823f0d4c1eb40e7823e11fc0f4800d045636ec4c490fb223e4974073837f0a1a13b4135819d0e5a0fa400182770eb211cc4a984fa83d301a400680e58462015a034c00d10aa047c230801b00ee062ca2f9103082e0dfc07285df2656265c012892d0402098c034844c823f0ccc0f485d9023d07a6199800d00ad047e02b8f950035015e08f861900ae1b2400b817588e259ec0dd4057893a05d437280570dbe) (ReplayFast.packedGroup 6 0x3e4018818d1b8a08841ed85eb0cf205a41a4814527f211ac203865281f31c541fc80f108a218d44bf87f90bd61f7487880f9104e05a40bd416382c6061ca5280310cf2183c48e8652830311c4237863d047a0f6a0bdd14f071505ce0c093bf06c211aa0a7c14f06ce2a220a7c173029e00c20b9c17306a232320b9c23d17fa11c40b9967b198105ce1f783f90802329c64d8123189d053e20193fb17fa053c1208882829f11449e68cc0826305dc06f410381fa0de207fc6e11ced030607f8c3101822ffc5018672818303041af8a6481ff03041b38a64818303045ff849301822ffc33991690ed20d7461840c18ce6280c618942d0c55013e30685ff08e2083422893cb01be05cc2bc8877110205ec05590ed04721e1471382331af60304027852f0f29037e0a793cc818b033c7da40518df2014426d40c388ba116c09040518df20142055c8d91af900f601e8fd0802707fc00986b50143076c7e8403d9f8e07c47dc40138ace004a014c02914e60d3454a402986ca0d4c62c401383fe004c2068411007a02ac061802700520d842f8402980261034208803d015600a406284bf014208d41bf40a183fe0282062c03d0156009c0ff8013081a10441b080c38052143423b80a106fe091424b40a189b2134201ec0130822103405080290186529401e850d09b611dc09884ee8187004c20880a106fe1034014802701860afc25f40c386c2143424b871703d502860098411081a07e401e850d09b6129429680c3092e24640de857909ee11ac02b81b4807b004c20681ff03be1b8438886b52169004e0ff8013007a009c05580a10092105c3e386e10e22077c85a88cb203e0a6c82740a1807a009c05580de807b00f4024810c812f0124157403d84621072009c01307c6136c276846d0e6d004e20b850d012e004c23b80270092533427b4013882e143402481f303fe07e410784632dfa00f400992d106fe1814a3696c50206586406280fe812f105c28681ff0156028438a809708ee1f84261846b0dc2125c02b9088812f17fc10584170a1a1c5404b804909ee114c2a384ed03e607fcb6a88770fca4974277847521fe1fbc29682e105c6099423f943701cd003e278800e844b13ac0074087810e003a10dc4b5001d080e274800e8403139c00741f189ca003a0f4c4cd001d077e354800e83b71a8c00741d3890a077a0e8c46906e504b69c8812c806b0a6401a40158cca0052061c48d0185002e00582b480270df400941c982860d5a0ddc143005106de3208296836b17d422141a388ae19420cfd0e30061062e07484e282eb0ccc013416d88fe05b487484ee82db012437686a5080a05b432286730e2617dc43c86cb21c618f20b6c0490dda101435288390ce505861778f6682a315bc2b68026810b0214007413d8e223ec209cc249049904de20186e6826b08240ed80308267080c100412b85a61ad208ac00f05823f12088c00d004d04361af836509ed0426388833481fb03f43db888321fa08c438840fd8462085c0ee80d5290d014e0ee805281f754b4abe823681db172437081950e2203547ab40b1943a287a048ce9f001d01a6118802680af12cc007402780ae06ec01380170d92261c393813880af009c00b86c902ea1862013c02700d2102402b81b701220dfc02b802700d210241b78467041e0adc8d687392a0a22fc19682e703a2072436f94fb121a074a048c057019218641f581bb004e01a4204847906de119c10785f7012220a443b819f02d2508cb31967f2326226c05895870b5502c68878bdf297d02460d1860d21da20d4a89911329ee1b7a034c1bb00d21b24372846d002e59ea034c6e5004e015c03483eb07ea024420a84310d4a06ec2fb87132b0221e422d86c503e247dc2d54091836a015a034c6e500ae032430c8475041a009c23381e9082e062c98a81bb0b5601a4a2f81f108b6561c17180cd047501a61cc80278c16009c02b86c900520fac21581ba804f015c01381bb00d2182c099887d0fbe20b43c0809112da0faa048c5f708ae1c5c1d883fd02f250642a584a90b9e56041c586fb0d3e1a84127803b0e5e0244431918504ad009e30581bb00ae01dc2bc83eb02f2096a007c00f0162009c55d856b0c25009e058800f004e184c18385631a7502fe2b18030801f02fc076800f004e042409a40bf82a202fa076c0bf0ed211fc07e80ed0f6e220c08880fb2e66344a07dc027026a117407d87b3105a02fc0bb8539033e04342b5816b06fd04460138c3881fb058405f40fb8f6e220c007802727c604d2076c0bf0ed20df40078027032a02fc12a8f4c817f009c09a800f0b6655e433d400f801e51ec05f86e127ca3fd2007c0bf2776003a05fc0bf0ed2009c07d93fb06be015a05fc0bf021a009c09a845d0ed2192c07d84750d9a4444a74887710fa1f7c23f80ed082e517487483a507020fea076c10d004e04d410583a7055203b41b6826e81f701241c940bf8ed2009c09a8049072638841d481e7068e0e92013c0bf277202fc01387e10db603f42d980fb021a10a433d40fb81f6009c05f87e10db603f43ae85b281f703f405f840f01f503f605f80fd12da043207ec0bf004e181496881690fc21b6c33d83e90b2503ee01380bf0fc20ea41fd85b3010602e411886db0c0a438c10d8e6504a20e4a07bc6370e2a21aa05fc0b10c26)) (q (ReplayFast.packedGroup 6 0xdc093826b04e900de065812101ca00dc25f942d008d039601b8027097e047c0968645004e08c42578037097e1af43fd878101c904b601b911f004e12fc09f811f869e0f5a00bc017004d039694c872727e21282065c03706ba12fa01bc0370d7e047c09080cb07ae08f4322812d095e51742ea81a107ea060423a90ed0fca08b4085929901ca0cf2096c0370d7e0db406583d7047a191423d811f018604841f4812d0baa0d6c0da412d806e1afc08f80c301960f5c11e864507d20db41be84750e1e04841ac863708ee21dc20d82f30fdd032e01b86bf025a12bc08f812105c6030c065870f221606d643b86368197032cae58026825b11fc096418190ee06d2096c45f092a047c0908415068211da08fc0cb004e572c0658027023e50b41eb411f806e01242ea81810c8a1afc1fa80cb004e047c257836d08ae1c5419387db10ee58b48a48751049e07949c9411f823e1054700411f869a11da072c72726b1032e11884af0286047c06580e5009200dc35f836d0baa0f9c172864508f657e443b9149025a4e4a072c23d023d032e1af8120806f00dc1eb81e7004e0ccc07282850396032a01bc1bb03d611dc0f48457006e12820f5c479081e0d1c89b812083d31754024812103d2079c1a383d683d3024c01341cb86b211da0ddd39d095d06d6ac384a0836705bc94a41ab8b96500207ad3fb030203d4abc80c0831303340b4817784ba00ca07ad3fb0302068407a81770cd903d60d093fb0302077438c80d522761b342cb86c50d961ae407a8a192dd65364385846504d20c5c17481b70c920c2a0c3c7e101e223520c0c6bf034219120b2c0fd095d035606a8711032a1b847a441478c824e34a7340bf8062051c06880bf158d052e9fd8026828f158c05340d181a2118405f85ef0062051c3f095cb0baa1bb422e86710ede091406f85ed0c1205a40f3826b08121acc1b7941f22c60b9a0a3c0bf01a217bc03486090ce200c412285d502ca4df2068c0d10aca00c2068c0bf0bde1bac06886eb0ce2118c018860508b64fac06f40d1817e19c401385ef0baa034410f80e50c1105067788eef0402390a07cc0f90c2904f65e580571791043e1b3818081e7024c4ab80f30126280c11140ff80063eac3a08fd081e7024c49180931406106c00980f308f644cc37080ff0126050c73b814b1dba158c08240ff883644cc07f40f3812611ec899814308c64f0c42d8189112e006c3709471002603cc07fc36502b903ce0a18ddd0ac64882049c017009203bc1af810d08f6106c89988970196012420d8897226618440248597024214d42a24017828601a400b81bb04c203cc049830d097d024e079814300d206ec00b8261069e024c1eb40f3802e050c034826101e60d3c0c540f3828601a40dd8dfb097d005e0a180690376005c19d82bd035617c412283c8802f050c00b801100d206ec25f84a1105e1912063c6291c621aea043c07706fd01060c380868043008402080c7083203fc07988a704ba385c16c822881ff04ec2dd80ff0202008406384190c461d8c1a2875f0876229c344934f1bd5040696d914081ff00840638419027601040a18e170282108a063c143027616ec1bf81c90282031a079c413050252bc1a1868b0d121e5a063c36706a60b1c666824503bd02f638880fe810f39ac73881f11cd901761af83670af50086010862322d206f2010c143002e01a40dd80210082017473b8fb1010e07f424b850d20e211da02ec29d06c2125c38b850c804306d437081bd05ca1494010404180ba02f40da81bd08ca050c02040bd817a017437080c70c463fd2063c15d06c227e2020c4890081017602e80bd8286005c03481ff0dc204f202ec0a3013a07fc0fa81fb028616ec0e4837f00ba187431181b30ac60a4c05e8a211dc20404b1280c71f9e5a242f440bd8526050c0f881cb028e02f476c8f69020258942c880c712ce000a05ec1470532050c96482d3017a3b2c7b08f5f020a0bc4b8340bd83d216440018e1d017a3ebc7c989ff1f0102f60a38f91017a3d144ff8f3a817b05640a180f30b4602f408787c12c121f346f08ece839707c414c8eed1dd63be478092c905a63bdc77a92ef21ee168a0d9c09d00ba18740a185bb06fe072405181f50ac6050c14993171df63d8c0a38ed30202589406385e903961c0c390405d802207fc04e85bb00ba0506311916880bb050cb19805d028214a430e86230bd2160438186ff0c6618ec35688da81d310640094011802203a40a1823d084606f429b925d036643ec9fa911f05fa028c12f82db0916551c2b385590cfe1ab20efc353174506f60a18367005103a6008823d01d2255c11140e99406004611e81bd0092050c155823104c200441c8801701d20d3c25f85af041601242c790fb24ba4fd434c819d0e2a0db4239872d077e000c3f392db243e0c7a073c0e709c506f611e80ef86a603ba0dac36506be0d9c625418d807a01344c64187830e3eec1008fc8830f080c1128fb683030d945f3417b8aca009a0b9c07b07b905162ba85550e1a00346c585c70b421d9a07cc0f90d720fbc236967b0cf103e60a7818101f212c40a291bb0c1d05160a780f9096205cc0a283da82e705cc0b1d42d004d05161a4826b08d503e60b9802701f2364414383db069211aa07cc173004e058c31e818108d203c430783f90e2a) (q (ReplayFast.packedGroup 6 0x43a438890bc80b7000c3b5847f0282159444b91370c0e1dac00186650cc2273c0a085650e1a197c6ec86ab0b82172438893610152016a0a0c6ab004e024c2e440ef86a603bc16c80e6823f4f6c2e6408b8a620c0c0a740638cca3e1a02fd067206a402c4ff8f1c805f00bc6f0405b8cbe19848548ddb04023aea016c02d1b524d2a02cd04904023a62022ce6f123e08047e3402f80765d0a010c2012149000e32f82d500b6000c01081491ce50086001805b00420b2c32f8555005e0c941909056805f00842ab82cb0aaa0ce402c86ab005e017c02b8a9a805f00bc2b1856b153100be013856507b5000e02d805900420b2c16a86650532018c0178e651cce283487b8002805f018c02d80210cca197c3558149005e3e44311817b028900be02d814900aa01640318299141a00bc3e081dd0f9a016c01082cb0532000c7d286230089000e31786331bce09e434283b10f96000a031c02100bb1bcc2aa8fd480b7008402d85570de6465a02dc5570cbe3c0a02cc0210cc6197c7de86f30aaa3efa017c02d1b52195a010c02f0cc600847db402f8cc6008416a8e6b0042198c32f802f210a016431186ab03d61daa017c0590cc6008448d802e80730174013402f8de6016432f86630cca008401782990ed6105401c900d0eb2156494c8f0d0642039a01cc6f30cc6198401686570f821f3442c87110071016601082d50cc63a84840865f0cc6008484a80210cca198c807865f0cc61994010802f053200b432b87c10f9a240c42c8f210ab2426201ccf1f0ab2425a017c2cb05aa0a6481d8e8f1ff600b432b87c10f92471c3c89041059640dc16a8e8f2072016c14c86f3207a1d642ac903f1e261a0c9ca84d703ba163c4a640218596199432f86ab053200e4100802f023e00847fe9045141a1f243c886f3208e412431180450ab207749ca8f148043047c35580390402199432f829900c6008431190ad12061f3c8c28140804300e402c811f005e1aac14c81590f1a01140ee841b0042022a0acc11f00721aac10086650cbe198414c918502b242a48098045070a07f47a94159941a1bcc80a4063823e00e401786ab0402199414c855900c61f3c3e991850f22056431181cb141a06c478741cb823e00e401786ab0402197c14c8f25036301140ee939482b300e435582010cca197c14c8141a036283485540638ab2047c35580390402197c14c806302820ccc8558f29004e0c8402f85650e1a50b41ed41418ab2050485885510c3a15ac2b181591bb23c942f482790b3e0ec496d41599e5218bc319814904f24d0c1d8806529261cea0a0c68510c23ca2031c11f00721aac10086650cbe0a6431187590282018c34288611de207dc0224141a0323fa479382ff141a0c840a487c50fb20c4c1b4411f8d5600e410082cb05aa199432f8299023e410c8088a0d0f821f34481909f214a15647918de70d0a1d64851403985960b54332865f053200e47408e911d4a082c50640458d56172201cc03905960b54355804502823a4c0fe85c905aa0b2c3118e98808b00e416a86650d561f040228e8303fa07fc2e4404585aa197c355864d053200ec0d88a0d04b24cdc1788eb106fa38fc0fe85c9008a15ac2b18b5882830a6435582d50cc61f3493483b10d0e379c0339255238e05040fd858f0b8a2224725403985960b54332865f0cc21aac14c81e9007205640e58ea91d2e3aec32b89ff23fe1f0472687cd24aa156475f41e99cb2395c72a8e5b00ce00ec32b89ff0f8239043e692550ab239720acc2cb05aa199433186ab0532160c10681e903ba104c10d81411d2639f40fb87a502b2397a10dc4190836200c32c805f01d9050634380670f9a471c93492551bce07ec2c792db028215647598ec103ee0ee473141419c96393c0fb83b90281083616582d50cca197c14c8e811d223a941c2820b8f821f343798ea70ab239246f386851d561d6475641e98b0600e416582d50cca193414c81e9097a200c40687cd0efa0e1473e80670d0e379c92a8e470ab23a1a0f4c6ab0a56017c2ba81e905aa199474181ff8c463a2a0f4c52b0d56017c2ba82cb05aa199432f8299070a1f043e691c703fe047c74982ff00ce495444481e883ff0b2c16a86ab0c4617142c78e9903f7019c29141eb883617220f4ce4b1d263a0cb838ea283cb4d842e240ed940e47c202fc56b0d5603b420a865f06fa086c16582d50cca198c32682990ed61b2c815812d20b209642ab85550f823ccc02f90d081db0794076856b0aae0b2c2aa833903d21dac31f80e683d3041c09340ed8d56157c078856b001a03b20f2c6cb05aa198c32f86ab0ad604b43b5841b0b92047e08f8eb08397405c1008e88829f053c65841bba772009a0dac6230079060604892b9030105ce1ef8172815717ec02b857901550606859909d04063ac20adce7b1f8a04fe1008fce825b3af485582012129048e7589085023f080484e40fd82b6383a039c1210d9e01ca023c2011d39005e0238017001a03966c98126802f005c02340cb808e005c0658047094a0c02065c047019650b4091857b06b2136a065c047078600341a3857a808f364c02380370bfe039406580fd0dda25fc30440fd81ca00dc02380cb000e17fc25294410c5243342f940cb8bfe186c25280ca81cb537c01b802701fa02fa065c617078617c44cf864e808f) (ReplayFast.packedGroup 6 0x4b69dc8143021a021c2e1412187fa0fd435d410d82864ee4034810d277201fc38886e11bb904369dc8093021a04840188085277208c437087110ab2144c7f686f51fc104869dc823108c6083c30292e5108206ca025c2d705ba012ca44410d82424ee49ce877f021904860968121025a1484302820f0bd10486090846310824b949dc814300d205ba096c14308c603240908031010a04b4b8c93410bba55ac91f8a132d6904b60a193b9024200c4042817509b201fc09b97190192284c096413782864ee42d88069138d04b601884630192083c09a81c709220e5ca914121a772024a08ccfab03c63d9a086c47906ca0434286871521c611ac36590e308c604647f3835313160b940734119a74226847f086f506a63fb437780e681df18c43868fe681db084c28a84a481bb1ad4209800301b702c414a86ac81631ad404ac003228101e603c8a03004d01e601d86cb042e009c02781050c6203643b48ee6807700ec5318079154e025455e81bb149a009ca3d803108ba00e455985391595025606d8079154e02c4526835d151209ac53b84010129036e55983ef012902c603c8aa7004e52040188403012b00ec531847101b901e65658079157a0fe401d882f14c501e6565802700f24ee45264079804e01e45598457279a21f4416891302d606fa03cc02706da0fa49dc941b149900ee0588aa7007600c40138095157a032452683fd0e2a01e2058c03b0062009c04a8abd0192293422e803915660fd488b872728322b2a01dc09500762af204ac027012a2acc87d803101622a9c0a680db149902c604a8ab321f600c492e81cf04a60dfa04ac48b016200c4a50809506fd02c623680b107da1c7456540b1949a11b424683b1004e0d5c05880ddacf62b2a06dd603154e08441ae8a89221e0d4454c4095825e2b2a01dc027012a2a2424594a1010e293487d8ab306fe1184a3d803b154e0f8c0d78aca812b009c24594a1010e293487d8ab306fe0d7455e947b154e06e4565404f804e013c0df8077150a025451483570242114454593cd2c2a220c54087ff12ca191c541409580ee2a1402781bf08a2100c54593cd11061ffc7c1842b29822a0c54085db14ad01de02781bf151601dc52b8027012a05ac54140c38386489204ac5f7004e4ee409080c30a7228a4a3d82a1150101de01380c9294a36ec0618a8314520fd40bf9418809f013c5428a8b00ee2a0401393b928f6048451480c30261022e4db807b80061ad2027c027091a01ec52b90cd14520d5c090804f151501ee03d8a8101161144013814d024228a40988a8a811743ec541812f151501ee03b802700f60d5c514891d151501de0458a2900ee01ea045c3fd0e2a009c9dc9117034a048203dc121048a2a2a03cc1a5222d019e23a8e3480c70f14523405f83425922023d067008e418200dd48100350176aa188c4801f160c00740178232005a02dc713092d015602b85d6808b06b4264403b8ed2549201cc197004d00be22f841521d20974b6487a727a100b61b18028803b017484c4003805e007400180ba803b00e4355802f0cca198c32f86610532007484a90d3205600ec9a587c10f921f343c8802d1e66155c2ac812d21564344166932520b100b614c802d025a42ac16690590d0e379a016cdd9053215542a790d10a924164166807b1d7a4e5402d90be803b015401780390cc21aac3318665003a00b409f8e7a805b017c02a802f007200b42b586610d56198c3328003003a0a641668fa51f2228344ff87c1215e1f3413c83b31ee6190c022405f805e199402a82990de6017c3e79185141a3c442ac902c80bf01540178039005a158c35586610cc6199400e86f300be156402e902d0796157c0458ee880bf00bc33286ab05323ca47888201141a39443e082cd238e3c64033809500be3ce202ac02f007200b4331891e805b05d40678565001a1c3200ec2990aae155400e82cd00f6153c2aa86f321aa40b47618f351c76052402a90c3005a016eb808190803b0a6400e806300b61bcc82d405b80f2036c340854900b609ec94b83b51e71036e86a8f350e7e09e486b83b3252e3df203cc7cf230a2834379902c80c71bcc84c405f8c5e18cc934926303f5017685682011d85016e340854926663bca01cc6ab005e000c33286630cbe418483b8039059a3a7410090670aaa1bcc83c40398de641e42aa855900bd00be01c8623005d01161d580ec805f198c01c891b0cc2197c332800300721da42b580450cc6016c3108563059a01e47e3829900ba018c85d904b203a42f4191802e80f3155c2aa854f0a0a01bc19e8ff9084649d46c5876680c7198432f86630cca000c01c804500b60b342b58769053201747cc806300ce18bc3198a0d0f821f348e3925524d202540fd83b124c2430202ec7590ab21bbc21182f100ba01e4b83904f0e7e414203ccf2f0e7e3cb202ed01f0e7e408202dc2cd20d6401c82f90310de641b42aa855920c627fc78d404580063eac01c856b0ac618843b486ab0006198c32f862f008a3764091855500b6081c01880db1cc2021405881372a0a06a202dd18b00f1011635586630072017402240398d56000c330805b004e037401c847f0281037602d80270006197c09d846101ba03ba0a0d0e90e220d7c0498611053e0ff4375405b80b6000c3b5847f0aca44dc386865f0cc2)))) (q (q (ReplayFast.packedGroup 6 0x7740eb871900a200dc37b8e0310ee22048768785000a003404187d5018e17ca002c033000a00340ee80c4806702f40248047002e11940038069004e016c078806104ba102ca81803319561b140c784bb013237348b38569001a077400385c903010186002804704e9016e002876b000a00dc05e8047002e001c4b4827529d2062489d4005817a011c00b800700d2009c23f928900b64e747009453000a033407880370126249c235400580b600340ee808300d2009c9ce923f017a012400b8061006600148ba806b02ad018600b96d7010611fc944805b273a380400681dd03ae48fcb99846504d20e741c681b729ce09fc32486e92619016e0348027002e003402d80f1006e03349ce80f500a21bdca74405ba51211fc041801702da011c232939d1c02018411093df073654f40068007238a13b402d81a11ed501869448069004e4e7400680f500a215a438f4051800e3da2024c01700d203840134047802e01a40b1401780d2009c00b85650e19005e03480270aca15a4318800703b63f72006c04700d2009c2b28017000e0034043870d0c621dac86886f5219500360348027001a005c3778126802f005c03480270fc200c49218069002e009c3f0803100921b8438880ee802f005c023c0bd0061005e00b9243006e020c387801700d2009c024804703ce01842ca85970c22117404b847506da014443b4061802e011c030806706b21432033c06900ce009a030c017008e01a401381e700c20d642768067a8e210dc0404061808e00dc00b800700d2009c1b683e90bfe1b3438a81a3049e0184054841b05bd01861b683e9006e17fc38a86cd0346444443b845900d2009c02480830e1e147c23a8051811e1fba023c01700d2009c00380e7008e0144054841b05be093c23f849508920d1c02485970c22025c1b6871507d25142028c0e700920492023c01701da039c0238036800f001c3478069004e15a4025c6b500061ab2023c049068e196c308809710fa20b44898544802f364c0438126800f019c0018069004e001c05686ad0d1218e405880a905aa011c04180610b8e0144025801703a50146041871903ae3dc470080ce808f001c0418069004e01440238067000602b435680b10c721a2403a80610e32075c2e38f750de63dda030c061166d019ea9b8006809701a4013800305aa02b406d4047800e01a401380470ed6012c00180ad237202c44c9404b80d2009c023876b03ce14fc092818a808f012c023800700d2009c00182d5015a1ab405882ba808f011c094405180d2009c05482ea8097049c023c61f020d005e1ba81d4800f1a740348027014e005c023800700960144231806705a2061c03480270fc201f42fd83470b1101f620a83e300d2009c3f0870d0e2221e2033c069004e1f841f1869d08d61b2c2fd805b10f1014600380a7002e011c0288049006e020c034802708ba01f427786b50a66580c286939d09da032443b888121da1e140338d7b0216026a064c069004e38942b7846a80fb001c0538017008e0144024841501a9014601b804b024a0d1c20a841b01ad012e27d84150315001e0238127002e1dac02383e3010601a4013804b0d8a014401b8e0310ee43b400383c30c36032c34c8fa5001a0c840338616800f020c003911c80a3197c034802708d203c402893530441012e3b58069004e15940258feb06a2059a025d2510c29011e03480270dde24ca00bc0170cbe011c025807500f9012e0238069004e012c00b865f1b721a5c1a1856f253501f64c8833e808f01f4034802700960b5c00b86c50002197c064830f284a097c0ab869b0aae1dac0c580470ade144c1a580d1019e1c241038761090a0f4418440d1a0f20c8c81a40478ed61ab405880470d121d8438440c9824e01f60348027002e380431880750ade0d0a025c01700d2009c0648dc702ae012c034807d004d032600b865f014e012c0aa80690d8a009c028803729d203340d3827480a301a4013892505d2228a025ce012b46005e053804b05ae014400b847f0192125422f850d2bce05c2064c069004e380427b847f092a117c28683e9068e13b40f384fa80a301a401386cb0d9a11acb7584f6802f01a4013804b05ae029c3b580c91f6a033c00b805081931dac28682432bce25e2062c76b0189012e02580bd80d205ea025c0bd019211fc24a845f04da012c09a85130115032607280bd85e238043b5925101f1029e14c86b500d202f4733829b1cca19948e986af1cea1bcc0538e72817b0a6435a806905620a947bf866523a61abc7cf86f31f3a029e0a88d70812747144e287a0810f01a40884083829601a6049806901060df406a4069810e01a40cf408780d20d7c3754083846201a4049860880d308c403481dd01c501a60a180690106029c05e80870c5902f605380830276040c21480c08107020c043d601027608c41a980e6810708c40ee814302ea04ec23f80c90106225c21080bd06be0d4c16480e70dde021a064c1dd046204240b2408782424c344a987270b2e184422b836d076e0d6c0d54083821a050c04380c906fe4ee40688083023213bc30680690a1a04dc0a4822f0f7620ac2c68496823304340a1808701921dfc0eb8119082a4ee40714119825a050c08680870232034209bc12d2772050c086808701a2020c1bf80c903c61c640c1840f1f55) (q (ReplayFast.packedGroup 6 0x4a2a00dc1f30015005e0f7800a8027020c00980e300a2466c00b807502b5004e00d80890aaa01d4009401b80ea005c041801b1cf5005e0fa80168027008c03a80670a9e1554009401b9fca080c7e740138ebe091c25c400b808e006c265800b002e0144009800d00de1a4c44295308037006c0588049002e16d40b0837e8037004c00b805106ee031a00bc075002745a4024801700b600d4026837f00ce004c2aa816100f2011c00d4013806a497400b806700260814023946f2a7601bcaa64017806a013403e80912a6e005c3af80230a064b6c03640178aaa005a03cc5170d1601ec358406da3c2020c08a4035806a0136044800b0186132c4a44035815e01342098173009a02bc06e80350826081401e935b0d6d013601a837f015e01f402d9317009a04041ef803c809b1d7c2aa8160806b02bc01a855507be1d7a01ac0af0066005e00b8114806702c405b875e80130024073401980961a340ad401780a201b2004c0170106013420d84110066002400c8067013656b404992db011e026431d855100a200d426340098d6a35ac148828f0c5e00249418040809b005c03a916880374c5c01e4017802e00cc0734017802e006c208939d12da082407e82068037026c028801700324b6c02384c0802f020400d9627002d006e04d80470161006600c80470d6a106c04480d10bca177406780b1016e014493b801b014e0c1200dc0890032011c35a841b00a238a4025967f0162012498d80f3268608fa00cc0470032006c00584cb0169006e028850b262d006600c80890036046c0268096803703cc024801b082e106c00c931d00a2032403c8a3e81931a9437091f1204a0ac475b401981e6006406580c90036022400b841100a2106c20b93df00924a1c1f1803b0bf602640b4939b0e4a29bca198a708033006c20d841700320572077c7150b31006600d84110836022400b92870031032e04480170b5a026a00dc0cb0036016c07780c28037022410482070382032c0c28215008e5abc00d80a281970224103820900a21b8402391a10196005a077c0510112082410381c1030a0854023801bad5e006c00b404d809a02040038f8481db28e452440e988ba2852070d15501c1039e04080ba81c3019c8d0804d0a8214f49b285e90c6603840af80890b010396028803081c301340af88752d85035e02888a481ab014494b91a1026501b6287931680cb01b496b401d8de60072010c021001a048c3798064816f1a2402540a59cde3f441128fb881473ad485c82252119019684f8065210d02867e780a103e2080c75040a19d7208048484021a11a008475a4035800210fc9ab9133083600d4197409f94b22a548be8a9a801b01d471494ad001a027c7e882251cdd027e04f854f1ba602dc3d3806f1b320c6a04fd4ad0079007e00f91be813b01d4050406986a229b2032c2011d6500ce20d80128017002c04f80af0146009602884c28017029404f80af013a022402480d5001600940348d990b5a0814028854f059200cc211806501c101a6044800b00d203a413940698112028c1028997042a16a42a780e0804b022420d80bb26ae081400dc0692315002e072857d0b4e002c0fc80ed09ba006c06b871b28e24f7200dc08903f20a2a005c0e50b4e15fc02480c5014602740f7855501da01442ab80250112002c3b38c6f003503960fc809d011203940c28e0a81cb02242a7821501c302dc7ed401b887a567400d94e103310356052809f015e02d6044803c814b027c00180af01121ab4346907f013e02bc00186ad0d1a02c43448089019e07bc16682d505a60a64821906320223d4484f90a30b4643dc33e409f814a0354044806f013e1ad401e40a58112004c05a803f040a029407085ad01fe038e346804a81c3029435a8013014a02240c640b58092011c05a40d787461b8206ac0d7009203540098fa881af1444044804901aa010c84d850b21f21d0c85040d5808601bc27c80b481a3012c05884ce819f012c0588ac0819716b414540058a12001200dc01b000902de05b800481930e5400240c7836a0012062c3570009030e9f48004817b0cac00240ad83920012054c91f0009029e1e580048137445c00240999406001204bd3c30009024e92c8004812348d4002408fa34e0012044c5bb0009021e2dc8004810716fc00240818ed2001203ec625000901d6311800480d3188400240678c3a0012030c6030009016e300800480a3158c00240498ad60012023c567000900de3658c2e806715544af4027800a500c00d802712b6001423482e50c0612241138cdf11c5009e00284692811005e28d8090801b246c0024007a77200160038005001a077406a4007800e12140028017001a0774034802701e200cc0f3877f112e5bf4073808903a24f7c22080370e72541489783af018615641e34037800a1c4400681dd010648a42e18f79069a060c2964033800e001400681dd0ed6129437087110b86431a003c005001a0774003841f022d001e00b847f226e00340ee800501aa001400681dd084211fc019801708c2020c0348027041e03c43f096fd22ca07444e39175028e26640738873002e00340ee800700d2009c01b89930c92373405681530b923c5a01bc55511a100ce0028017001a07740418069004e1c640eb803301e2225cb7e93df0e220cc2019c083001a) (ReplayFast.packedGroup 6 0x6545cf863f0106394a00dc1db013a3f92006c1dd007e014404281db003a00ac006807300ba076c37784890122022c0128e708027005400d848901ca011c00981db01163f4200dc01b009e2b7200dc00900b9005600d804700a2005404081db003b00cc7f2401580aa085c02280631dc201ac03d80148037011c0288055003a00c403d801a803b007402a957900f6350a00ec07d001200c4042801d03b639c200ec07d006a0024018808501c602dc025935d1ae239cc0108075003900d6230804d0082012c6b8931b006a0b4435a40418082155c044407d8012118410b806f013e026402680a104be025403e40a18012085c04f8461062a0c440069216809b461c0264099825600d2035c031010a01d476b809f1cdd017602a80988033006405d404980d60172007c6cb03990006007800080470124011401f8092007a02ec04900b9027e0248c608137043c000409983be000204bc04901f502160428000812b012427f4093914e0002046c0490325022671e800081070124a9c407bac6a000203bc049242101be02480b880d3044c00040638092041202bc365000101561b38000809f0d4c00040118022000201fc0010092021405c803b9cf600e603a8e6e805b01d47e3402b801a01d47e9400180920004040802b005a134c125805101361ce40df8007234a00e4a1c834b0cd60124028803b0d960024018803f0d4a023403d8082807f01240378a3e80730124028803b0d960004040802b01361ce485f804700b500b6024805100020024018809b00561c9c003808100ee4d0c318810501ee3b9c01c813880570124000809b0e4e001c0408051001200c40158077268618c40248051020a00eca218ee710fa00fc06c878107ea50fc527402b813200060248051007600042fd86cb157e1c4c3a7887d10fe20b441280470092014401d85fb0d960152013c04700ad0006024806900a200ac0188403007611447d6835d1102220c02787850ffe000455a9569148e0014a608a5c80030124028803b1f5a22043c2835d009e1b2c000835106c600ac018848d005a55a40138a43000a018a013c049277e443c0138a3e805b012401693bf14f101a60248051005600c401d88051f5900ae024808921f600ac11e8bb08057012404480950a6e06fc024808921f60144015887d105a00ec049844f156a244c05580df154205a41b1806914e1025602480890a6e06fc396925d033a0fbc028803b1f5a0d740978877009e0d443f283bf10660dac04a890f153502560248aa88127012404490fb091a0314028803b148e497429b819d037e3eb404b872d10ee0ab452240898092024c24680c5013e0254024848d018a027c028803b148a022422588e50ff1027e024805100760d7402785fd01263eb444187ff06c6066c1a8809f01420acc4bf8aa1277e29ba050c04906a229644bf8a90813f012404f852504d629b204fc04914e2453454940978092024c24680c5012b0d441ae8a4306c6013c8a68a3e805308f401440938092014424680c5019a00ec0498097013e012424680c5147a43ec04a40938092014424680c5020a024c232962525aa02841b7840d2b86483c08e40a180920284238848d018a025652383ef012902860248051019a00ec04fc44f0bfa574cb5c40938092014424680c5020a033401d8093013e11c4050849b06a20fbc1fc8aa1277e2a42050c049013e11c424680c5148a0fe404a409f8092033424680c5012e012424680c500a200ec04a83f9124e291204ac04908a2014401d848f12ea1fe2049c049091a031406680950126025e0248051019a00ec23786cb29d20e8451e409580921234062847101270d8c0248051007628fc4988a6e81230b9414183368113012451e86bd148901be0378a788107012400484fd009200248f886e1032a3d6a03ec0c7022901ee204811e80df1174098406980260ef2033c0131299006e00480148033006c00c40658092002406240638092027a022c049043203b401d402580920092021d60306fa03bc37080811fe90056024803b015a2f242ff845d1a864f2c4408785043a03347108cb12c2a342ca1a81690026010c1de8c730d4a3f4423280132b720054aa48d3f08760112021cd430e26004c0ed8fd101d63f5a01fc04900c500b602482c715360d4455f4029837a012401680690051009616280b280330124495400f810a076c0f6800f0e99005e62b81fa8017002c00b8049004a00647b781dd017200fc02182c903ba02e414c81150aaa01bc4478fe51f4a3e447f886771dc100fe0ee80170092009400c8065007e13fc08a406580ce3dba00bc04900323dbc00b800b03ba02e416a80668017006400580e4802f006400b80e50032012400b80b905aa000c169803f09fe5bc4032802501763ed47e28fcf1f4a3c2c7c8970701b60d7c50e40679f6a07847a6404380360b3c05c40258032010c012401980f6004c03e806700323f92033c07b00ce004c34e8083014235d40f24083844a02a203ec0e101ca0dc47b7407b80f6028c85c807d1d6a080c06a90a480fb035c133407b80fa0124067837f00f602c4864407d81c6429203dc5911ef500f6024801f06fe058401e8049012a02e201ec05b0079018e069806280f305e40be8ad680db05a405e405b80261712016c299005901369d38314806b118446a4023ab7e))) (q (ReplayFast.packedGroup 4 0x140058b6f00da000c38980372b0a21f44168c2f004e162a002c00300a200040608055182e30bc0bc802707c10006000823d012500060288055001a002c00281dd17962f2436587132b0a21f43d6881b0f02015c5c1800f0026014c1518bbb07ea011c000401397961c4c5e486cb2b0a21f4416858b027a021c7ab87a71ea9003e02b8b83032a02348a6805c801b003c24188432aaa071400686e10f4e119400982a30051004e00281dd011a286a006c843000a07740098465002a102c006401586de56ec1444013800a002c0778ff500ea3f5a007c013000a447c0ee925d12aa01dc8d7807103b2122c04b800f02ee1b82007c00f08ca0974819400f80160774007401383ba49744aa848b008e022c02d84c30149003e077841f0a0e3ec2006c0030052026a005c05500f655e40288d428007011c006806501ca0034032822b010a006c07180510006163c00580391b7a019c01e400b8016007c73d40038036014435a8299000600342608013002a003c219808a802b021444a8017034211d402f80692b55004e0718fcf01c600b2007c04b0d1e003c03a8f98801f012c347904100961a3c071806500c2002c0248058801b011c009801504560214006801b0d6a02dc02580510d1e003c00c8e7a801f02140ee802b00e600bc0218953001e) (q (ReplayFast.packedGroup 2 0x40038003000a030400581dd004600341f1801b009604acb3f83ab2af22daa006c003000a030400581dd00de00040068b6b0e26105400d80eb1f6100360018005018201fc074400b80060774011800501820df41fe80790e2e1b847ab8f4f1b4e076c7ad400580022064047400180aa000c00080510182) (ReplayFast.packedGroup 1 0x2004400140018006000405f400380a20004002800300aa30bc57c806500f62dba002c00100120392000c0470002021401d4001808e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36354 : (runProg 6 (evenMask 217) (s36354,get4 s36354 0) p36354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7495,(R u1 Z3 1)⟩,⟨(R Z612 u80 80),Z4567,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1431 60),Z5216,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2357 109),Z6438,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z146,Z3878,(R Z7740 u64 64),Z146⟩,⟨Z967,Z4800,Z967,Z967⟩,⟨(R u93 Z1590 93),(R Z5398 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z6797,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z295,Z4133,Z295,Z295⟩,⟨(R u24 Z1111 24),Z4931,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1852,Z5588,Z1852,Z1852⟩,⟨(R u113 Z2928 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,Z4319,Z483,Z483⟩,⟨Z1322,Z5076,Z1322,Z1322⟩,⟨(R Z2133 u106 106),Z6062,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3333,(R (R Z7400 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7550 u44 44),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),Z4676,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1463 u124 124),Z5242,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u104 Z2475 104),Z6586,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z178,Z3994,(R Z7779 u44 44),Z178⟩,⟨Z993,Z4826,Z993,Z993⟩,⟨Z1659,Z5438,Z1659,Z1659⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6847 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z328,(R Z4162 u106 106),Z328,Z328⟩,⟨(R u24 Z1154 24),(R Z4959 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5633 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7136 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z518,Z4351,Z518,Z518⟩,⟨Z1350,Z5103,Z1350,Z1350⟩,⟨Z2223,Z6154,Z2223,Z2223⟩,⟨Z3385,(R (R Z7420 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R Z7596 u64 64),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4753,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6731,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4028,(R Z7828 u44 44),(R u1 Z207 1)⟩,⟨Z1009,Z4853,Z1009,Z1009⟩,⟨(R Z1759 u106 106),(R Z5474 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2720 113),Z6879,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,Z4206,Z347,Z347⟩,⟨(R u24 Z1202 24),Z4985,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1963 104),Z5712,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u60 Z3061 60),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z547,Z4427,Z547,Z547⟩,⟨Z1384,(R Z5131 u106 106),Z1384,Z1384⟩,⟨(R (R Z2289 u106 106) u124 124),Z6278,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3488,(R (R Z7450 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7696 u64 64),(R u1 Z101 1)⟩,⟨Z922,Z4774,Z922,Z922⟩,⟨(R u93 Z1528 93),Z5334,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),Z6774,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z4080,Z276,Z276⟩,⟨Z1042,Z4909,Z1042,Z1042⟩,⟨Z1815,Z5527,Z1815,Z1815⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1218 24),(R Z5037 u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5958,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7294 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z568,Z4496,Z568,Z568⟩,⟨Z1412,Z5193,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3569,(R (R Z7476 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7516,(R u65 Z19 65)⟩,⟨(R Z617 u80 80),(R Z4594 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1440,Z5224,Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z6510,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z161,Z3954,(R Z7751 u44 44),Z161⟩,⟨Z972,Z4804,Z972,Z972⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5420,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2602 113),Z6803,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z299,Z4138,Z299,Z299⟩,⟨Z1128,Z4940,Z1128,Z1128⟩,⟨(R u104 Z1856 104),Z5598,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2942 u125 125),(R (R Z7080 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z496,Z4327,Z496,Z496⟩,⟨Z1330,Z5082,Z1330,Z1330⟩,⟨(R Z2159 u44 44),Z6082,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3341,(R (R Z7405 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7558,(R u1 Z36 1)⟩,⟨Z722,Z4736,Z722,Z722⟩,⟨(R u29 Z1471 29),Z5252,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2497 49),(R Z6646 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z184,Z4006,Z7788,Z184⟩,⟨Z997,(R Z4831 u106 106),Z997,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2648 60),Z6853,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z332,Z4167,Z332,Z332⟩,⟨Z1167,Z4967,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5656 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z3003 60),(R Z7144 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z525,Z4374,Z525,Z525⟩,⟨Z1356,(R Z5108 u106 106),Z1356,Z1356⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨Z3432,(R (R Z7435 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7604 u64 64),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4757,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5314,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6739,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4051,(R (R Z7832 u44 44) u64 64),(R u65 Z232 65)⟩,⟨Z1023,Z4863,Z1023,Z1023⟩,⟨(R Z1763 u106 106),Z5494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2746 56),(R (R Z6902 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4212,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1206 24),(R Z4995 u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1969,(R Z5732 u106 106),Z1969,Z1969⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7199 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z554,Z4436,Z554,Z554⟩,⟨Z1390,Z5139,Z1390,Z1390⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6309 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3495,(R (R Z7455 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R Z7712 u44 44),(R u65 Z115 65)⟩,⟨Z927,Z4779,Z927,Z927⟩,⟨(R u93 Z1534 93),Z5346,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,(R Z4094 u106 106),Z283,Z283⟩,⟨(R u93 Z1077 93),(R Z4914 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5536,Z1828,Z1828⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7033 u64 64),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z459,Z4264,Z459,Z459⟩,⟨(R u24 Z1222 24),Z5059,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5990,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u127 Z3300 127),(R (R Z7301 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4517,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u60 Z1417 60),Z5198,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6374 u44 44),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3575,(R (R Z7481 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7532 u44 44),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4602,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,Z5229,Z1445,Z1445⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6546,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z165,Z3978,(R Z7758 u64 64),Z165⟩,⟨Z984,Z4813,Z984,Z984⟩,⟨Z1639,Z5425,Z1639,Z1639⟩,⟨(R u113 Z2612 113),Z6809,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z305,Z4143,Z305,Z305⟩,⟨(R Z1142 u88 88),(R Z4945 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z5603,Z1860,Z1860⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7094 u64 64),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z506,Z4334,Z506,Z506⟩,⟨Z1337,Z5090,Z1337,Z1337⟩,⟨Z2209,(R (R Z6110 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3357,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R Z7581 u44 44),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4740,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5261 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),Z6658,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z4011,(R Z7796 u64 64),Z188⟩,⟨(R u24 Z1001 24),Z4839,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5455,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2677 u120 120),(R Z6864 u44 44),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4190,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1192,(R Z4972 u106 106),Z1192,Z1192⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨(R u127 Z3037 127),Z7164,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z536,Z4384,Z536,Z536⟩,⟨Z1360,Z5117,Z1360,Z1360⟩,⟨(R Z2237 u111 111),Z6214,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3452,(R (R Z7441 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R Z7616 u44 44),Z87⟩,⟨Z894,Z4762,Z894,Z894⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5321,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2526 49),(R Z6747 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z261,Z4064,(R Z7845 u64 64),Z261⟩,⟨Z1030,(R Z4883 u106 106),Z1030,Z1030⟩,⟨(R Z1787 u39 39),(R Z5514 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u62 Z2754 62),(R (R Z6935 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u104 Z383 104),Z4219,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5006,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5756,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7258 u44 44),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,Z4446,Z558,Z558⟩,⟨Z1402,(R Z5150 u106 106),Z1402,Z1402⟩,⟨(R u45 Z2301 45),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3501,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R Z7716 u44 44),(R u65 Z125 65)⟩,⟨Z933,Z4787,Z933,Z933⟩,⟨(R u29 Z1556 29),Z5358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z287,Z4104,Z287,Z287⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨(R (R Z1844 u40 40) u44 44),Z5546,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u56 Z2841 56),Z7059,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z466,Z4277,Z466,Z466⟩,⟨(R u93 Z1286 93),Z5063,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2071 104),Z6010,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3319,(R Z7346 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z594,(R Z4527 u106 106),Z594,Z594⟩,⟨Z1421,Z5203,Z1421,Z1421⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6390,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3591,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,Z7537,(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R Z4651 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1453,Z5237,Z1453,Z1453⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z6562,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z173,Z3986,(R Z7765 u64 64),Z173⟩,⟨Z989,Z4817,Z989,Z989⟩,⟨(R Z1655 u80 80),Z5433,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),(R Z6817 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z4148,Z321,Z321⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨Z1864,(R Z5618 u106 106),Z1864,Z1864⟩,⟨(R u62 Z2965 62),(R Z7106 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4344 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1345,(R Z5095 u106 106),Z1345,Z1345⟩,⟨(R Z2213 u44 44),Z6134,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7590 u44 44),(R u1 Z44 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4745,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1487 93),(R Z5270 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),Z6678,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,(R Z4023 u106 106),(R (R Z7822 u44 44) u64 64),Z192⟩,⟨Z1005,Z4844,Z1005,Z1005⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4196,Z343,Z343⟩,⟨(R Z1197 u88 88),Z4980,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1948 u40 40),Z5693,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3044 127),(R Z7172 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z543,Z4404,Z543,Z543⟩,⟨Z1380,Z5122,Z1380,Z1380⟩,⟨Z2273,Z6238,Z2273,Z2273⟩,⟨Z3460,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7626 u64 64),(R u1 Z91 1)⟩,⟨Z907,Z4770,Z907,Z907⟩,⟨(R u29 Z1508 29),Z5329,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z6755,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z4070,(R Z7852 u64 64),Z267⟩,⟨(R Z1037 u88 88),Z4905,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1796 103),Z5522,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6940 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5022 u106 106),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5797 u106 106),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u127 Z3242 127),(R Z7276 u44 44),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z562,Z4472,Z562,Z562⟩,⟨Z1408,Z5159,Z1408,Z1408⟩,⟨(R u45 Z2308 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3547,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R Z7729 u64 64),(R u65 Z129 65)⟩,⟨Z957,(R Z4792 u106 106),Z957,Z957⟩,⟨(R u93 Z1580 93),Z5368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z4126,Z291,Z291⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨Z1848,(R Z5566 u106 106),Z1848,Z1848⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z475,Z4296,Z475,Z475⟩,⟨(R u93 Z1299 93),Z5068,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3325,(R Z7380 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z605,Z4555,Z605,Z605⟩,⟨(R u60 Z1426 60),Z5211,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2336 45),(R Z6422 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3615,Z7490,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z7498,(R u1 Z4 1)⟩,⟨(R Z613 u80 80),Z4568,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1432 60),Z5217,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2359 109),(R Z6446 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z158,Z3879,(R Z7748 u44 44),Z158⟩,⟨Z968,Z4801,Z968,Z968⟩,⟨(R u93 Z1591 93),Z5403,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),(R Z6799 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z296,Z4134,Z296,Z296⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨Z1853,Z5589,Z1853,Z1853⟩,⟨(R u113 Z2933 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z486,Z4322,Z486,Z486⟩,⟨Z1323,Z5077,Z1323,Z1323⟩,⟨Z2156,Z6066,Z2156,Z2156⟩,⟨Z3335,(R (R Z7401 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R (R Z7551 u44 44) u64 64),(R u65 Z32 65)⟩,⟨(R Z719 u80 80),Z4733,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1464 u124 124),Z5247,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u104 Z2478 104),Z6590,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z181,Z3996,(R Z7780 u44 44),Z181⟩,⟨(R u24 Z994 24),Z4827,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6849 u44 44),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z329,(R Z4163 u106 106),Z329,Z329⟩,⟨(R u24 Z1155 24),Z4960,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1905 109),Z5638,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7138 u44 44),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z519,Z4352,Z519,Z519⟩,⟨Z1352,Z5104,Z1352,Z1352⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨Z3395,(R (R Z7421 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R Z7598 u44 44),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4754,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5293 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z6732,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4031,(R (R Z7829 u44 44) u64 64),(R u65 Z221 65)⟩,⟨Z1017,Z4854,Z1017,Z1017⟩,⟨(R Z1760 u106 106),Z5475,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2731 u125 125),(R Z6880 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z353,Z4207,Z353,Z353⟩,⟨(R u24 Z1203 24),Z4986,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z1964 104),(R Z5718 u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u60 Z3067 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z548,Z4429,Z548,Z548⟩,⟨Z1385,Z5132,Z1385,Z1385⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6294 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3489,(R (R Z7451 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3852,(R Z7698 u44 44),(R u1 Z102 1)⟩,⟨Z923,Z4775,Z923,Z923⟩,⟨(R u93 Z1529 93),Z5335,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),Z6775,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z4083,Z277,Z277⟩,⟨(R u29 Z1044 29),Z4910,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5532,Z1818,Z1818⟩,⟨Z2787,Z6956,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5042,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5970 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7297 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z573,Z4513,Z573,Z573⟩,⟨Z1413,Z5194,Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3570,(R (R Z7477 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7521 u64 64),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4595 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5225,Z1441,Z1441⟩,⟨(R u45 Z2386 45),Z6533,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z162,Z3973,(R Z7752 u44 44),Z162⟩,⟨Z979,(R Z4806 u106 106),Z979,Z979⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5421,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2603 113),(R Z6805 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z4139,Z300,Z300⟩,⟨Z1131,Z4941,Z1131,Z1131⟩,⟨(R u104 Z1857 104),Z5599,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2946,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z497,Z4331,Z497,Z497⟩,⟨Z1333,Z5083,Z1333,Z1333⟩,⟨(R Z2160 u44 44),Z6086,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3351,(R (R Z7406 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7560 u64 64),(R u1 Z37 1)⟩,⟨Z724,Z4737,Z724,Z724⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2498 49),(R (R Z6649 u44 44) u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z185,Z4007,(R Z7790 u64 64),Z185⟩,⟨Z998,Z4832,Z998,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2670,Z6854,Z2670,Z2670⟩⟩,⟨⟨(R u103 Z333 103),Z4168,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1186,Z4968,Z1186,Z1186⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨(R u60 Z3008 60),(R Z7154 u44 44),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z529,Z4378,Z529,Z529⟩,⟨Z1357,Z5109,Z1357,Z1357⟩,⟨Z2231,Z6194,Z2231,Z2231⟩,⟨Z3433,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7613 u44 44),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4758,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5316,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R Z6741 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z4052,(R Z7836 u64 64),Z244⟩,⟨Z1024,(R Z4869 u106 106),Z1024,Z1024⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z6917 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u24 Z365 24),Z4215,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1207 24),Z4997,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1970,(R Z5733 u106 106),Z1970,Z1970⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z555,(R Z4442 u106 106),Z555,Z555⟩,⟨Z1394,(R Z5141 u106 106),Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3496,(R (R Z7458 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R Z7713 u44 44),(R u65 Z116 65)⟩,⟨Z930,Z4784,Z930,Z930⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z284,(R Z4095 u106 106),Z284,Z284⟩,⟨(R u93 Z1082 93),Z4915,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u127 Z2831 127),(R (R Z7038 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z460,Z4265,Z460,Z460⟩,⟨Z1254,Z5060,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5994,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7304 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4519,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1418,Z5199,Z1418,Z1418⟩,⟨Z2329,Z6378,Z2329,Z2329⟩,⟨Z3579,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7534,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4603,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6550,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z166,Z3979,Z7760,Z166⟩,⟨Z985,Z4814,Z985,Z985⟩,⟨Z1645,Z5426,Z1645,Z1645⟩,⟨(R u113 Z2613 113),(R Z6811 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z4144,Z308,Z308⟩,⟨(R Z1143 u88 88),Z4947,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1861 104),(R Z5610 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7097,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4336,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1341,Z5091,Z1341,Z1341⟩,⟨(R Z2210 u44 44),Z6114,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3359,(R (R Z7412 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,Z7582,(R u1 Z41 1)⟩,⟨(R Z748 u16 16),Z4741,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),Z5262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z6662,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z4012,(R Z7818 u44 44),Z189⟩,⟨(R u24 Z1002 24),Z4840,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1723,(R Z5457 u106 106),Z1723,Z1723⟩,⟨(R Z2678 u124 124),(R Z6865 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z340,Z4192,Z340,Z340⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨(R Z1945 u40 40),Z5674,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z3038 127),(R Z7166 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z539,Z4388,Z539,Z539⟩,⟨Z1368,Z5118,Z1368,Z1368⟩,⟨(R Z2238 u111 111),Z6218,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3454,(R (R Z7442 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R (R Z7617 u44 44) u64 64),Z88⟩,⟨Z904,Z4763,Z904,Z904⟩,⟨(R u29 Z1505 29),Z5322,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z262,Z4065,(R Z7847 u64 64),Z262⟩,⟨Z1031,(R Z4884 u106 106),Z1031,Z1031⟩,⟨(R Z1788 u39 39),Z5515,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2770,(R (R Z6936 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u104 Z386 104),Z4220,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5007,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5769 u106 106),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7260,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z559,Z4450,Z559,Z559⟩,⟨Z1404,Z5151,Z1404,Z1404⟩,⟨(R u45 Z2302 45),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3505,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7722 u64 64),(R u65 Z126 65)⟩,⟨Z934,Z4788,Z934,Z934⟩,⟨(R u29 Z1564 29),Z5364,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,(R (R Z6788 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z288,Z4122,Z288,Z288⟩,⟨(R u24 Z1096 24),Z4923,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1845 104),(R Z5552 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7067 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z470,Z4278,Z470,Z470⟩,⟨(R u93 Z1287 93),Z5064,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2074 104),Z6014,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3320,(R Z7369 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z599,Z4531,Z599,Z599⟩,⟨(R u60 Z1422 60),Z5208,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),Z6406,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3596,(R (R Z7486 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7538 u64 64),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R Z4654 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1456,Z5238,Z1456,Z1456⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z6574 u44 44),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z174,Z3988,(R Z7776 u44 44),Z174⟩,⟨(R u24 Z990 24),(R Z4819 u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5434,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6833,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4151,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1147 u88 88),Z4955,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1868,Z5619,Z1868,Z1868⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7121 u44 44),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4345,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨(R Z2214 u44 44),(R Z6142 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3378,(R (R Z7417 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7592,(R u1 Z45 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4746,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1489 93),Z5272,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z6698 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,(R Z4024 u106 106),(R Z7823 u44 44),Z193⟩,⟨(R u24 Z1006 24),Z4849,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1736,(R Z5466 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2708 113),Z6875,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4200,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1198 u88 88),Z4981,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1950 u40 40),Z5708,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z3049 u124 124),(R (R Z7189 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z544,Z4422,Z544,Z544⟩,⟨Z1381,Z5127,Z1381,Z1381⟩,⟨Z2275,Z6254,Z2275,Z2275⟩,⟨Z3462,(R (R Z7447 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R Z7629 u64 64),(R u1 Z92 1)⟩,⟨Z908,Z4771,Z908,Z908⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5330,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2531 49),Z6759,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z4072,Z268,Z268⟩,⟨(R Z1038 u88 88),Z4906,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1800,Z5523,Z1800,Z1800⟩,⟨(R Z2783 u120 120),(R (R Z6941 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4235,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1215 24),Z5023,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2016 103),Z5802,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3244 127),Z7280,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z563,Z4477,Z563,Z563⟩,⟨Z1409,Z5160,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6334 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3563,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7731 u64 64),(R u65 Z130 65)⟩,⟨Z958,Z4793,Z958,Z958⟩,⟨(R u93 Z1581 93),Z5376,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z4128,Z292,Z292⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨(R u104 Z1849 104),(R Z5567 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2907 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z477,Z4314,Z477,Z477⟩,⟨Z1304,Z5073,Z1304,Z1304⟩,⟨(R u45 Z2095 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3327,(R (R Z7382 u44 44) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z606,Z4556,Z606,Z606⟩,⟨(R u60 Z1428 60),Z5212,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6426,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3616,Z7491,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7500 u64 64),(R u1 Z8 1)⟩,⟨(R Z614 u80 80),Z4569,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1433 60),Z5222,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2364 109),Z6494,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z159,Z3881,(R Z7749 u44 44),Z159⟩,⟨Z969,Z4802,Z969,Z969⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5418,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2590 49),Z6800,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z297,Z4135,Z297,Z297⟩,⟨Z1120,Z4937,Z1120,Z1120⟩,⟨Z1854,Z5592,Z1854,Z1854⟩,⟨(R u113 Z2934 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,Z4325,Z488,Z488⟩,⟨Z1327,Z5078,Z1327,Z1327⟩,⟨(R Z2157 u44 44),(R Z6074 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3337,(R (R Z7402 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7554,(R u65 Z34 65)⟩,⟨(R Z720 u80 80),Z4734,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),Z5249,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6630 u44 44),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z182,Z3999,(R (R Z7781 u44 44) u64 64),Z182⟩,⟨(R u24 Z995 24),Z4828,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6851,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4164 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1158 24),Z4961,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),Z5653,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7140,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z522,Z4369,Z522,Z522⟩,⟨Z1354,Z5105,Z1354,Z1354⟩,⟨Z2225,(R (R Z6174 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3417,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7600,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4755,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),Z5298,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4032,(R Z7830 u44 44),(R u65 Z226 65)⟩,⟨Z1018,(R Z4861 u106 106),Z1018,Z1018⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨Z2734,(R Z6882 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z354,Z4208,Z354,Z354⟩,⟨(R u24 Z1204 24),Z4991,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z1965 104),Z5719,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z550,Z4432,Z550,Z550⟩,⟨Z1388,Z5133,Z1388,Z1388⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6298 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3491,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,Z7702,(R u1 Z103 1)⟩,⟨Z924,(R Z4777 u106 106),Z924,Z924⟩,⟨(R u93 Z1531 93),Z5343,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z4084,Z281,Z281⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5533,Z1821,Z1821⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7021 u44 44) u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4260,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5057,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5974,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7298 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z579,Z4515,Z579,Z579⟩,⟨Z1414,Z5195,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3572,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7527,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4596 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5226,Z1442,Z1442⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z163,Z3975,(R (R Z7753 u44 44) u64 64),Z163⟩,⟨Z980,Z4807,Z980,Z980⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R u113 Z2604 113),Z6807,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z302,Z4140,Z302,Z302⟩,⟨Z1139,Z4942,Z1139,Z1139⟩,⟨Z1858,(R Z5601 u106 106),Z1858,Z1858⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7085,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z499,Z4332,Z499,Z499⟩,⟨Z1335,Z5088,Z1335,Z1335⟩,⟨(R Z2162 u44 44),Z6090,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3352,(R (R Z7408 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7563 u64 64),(R u1 Z38 1)⟩,⟨(R Z745 u16 16),Z4738,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1475 29),Z5258,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),(R (R Z6650 u44 44) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z4008,(R Z7793 u64 64),Z186⟩,⟨Z999,Z4833,Z999,Z999⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5449,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6855 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z334,Z4171,Z334,Z334⟩,⟨Z1187,Z4969,Z1187,Z1187⟩,⟨Z1930,Z5658,Z1930,Z1930⟩,⟨(R u60 Z3009 60),(R Z7155 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z530,Z4380,Z530,Z530⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨Z3434,(R (R Z7438 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7614 u44 44),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4759,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5317,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z6745,Z2522,Z2522⟩⟩,⟨⟨Z247,Z4055,(R Z7841 u64 64),Z247⟩,⟨Z1025,Z4870,Z1025,Z1025⟩,⟨Z1774,Z5510,Z1774,Z1774⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4216,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5003,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z556,(R Z4443 u106 106),Z556,Z556⟩,⟨Z1395,Z5142,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3498,(R (R Z7459 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R Z7714 u44 44),(R u65 Z117 65)⟩,⟨Z931,Z4785,Z931,Z931⟩,⟨(R u29 Z1554 29),Z5354,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z4101,Z285,Z285⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5544 u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u103 Z2832 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z462,Z4272,Z462,Z462⟩,⟨(R u29 Z1255 29),Z5061,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2067 104),(R Z6002 u44 44),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3317,(R (R Z7305 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4525 u106 106),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1419,(R Z5201 u106 106),Z1419,Z1419⟩,⟨(R u45 Z2330 45),Z6382,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3582,(R (R Z7483 u16 16) u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7535,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4604,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,Z5235,Z1450,Z1450⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6554,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z167,Z3980,(R Z7762 u64 64),Z167⟩,⟨Z986,Z4815,Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),Z5431,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z314,Z4146,Z314,Z314⟩,⟨(R Z1144 u88 88),Z4952,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1862 104),Z5611,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7098,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4342 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1343,Z5092,Z1343,Z1343⟩,⟨(R Z2211 u44 44),Z6118,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3372,(R (R Z7413 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z7587 u64 64),(R u1 Z42 1)⟩,⟨Z750,Z4742,Z750,Z750⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),Z6666,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z4015,(R Z7820 u44 44),Z190⟩,⟨Z1003,(R Z4842 u106 106),Z1003,Z1003⟩,⟨Z1725,Z5458,Z1725,Z1725⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6868 u44 44) u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4194,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1195 u88 88),Z4974,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1946 u40 40),Z5675,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3042 127),(R Z7169 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z541,Z4399,Z541,Z541⟩,⟨Z1369,(R Z5120 u106 106),Z1369,Z1369⟩,⟨(R Z2240 u111 111),Z6222,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3456,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R Z7622 u64 64),(R u1 Z89 1)⟩,⟨Z905,Z4768,Z905,Z905⟩,⟨(R u29 Z1506 29),Z5327,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z6750,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z4066,(R Z7850 u64 64),Z263⟩,⟨Z1035,Z4889,Z1035,Z1035⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨Z2779,(R (R Z6937 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u104 Z392 104),(R Z4226 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1212 24),(R Z5014 u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5774,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7273 u44 44),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,Z4451,Z560,Z560⟩,⟨Z1406,Z5152,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3506,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z7724,(R u65 Z127 65)⟩,⟨Z936,Z4789,Z936,Z936⟩,⟨(R u29 Z1565 29),(R Z5366 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R (R Z6789 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z289,Z4123,Z289,Z289⟩,⟨(R u24 Z1098 24),Z4924,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1846,Z5553,Z1846,Z1846⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7068 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z471,Z4280,Z471,Z471⟩,⟨(R u93 Z1292 93),(R Z5066 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z6026 u64 64),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3321,(R Z7378 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z600,Z4535,Z600,Z600⟩,⟨(R u60 Z1423 60),Z5209,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3613,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7547 u44 44),(R u65 Z29 65)⟩,⟨(R Z695 u16 16),(R Z4655 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1461 u124 124),(R Z5240 u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u104 Z2472 104),Z6578,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z175,Z3990,(R Z7777 u44 44),Z175⟩,⟨Z991,Z4820,Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5436 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2628,(R Z6838 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z4152,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1148,Z4956,Z1148,Z1148⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7127 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4347,Z512,Z512⟩,⟨Z1348,Z5097,Z1348,Z1348⟩,⟨Z2217,Z6146,Z2217,Z2217⟩,⟨Z3382,(R (R Z7418 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,Z7593,(R u65 Z62 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4751,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),(R Z5278 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z4025,(R Z7824 u44 44),Z194⟩,⟨(R u24 Z1007 24),Z4850,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1737,Z5467,Z1737,Z1737⟩,⟨(R u113 Z2713 113),(R Z6877 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4202,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1199 u88 88),Z4982,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1951 104),(R Z5710 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u60 Z3054 60),(R (R Z7192 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z545,Z4425,Z545,Z545⟩,⟨Z1382,Z5128,Z1382,Z1382⟩,⟨Z2277,Z6258,Z2277,Z2277⟩,⟨Z3463,(R (R Z7448 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R Z7631 u64 64),(R u1 Z99 1)⟩,⟨Z920,Z4772,Z920,Z920⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5331,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2532 49),Z6760,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z4077,Z270,Z270⟩,⟨(R Z1040 u88 88),Z4907,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1808 103),(R Z5525 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5024,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u103 Z2022 103),(R Z5838 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3246 127),(R Z7291 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z565,(R Z4486 u106 106),Z565,Z565⟩,⟨Z1410,(R Z5173 u106 106),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3564,(R (R Z7474 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3876,(R Z7732 u64 64),Z139⟩,⟨Z959,Z4794,Z959,Z959⟩,⟨(R u93 Z1582 93),Z5377,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),Z6793,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨(R u24 Z1107 24),Z4928,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1850 104),Z5572,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2921 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨Z1307,Z5074,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3328,(R Z7394 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z607,(R Z4563 u106 106),Z607,Z607⟩,⟨(R u60 Z1429 60),Z5213,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3618,Z7492,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7515 u44 44),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4572,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1434,Z5223,Z1434,Z1434⟩,⟨(R (R Z2381 u106 106) u126 126),Z6498,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z160,Z3922,(R Z7750 u44 44),Z160⟩,⟨Z970,Z4803,Z970,Z970⟩,⟨(R u93 Z1593 93),Z5419,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),Z6802,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z298,Z4136,Z298,Z298⟩,⟨Z1127,Z4938,Z1127,Z1127⟩,⟨(R u104 Z1855 104),Z5593,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2939 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z491,Z4326,Z491,Z491⟩,⟨Z1329,Z5079,Z1329,Z1329⟩,⟨(R Z2158 u44 44),Z6078,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3339,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z7556 u64 64),Z35⟩,⟨(R Z721 u80 80),Z4735,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5251 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2490 49),(R Z6638 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z183,Z4002,Z7784,Z183⟩,⟨(R u24 Z996 24),Z4829,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2647 56),Z6852,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z331,Z4166,Z331,Z331⟩,⟨Z1160,Z4966,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5654,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2999,Z7143,Z2999,Z2999⟩⟩,⟨⟨Z524,Z4370,Z524,Z524⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨Z2229,Z6178,Z2229,Z2229⟩,⟨Z3422,(R (R Z7434 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7601,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4756,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5313,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2518 113),Z6734,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4050,(R (R Z7831 u44 44) u64 64),(R u65 Z227 65)⟩,⟨Z1019,Z4862,Z1019,Z1019⟩,⟨(R Z1762 u106 106),(R Z5489 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u24 Z356 24),Z4211,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4993,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u104 Z1966 104),Z5720,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7198 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z551,Z4434,Z551,Z551⟩,⟨Z1389,Z5138,Z1389,Z1389⟩,⟨(R Z2293 u124 124),(R (R Z6306 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3493,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R Z7704 u64 64),(R u1 Z104 1)⟩,⟨Z926,Z4778,Z926,Z926⟩,⟨(R u93 Z1532 93),(R Z5345 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z4087,Z282,Z282⟩,⟨(R u93 Z1076 93),Z4912,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R Z5535 u106 106),Z1822,Z1822⟩,⟨(R u103 Z2829 103),(R Z7030 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z4262,Z455,Z455⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5058,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5978,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4516,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1416,Z5197,Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3574,(R (R Z7480 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7530 u64 64),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4599,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,(R Z5228 u106 106),Z1444,Z1444⟩,⟨Z2435,(R Z6542 u44 44),Z2435,Z2435⟩⟩,⟨⟨Z164,Z3976,Z7756,Z164⟩,⟨Z983,Z4808,Z983,Z983⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5424 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z6808,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z303,Z4142,Z303,Z303⟩,⟨Z1140,Z4943,Z1140,Z1140⟩,⟨Z1859,Z5602,Z1859,Z1859⟩,⟨(R u60 Z2949 60),Z7086,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z502,Z4333,Z502,Z502⟩,⟨Z1336,Z5089,Z1336,Z1336⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨Z3353,(R (R Z7409 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7565 u64 64),(R u1 Z39 1)⟩,⟨(R Z746 u16 16),Z4739,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),Z5259,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6654,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z4010,(R Z7795 u64 64),Z187⟩,⟨(R u24 Z1000 24),Z4838,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5454,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6863 u44 44),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4172,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1190,Z4970,Z1190,Z1190⟩,⟨Z1931,Z5663,Z1931,Z1931⟩,⟨(R Z3025 u63 63),(R Z7156 u44 44),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z531,Z4381,Z531,Z531⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨(R Z2236 u111 111),Z6210,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3451,(R (R Z7439 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7615 u44 44),(R u65 Z71 65)⟩,⟨Z883,(R Z4761 u106 106),Z883,Z883⟩,⟨(R u29 Z1503 29),Z5318,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),Z6746,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z249,Z4062,(R Z7842 u64 64),Z249⟩,⟨Z1029,Z4871,Z1029,Z1029⟩,⟨(R Z1786 u39 39),Z5512,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u56 Z2750 56),(R (R Z6933 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z380,Z4217,Z380,Z380⟩,⟨(R u24 Z1209 24),(R Z5005 u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5755,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7245,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,(R Z4444 u106 106),Z557,Z557⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3500,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R Z7715 u44 44),(R u65 Z118 65)⟩,⟨Z932,Z4786,Z932,Z932⟩,⟨(R u29 Z1555 29),Z5357,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z4103,Z286,Z286⟩,⟨Z1091,Z4921,Z1091,Z1091⟩,⟨(R (R Z1840 u40 40) u44 44),Z5545,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7058,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z465,Z4276,Z465,Z465⟩,⟨(R u93 Z1281 93),Z5062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2069 104),Z6006,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3318,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z593,(R Z4526 u106 106),Z593,Z593⟩,⟨(R u60 Z1420 60),Z5202,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),Z6386,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3589,(R (R Z7484 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z7536,(R u65 Z26 65)⟩,⟨Z671,(R Z4650 u106 106),Z671,Z671⟩,⟨Z1451,Z5236,Z1451,Z1451⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6558,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z172,Z3984,Z7763,Z172⟩,⟨Z988,Z4816,Z988,Z988⟩,⟨(R Z1654 u88 88),Z5432,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2615 113),Z6815,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z317,Z4147,Z317,Z317⟩,⟨(R Z1145 u88 88),Z4953,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1863 104),Z5612,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u60 Z2962 60),(R Z7100 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4343 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨(R Z2212 u44 44),Z6130,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,(R (R Z7414 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z7588,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R Z4744 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5268,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z6674,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z4016,(R Z7821 u44 44),Z191⟩,⟨Z1004,Z4843,Z1004,Z1004⟩,⟨Z1729,Z5459,Z1729,Z1729⟩,⟨(R (R Z2680 u120 120) u124 124),Z6871,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4195,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1196 u88 88),Z4979,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1947 u40 40),(R Z5688 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z3043 127),(R Z7171 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z542,Z4402,Z542,Z542⟩,⟨Z1370,Z5121,Z1370,Z1370⟩,⟨(R Z2241 u111 111),(R (R Z6234 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3458,(R (R Z7444 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,Z7623,(R u1 Z90 1)⟩,⟨Z906,Z4769,Z906,Z906⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5328,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2529 49),Z6751,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z265,Z4069,(R Z7851 u64 64),Z265⟩,⟨(R Z1036 u88 88),Z4904,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1791 u39 39),Z5521,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z6939 u16 16) u44 44) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4227 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),Z5016,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5796 u106 106),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7275 u44 44),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z561,Z4452,Z561,Z561⟩,⟨Z1407,(R Z5158 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R (R Z6329 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3531,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R Z7726 u64 64),(R u65 Z128 65)⟩,⟨Z941,Z4790,Z941,Z941⟩,⟨(R u29 Z1567 29),Z5367,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z4124,Z290,Z290⟩,⟨(R u24 Z1099 24),Z4925,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1847,Z5554,Z1847,Z1847⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7069 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z472,(R Z4288 u106 106),Z472,Z472⟩,⟨(R u93 Z1293 93),Z5067,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3323,(R Z7379 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z601,Z4536,Z601,Z601⟩,⟨Z1425,Z5210,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6414,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3614,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7549 u44 44),(R u65 Z30 65)⟩,⟨Z696,(R Z4656 u106 106),Z696,Z696⟩,⟨(R Z1462 u124 124),Z5241,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2473,Z6582,Z2473,Z2473⟩⟩,⟨⟨Z176,Z3992,(R Z7778 u44 44),Z176⟩,⟨Z992,Z4821,Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),Z5437,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6841 u44 44),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z325 u39 39),Z4155,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1149 24),Z4957,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1879 45),(R Z5632 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7134,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z513,Z4350,Z513,Z513⟩,⟨Z1349,Z5102,Z1349,Z1349⟩,⟨Z2218,Z6150,Z2218,Z2218⟩,⟨Z3384,(R (R Z7419 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7595,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4752,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),Z5279,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6726,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4027,(R (R Z7826 u44 44) u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1008 24),(R Z4852 u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1754,Z5468,Z1754,Z1754⟩,⟨(R u113 Z2714 113),Z6878,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4203,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1200,(R Z4984 u106 106),Z1200,Z1200⟩,⟨(R u104 Z1962 104),Z5711,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z3056 60),(R (R Z7193 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z546,Z4426,Z546,Z546⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨Z2286,Z6270,Z2286,Z2286⟩,⟨Z3467,(R (R Z7449 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R Z7690 u44 44),(R u1 Z100 1)⟩,⟨Z921,Z4773,Z921,Z921⟩,⟨(R u93 Z1527 93),(R Z5333 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),Z6766,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z275,Z4079,Z275,Z275⟩,⟨(R Z1041 u88 88),Z4908,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1809 103),Z5526,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2785 u126 126),(R (R Z6944 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5036 u106 106),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5954,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z567,(R Z4487 u106 106),Z567,Z567⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3566,(R (R Z7475 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3877,(R Z7734 u44 44),Z141⟩,⟨Z960,Z4799,Z960,Z960⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5385,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2587 49),Z6795,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z294,Z4132,Z294,Z294⟩,⟨(R u24 Z1108 24),(R Z4930 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1851 104),Z5587,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2927 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z479,Z4318,Z479,Z479⟩,⟨Z1321,Z5075,Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6050,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3331,(R (R Z7398 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z611,(R Z4564 u106 106),Z611,Z611⟩,⟨Z1430,(R Z5215 u106 106),Z1430,Z1430⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6434,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3619,(R Z7494 u44 44),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36354 ok36354)
