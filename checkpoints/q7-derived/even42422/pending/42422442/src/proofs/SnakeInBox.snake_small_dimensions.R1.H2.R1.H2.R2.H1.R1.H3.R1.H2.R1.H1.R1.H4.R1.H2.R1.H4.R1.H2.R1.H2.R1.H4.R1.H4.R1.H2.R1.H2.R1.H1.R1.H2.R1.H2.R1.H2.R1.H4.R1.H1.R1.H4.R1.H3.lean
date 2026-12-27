import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s23721 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138553499082876) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 1062946279485440048) (lf 59926672416781) (lf 59926672416781)) (node (lf 59929625468997) (lf 7674728331454972461094) (lf 59929625468997) (lf 59929625468997)) (lf 139104664576213)) (node (node (lf 110511187370117) (lf 954862087652933684) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864341) (lf 9002758780282980319240) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 8560181070686570725444) (lf 990909030104334484) (lf 990909030104334484)) (lf 3482023)) (node (node (lf 1220629) (lf 123157382545460) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 7674728317161321299980) (lf 1564827) (lf 1564827)) (lf 141302345474257) (lf 3277145)) (node (node (lf 1368227) (lf 698136016963354636) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 7305739396888977145876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908841) (lf 810742501865848876))) (node (node (node (lf 1089541) (lf 900815593186852910) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 936857584546742342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 9076626843361478115376) (lf 130306155323533) (lf 130306155323533)) (lf 16577781975)) (node (node (lf 112711552835723) (lf 123159530684500) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 9002839845076273135624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 8781587036667273412678) (lf 135804116066455) (lf 135804116066455)) (lf 3178789)) (node (node (lf 954862087049461892) (lf 109964048318536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091061) (lf 1153051256375050252) (lf 16980091061) (lf 16980091061)) (lf 1925351) (lf 3277175)) (node (node (lf 30239724199943) (lf 1107962482402443276) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 9076861016248450646038) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315497005) (lf 123158389964846))) (node (node (node (lf 13221601413) (lf 15033958552) (lf 13221601413) (lf 13221601413)) (node (lf 105015240155279) (lf 1108016360619688046) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364581849158054887438) (lf 8560226095687728234544) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1007723)) (node (node (lf 95668115988614) (lf 954868685662224428) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802102669463) (lf 8781587002582412951560) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844770111562) (lf 8781713156148537688168) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3457327)) (node (node (lf 118208171532435) (lf 1135023667215827028) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115557171377) (lf 7231871352502177021966) (lf 106115557171377) (lf 106115557171377)) (lf 7852564549) (lf 98966986489908)) (node (node (lf 15637815463) (lf 792718756500865044) (lf 15637815463) (lf 15637815463)) (node (lf 4899512329) (lf 9076590807967389319204) (lf 4899512329) (lf 4899512329)) (lf 16040911023) (lf 117660630409302))) (node (node (node (lf 9597689991) (lf 138553498730620) (lf 9597689991) (lf 9597689991)) (node (lf 401453) (lf 6493893499862860808200) (lf 401453) (lf 401453)) (node (lf 123159329734856) (lf 7674728341350577111096) (lf 123159329734856) (lf 123159329734856)) (lf 17248936159)) (node (node (lf 663565) (lf 123158188638254) (lf 663565) (lf 663565)) (node (lf 106115288703129) (lf 7674584201973245181964) (lf 106115288703129) (lf 106115288703129)) (lf 761933) (lf 3162439)) (node (node (lf 101165338640520) (lf 698136016694919176) (lf 101165338640520) (lf 101165338640520)) (node (lf 1728707) (lf 8781541969884674048014) (lf 1728707) (lf 1728707)) (lf 7047274535) (lf 107213927727148)) (node (node (lf 1044931881714614408) (lf 1062939682415673380) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044949476249747652) (lf 8781587017975575740452) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986913395) (lf 112155421147203)))) (node (node (node (node (lf 1204357) (lf 112160790478924) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 140749300785200) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 8707800042780114944038) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104664330421)) (node (node (lf 9814001136676590682123) (lf 112163072229452) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 101716973740197) (lf 7305703361494888349704) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653250196) (lf 8560226106682844512324) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211529)) (node (node (lf 10182981059645083369476) (lf 900825490804768822) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855787295240175770) (lf 8707754992490189996044) (lf 855787295240175770) (lf 855787295240175770)) (lf 1153045214564942032) (lf 3473755)) (node (node (lf 55528894341157) (lf 747682759690207244) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 6125057705276382412822) (lf 47834058006599) (lf 47834058006599)) (lf 128108541542600) (lf 900814494413422636))) (node (node (node (lf 4630585349) (lf 123156980498478) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1098987171132375110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 8707746005082144538672) (lf 130306960629901) (lf 130306960629901)) (lf 974965)) (node (node (lf 918828891447050372) (lf 138553498779772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 8560172030501967134728) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 9076843028238220197958) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162407)) (node (node (lf 10256777044238822162438) (lf 1135017070146060360) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575607) (lf 7674521152677973508110) (lf 12953575607) (lf 12953575607)) (lf 1990891) (lf 3219847)) (node (node (lf 10847144907794593103878) (lf 738675560569667598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 8560036937906308562980) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590573) (lf 105565331415094))) (node (node (node (lf 7231862348606289805445) (lf 112160387219532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 140753998405750) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 9076734929752535203888) (lf 5436465229) (lf 5436465229)) (lf 14020088513050675216444)) (node (node (lf 3288457229) (lf 1008916279237083180) (lf 3288457229) (lf 3288457229)) (node (lf 9076653869361651925158) (lf 9076842994153359736840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1153055660595642472) (lf 1810587) (lf 1810587)) (lf 3408183)) (node (node (lf 7895918115861830975622) (lf 1008923977697640520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 869299194305118384) (lf 7305703364793423233038) (lf 869299194305118384) (lf 869299194305118384)) (lf 16443580645) (lf 12886147139)) (node (node (lf 12416589989) (lf 1062934734143586324) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 8560118002699601379364) (lf 57729796874249) (lf 57729796874249)) (lf 7449976881) (lf 15033983168))) (node (node (node (lf 10134610055) (lf 918828892587393068) (lf 10134610055) (lf 10134610055)) (node (lf 12953460909) (lf 8559928836122088685576) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 8560226100085774745656) (lf 16309199059) (lf 16309199059)) (lf 140753462083774)) (node (node (lf 5436219401) (lf 9298113871936450363438) (lf 5436219401) (lf 5436219401)) (node (lf 516157) (lf 7305703363693911605260) (lf 516157) (lf 516157)) (lf 16980386013) (lf 3342663)) (node (node (lf 1269899) (lf 747682759421771784) (lf 1269899) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 9002947934765865107470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7986798631) (lf 109964250300488)) (node (node (lf 3154485291) (lf 882796796832153638) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 9076843009546522525732) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577880275) (lf 123158994116684)))) (node (node (node (node (lf 1204359) (lf 15033680024) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 891820488761327684) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1153035864956862502) (lf 114912724082829) (lf 114912724082829)) (lf 1103514964915290292)) (node (node (lf 11476787339) (lf 15033958558) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 8781442887394336833544) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 9076734940747651481668) (lf 5839052823) (lf 5839052823)) (lf 3391755)) (node (node (lf 99516071190661) (lf 1135012671428460598) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107765) (lf 8781587004781436207116) (lf 8389107765) (lf 8389107765)) (lf 827427) (lf 3195235)) (node (node (lf 10773348927598900822020) (lf 882790748511567884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 7674584207470803320854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726091) (lf 107213927071788))) (node (node (node (lf 4630683653) (lf 105565331324982) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 1071971070926241872) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 1153029268558086192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974905)) (node (node (lf 1171471) (lf 783720898397323308) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 9076680864566774104072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 712777) (lf 8781695128555888640080) (lf 712777) (lf 712777)) (lf 3326247)) (node (node (lf 118207768879251) (lf 123158994092108) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292335) (lf 7231862345302922264590) (lf 12819292335) (lf 12819292335)) (lf 1990819) (lf 3441021)) (node (node (lf 15503581351) (lf 882790748645785614) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 6789194542823244169252) (lf 44535120453641) (lf 44535120453641)) (lf 1135037413930598572) (lf 109964048269379))) (node (node (node (lf 2617319431) (lf 1135019266484961356) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 7305541231908302716936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 663631) (lf 9076843016143592292400) (lf 663631) (lf 663631)) (lf 141304224719069)) (node (node (lf 5435940873) (lf 1008922876306948140) (lf 5435940873) (lf 5435940873)) (node (lf 3825655861) (lf 6051171644292049518604) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 1153055660864077932) (lf 1728715) (lf 1728715)) (lf 3391803)) (node (node (lf 7896026205551422750854) (lf 123159664312398) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620096901296) (lf 9076590795872761413646) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906676933) (lf 13087473742)) (node (node (lf 15637880997) (lf 891797948437413910) (lf 15637880997) (lf 15637880997)) (node (lf 110514274869385) (lf 7674728330355460833316) (lf 110514274869385) (lf 110514274869385)) (lf 7315726417) (lf 918844280247222339))) (node (node (node (lf 13355901063) (lf 105564794503214) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 1152999579059339272) (lf 12282405043) (lf 12282405043)) (node (lf 7852433477) (lf 1153035866164822072) (lf 7852433477) (lf 7852433477)) (lf 17248821441)) (node (node (lf 1543675923) (lf 1008906384169156660) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 8781442889593360089100) (lf 417835) (lf 417835)) (lf 6376054863) (lf 3359055)) (node (node (lf 122606218043535) (lf 891797947497889800) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 9076861011850404134926) (lf 117111747322053) (lf 117111747322053)) (lf 15638257863) (lf 15033720990)) (node (node (lf 11745452171) (lf 1107976778201088038) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 7231916401692590342182) (lf 13758980235) (lf 13758980235)) (lf 2007157) (lf 15033024579)))) (node (node (node (node (lf 1335435) (lf 963864888458526764) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 1071964473856475204) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 7674674293757002055728) (lf 130306155323589) (lf 130306155323589)) (lf 7986896951)) (node (node (lf 368653) (lf 963882481047224396) (lf 368653) (lf 368653)) (node (lf 134702322458773) (lf 7231952413996934955016) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 1153051260133146692) (lf 135804116164807) (lf 135804116164807)) (lf 3162391)) (node (node (lf 810731505810817156) (lf 1008923976489680950) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559221) (lf 9003056020057410568204) (lf 12953559221) (lf 12953559221)) (lf 1925349) (lf 3375473)) (node (node (lf 12148056197) (lf 1062934733606715404) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 1153011674626949142) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941613) (lf 1135014320024813612))) (node (node (node (lf 11074084997) (lf 112163072180300) (lf 11074084997) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 1108015261108060268) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523106831) (lf 8781541988576371720240) (lf 44535523106831) (lf 44535523106831)) (lf 860217)) (node (node (lf 783713206178758790) (lf 1008905284120641580) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 8707754990291166740488) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 9003074071839315427408) (lf 761931) (lf 761931)) (lf 3522861)) (node (node (lf 100615582834823) (lf 15033958478) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564847) (lf 8781388847497343172622) (lf 1564847) (lf 1564847)) (lf 7047258181) (lf 3383707)) (node (node (lf 12416508069) (lf 1071941932995690510) (lf 12416508069) (lf 12416508069)) (node (lf 5436416069) (lf 8560081973902582349860) (lf 5436416069) (lf 5436416069)) (lf 1957999) (lf 112163273834572))) (node (node (node (lf 4764852231) (lf 123159530635348) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 9002641686692668473352) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1153051258790969392) (lf 123709085556937) (lf 123709085556937)) (lf 1153060608667254972)) (node (node (lf 106505) (lf 7822230230848925761582) (lf 106505) (lf 106505)) (node (lf 12953526455) (lf 8707502790911056789516) (lf 12953526455) (lf 12953526455)) (lf 6241820749) (lf 3178821)) (node (node (lf 101715094446217) (lf 1135030265761988694) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 9002839848374808018958) (lf 680003) (lf 680003)) (lf 15369543845) (lf 15033983128)) (node (node (lf 15637815433) (lf 792723704772952100) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035269) (lf 8707755005684329529380) (lf 128107132035269) (lf 128107132035269)) (lf 1657385143260282928) (lf 963880277192015939))) (node (node (node (lf 10268778631) (lf 963865988372807726) (lf 10268778631) (lf 10268778631)) (node (lf 1482805) (lf 7674584199774221926408) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 1153051259327840312) (lf 134704470319301) (lf 134704470319301)) (lf 3293443)) (node (node (lf 12013723795) (lf 963875885453852724) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 7674674273965792755724) (lf 1548459) (lf 1548459)) (lf 1827031) (lf 3359063)) (node (node (lf 999903581552459918) (lf 1071941932593037320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 7305703368091958116372) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 138549069316163)) (node (node (lf 26941055131685) (lf 882802294390292528) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1153018272770555942) (lf 42336231399437) (lf 42336231399437)) (lf 8389566517) (lf 123159664312387))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568604434476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1071953478740197424) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7674737338654227218470) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576181)) (node (node (lf 13490004101) (lf 123157383200820) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 1153012773199069192) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 9002902928456405270596) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3514795)) (node (node (lf 5704425491) (lf 1008923976355463220) (lf 5704425491) (lf 5704425491)) (node (lf 1466539) (lf 8707745985290935238668) (lf 1466539) (lf 1466539)) (lf 1153045214564942032) (lf 3359067)) (node (node (lf 1400995) (lf 698139315498287116) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 9076861015148939018260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 860233) (lf 105564660326444))) (node (node (node (lf 872488965) (lf 95667712802862) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1044943975603830854) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 7305793455477668479024) (lf 130306960629957) (lf 130306960629957)) (lf 16577650871)) (node (node (lf 112711552835717) (lf 1135023664934125652) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 9076626821371245559816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 9002947965552190685254) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195173)) (node (node (lf 954862087250813060) (lf 954873085050912840) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091053) (lf 9076897039547911536652) (lf 16980091053) (lf 16980091053)) (lf 1990887) (lf 3424633)) (node (node (lf 56628540203047) (lf 140747891376140) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 6494001601647080685604) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 105565197197364))) (node (node (node (lf 11074183301) (lf 138551351246972) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 140753461534830) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 8707800048277673082928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2072701)) (node (node (lf 783713206178758790) (lf 963875884916981804) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 9002947931467330224136) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 9003074085033454960744) (lf 1827037) (lf 1827037)) (lf 3506479)) (node (node (lf 118208171532423) (lf 123159665180758) (lf 118208171532423) (lf 118208171532423)) (node (lf 141300197728441) (lf 7674593210272011567118) (lf 141300197728441) (lf 141300197728441)) (lf 7852564517) (lf 107214464548916)) (node (node (lf 12416508041) (lf 882790749048438804) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 1153018272636338212) (lf 57729259970569) (lf 57729259970569)) (lf 131407344877742) (lf 117660629778499))) (node (node (node (lf 10134560903) (lf 783720903766032428) (lf 10134560903) (lf 10134560903)) (node (lf 11879702701) (lf 6789041405042750504968) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8560172056890246201400) (lf 1728595) (lf 1728595)) (lf 17248936127)) (node (node (lf 5436219405) (lf 1135012670891589678) (lf 5436219405) (lf 5436219405)) (node (lf 12416622745) (lf 8707601870102859120652) (lf 12416622745) (lf 12416622745)) (lf 1024093) (lf 3211591)) (node (node (lf 101165338624136) (lf 698139315229851656) (lf 101165338624136) (lf 101165338624136)) (node (lf 1613893) (lf 8560226076996030562318) (lf 1613893) (lf 1613893)) (lf 7449927751) (lf 12886237342)) (node (node (lf 1044936280432230536) (lf 1071946881670430756) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 936859236700815496) (lf 9002947946860493013028) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577896691) (lf 954875276826345539)))) (node (node (node (node (lf 1335429) (lf 10604445774) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 882806692436803640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 8781587019075087368230) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135041812513980628)) (node (node (lf 9597722763) (lf 12886196302) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 7674638242969750470664) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 8707800059272789360708) (lf 1761367) (lf 1761367)) (lf 3260681)) (node (node (lf 99516071190675) (lf 918839889314283574) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548349) (lf 9076689873965052117004) (lf 1548349) (lf 1548349)) (lf 140752589668560) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 792718755963994124) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47834057990151) (lf 6493992586751244533782) (lf 47834057990151) (lf 47834057990151)) (lf 1925227) (lf 918828892922937388))) (node (node (node (lf 2483134469) (lf 1135002773810544686) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1107994370387132486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 8781532981377116962864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913337)) (node (node (lf 112161729912970) (lf 6641611587432091074604) (lf 112161729912970) (lf 112161729912970)) (node (lf 65424767508519) (lf 8707745983091911983112) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 1153049061244076102) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211559)) (node (node (lf 1252047979033059334) (lf 112163071574092) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12953575599) (lf 6125057700878335901710) (lf 12953575599) (lf 12953575599)) (lf 1925315) (lf 3375485)) (node (node (lf 10847144912192639614982) (lf 747682759824424974) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 8781397866791225835556) (lf 40136939708425) (lf 40136939708425)) (lf 130307497500845) (lf 123157516673078))) (node (node (node (lf 1105927) (lf 954875281389813836) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 5239505895649074839560) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 1153035865627951152) (lf 5436465229) (lf 5436465229)) (lf 14020088513050138345532)) (node (node (lf 5435940877) (lf 918828887218683948) (lf 5435940877) (lf 5435940877)) (node (lf 9076626847213796245654) (lf 9076861008551869251592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1153056760107286632) (lf 1827027) (lf 1827027)) (lf 3424567)) (node (node (lf 7896026205551489900690) (lf 1135030264822464584) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1153027620231151800) (lf 7674638246268285353998) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638241477) (lf 109964250251336)) (node (node (lf 11879620745) (lf 1071941933398343700) (lf 11879620745) (lf 11879620745)) (node (lf 7047028745) (lf 8781478931584518651940) (lf 7047028745) (lf 7047028745)) (lf 7449944145) (lf 138551351337084))) (node (node (node (lf 11208351879) (lf 954857689606422572) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 8707502788712033533960) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 8707800052675719594040) (lf 14295916691) (lf 14295916691)) (lf 135255903944894)) (node (node (lf 663601) (lf 1008923975952810030) (lf 663601) (lf 663601)) (node (lf 499755) (lf 7674638245168773726220) (lf 499755) (lf 499755)) (lf 14832804045) (lf 3375437)) (node (node (lf 172045) (lf 792718755695558664) (lf 172045) (lf 172045)) (node (lf 97926681079912863791333380) (lf 9076734911060837531662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6912794663) (lf 112160789856323)) (node (node (lf 11745468587) (lf 936839992360697894) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9076861023945032040484) (lf 1663051) (lf 1663051)) (lf 16577880243) (lf 1135019267223158860)))) (node (node (node (node (lf 1335431) (lf 138549069545596) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 936856485035114564) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 9076861025044543668262) (lf 130305886871749) (lf 130305886871749)) (lf 9298262528114529304756)) (node (node (lf 13624270987) (lf 138551351296124) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 9002803816279254106120) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 1153035866970128452) (lf 7986667543) (lf 7986667543)) (lf 3408145)) (node (node (lf 117108257235077) (lf 7527172402059630149686) (lf 117108257235077) (lf 117108257235077)) (node (lf 499757) (lf 9002947933666353479692) (lf 499757) (lf 499757)) (lf 843843) (lf 3309923)) (node (node (lf 12148121765) (lf 891797947766325260) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 8560027923010472411158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726059) (lf 954857689941966892))) (node (node (node (lf 4630814725) (lf 900819991233364022) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 1062977065811017832) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 7674737344151785357360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958569)) (node (node (lf 5301985295) (lf 7822203208151649861676) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1153029265873731592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696393) (lf 9003056057440805912656) (lf 696393) (lf 696393)) (lf 3375405)) (node (node (lf 87421443301511) (lf 1135019269169315916) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819292319) (lf 7305649321597894688782) (lf 12819292319) (lf 12819292319)) (lf 8929278100447367282850) (lf 3473789)) (node (node (lf 100617059360903) (lf 891797947900542990) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 7231916400593078714404) (lf 7047028807) (lf 7047028807)) (lf 1067481769849749676) (lf 109964250579016))) (node (node (node (lf 4764803079) (lf 117657945423950) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 7674476113383164837896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 8781713125362212110384) (lf 5436448841) (lf 5436448841)) (lf 141304224653533)) (node (node (lf 401423) (lf 1008923975818592300) (lf 401423) (lf 401423)) (node (lf 171527639580724) (lf 6493893502061884063756) (lf 171527639580724) (lf 171527639580724)) (node (lf 1728667) (lf 1153056760375722092) (lf 1728667) (lf 1728667)) (lf 3473723)) (node (node (lf 84122774184073) (lf 138553498501198) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 7231952417295469838350) (lf 565315) (lf 565315)) (lf 15906676901) (lf 116559172534356)) (node (node (lf 15637717129) (lf 1062934734277804054) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 1153029267752779812) (lf 128107132035271) (lf 128107132035271)) (lf 7315726385) (lf 918844288233209928))) (node (node (node (lf 13356032135) (lf 900815593589506094) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 6493992579054663139336) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 9003056044246666379320) (lf 5704818709) (lf 5704818709)) (lf 141304224555201)) (node (node (lf 10134659219) (lf 900825490670551092) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751533025017898) (lf 9002803818478277361676) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 15101321431) (lf 3408207)) (node (node (lf 855771350710796430) (lf 936833943771676680) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 112713432342661) (lf 1153051256509267982) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 15033679939)) (node (node (lf 15772016811) (lf 1107976776053604390) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 7305703377987562766374) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852679221) (lf 138546787237955)))) (node (node (node (node (lf 1597579) (lf 123156846280748) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 1098986071620747332) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8560118009296671146032) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575)) (node (node (lf 630797) (lf 1135019266887614540) (lf 630797) (lf 630797)) (node (lf 6936804533563976614036) (lf 7305739390291907379208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1153052359644790852) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 954846693886673028) (lf 9298122883533751631926) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 9076842996352382992396) (lf 12953559213) (lf 12953559213)) (lf 1990885) (lf 3408241)) (node (node (lf 99517413499013) (lf 1071941932861472780) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 7674674279463350894614) (lf 963880284776317062) (lf 963880284776317062)) (lf 7315693613) (lf 105564794544174))) (node (node (node (lf 13221568645) (lf 12886147150) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 1108015258960576620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806735) (lf 9002902917461288992816) (lf 61028331806735) (lf 61028331806735)) (lf 1693418338862825528)) (node (node (lf 86871016292486) (lf 9297969755648862617644) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091751) (lf 9002902895471056437256) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 9076861048134287851600) (lf 1007709) (lf 1007709)) (lf 3359023)) (node (node (lf 118207768879239) (lf 138551351017550) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564831) (lf 9002749776382260445198) (lf 1564831) (lf 1564831)) (lf 7047258149) (lf 13087522968)) (node (node (lf 15637733541) (lf 1107970730014720014) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 8707655926492527198244) (lf 57729796874309) (lf 57729796874309)) (lf 7449731119) (lf 12886237262))) (node (node (node (lf 2617434119) (lf 1135023664531472468) (lf 2617434119) (lf 2617434119)) (node (lf 3288719405) (lf 9076428662987640897544) (lf 3288719405) (lf 3288719405)) (node (lf 14027423944) (lf 9076897059339120836656) (lf 14027423944) (lf 14027423944)) (lf 1139544861982818492)) (node (node (lf 3288440841) (lf 1008905284254859310) (lf 3288440841) (lf 3288440841)) (node (lf 106115288719513) (lf 8707529812508821061644) (lf 106115288719513) (lf 106115288719513)) (lf 8389369941) (lf 3195205)) (node (node (lf 84122707067016) (lf 96767426125872) (lf 84122707067016) (lf 84122707067016)) (node (lf 1614019) (lf 7674728318260832927758) (lf 1614019) (lf 1614019)) (lf 1892455) (lf 138549405089916)) (node (node (lf 15637880969) (lf 882795697320525860) (lf 15637880969) (lf 15637880969)) (node (lf 114912455598217) (lf 9076689887159191650340) (lf 114912455598217) (lf 114912455598217)) (lf 1657385142991847472) (lf 123158725681224))) (node (node (node (lf 110511187370119) (lf 123156980547630) (lf 110511187370119) (lf 110511187370119)) (node (lf 29140480991253) (lf 6494001586253917896712) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 9076897063737167347768) (lf 134705007206597) (lf 134705007206597)) (lf 3350935)) (node (node (lf 14161207443) (lf 123158188687412) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 8707691942095406694412) (lf 1548443) (lf 1548443)) (lf 14967038111) (lf 3424599)) (node (node (lf 303139) (lf 1098963530357309448) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 7674638249566820237332) (lf 117111747289221) (lf 117111747289221)) (lf 16577781959) (lf 138551552622716)) (node (node (lf 24741897609229) (lf 891809493645049904) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 7305739406784581795878) (lf 59928820162629) (lf 59928820162629)) (lf 7852564533) (lf 123159665205334))))) (node (node (node (node (node (lf 1106053) (lf 12886196376) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1098975076504469552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 9002902911963730853926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664461525)) (node (node (lf 13490135177) (lf 1135006072748081204) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337380) (lf 6789194527430081380360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 9076689904751377694788) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3383707)) (node (node (lf 5704425477) (lf 9298122882434240004148) (lf 5704425477) (lf 5704425477)) (node (lf 1466523) (lf 9076680866765797359628) (lf 1466523) (lf 1466523)) (lf 123709958095056) (lf 3391835)) (node (node (lf 1466531) (lf 698140415009931276) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 1153051256911921172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257865) (lf 105564659540012))) (node (node (node (lf 1409359877) (lf 954858788715397166) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 1062958374113345606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 7674728336952530599984) (lf 121509793800333) (lf 121509793800333)) (lf 1112522164304265398)) (node (node (lf 94567463469188) (lf 123159664902230) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424645268) (lf 7305793433487435923464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917328870719638) (lf 9076734941847163109446) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309861)) (node (node (lf 1237015) (lf 963880284305670216) (lf 1237015) (lf 1237015)) (node (lf 1135012671898681516) (lf 6051198666989325418510) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1892547) (lf 3449251)) (node (node (lf 10846928735012479320070) (lf 698139315632504846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 6789149506826970382372) (lf 44535120453701) (lf 44535120453701)) (lf 139104127639725) (lf 954870335466537012))) (node (node (node (lf 13221666949) (lf 109961363963976) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 1108019659154571380) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 8781587024572645507120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 14020088513050675347548)) (node (node (lf 1006739465) (lf 123158188621868) (lf 1006739465) (lf 1006739465)) (node (lf 135801968320663) (lf 9076734907762302648328) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 9076861061328427384936) (lf 1810643) (lf 1810643)) (lf 3424565)) (node (node (lf 118209782210711) (lf 1135024766727454806) (lf 118209782210711) (lf 118209782210711)) (node (lf 141300197728433) (lf 1153012773601722382) (lf 141300197728433) (lf 141300197728433)) (lf 6778560549) (lf 107214598766646)) (node (node (lf 15637880999) (lf 936833944576983060) (lf 15637880999) (lf 15637880999)) (node (lf 7047094345) (lf 7305739405685070168100) (lf 7047094345) (lf 7047094345)) (lf 7449976937) (lf 15033958563))) (node (node (node (lf 11208302727) (lf 105564660285484) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783085) (lf 7231763262812585050120) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 7674737348549831868472) (lf 5839167571) (lf 5839167571)) (lf 140753999085790)) (node (node (lf 401417) (lf 1008916279371300910) (lf 401417) (lf 401417)) (node (lf 12953526425) (lf 6789194529629104635916) (lf 12953526425) (lf 12953526425)) (lf 15101305045) (lf 3260743)) (node (node (lf 1302683) (lf 698140414741495816) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 8707800029585975410702) (lf 46734412161093) (lf 46734412161093)) (lf 7449927719) (lf 12886196291)) (node (node (lf 1044936280432214152) (lf 1098968479434702884) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044945627757707400) (lf 9076734923155465437220) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662547) (lf 954875284275494988)))) (node (node (node (node (lf 1597573) (lf 116558836990036) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 936849887965347896) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 9002947947960004640806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135041812513980596)) (node (node (lf 11476770955) (lf 116561118740564) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 8560081958509419560968) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054855) (lf 8781587035567761784900) (lf 6376054855) (lf 6376054855)) (lf 3293449)) (node (node (lf 117108257235091) (lf 105565330718774) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074925) (lf 8560226075896518934540) (lf 4094074925) (lf 4094074925)) (lf 140752589652176) (lf 3514795)) (node (node (lf 10773348927599370608674) (lf 792710508485935116) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821735768226848834) (lf 6789140491931134230550) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7449976939) (lf 918841537910636588))) (node (node (node (lf 4630618117) (lf 105565197107252) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 140750777180230) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9002893910262034235440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974953)) (node (node (lf 918828891447050372) (lf 864786797509853228) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633159703) (lf 8781532959386884407304) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 9076861042636729712710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711)) (node (node (lf 87421443301523) (lf 954875284074168396) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953575583) (lf 6493992582353198022670) (lf 12953575583) (lf 12953575583)) (lf 1925283) (lf 3391869)) (node (node (lf 12282355879) (lf 792718756098211854) (lf 12282355879) (lf 12282355879)) (node (lf 5436416071) (lf 9076545771971115532324) (lf 5436416071) (lf 5436416071)) (lf 139104127393965) (lf 123158390030390))) (node (node (node (lf 1006706695) (lf 963882480644571212) (lf 1006706695) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 6493884492663606050824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465225) (lf 8707908134668730171440) (lf 5436465225) (lf 5436465225)) (lf 114852565098911132447113276)) (node (node (lf 122889) (lf 1008918478260371500) (lf 122889) (lf 122889)) (node (lf 9076653869361651826838) (lf 9076897037348888281096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 9076870070726705397868) (lf 1827019) (lf 1827019)) (lf 3178809)) (node (node (lf 7896026202252887867526) (lf 123158993158220) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231151792) (lf 8560081961807954444302) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15638241445) (lf 112160387203139)) (node (node (lf 15637815461) (lf 747682760361295894) (lf 15637815461) (lf 15637815461)) (node (lf 114912455614661) (lf 9076626836764408348708) (lf 114912455614661) (lf 114912455614661)) (lf 7449944113) (lf 138551351017539))) (node (node (node (lf 13355835527) (lf 123156846329900) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9002650693891923230728) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 9002947957855609290808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249050849)) (node (node (lf 10035389090457404407816) (lf 9298122879135705120814) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 516147) (lf 8560081960708442816524) (lf 516147) (lf 516147)) (lf 16980353237) (lf 3457357)) (node (node (lf 1279072875734794252) (lf 828747552714588168) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 97926681115941660810297348) (lf 1153035863346249742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 112163273556044)) (node (node (lf 11611234443) (lf 1062940781927301158) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1153051257985663012) (lf 5302231115) (lf 5302231115)) (lf 16309182643) (lf 1135019264605519939)))) (node (node (node (node (lf 1597575) (lf 105564660236332) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1044942876092203076) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 7231952435987167510576) (lf 112713566560397) (lf 112713566560397)) (lf 1135041811574325428)) (node (node (lf 7453250302387237781643) (lf 123158725378120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 9076590792574226530312) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1153049061109858372) (lf 65426780905495) (lf 65426780905495)) (lf 3457297)) (node (node (lf 117110136316053) (lf 1008916279908171830) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107757) (lf 9076734909961325903884) (lf 8389107757) (lf 8389107757)) (lf 106994141370981130044981282) (lf 3342691)) (node (node (lf 11611185285) (lf 936833944040112140) (lf 11611185285) (lf 11611185285)) (node (lf 127008023060679) (lf 8781388851895389683734) (lf 127008023060679) (lf 127008023060679)) (lf 16040943819) (lf 123158389948460))) (node (node (node (lf 9463472261) (lf 123157517369398) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 1071986464089030764) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898083468) (lf 8560181059691454447664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852597305)) (node (node (lf 96217938911371) (lf 1008901985585709100) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730988573316399126) (lf 7674737322161552801800) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 189121772027976) (lf 9076843033735778336848) (lf 189121772027976) (lf 189121772027976)) (lf 3391789)) (node (node (lf 100615985504407) (lf 116561118134350) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564855) (lf 7674584203072756809742) (lf 1564855) (lf 1564855)) (lf 1876069) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 936833944174329870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 7305703376888051138596) (lf 4899528713) (lf 4899528713)) (lf 1135037413930401964) (lf 112163072270412))) (node (node (node (lf 1543626759) (lf 15033630798) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 8559919828922833928200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663629) (lf 9003074054247129382960) (lf 663629) (lf 663629)) (lf 1153060609204256988)) (node (node (lf 663567) (lf 9298122878036193493036) (lf 663567) (lf 663567)) (node (lf 106115288719541) (lf 6789041407241773760524) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 1153056760912593012) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 101715094462613) (lf 9298122900026426048596) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 7674674275065304383502) (lf 581699) (lf 581699)) (lf 16443547845) (lf 116561320018004)) (node (node (lf 12416589961) (lf 1071941933532561430) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614601) (lf 7674737337554715590692) (lf 114912455614601) (lf 114912455614601)) (lf 7315529777) (lf 109962102161480))) (node (node (node (lf 1122313) (lf 95668115456046) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 7231862342004387381256) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 9076843020541638803512) (lf 7852433429) (lf 7852433429)) (lf 141304157438144)) (node (node (lf 12013707411) (lf 918839889180065844) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 9076590794773249785868) (lf 1564861) (lf 1564861)) (lf 1843423) (lf 3457359)) (node (node (lf 999886538786652302) (lf 1044920334828765192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111478853765) (lf 6493992585651732906004) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 15033983134)) (node (node (lf 8633859947400709554314) (lf 140748629696550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 7674638259462424887334) (lf 1679437) (lf 1679437)) (lf 68727329415253) (lf 123159530987604)))) (node (node (node (node (lf 1597587) (lf 1135001674298916908) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1107993270875504708) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 8707691961886615994416) (lf 130306960662733) (lf 130306960662733)) (lf 13798700558169410289718)) (node (node (lf 5167751181) (lf 116558836432974) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759972) (lf 7674674271766769500168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 8560226107782356140102) (lf 135804116164759) (lf 135804116164759)) (lf 3391773)) (node (node (lf 954862087250813074) (lf 1135030263614505014) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980123837) (lf 9003074034455920082956) (lf 16980123837) (lf 16980123837)) (lf 1876163) (lf 3457393)) (node (node (lf 8412526040113556504708) (lf 1098963530625744908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 7674737329858134196246) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8389501005) (lf 918841538044854318))) (node (node (node (lf 10000375941) (lf 116561118691412) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510351) (lf 140753327317100) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197556295) (lf 9076689893756261417008) (lf 61028197556295) (lf 61028197556295)) (lf 1024123)) (node (node (lf 95667109314694) (lf 1008906383632285740) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107859607) (lf 8560226073697495678984) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 1153052360450097232) (lf 1007711) (lf 1007711)) (lf 3408175)) (node (node (lf 118209782161559) (lf 963886881375436884) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115691389105) (lf 9076536752677232869390) (lf 106115691389105) (lf 106115691389105)) (lf 7315693637) (lf 94568939978796)) (node (node (lf 12416589991) (lf 140747891392526) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 8781442902787499622436) (lf 44535120437257) (lf 44535120437257)) (lf 61030076637231) (lf 12885540931))) (node (node (node (lf 4764917767) (lf 123159664853078) (lf 4764917767) (lf 4764917767)) (node (lf 3288719405) (lf 1152998479547695112) (lf 3288719405) (lf 3288719405)) (node (lf 15034097868) (lf 1153055656837546032) (lf 15034097868) (lf 15034097868)) (lf 17249001711)) (node (node (lf 5435924489) (lf 900825490267897902) (lf 5435924489) (lf 5435924489)) (node (lf 12416639129) (lf 6493992581253686394892) (lf 12416639129) (lf 12416639129)) (lf 761941) (lf 3293509)) (node (node (lf 101165338640532) (lf 129752774959212) (lf 101165338640532) (lf 101165338640532)) (node (lf 1630403) (lf 9002893891570336563214) (lf 1630403) (lf 1630403)) (lf 7449944167) (lf 138551552573564)) (node (node (lf 828759099600830600) (lf 936838892849070116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595131529) (lf 8560226089090658467876) (lf 128106595131529) (lf 128106595131529)) (lf 1657384043480219696) (lf 1135017065582231619))) (node (node (node (lf 13490004103) (lf 1135002774213197870) (lf 13490004103) (lf 13490004103)) (node (lf 31339638464533) (lf 7231871349203642138632) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1153055657374416952) (lf 134704470204565) (lf 134704470204565)) (lf 3416479)) (node (node (lf 14161436819) (lf 1135012671294242868) (lf 14161436819) (lf 14161436819)) (node (lf 1564851) (lf 8781478918390379118604) (lf 1564851) (lf 1564851)) (lf 1826975) (lf 3178841)) (node (node (lf 319523) (lf 1107970729612066824) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 9002803822876323872788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927) (lf 783720904101576748)) (node (node (lf 26941055082509) (lf 936845489918836784) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 7674674288259443916838) (lf 44535388872717) (lf 44535388872717)) (lf 7852433461) (lf 138553498820732))))) (node (node (node (node (node (lf 1138821) (lf 109961767223368) (lf 1138821) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 1107982275759226928) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344237589254090412032012) (lf 8560226090190170095654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664461493)) (node (node (lf 900803497552822404) (lf 109964048973896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337364) (lf 7231916385199915925512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1153030369411907652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 5704687637) (lf 1135030263480287284) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 7674737324360576057356) (lf 1400987) (lf 1400987)) (lf 140752589668572) (lf 3440987)) (node (node (lf 1351717) (lf 738675560435449868) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1153055654958497812) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 107215270019116))) (node (node (node (lf 2483101701) (lf 963865987970154542) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 1071965573368102982) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 8560172052492199690288) (lf 130305886822541) (lf 130305886822541)) (lf 7986913385)) (node (node (lf 112159649513604) (lf 1135024764445753430) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499191) (lf 7674728314962298044424) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1153035867104346182) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326245)) (node (node (lf 1252047976952643590) (lf 123158725656648) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4228309039) (lf 6051207674188580175886) (lf 4228309039) (lf 4228309039)) (lf 1892515) (lf 3187075)) (node (node (lf 10847144912193109418018) (lf 698140415144149006) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4899528773) (lf 7674593222366639472676) (lf 4899528773) (lf 4899528773)) (lf 130307900154029) (lf 123158390014004))) (node (node (node (lf 13221798021) (lf 123158725328968) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 140753864188020) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 9002947953457562779696) (lf 1712209) (lf 1712209)) (lf 14020088513050675347516)) (node (node (lf 122893) (lf 7527172396562072010796) (lf 122893) (lf 122893)) (node (lf 7010591510958326464662) (lf 1153035862943596552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 9076897090125446414440) (lf 1810635) (lf 1810635)) (lf 3359031)) (node (node (lf 6715326495144419672198) (lf 138553499058300) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 141300197695665) (lf 7231916388498450808846) (lf 141300197695665) (lf 141300197695665)) (lf 15906709733) (lf 12886237336)) (node (node (lf 15637733513) (lf 1044920335634071572) (lf 15637733513) (lf 15637733513)) (node (lf 5436416009) (lf 7674674287159932289060) (lf 5436416009) (lf 5436416009)) (lf 7449976913) (lf 15033958467))) (node (node (node (lf 13355786375) (lf 900814494077878316) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 7674485120582419595272) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 8560181064089500958776) (lf 14430150867) (lf 14430150867)) (lf 140753998954686)) (node (node (lf 663561) (lf 963865983540903982) (lf 663561) (lf 663561)) (node (lf 864792845495992472) (lf 7231916387398939181068) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101305037) (lf 3293511)) (node (node (lf 1269907) (lf 738675560167014408) (lf 1269907) (lf 1269907)) (node (lf 97926681115943860034904130) (lf 8781587005880947834894) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7986798663) (lf 109962102816840)) (node (node (lf 1400875) (lf 792724804284579878) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 1153035864822644772) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443662515) (lf 963882476215304259)))) (node (node (node (node (lf 1138823) (lf 117658348617814) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 1062950677531951160) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 9076734924254977064998) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513849524)) (node (node (lf 13624254603) (lf 117660630368342) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 8707655911099364409352) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667591) (lf 9002947964452679057476) (lf 7986667591) (lf 7986667591)) (lf 3326217)) (node (node (lf 117110136283283) (lf 123158188703798) (lf 117110136283283) (lf 117110136283283)) (node (lf 499765) (lf 8707800028486463782924) (lf 499765) (lf 499765)) (lf 843877) (lf 3162467)) (node (node (lf 10773348923200854310916) (lf 828747552983023628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 7305649325995941199894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040960235) (lf 94568939372588))) (node (node (node (lf 2483200005) (lf 123157383151668) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 1062963871671484496) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 9076680886557006659632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986815033)) (node (node (lf 112161729912964) (lf 7527055302971760164908) (lf 112161729912964) (lf 112161729912964)) (node (lf 93696104730989123407855638) (lf 9002893888271801679880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712789) (lf 8707908152260916215888) (lf 712789) (lf 712789)) (lf 3309863)) (node (node (lf 100615582834835) (lf 963882483328925772) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581247) (lf 6789140487533087719438) (lf 1581247) (lf 1581247)) (lf 1990851) (lf 3416479)) (node (node (lf 11745419399) (lf 828747553117241358) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874311) (lf 1153012775078117412) (lf 57729796874311) (lf 57729796874311)) (lf 1135037413930598604) (lf 109964049014856))) (node (node (node (lf 1543577607) (lf 123158993764428) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 6789032397843495747592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465225) (lf 8781695110963702595632) (lf 5436465225) (lf 5436465225)) (lf 141304224719085)) (node (node (lf 3288457225) (lf 123156845674540) (lf 3288457225) (lf 3288457225)) (node (lf 1515577) (lf 1153055654153191432) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 9076897092324469669996) (lf 1826971) (lf 1826971)) (lf 3359035)) (node (node (lf 7896026205551489900678) (lf 1135030265090900044) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1153027620231119024) (lf 9002803819577788989454) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16443613413) (lf 112163273506892)) (node (node (lf 12416491657) (lf 792718756635082774) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147973) (lf 1153022670682914852) (lf 128106595147973) (lf 128106595147973)) (lf 7449747505) (lf 138551552901244))) (node (node (node (lf 11208417415) (lf 1135001674701570092) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 9076437670186895654920) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9076734934150581715000) (lf 1744981) (lf 1744981)) (lf 17249050817)) (node (node (lf 1204243) (lf 1135030263077634094) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 8707655913298387664908) (lf 516139) (lf 516139)) (lf 16980353229) (lf 3490125)) (node (node (lf 105014031999119) (lf 882790748243132424) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 9003056021156922195982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577798375) (lf 10940039246)) (node (node (lf 15772000427) (lf 1071947981182058534) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 1153055656032239652) (lf 15772262603) (lf 15772262603)) (lf 1108019665060905138) (lf 1135019269370642508)))) (node (node (node (node (lf 1204363) (lf 918828892184739884) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 1062957274601717828) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 7305739412282139934768) (lf 130305886871693) (lf 130305886871693)) (lf 2023543)) (node (node (lf 1155085) (lf 1135017067864358984) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 1153018270757289992) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 9076861041537218084932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195157)) (node (node (lf 117110136283269) (lf 9298059833138968330294) (lf 117110136283269) (lf 117110136283269)) (node (lf 1024061) (lf 1153035863212032012) (lf 1024061) (lf 1024061)) (lf 1892581) (lf 3285391)) (node (node (lf 15369347237) (lf 1044920335097200652) (lf 15369347237) (lf 15369347237)) (node (lf 118210990497927) (lf 9076536757075279380502) (lf 118210990497927) (lf 118210990497927)) (lf 16040943787) (lf 1135001675037114412))) (node (node (node (lf 10000343173) (lf 109964048924744) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 1099008061853302892) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 8707755012281399296048) (lf 61028331806791) (lf 61028331806791)) (lf 958521)) (node (node (lf 96217938911367) (lf 7822230229749414133804) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957911) (lf 8560181037701221892104) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 8781713142954398154832) (lf 778333) (lf 778333)) (lf 3457325)) (node (node (lf 118208171548823) (lf 117660629778510) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 8560027918612425900046) (lf 12819226783) (lf 12819226783)) (lf 7315726437) (lf 3539325)) (node (node (lf 11879637157) (lf 1062934733740933134) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 7674638258362913259556) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413527748780) (lf 112163071557699))) (node (node (node (lf 2617368583) (lf 963886878691082324) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 8707493781512778776584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 9076861030542101807152) (lf 663625) (lf 663625)) (lf 1153060609204125884)) (node (node (lf 5436219407) (lf 1135030262943416364) (lf 5436219407) (lf 5436219407)) (node (lf 101717107974297) (lf 7674485122781442850828) (lf 101717107974297) (lf 101717107974297)) (lf 999920077649821850) (lf 3547567)) (node (node (lf 101715094462601) (lf 1135030265627770964) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 8560117990604973473806) (lf 614467) (lf 614467)) (lf 16443547813) (lf 15033630787)) (node (node (lf 15637881009) (lf 1107970730551590934) (lf 15637881009) (lf 15637881009)) (node (lf 128106595147913) (lf 8560181053094384680996) (lf 128106595147913) (lf 128106595147913)) (lf 7047094321) (lf 954873085252239432))) (node (node (node (lf 1188989884648439812) (lf 954858789118050350) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 7305649318299359805448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 9076861034940148318264) (lf 64327135043605) (lf 64327135043605)) (lf 3187075)) (node (node (lf 14161191059) (lf 954868686199095348) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 1153018271025725452) (lf 1548467) (lf 1548467)) (lf 15101321375) (lf 3490127)) (node (node (lf 999903581552459926) (lf 1062934733338279944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907571875973) (lf 7674584206371291693076) (lf 125907571875973) (lf 125907571875973)) (lf 16040911047) (lf 138549405139068)) (node (node (lf 1417261) (lf 828759098861748272) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9076590809066900946982) (lf 59928551710789) (lf 59928551710789)) (lf 8389566549) (lf 1135023662652096579)))) (node (node (node (node (lf 7158066364012550996100) (lf 105564794454062) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 140750642962500) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 9002839867066505691184) (lf 121510062301325) (lf 121510062301325)) (lf 16577880279)) (node (node (lf 5167751181) (lf 117658348077134) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 8560117987306438590472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 8707800060372300988486) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 7822230218758660702340) (lf 918844288031883336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 9076861010750892507148) (lf 12685058221) (lf 12685058221)) (lf 1876131) (lf 3482023)) (node (node (lf 1368103) (lf 1107970729880502284) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9076734915458884042774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389500973) (lf 107214061289518))) (node (node (node (lf 11074117765) (lf 117660630319190) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 1099009161364930670) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 1153030368069730352) (lf 61028197523471) (lf 61028197523471)) (lf 1007731)) (node (node (lf 95668115988618) (lf 900825490133680172) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802102669479) (lf 8707800026287440527368) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007691) (lf 1153055658985029712) (lf 1007691) (lf 1007691)) (lf 3440943)) (node (node (lf 100615985488019) (lf 123159530963028) (lf 100615985488019) (lf 100615985488019)) (node (lf 141300197744817) (lf 1153011674090078222) (lf 141300197744817) (lf 141300197744817)) (lf 7315693605) (lf 107213927677996)) (node (node (lf 11879637129) (lf 738675560972320788) (lf 11879637129) (lf 11879637129)) (node (lf 7047028805) (lf 9002803831672416895012) (lf 7047028805) (lf 7047028805)) (lf 16040943791) (lf 116561118781524))) (node (node (node (lf 4765048839) (lf 1135024764043100246) (lf 4765048839) (lf 4765048839)) (node (lf 401455) (lf 6051171642093026263048) (lf 401455) (lf 401455)) (node (lf 15034097864) (lf 7305793459875714990136) (lf 15034097864) (lf 15034097864)) (lf 17249001663)) (node (node (lf 401421) (lf 963875885051199534) (lf 401421) (lf 401421)) (node (lf 12953526453) (lf 7305649320498383061004) (lf 12953526453) (lf 12953526453)) (lf 8389369933) (lf 3342661)) (node (node (lf 828746454143238280) (lf 698134917183275016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 1153029266276384782) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 94568940027948)) (node (node (lf 1044936280432230564) (lf 1044925283906158628) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128107132035209) (lf 8707800041680603316260) (lf 128107132035209) (lf 128107132035209)) (lf 1990771) (lf 1135017070347386952))) (node (node (node (lf 10268778629) (lf 105565197156404) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864357) (lf 7674593206973476683784) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 7674737355146901635140) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 1008916279773954100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 9002839847275296391180) (lf 1564843) (lf 1564843)) (lf 141302345490641) (lf 3211609)) (node (node (lf 1351843) (lf 140747891343368) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 9076590799171296296980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15503777959) (lf 878297596391964716)) (node (node (lf 59926672416805) (lf 1044931880975925296) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 7305793449980110340134) (lf 59928820162573) (lf 59928820162573)) (lf 68727329169461) (lf 138553498501187))))))
set_option maxRecDepth 524288 in
private def p23721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36c6134831b065e0d32286c33b1021142e28684c30a151b2e39286ca9b5f088c11581ed014d36b605e81789b57115441c4da9900a21046d3c4f70a09369606980c715d5368e04580a69b4305a40534d9f81a62d8c3198b689b3b022c05d4d6781aa03840758ad2983732d40758d671835366e0c181ed003d366615581aa9b2f0cac1a44d95845a170a6c9c0130a6536462b58d8f86aa0e4263dc6330c7231ea534c0d514d136360c085790a65362e06086869aff073c1104ce38e521a224e3c6e10e4e1a1a391c011002e02ea23cc63d19c5108e29985e909ad083e2a7864f0b5e083c21186610a0a153c32785af0b62083c21386610cba198c23c89c705f60c1c18286751b1a1c8c6bf8349042e0a6c23e8d8a9b1b185423e82691b1a18b44cf4d8d82d627042eb89c4938f108c213864f0a9e363430a837108fa34544e3816b132d3636183864f0d26141413486749aff0c6c149834704411c8e18d82651afe343a33fc67f0e45362e30585230b8536261a9836a871b0d541c64d878e4e1b826c1c4c909aa10b2323c17b031d191631e86468853037c0758b0c882f036407380e515d50a3e12685c2851718f432242118ada1622107c54f0c9e16bc2d886610cc6083c0b382fb0992134c26a8505085a19d410d80a30692336c30a848105ca0462107c6630cc2153c32785b10b5e083c10d84170852084410f850509ae0c2433a85e506920a2c306420f8cc619842a7864f0b5e16c414785230bce360c27384eb0cea185418d8309041e336a6c2c3530a720eec1b54d838cc619842828675063636062e181eb06110a3e327854f0c161834275831f0a0a10b433a84d109020a541478349041e0c2223cc64f0a9e104c211866109ae179423c860a9aff0a4c1104d7d8bca135a6bdc6090cad35e6079811a9aef13f419d8668815702ac00380ae99ef0ccc67b4d7589d60dc421646018c0a18042994d73862a168c3254d6f82ca05da25cc32f09ea19c43338575063a13a432c858f0245103627a8d6e8813102425c840c9ae3137c2ce8ce29adf19c46b6c32f0cd10d4627786588247195c32c85e30a9e14ca08ec11d0012048a1a7c35105ea0d3a6b5c59507e50e8603883a09a1f09946874d69829a022c0b943a186ba12842bd83a09ac312846b04c1b983618c46284d678c7218b46104d65867219aa6b1c53b031d11ee23c847b09ad35861628d4e9abf178c16086249abb09c41644cb5996a31a43168c6e996b18e43188cb49ab70c84191819c9ab303cc0a64d5786b605fc023801e9aab119c26b4d53879e1a9a6a8c55108460e124dcc9b909ad1b7638586dc8d471ca43514d4f8bc618926a6c3d30d4f15c46a4467b8cf61a9a04ac16901291c0638b87009a97024c05d439b86ba0e6a6a4c35d0739351e2bb8d458afe093a69dc35d1a75350e0ca801e9a83138c46b4d3f848a0c2269ec1b50af215f43354d3b8afe0e7269cc181036934de22c85049a6b0434089801e9a6714a43064d3189d61202697c57b1a5b0d741d04d2b85ca09a41a44d2986ba15fc1d04d27830215fc0da46f18e721bc2692c5e30c151bd639486da8d031a0437a46b58e5e1ad2691c6dd0e161a9267dc31b19f51bfe36d87290dfd348609b81609a3f05940b480ba9a3b17e418886489a37099c6864d1983d6093a68bc56f0b1134562a4860d0a461622689c6830e693446680859f0e66176438ec6810e3934061898d009a1f0c6c1a446f9861e1be2686c2e506911a7e170869e9a17060c0c283089a1303e400f4cfb83d6089a491c6a90e4e1b62387c3f109ad1aee19185ad0cb5066e387845909fe139c223866d0ce2066c35d48dd8c7a33ea37cc63d09c617e4324469d8e5e1a72349c193063e0882342c0b702f119f607d8176887b0d7c1b084d6833723744908887087a24243d987af088e05940bb817900d202d441b8137025a249400f819b0226248a0cdc137124a186c3d987af025a007c49484e3062e049431e8d090c921cac39687330d0a19f434086c70df21c0c349871b0d6e342c45f81eb0146066c491c4af1245342e18b8261013203b4681807505de0bc40b182cf055d10f60588ce7110d066e494863d06f61224240846309a217942338433124a16642d5861b09e2125c30684c1063e066c21e822104b21762684c7b30f5e17c42fb8923090612242358d0786f6007a682cce10bb9340e2cf82089a03138c2cf864a99bb07ac18f83088d771aec46ec83719ee221a25bc63d062a167c2ec87190e361a1433e86f10e5a192c25b8cdc8d77221c0b2817702f2049403480b1017a022c048892912422374484825f0b7620dc09b89251a02186c35d4d0189c60c5c31e86490c9617e42cc859f11e622fc18f8cff832608a235dc3270e561cb4342867d0d761b1c38d823b0bb60bc431c82ae950b2b9406c8a8499fb0b740b04cfb89c6192267cc2e3022a058a67bc165026a05da67ac2e30c1933ce2a4858899e315541c14cef8d42030639386a8817f02fc00780c08e1f1164338833b110d19de33b870f0a2904e609c81608d831c7c3604ced84761c64675c7390d7533a6079801e99cf05940bc4ce588ce120a671c5d90c96338638d8cdf8e5e1cb266ec4b90885336e16f869f86320d22341c6830d3d2c465878aeb0b922c4266cc5290a4205940bb8137026a189266bc08502c5) (ReplayFast.packedGroup 6 0x193c305436b8d121ca436d85130d4e0f3c5e8835300520db41b58dcb08e637c4237840317c62ddc5f28ae1052a0ab401e8b9102aa36fa6f8c3531be1144e028817d0d121a34394870b0db61abc0d585130ad22f9435383cf17a237c6014836d1b9611cc6f88be3052a2dda6f4c6890e521b6c346870b0d5e01443188be717ca37a415382a91bee12845c84de982fa06ac2b28de89bef15c41ae839f0c4a0f3c2f18bd11be62f8a6facbd1079e0e72671cce30db537ce0148dca9be300a41b68dcb08de2f8c2a485929bdf170c5f0469182fa15ac0d540898d2202226f6c33b09fa199a6f5c22f035137a632e8be09bcf0d54312865d09162f842b183929bcb0d540be856b03560e4c153848b0c49378e11680c29bc31b9c6db81a89bbf2f8432e8be69bbb0d542b3848f0725376e19d84fd1add2d360be8b4c848301dc5f3868d0e161abc2e2824117c1376637a86e29baf07545db4dd5852a047a6e0c6250aea10326dbc70b0d5d09066e0865d17c908660128b7701e600a45e8835b1b5600844ee80e5019a2edc59a808b003e06140c18219061205bc1208db6843308642864dd3846206a26e8c64f1b9f16c46e6c5290c15372e1a9854108e20db26e4c63717c512ae13c8610895312a426584aa9b8f01cc69d4dc588ce129a6e1c47306d933c61ad8cf09b830ab46844daf8c7218cc5e3829517c536ae013802315c136a61aa8393024e1a6c3724da58ace12541c94d9f80ee0b36385868c85970b2c17e82cc9b3701540934d0982fa34226b4c009000a051a6b3cd8b00ed34262b0805b03550e661ae83988d371c5c34d42a580da0e72150c2a505ee0a8260dc4e516df13cc2824b13826e13ec253473788b2183a0a7c3d90a9616220a5c14f0022052a30ac0f30231183e27285048b6f185428d860e8b6b16dc28c85b48daf19b433446b98c7a137c04e8d730b46082435bc73303db1c7c35b41778bf217f44a0413f88aa114442440af810602141ed81ed027e02bc0ea86b90a160d140bb88048d730964185884104ce0c7418c8b13105e218440d88290bf223740f487371a061b5c35c472d8bf2191439687330e5e1c7c38d86b70bb203841044b4d8d521b840d480b31b2105e60f4823a815f04fc0f683dd07b6020c04280af02f2210258ac559033905e617d82f5063a0c644088b1509fa199c0bc842916992c5618c831d06862c525acc451096f098425b4b15983610a458a8b4d9ad2143604580a4836b178c30640af827e07b41ee83db00fa020c28580af0ce60d0c18c8c1b036a10a62f185550c1906d658a8b4d1ad105de17a82f71b4e13dc27284e91b6635bc19285550ab235e415040af83da0f741ed8083010a02bc6d38804815f139c057413f83da0f741ed807d010602142868b6f02ee073c6da813f0aaa36cc659413f86b610a45a68da9098613942738db31aa2201428f85170a320cec6b78d79027e007c05a85c31b5606d209fc13f01f20a8c1734b4d811602a42738b119b4e3672214c42901d6367a214cdaf01aa2d3c3198b4c815f0d6c6d480af09ca36cc6a885550852038406f8dae885336940758428836b36bc06f8b1082ef142c338835b1b52130c26484e71b662014057851f0a2e15646b38c1b03be34240bb82c5036a09145ac4d0986660cdc0da4b6f87b614340f6807d010602146da8b6e996713d42824b5786620b1a58acaed01aa2c545ab4b6f86b636a440284c3099236cc28f826b066e05e40bb823d16b302d4684830896af2d5c3198b58962b18e431b8b6e8a1b07b41ee83db0106021428681d5162a0294420881102d2022c1968d9a929b114422a894c962b371c5898b0d0c722be2589c09910352bb65768cb30c6e31a20c7c17b0056080c0c74aed8c7218cc636450d87ba0f6c042850d10222bb4589442981be10a42e98b0e96272104196834d19b6370406f84290c6618b45898b150aaa178c306865d0c9e2c426e0cc411b5e18b42aa8c490bc6183432e864f08252bb607080eb15da2104196834d19b618cc3168af315ea15542f1860d0cba193c57885c515dd36fe079811e9ad335a407080eb1b4b2bb43198af29ad336bc06f84290c662c4a6b3cd671b4a2b5c06f8b4a8a1b02142868d689b6f022c05c4d6983da01f404180851ad136b6045801e9ad335a44204d9b89fa05e26b4c34905b2366c0528811002e05a46b44d9b814a20440b4808b09f605e240fcd0b061217ac13b45938bc61842209cc43188a171462041ed87ba0f6c03e8083010a207c134831b1b6e36fc196834d19b60d240e782d906b63704110822b03da366c2c981eb0aa236b4414825f082616bc6e2884e9b8320bc6e18dc104460dc40f5811d10b220a4083825f16f6371e22888548827104c27e867c9b8b193c22a8dae8cfb059433e84d69b5b05942618dac9b87109c6e0c165014e368c00b817302f213ec0a64dbf9b6e02144084dbd830236ee2be81b49b6f207c1ed8db58ce2142a6d7cc470c66310240fc3db06b6020c0428db71b5e0bd418582f905f60c8c4218da9100a130c27284e71b6605e46a885591b46089412c82630c7a20e440f883b0b7636ea6d7c3db1b6e01f4041808509ea0d6c28284c909ca139c6d988051aa215646d782631b7236d26ddc4551ae136e605e81ed011608a26dbc085108136d619d81789b670d6c27284e70709)) (q (ReplayFast.packedGroup 6 0x1aea53cc41b07011ca623384a28e4f04b400f422b81e63752112c22505f208aa370c0671a591b6e1df87268d6300c439346978aee35221b5c58f0b5d09062a8836a8003000431c862d04822f1a289c6d50d610e46153848b029909065f28be70482000432e8be10b9a375a120ca7900020f2c084ca790a262e9c0288513174e1b846e9839114f20004316863317ca2f8c5f384a10bc62e440848b771b5e37fc5e8802904822f7c2a7864f0c19144e5db8dd2821300040128e0701e21a24394865d0db61a5c5f0872717a204242e28bde82131554289864f08de10a413c81088e4f0d4c29c8dc28dc3374c1c8848b14f200045ea83550abe014c1c986e10e4e1a1c3198be31c0e2ddc000862d17ca37fc5e8868d805201da1c8cdd314f20004316863317ca2f8c5f382bf174e05f42b080511a122e441608d4f0cba15ec5f08bd51bc20d5459a80691ab22ddc703868f0d1a1b5438586e90d5e0e442dd81a89a1300043168be50c662f8c15f8ba700a23424703807716ee00a46ff8bd09a13000415f8ba70ac21a3c34686d50e161ba43578d09054e353c2bd8bd50d330d5434c42bf8afa0afc6a74e119afa135c07d846c9c1f01cc69440f781ee135a6f5c17d046e06a21b6c35306d906ae0be81aa976f37ac0de8bb69bc305f457082371bc138362ba8dcc9b7701bc0c082c51b75382e2a785129c13011400f4deb800237ac7044dd39ba60002704c62d17c9381e01280769ba718e45e3470782fa374a37dc4c10df61c943834e058ac236aa701c06d1a5937fe2f18dfb8aaa37fa6f5cdeb000137de2c78def8c9e16ba6f5cbe70cba17345f04de999c601da6d4c49f1b51379e2b88ddf874635226e4c5710b112f761ae807109420e7a1cec35d073900066e48bdd0ae200041d1835d1bbe0e76033839c9bbf29e46ef800117ba152c1e08bd09bbf37245ee85710d9e00026e4cbd500022f746e483b503b629e26e4cbd5178e2f746f48001074e2f445ee854b0d9f0e8c2c4450989ea1422366c5730b11122639c86cf05e50006000848900ce29e403686cc904315c46f7448980022f7424481db17ba20840004dab82fa37aa410ca790912075c7014489891201e4032806300c201f45d38bc717220aa459a883303b22edc1178dab104112265e38bd5009629e42448ba70c2a2e4403486cc8c2b124430a4489891229e26ccc5c30a5218926a9c5471be12b862b1843f1b1d1b360668b348d5314a42e1461586aa15ac6fb82d2891301ac0e08b35019e2eda169c2a90d2100065ee800114f212240008a7917ba076c5ea8d99178e354c5c88355038e07645d38bb702fa017c2b58dc9010e0f742c28b4d17ca2b8416983930dce1c2c35781a90462377a169c0f3174e017c245814d054e1a4435487270d9a0b4c13c861495c32e9c2b5805f02fa2edc1aa8ae107261b9c38586af04be06a2570cbd116ee11cc0188bc7174e2d345f2805f176e0d54245863717c6178c06f80d30c4a2b8459a82a70d221aac39486db06d20fd46d14dc9806a037c5704d9997aa36645c88bc7038e07645d38bb7169a037c0698be515c22cd42b7808b1bce0a9c6e485e30c4a04dc05d4dc99b922f1a6f3cb4d17ca017c34886b10daa1ba431b80bb17c62f9c09a85e31bcd354e02e8d5289130d742b883d70739121624284c509112d3602f8b4c87070d6c1c14df78b7a0e4a6fac5190b8537a62b78df69b572d5c19883030499366602e8bc71aa70d540e38ba702fa15ac1548d530355359e17c824c9aa71ac436a86e90d3312441c94511806211cc078836d02521b6410cc7270d3100065ee8d67000208646f485110a1e07145d3805100ee1a3438586af035237ec5ef853d1aa5359e5e38219000237a40728bb71bea070403b8ba70d1a1c2c35784251b322e445f28de90ae20d74288850f09420e7c1e78bd10a822f8c2f18625054e0b145d380511ace06aa212c5110a1e0aa40d5436b86b60104212400197aa380c10c850f03822e9c000836a969b37742de8d9886d7014c03b86870e4e2d3459a8dab01160daa6fac05103822e9a6ccc17d1b31105614a811c843308640288e05174d0dae06c8ae0843308645ea8de9082a2f947028ba70ad205f403b868d0e161abc0d481ab05562f1c1b58dfb17bd37a62b8835d005237d22b3c5250a4e007a10cc053082a2f947028ba70e222e4410c841517ca014c7028ba70ace033406c8b3515c2022c6d580769b6f0adc1844dab82fa1a3438586af0352369611680bc8e230d541568da50d2216f66db86e6882b380c0e08ba703ae2f1c2de8bd5082a37a22dece0303822e9c02885bd0002014403b45bd8d121a3c34687290daa1c2c38886e90d5e16f46c849dd86ba151c02083cf084b109c1c0441586ba15bc4ee8021005236ac5e8854b079e0e7c1c08499093e109420a84d69bd301446f480769bdf152c6f74da98932135a000c0011b5208645c84da98ad601442488da89c0b0704701c0e5176d38060298ddc9aa7354c5e84dff88fa0a543084dfd811602f26fdc22d0ae2075c5db82311b9a2f826fcc17d00a236662b48d989bef18c45f24df18b1e16ca6f7c3cf0b1137461a9802906d937362c785c29ab305546ac45bd8ad605f40d4822d06aa16f22efcdd10c9e07ac34985b68b7b15bc6f285290bbe14542de8dee9b7f37342d745138bc6) (q (ReplayFast.packedGroup 6 0xe8c6d28cc50abe0e4c37485131b9e36ac6094dcf9b4a33146d7c1c3172d36965b883df01aa32ea5e2c5cd18ad1a665f48b1f1742369434c8ba99826070c0e38bc48d330e8c34c8cad07ae2ea4662469980b6022c03084910ad60e4c37485130d3136965d08be9163e018401a8bc918ae021c6d28c7703b60b946628bcd195a12a41d9849112492f362e68bcc9b4b018401a808b174218e431b8cc5199e071c2a48c1300b60aa46d286ad0d3636bc2c44dc389220eb41c94daf8a4a149c2b8801f195a03bc24881289b4b36940d24d9b839e074c5e24d7382d62e0a69ec5450c8e348c1b64d0187ae0f545f28cc497d32f2406f8c5697cb175c65d4bdb83b631da5ebc5cb19892e661ea8b98979f1c5c58f4bcd8d2e33325e5c6a303212f260ec81d5178b2e5c6624bad975a2e0a5d7c63919892eb631c815918ed2eae12180bc975301841ea8cbb0bae315c2e58ccd174b090c6fe4b999976175c62b81d5172f18e463b4b938c66333a5c7c5cb197509ee34486870d4603040c88647035206ac186827b03d20c9c33c86c9055d10d60288e06885f10bc2638434908b030459f8691002e21125c4c56b00be08c421b8d26965f00c45974b3f8ad6017c06086999b4a06a20dfc24b0af234e202ec05d0d3102be6b980af037e000259ec5d70b962ef20f9c1f30a652cee23e8384967314842d74b378ada3732599c633177d03c60788d9a965f11cc1b44b25866a0c2215bc2b7029916f614a847e821f15dc69640af821e0e8c00080af07ae07642c281db0b7a2e945d18631175a2ebc32e85cf175516f600085bd165e2ccc31b863116762cf459f85e30cba189459c8b928b7b000406b8bb517622d345c48b24815f000405785bd166e035c5dc4b8d89ca1202570c05715c116f600080af0b792e2602b8bb517861c94595c65d17792c9602b8bdb15c22f022dec62d0b96175c5de8bc10cba2f0a057c10f00fa0e8c00081d5015e16f459b8ba917922cac5928bd6965710e468445bd83aa16f4057810f00022cac0ea8d3c965701540ea83a30c722cac5e287110e4a2f345e5865d179d2cae03e8b259a5e2fa2057c1d5015e34022dec639165d02be0ea810f074600040578b89171a2c945c784390b7a2cac5f2865d17312c960ea807d1a5e2e5a057c10f164a02bc1f04d3d974a172c3178bab175e19745d64d0386762f4627e8ce6815f02bc0874b2583aa0e845f44ad189ce10aa422c2a70299043e4228ad117a22c9207fc10f01fd2f860168d3c964b201c5928836972b175c0004b93854e16f2598c49317812cae5c985cb17292c9e01d854b070106fe0e381bf166d2c96196817295a32b4400081d917c12b4668e8bd115a200d44228b251ae62c9c59b8b330abe124402e83930dca1c0468184b5166211c4316863916762cf415f8b2e964b34745e88ad1006a21146d781591ae62c9c5928b3716562ccc2b0805f09220e4c37186e50dea1c043588d03166136be6b98d019a022cba684c2a90b792f460008d7317a234226c8c54b04212f46033839f17a135ce06a80009ae313f40ba4d6b899a14125cbcb93171a18bc5cb4d03896a18cc2378d0299e311f46784d1d80ce0e6a5f4cbe9179a18b45e44d09875a2cca5f2c2a905562e5a5f1c3fd1b112b465688000837f175c0df8b2c908b0004684884503b2076c5d880d7165d211603180011a122f8c6b888450736000468e8be4908b21140ab8d6a9ae307546b5c0d5165d358e02b8e049ab715840d44bd1878a2cda2decbd10b7a1a426a8c5470b1134f61fe8d849a4f2f9c5e84be98c6218e45f44d1d88722cb42eb8b3695c32b842b58d11845e2f9a684cd0917c20002687c4f719cd34260ec800101aa3402681c3830aaa2cea680c639166d2b4606a80e115a12ce621c843716712f8e031839b17c600025f3c6e90a2606a25f2cbb50bae2f5a5f1c3c5075a2f5a5f0c0d501d62cb21cfc571073d2f7e02f8de48bbf153c2ef4a79887a384239cc63d1ae11cbe31e8d108e4b158c6f0461580be185235cc3150d71083e2c7820e8e43060469e471f862a340a38bc35b14f11c560268e048e2701446d5442580b61092388c05f0e210b4e02f82d28e1b05ec6b1470b8c7a35ca25cc4b90819193631e864c831b05ec0c6418b82f6062a0c8c17b03210d9e1a9836686d30d4c1b4436f86a60dba0d2c17d03490e4e1aa8392835305f40d441a782fa069a342c3370d091c2631e8d008def18f468e46498c7a19221c7c355071d192e31e864a8d630efc35846ef8e1a1bda36ac70d0ddd1a3e36a868e80071c2c00146e78e161b9a376c71f0dd91a5638f86948d8b1c9436246d18e5e1b4233cc72f0cf1022639780888da71ce436946c78e721b1a382c7170e41145638a85148e071c4c28a44c18e121302369c70309811b4638284c085e71b4c17946798da20bca001c67900052f76327854f1b9d2b862b5805f0872363a02cc05915c11a4602f869097ab0ed470042a586ba0a9258ac17f1629063e29f818e97a3017c6c84bc786be35aa5dbc32b1a1d2e9e0bf8d5a97230d6c6a840ff82ce03fa0fac18303e90fce1af83f2833b05fc0ce437f86b60dfa1c2c35b07090e7e1ae839e84ef061413b446d86c211b20bac16502e905ce0b2817291bb0c5c46e438186b60e021bec35b06f92dde2bd8bdc966b01cc69346bb89de) (ReplayFast.packedGroup 6 0x1dc29d80270d121a1c35180c10e1a06446ad830d03d2366a6d2cdd71b4a2c7a6ebc02f030e2dc4093808b174a07846eac24b01790aee0c38b71024e00bc2bb806d1a5a369458f808b174a07940f081bf0496373c15d80c309f635ba6e9cb71011601b409385771a5a00bc5658daf1742370c0288c131b9f06fc12581450185370e0178077159536be0178acb009e01da6d2c02f01b22b2a6cdc56100a2356c0d5826f064e0bce11d86c105e534a627a86669a2301b434b4ce39bd2372a36dc0251c0e338c36d4d0189121acc1044cf18a461aa25ebc02507820e425b8cbd716e108fe2ac823e999b0c242f3c5e704ed2f3e01e8120979b2f342eb83cd19752f1e29d818a978b15640238384971f023c5e34b2f8b2e07d2422c3410611049e0178acb024e2f3a374cc570c72072463b423f808e0e0a0dbc6871b0e0172093c845198a00bc56583cb108a33146668bc5005e2b2c093804d16e20144609804b047e37f2093c845198a049c5f5853b171e33340178acb00ee1a2434386a301821c340c881f70b9a315c66981b7182606f45cb41b7999a2114662855d1ab606ac11682d104d60d1c63b4127971e00bc565812716e2013403b812716e233344228cc5036e2f12093c03f02fe2e3c3748cad06ba2114662802f1596022c036801f01de367467880770d0e030410c8b2f091605040938ba099e300bc565804f00a22e8460981411a512cbe03680bd1a5a08b42bf8b2e97af00bc0668aca836f00bc565804d108a33146668687018206dc60982371ab52e3e3748cad108a3314666802f1596009c0148beb192e15645c78717879a1c5a374c6e90042010401f803d192e2fac5c1802f1596014c6cf8845198a333466985cd18ae14e435786a500621c3463b81f7068e09ac0de822d165f356c60946e9805e2b2c597802f15962f5c65d86e90052325c5f4c41b1b451ba6374808b17d12f8e29c8be297d300bc5658053199a2114662855d00ba01dc5d0868700d202f459f8c13047e2f12374cbd7197600bc56580530dd21a3c03b8845198a00bc5658027005200945f58c971706156420d8385172711f45c94bd7999a2f5c422c02f159621140728c5697cf152c1ec871780821c5a5f1c36d1b121364232840b0dda1302383c5650e0d2f6e0178acb004e07445f5454384fe150a353c0710d4d21160178acb108a2f3e06c8b1e979315146c446998ae21a622a1c54303212ebe06e8b1e975b15145f14ba9805e2b2c02881c118252e662398d3c908b33340e08c130aca00bc5658051039a2fac0eb8c77173206a402d822d046e2e844228b70973300bc56580270d5e0b3403b83a304562e64656422b805e2b2c11583ab0082325a5ccc02f159615c41528b2f819a2dc2422c0691bf91a6e1168d268d330f4c15244cb9a9a32ec1fe8b2e898700bc56583b1075632ec0a78c96845700bc56583a307620eac6e74211874a2b820c5c02b03fa191a018c03104fa064202dc05b055206aa095c4c3094d047e265850481e3111c64b818718ae2c7c112842f03fa0ff440b4055806615141c8827d0dbe19ec0c8402f9792315c0788cad1b362fac0178021007600dc01a8c9717062c7c1d3847303fa34f2017c05501e232b46cd822b198a018c01783a3075a0e9c0438cbb192e054c2a58b830e2e05ac58f402f80aa03c46568d9b045633145f580631792315c08f850f0a6a15142a18c97199e0f7434c8cf1038e2e0c609802f00be04ac0c586a1018236ac5b8816b167e022c58f412b83fa2c7c38b80eb1975047e1158cc517d604ac422811f192e03cc0198b8307221b7c33d819104fa2f6a095c22b198a2fac5e48c5704f204ac0a9815717060a84017854903221a8435280c10dba0e4464b83dd038e08446098ccd073f017c2b58706872311cc1b6412b80c62f2462b8087038e0f7c1ee8c131976325c02f856b15c200cc5b8819102561a8208fc0630d361aac3718845192e00cc08f86df0cf606441cf81c71826017c2b5869107220e4a1cfc15302ae0e7a422cbc918ae0f742a580eb01be2f3c65d469b80c61bd4351811f192e0f7434c80870322054c0178b82823f00cc1b6846f08e62e0c0a9811e8d33018c1ee808703b6054c1cfcc7704fa2e0a115cbeb073e08ac5cb439f9792315c010803b006e00d464b8b83163e11cc0fe86988457055c1d9855f00c62f2462b80870386304c02f8633199e08ac64b83db17c908ae1cf846f08e608ac5c1439f806614ec34c836d0db2030412e81a88257361c422848b072503c602a80631792315c0788021007600e401b8035192e2fac5c18b1f08e607f41cf81fd02561a661df8d3c873f0e8c69e40f180aa2f2462b8d0101e104ae3538cc481e3018c043815718ee2ebc03186a680ab2f2462b8ba10d322dc402a8ba9195a019c0788cc507ae071c1cf8c130916076c1178c7705520694356869b025503c607885611b5e304a078cba9195a03c42458b991a3903c65d48cad00ce2e8434c8b7100aa2fa458f80351792315c6d78c13045e06a435586ad0dea1a6c5cc8087175a325c078815919e231ea5d6c6b117592ea65d0869916e22fa458f8da51752124402a80351792315c117856b17ce33146888dc281e303c45c14dc389220e4c6e183a71b9f32ec64b854b0e2d2f9e2b583b317ce0e4a6d2cba109222dc402a8bc918ae)))) (q (q (ReplayFast.packedGroup 6 0x7fc3c68dad1b36132426a835b086607fc3c68dad132200cc1ae89930a7e15e417d859d0f32196c67981c70746191c4af86a500a6367a6d6c35b0806174c50a81c701b625ba6d2c35b1b4a08043c6840313b606ec2e98a149b4b261c0dd8d9b8ba6265a6bdc16702d21dfc3be801e9ae707fc4c34d2b82d2059406780bb1301346e27683211af5344e2a8854f08fd33a62ca84d699a7060c0c0824c999f05040a1801e8c0f07c412946038c06181c2994ccd866613ec0a28d6e998b148c28b861099770fa41f185711a5905ce199813502e532b627d813702e9082e27d81371add081e10582eb040d095627c866684a3095417f8250992f094c0de825698ef0cbc3388bea8d7307a412d86b898af0cac68d46b3974208ec67586b298270c7432c4beb86320b841a54be584ba07a42d0809f04112f6e27a8506979b0cbc337834a975f137c3254bad852a18325d4c1e91a01225e2f4846c912b0c641a548878b721032284c6710a1121ce689816c900f139418644c3910e130c17288068987221c261834f0ce222523b3c2f905ea0bdc0d6824f0cba0b22261c88704ce21cc26188670ece225c5d2c59f062a1c2404c87698e6607b45d04767912a221c3b3876909712e860f4825d04111c2e26f870a972f0fb420547038c360aba0d9c1b316ad000e00187029727167432544c3910e0c6c261889497070b641a44b7184de0b4414345ff8bfe0a1a58fc4e9163d2cfe15d8404963f13d43368506959709bc143c311050d28ee2aa8380938f19b428546ef8636130e13484c2850f0a1c36287310c911ba618d832f1a550a2e682828a8dab193c111439b863609941cd46a988ce1292330c3ed088518d60728a708c2b116c28545e588aa1ce22cbc31b0985156627b8cf68a2315ec1cc450f85460c0c11144db8692132e17f822289870cbc338834c8957136c2fb8648884b37042ba86a887370cac1a643838dde110a186c4f30a0d0b4e2728506859b15ec1ce42bb8daa1cd2115c3f309ad086611081ef0b5d084e57d8637163908360d6824c82df01c41cd412786520b6c1a540f180a20ed42b58077138e0e4a077c0330a86348c6e5402f824e2dc40778d11195a05bc10c821301e215b40178acb00ee1a1c060820d0b8614642c44219824e2dc40778d11195a05bc2b684c28427049c5b880ef1a2232b40b7802f159600840138029004a008c5ed8beb192e2e0c58f8c7702fe06ec1ad808b0456304c30a8ba1025301a467440ef874603c40948dc302de03bc1ec8cbb005e2b2c0138beb039a084a094c16f01de0f6465d802f159604a4109c0e918ad08360788b71024e08b41258c13036f15ac0d441298d0e03040b780ef07b232ec1e78cad16e2049c0178acb0382075c6098c7705a62e840348ba5175d03be0b785870746049c2b68b71005e2b2c64b802901de315c12181d7039a31dc5f585450b8614a409486890dea1a8c1b68543032211bc2558cce825303c46e140ef805e2b2c64b802907462dc40778cad025201ac0348c13174215ac0db83a31b5d04a60178acb01b62c7c64b80ef195a00bc5658029074603c45b881270116370c3438b3f017a092c60940ef805e2b2c014816f0746049c2b68b7106ba01b41e982cd1a5a32ec344868709161bd435180c10432372c667820d17d603bc5d08129163e0ff42658369170611bc021829901e60482094c16f0376304c0bf802f159600a40788b71007e022c00f80f302822e0c0618391045a143c0d440ef82de074463b81bb182605fc0178acb00520d4c0788b71084a0aa42888d8902522e0c1fe80ef008636b458f420d805e2b2c01483a31b96333c0b7858716e215145d6819107220db458f8279170611bc0458611007a14c42f2801f09f203cc25340f1824e05bc2b68b71005e2b2c025804f00a2014c5d48ba1182632b412581bb166a34441e983cf17d634b46e78cbb027a022c078416f805e2b2c66282bb17d605bc028830d182505be15d8beb198a1ba40b78cad198a08345c18be5024e15dc5b8806d1bbe34440178acb079a084a106ccc5041a2e5a166c02f07062b2a106ccc505762fac0e48c5702de32b4093857716e201b46ef802f159608341668bcd192e00a41c1cdd301b62c7a106ccc505762fac0dc8c130ac20a44106816f195a1abc6ad81ab045a0a9c17381270aee28e42e18cd30cc614a42cb8343061203d607a8276841b33140b78cad024e15dc5b8806d1bbe34b415d8beb005e2b2c1068c97005214e403b86890dea372c1b68ccf08de155c14c86390c2231dc66985e502aa1984253420d998a2e5c5b882bb17d601b466281c9179a315a0b7c2bb17d633140178acb070e05bc0108029004a008c64b8b83163e15645c98383178a106c1f3416f805e2b2c66283b70abe370c3438d8700ba05ba0dfc06b037d05be5b88cc50abe00bc56583b705762fac6e186871b0e0e4c2458ba1018228ec6098691054e01a40b78c771ab22e0c0b58b1f041a022c6ab82138db6325a106cba116e201a400b8b3e82df03046098691054e2dc4034802f198a0aec5f5812714720b3c31a81e3199e2e942ab8b1f1ae605440b7816b1706010c14c819d041a084c6664d7381e635ca51dc2bb17d63314186c1b9172d0aee6628b710162049c2dc802f159628ec0c38027057632b402983b71b4a01ac60981e104b2) (q (ReplayFast.packedGroup 6 0xa4c5e381670992134c0b489f90232270424084730eaa1d4c00f411982ce1324269811b0b7a04625e3c29313160c1c0b382fb02d20d6c6ab801f0442026439e4a0987460efc1e28a0593f227f44e7c5510e250a4e1fc89ff05460c1c17d84c909a618b45038633140a28242a785e30c9e382c306811705261204110837b0b691f9629c853b13f2011c4ec471388320e021fcc98b054613540b384c902d20fe4389801f06b627e44e789fd085a0ff41ad89f90a56151c26484d3141216bc3278a0508fe11c43f249cf931605a40b383f90e26007c1ad89f9005a0d744fd852b0ace0a8c2a3830705f60e9c4e7822113b216cc2a283f51b121b7c3478bc7169a25aa5e3c16507be130a5a6c05300ed273e1ae89fb06b627e41d3802d0a5e16241ef896b00a607440dd89f713ce01dc5a68687140e03046c38bde916710b42d94713931605fc4ec802b05f60c1c110852d07f2159c15185471aa216cc1fa871313fa360c1ee80dd12d51c4e1d1817f13b20f641e989f913f6151438986d91b111c4e0c089e700be15ac0b381650182361c02e8393139e122c0a882a70d21159e0b381690acd0fe61fc89f900420a8c2a3830705f61c4c2c788b312d600e401b822113b227042d9854508e60fd41b786df0cf6076c01889f68e271c4c4b588b381b2262a389c3f913f2262c18382fb0992134c01c8037044227042408473038e280c183830113ce093c3c389ad046e026445943f9931600ec4b580210e260fe42b985710ade279c4fd8a07091e03c2389c03b12d60f6406e89fc87f300ec4b5814f13fa0f1c46342a38546262c1fc871301b225aa389c03702d62702151c3f9054626643898a3d92ee00dc0b589c8918f05942614713854603644cc4465809a1b6a1ffc16902ca15ac3898d9a87f7266401d80d912ed0a8e1fc82fb060e089c1ff88b705460fec01b816b0192347c4d243fb85f60c1c11383f907fe22dc15183fb08ca100c4b787611479119645b83ff07f20bec18382270546119434b89710402231c4b7804502d6258a463c4d509920d8c1d38433118d11961fc83ff116e0bec183822705460fec26a84c9178e0d8c201843308c92f1e4b783d9147b174c4ba446587f20ffc45b82fb060e089c151820108c9272e064896088cb059443443fb81c625ca151c4d50992257c01d8039006e10cc51e85d3132e0a8c23283fb00fe205a232c56d07be33ca151c983130e264417d84c9060a134c4ce82a3090e119245bc0db1a551e7620183c31b111dfe1da83c714411d862b6814e8c5f05a40b2824b0185119623b8283116d0ffe183830107fe347c12943ff87f20bec183822707fe172451e8465007625e426a84cf0992134c0b48165019e030c4dc446593361354264816508662864201886887ff0fe402185c9133605ac4e543f982ce05a41fc83ff02fe355c317801f08ca1d841008da48ec3132426a8433060e0c044cc8a350ec2093c4f68231013e1e723b0c1bb0b9a28ca232c2fb060e089c1ff816902ce05fc3b043ff87f20bec183822702ce0c040b483ff08ca28f43bf8be1049e060400f8d73178e36962e4899a978f100c5e34d73813626625f0ca3d1af605a40b280c302ce05a44c481810ec31d8400f4bc786b6172450c4a3d947a35cc4cc446587fe0fe417d8307044e13540b38301099205a4219835b003e06041278787131235ec51e8465133128f60fe820113c126264c48233045e27ba4c4c4d5099e132426989ab046226e23c3c16902ca030a1ffc3f905f60c1c11384d502ce0c04264816902ca28044c58a0313b20ffc101843306b6007c0c0824f13ce35ec11b80c313590fe617d8307044e13540b384c902d205941fc8a01131618bc4ec820307fe10cc1ad875f003d0ffe4ec820302ce05a43bf83ff080627f44fc835b003e060428f8a3d070118be4c58a0105f60c1c11384d502ce13240b4817f1aae007c21989f9080602643c64465931226044c3822f03fe35ea1fcc3f905f60c1c113862f02ce05a423281ff0402261c0bf801f1a3e14ac292828f860e0c04147446585f60c1c11383f908ca132426a84330efe059c17d84c902d22f1c00f859d0f3219643378786978f0bec264859d0f2e196433787828eff059c0b4878b0f1a007a1fdc77f07fe0fec4c8477f932a100c509476182ca1d8226cc99501b625ca232c16902ce0d6c00f852d0a4e0c0468f8cd30b850fe617d8307044e18bc0b38169133227b41fc801f02fe147c29389e103fa136450b877f144a2f8423286ab0d462f1c2c48a3297c305fc4cc82fb060e089c26a84c901361e2c2188a3d87b20f6c0f0477f9a920f441e781e089b30bec183822702fe27844cc81fd09aa13241b1843301361e2a232c16902ca15ac02f846487f30bec18382270c5e27b44cc85b902d205941ad835d142e2894016856b00be0fe44f081fd0a8a191c26c86a087f30fe451981d31479136606084659b56366a1fcc9ed06ba289402f856b06b6285c016895d060e0c041d485391b4a1b74373836d1b122f846c7839309b20fe423284f10da21bcc22180b1045e093404f877e9b4b017c2b5816902ca1abc6b18d9b8352378c4db4a3d81b625da317c4d502ce13240b48181003e0d6c2198d9b133236944f081b90376283c519862f147a197451c4da583fa026c3c64d9b899213541ad84331b4a) (ReplayFast.packedGroup 6 0x10e451347138e261e1c06280cb12e51e1e4af80d113291c4e4b0898101ba26d22adc65d024510fe2bb8dcc854710fc473418b892203c208cc02d0232262c06c80c712d601844d6411981ca037c069895f00c22602016c2fb060205940168119010a062c0e783491009062e0168119010a0594402802d0316046404281650546116440842a385460bec180834d060e088433785b48233046406f811902ca130c2ad878701a626022adc2a3005a062c2ad830706021e3c129824f13461c4a3c7c2a3005a062c2ad83070602347c34b824d0e27071c4c889970752264a2fac713077e17d2389ca11076628522fac3a71445156e2a8803b07b61c4a26cc16702d20d6c01d801e8317062c08c8d1f09b2035c4c044d98316038c08c442d860e0c042fa43fd82fe00e400f418b932a037c08c411d82ca1d7a016c119005a13642ad818b07ea046408e802d11660a8c183816705f605a44af83fd12de355c1108d530b15062e1518119023a00b445984d502ce13240b4855b0316259c6ab842d0b1615b40bf85470b1e16bc18284d312fe193c32e866d0bde1fa4299418b85f60c1c0c382210ab6257c08c81fd05460474016818b1166151c26a81670f26258c3c7856d1aa6360c45d80450b1235d408d812105c607723c7c97102ce05a44bc843711961e3c3c88e091b051e4e08c858b05f60c1c0c3822112be04640fe82a3023a00b4459854709aa059c0b4858f0ada354c2d88d8306b616246ba8373003e1e4c23a898592fe193c4bd48bb86b615b40b381690302007c1b985889167266c4ba48ab87820f1c509418b805a282c1ae84d502ce13240b488ab1166355c216818a91670a8c50588ab0b1e00b42a384d5060e0bec2648221104222ca455c55b005a25cc08c858b8b9e25e22adc119005a266a0c5c2a30a8e0c1c0b382fb02d2163c2d9822102fe350a016c11d023228242ad8119060e0bec180802d0442162c4af81bb0315218e2b7866a8b1704642c589848beb093c3c345df804600a44c8458b85f60c1c01682210ab605a4183830102ca030c0dd824e805b0a8c08c848701ca00b22a0cd330b61121e2a384190b6614840a7402d8ab6257c08c8307060200b40c5c24f03150a7e21f8d4d12e100b608c855b0546151c4af88630b6a16c42c5816902ce14b4295801f005a062c0b481670546151c2d8852d0a56007c29481bb009225fc2ef81170c19062e3c389ca805b25bc4bc830706020a7c016896104a608cc243402d87ea1a644b88563038a06ec4b6897b0a8200b41a982fb060a259c14e817b03fa09fc0c588bb0d421a9433b86dd0bea0dba243c97b05f60c140dd81c512ce25b414e81fd04fe22aa14fc96f12f615044bc830705f60c04264830509a625a412782310f0e258402b8a1d008607444b18487053e0a044b64a1d92d2259c0c58cef0e0d218e4bc83070602218c0dd824f03a206ec4b4823112fe193c4b6896f0992134c4bd8a1d008606644b18487050311dc14088d8943b09846bd486390c607144bf896d0c9e18dc4bd486392ce07f44bc8307060205944b4824f0462218a45bccef0351156e08c82a30b1e282c2ad88b712be0324317896094370ed41e08a10930f009c0118986916f22dc08c4a0b823a0464504c99701b625d24dec3e50985156e2b6855a8e2b347c126455b860e0c040b481650b8602ec12643c98b7a25f208ec2a3060e059c17d8169023a1c541e489bb1aae08842ad49bb87461a5c1e58971075225ba1e4c11d07920f144b943c9879604721ddc3bb07860f2450943bb92e60eec4b74715823a0f2c38a49a3860e0c040b4816501863514152455b8aa2156a4cfcd3b03c1266e07480db1329261606780db13011c564bc85cd023115862e689788527189c4bd411d82320a8c183816705f605a408e829312de15446ab82210b9a25e42c7863312f625fc32785b08ab710646f8429382320a8c183816705f605a431c86330c5a0a4c6ab82210ac2156c06d899c8ac3036c4cf455b8ab6382c06d89a28ab72614327855106b6059c0b485b10b6a14b468342938992134c5058a1b143e0a4c50e411d85460d8c31c86330c5a04741fcc4c909a625b44bd897f12fa0a4e2a78e0b0bc6193c5d68480823b0a8c08c862d0c7200a4149811d0db203042e6855b0ac21c545a683f88e2b266c2bb857b14811586028825f0351156e08c85cd0c5a156c2af856113360fe65138a2b0cba28b2149c0290c5a18cc29c86890dea0db42e684af0e2a157c2b080290a720db4237829306ba0fe238ac5cd005214e434486f506da11bc4dd86871b0e27c438a8292937729045218e0b147d1c561ae85cd0d0e030434486f50a720fe438a8051035208b43c389bd0cba26ea4f8c0530725266e26784d302d234b44cd89f1094e29044cf8dcf018a26ea4cdc9850cba03644cd498581b2268a08ec0290a721ac41b68dcb08de047406c898e823b036c4c1899d052a04740aa8077009e26124fac299024116f632e897e87f300a46f98d8906da0fd423783f9147e291432e8a4687f3153c1fc8a411bee29221fcc54f0bc6382c52189f50b1e3632149ca2b145a382c514411987f227fc08c863913ed04661fc89ff0546059408c82931412130c04282a307f227fc1498a0902ca130c0b381690ea616f400f475386b60d741f245bd87f206040bf81e08233))) (q (ReplayFast.packedGroup 6 0x2b410e81e087a316cc1ae811900ea00e40b480210052009c01288cb052215442138385015a08741e889be8523276c4e18553043a067414881e28b67046407285b313f519ee1fa8421084e27f46c289f88bdf00e40fb821d0e1a27622adc1690ab516ce029803902d2156c01c81690b66029c1c880a507ea109c4fe81f7043a27e46c289d90dbe19ec38645b38abe256c04b8041007e1f944fc89d90b6602ac0fb870d0d421a946c386dd1b1e0e4c6c483ed09e2112c5f145b3808227e43f2855f00720fd42108d8913fa1b646c384511b1d15e621084271425156e0108029004e27e44ec84270a77087405644ad8ab6133c180830509a617bc3278666835f06bc1264495935201644f1441b879a273a1ffc5650e0e06a411b89ac87fb0f0450a43fb818e257a1e8c47d0c6627921d7c5791b990ea606680d913010e462108da0854705943b8427b8602133c3354257899e0c1c180825709a612944d389cd13a227544eb848f046e0a8a10ac5470b6507260b381690a5614b400f418b899e049426984ad06020c1c12689fd135a27ec4f38a03140e1e1c11b849511cd01362ba85c280730ea410a8a2f009a25dc1ea8a2507be28cc2af83a302ce059401c86d91b0e017431689d3147218e40318a0f0582055c0a3403987520854517804d12ee0f7c51981c9142e00e44f0854500660e8c0b3836d072211bc4e48037023605641d7404d809a289402981c9142e00e44f0803307520e8c0c589d300ee0ea403a804d03920f945128a17007227842a2803307460bec26486890d0e1bd46c38df306da2f5402e8a3708de28e42b185490bc628d4305865d0cb1062e06689b700d2347a026c1c9142e00e44f0803307520e8c02680770316272401c89e1042a28bc1d483d31466072450b854500660e8c0b386890dea1a8c1b68d8903221c342378279179e027c4cc418b842a28bc1d483d31466072450b83a30db60136025804d0edd00e60c5803912ee001401f8999018a1dba0c5c1c9142e0ea41d18215145e09ec51983df07a625dc512802900a607340dd8077140227b4343818b01820ffa13dc27b12ee073c1d7427b8392285c29c817f07520e8c0b38169005209ec512835d003e012c36d89c900ee1a2437a836d1be611bc4fa8a3684f7157c0e48a170a72036402981c9142e00a41d483a302d205944cc827b136e029c68f83f500d6362405f89ed0db208b41fd427b933205a406789948393085451781c907a226620e4c215145e0ea41ed897707fa09ec4f0816902ce355c01183cd144a014c1ec8a330abe0e8c0b280770d0e03046c389f100ba122c4e9806900de26dc4f68d630d22280415381c902c6052a1fec27b13c2011c10a8a2f07520f6451981670c6628dc23e89f484f7085451783a907b625dc011827b1392011410a8a2f07520f6c4bb802307b228cc1fe8633146d0ff613d89c9042a28bc1d483d91466059c23e8121052a0ebe31c8a0e84f7085451783a907b625dc1ec8a330a760f3451280530abe0e8c4ae8e070d0e18cc31c862d1b0e28dc5078a3913e20174245827b057e27b21d4c3a9118e0ebc4db806d00c20ff21d7c3af142e085451783d1018e26621feca25076a25da1fdc0c10351062e0c589d300d2033c4db43af82ca130c1d783c112ed0ebe1d48067074e28921d4c3af1466106c4cc83fb142e0ea446383c314790ea668f83fb142e106c4cc83af14660c1c0b382fb02d2231c1d483c3144a25dc1ae8697003e0ff4114877c87f7106c4cc83af14660c1c0b382fb02d20d6c6ab822907f6007c68f877d0d2e28941d980990f111df64db818113da0c1c1808a3504ae08dc04c877c8edf347c4db43fb87f6106e1d78a33042a28bc0b283d1142e106c01a89770786130a20dc3af14660854517841b144a1a5c51a855d06ba0f4450b853902ce05a42b380a51196007c15281f713da05fc4db89e100ae08dc01988b68d3733bc323441b875e28cc0b2841b09850f4602083d08837085451783b7075225dc50b803507a3106c6d043af842a28bc6a68a2502ca130c1da8977060e0bec0b481d303b200b41118035014908560b381691166266434d89b711760d6c020899107a2289421c82150ede0ebc00f87d503b21fa21d7c991042a0ebc0ec8a32875f264403189d300ca27b410a869b136e0f445128439075e34240ea8a0e8edf264445d876f00fa13623b7c69b136e0f44512843902ca1dba10ac4471166266410a830705f6264a1e8c8bb11662664020899107a2019c3c949918d362642465c16702d20604039801e9177111c26484d508561a6c4db88b31332368401a88ca8d3722ec34d48b7916e191a34dcd1f00d627b44cb8a0102ca1a6c4cdc243017d1a6e512856b00be347c03089770762059451a84370d3602fa45dc8b31332111c4cb8a01117605a40b2806d04c602e24cbc21511662664223830705f609644c9c22311771354264816901560294020842a842b22cc4cc844709aa059c2648169007e22ec4598999132626dc10a80d71401085601f81690429264e4598999007e05a44c989959402085610a80a4932701840748976932326dc465c0d112ed22ee6ab842b1b4122ce45980dd12ed22ce06589b702d2059403080ba87fb059c0b483fc8fd30ebc51947938ace35223c8c9fd14621c1c4f5478f89c60c5c32547878876) (q (ReplayFast.packedGroup 6 0x6be1088307060206bc01c803100fa25ac108896104ae012c147806f12d21c940db89790d5e163c373804d1bba25f2147c387099e134c0b28965094a124443c4257845a08cc1178979075e25a2108c11900721c540028391006201f438a806d12e201a44b2806b12d225ac4b983ad17121c441e489788317232c0dd81c5007a259c4b6805512c5042617281dc80fb01f401681651b3a01f4016853b007213540c583a31b42109c2328169014a07dc1fa839107760ff4084407d80fa062e08c853b0072133c26981690722029426a824103ee0a3c2b3804b00ce01940308063094a02bc15185f50ada15bc108818b04ad0a8e0b480a503ee36841fa803909aa11941fe8494851f00e429d816904820e440b384cf099215e4147847d06ba007c28282a288fb368401c8169014a07dc1fa84d50bea119423e89df142a0ff62a283fc851f14ec6d0803902d202942d381f709aa0e44025806700ca01842fa828f042211922bcc0390a7636840b480a50b5616222adc5d712e914ee0028035005913560b4821d014912565088a1313d22b844d8447d82d2029c1fa80a503ee11f429c83fd172911f62eb8a1287fb00cc1fe446593b227e40198464885b00cc2a28bc906da0fd42378dbe8423084401c8169014a0874216421189aa133c26484d313de28645188a27042226e2216c109077601cc35080c10e0e1e4406b89aa8777284c06b89b08213000406b89a880e700cc2a28646806300e40188109077601cc50d842d0efd0eee08483a30775042601881090cf60462148c16506c61b5a084c291021211f40748a2088fb11f468f8579052111f6148806d0af1092e2b88dcc821300c403981670212008c012824b130e260c0e8898f08fa048414c849488fb01cc1258109004600944c185df130e07444c7847d092b18dc4ce424b807201cc01881090496009c148849501d2000224ac03900e600c4084824b070e01d40b48165043a02b421386d68497009c0148169085a177c4ed84210a750426018803902320e4408482910062092c2bc806b02d2059c0c0801f06b60e1c03a81650dad092e183830102ca093c05f857882130464148803900e6151c2c784950b5e16c4210821d021200e4210856d0b1e170c116855b049615e607486da8ab700e421083f500a603a44f58579036e248c5e4410980ea03a40844495807204640188169014e16b405243ff802a364a148c03905220ffa232c03902d2029c05283f503ee08744ec854507fb36246918646852311941fe807507c6046401c80310521119601c8031072204621ffc03107fa27ec1ff88c6885b0f644e743ff87460eac1d88a0487fb00c401c83fd078e0f044fe841b13f10ff61fe806d135a0ffc062898a87ff0ff4180835d0062232c183806d049a279c02880730ae200e42ad80770d0e03041ff8dcd14050eee03980390ae2231c2a386ce806300140168041077627e41e083bb006227ec00283fd80e600e41e889fd01a2347c4d64031800a00b401e83bb138200fc4ec804113f20084005800d007201cc2a38053006227dc0e2846513ce280c216872513590eee002802d007e01040108073077616cc1fe862f0ee207143be80530f0e1b643b7807700621a1c6c384948db30014016803d0db11e1e06789ae806300c46cf86a48efb033c4d94771800a1c5601681651b391b5e1f184c28c5f0014016804114350ff603985b30ae60014016800d0072151c2c783fd1b1916ce2d98005005a002c006803900e6151c2328005085a033c4d545b387760014016804100e600e40cf8051143616cc21689890c5e1a1c0608707035215ac513462f804201da2f7c4cf06021b5a2d9c005005a002c006854708cb163c2b6853307fb0ff423244ad8ad6349a1fec58f0016003417d84c909590eee002802d00e600e41dd83d10ae200f402083fd0b6603a44e245b3808222ac0288e070d121a1c37a80c10e0e2f5c01f80390a8a278c005800d0a8e0bec264858f0a6612b4232c5af014616c21fec0e914250eee03980051a9a0ff41dd8073000a00b401f803d008203a40e2846480631514018446594262714000805514190ff6039803907a203a44f543d18ae2151c1e98588877700146f3807380ea00e408c8073074609041e883b707860eec508867b000a00fc4cf43d180e6046401c83a304820ff2039c07301ca27fa148c4271b4101ce08c8075007205a42d9835d07a201cc0108029004e00944658579052202b438b821d021101ce1e885b3023201cc23285ef0e2a11941ae88cb0c5e01043b845ef823216cc1e8807308ca00e42f78717146217344fe45ef93f217bc3b8c9f90edf033c4d847178aa21c5a232c0390af200146d0407387a216cc08c803900e6001403683910edd01ce03985b308ca1c5601c843f860e0c0438a843e88cb01cc1e8811900ea11944fe867b007e078233dc3910071119606784648bdf02c4232c5cd0bdd01ce1e885b3023211940398d1f019a26b2232c46500e6033c33d446586ba232c01f803d00e618bc36c84650edf27f436dc0cf1369119601c8421015607dc2328b9913511b664e080cf134919ee68f85ef0b9a26b22f7c4d5099e13242698d1f13710f461e881190082111c03a816507d2130a1e8c11907a21b6401c816901d202942f78d230cf51b662d9835d1196046403a803902d2) (ReplayFast.packedGroup 6 0x3140688aea850309c414041a391c2096c46241a18222159a001c1a30342000a269c4d3040915ce2b98d3889a7040426946db8c4a0a8a36cc32d19cd1b5e196869e8d9f026446b46af81ba298a342c56d10c519ee0f58263044515e66f68d7709fa15d42bc42c784e20b1a205c455081518be6b7806919cd189e5308ad301ba2d2a2efca61149a032c54545bd88da135a146c28d061116ce031814c8b5b09a466d406583ca077c0328dbc885b13f419d842c8b4f188c33545a3826e05722c5c115054115f62e08d648af310f4091456783320a822b0c3390b82093c2be82a28abb16e430b82a28ab70184034815a8a77160c2ee44d5898a134421944d3830e0a820f7c1ef061112b60998726892b0e245b042b582ce09cc66e423984720bc415a43f9816e0fe215dc70b05760272243cce701160e4223ec4fd19ed11966738091072110fe04d86ed05250ade27582b6813b137c2d1809c8873006c05d443587e20e42216c72100d62f4220dc5171be90c1e18481ef0b85069e06081a683e70c0c17c830703e50ff618182f905390fe605a801e87a3167c46641f39a1607cc18443c984ea0c221ddc51b0a2e18921d7c06f0e410e466b78ce700d202f21b6c04107090d4600b814c8663108422e42ed87d21b841f042b786e210aa159c09103e90ac66f6804d1aed0a8e27e833b0cd50a7e2e0853285130a24114409d813a0a4e2258b96852311442ec428f8162339a140c333061109ee092870284af16745d741b3835e06ca129c3cb0869092e07c82b68317098c0c541b780be06da120c31d179908461e08df2841b0cb468741cd8c5a31ea0e4c1650d0901662aa805883770f745934047808e2c520d9c4fd1aee37b467b85750c4906be196820a83170ce42e081b11a31046627b850681df0cc410640c3826a0ccc16340ad8b5a0d4203ec2b305da0ac202ec0511ab501660228b3a80ab00cc2a2836c8063153c6df402b80fa00c44ba805512f200ac2e58972805700c44ba805512f21574010803902ca02b407782170056259c35086a51b0e1b744bf805d12f6030c3278529085a182c4b7805906ea130a02ec0310c6625d202cc1c9083625c402e805912ca01a44b040ef806225d431c803112ea00e44bf86330c5a25ec1fc864f083216d2056c03112ea00e42a7863312f5015601889750072163c2de897d00aa01f405682930187008401c854f0c9e16c42d781f7042e0fd420c896707fa25ba056c055006225d42de897d0072189c107897a80fb00c42c1897480ab16f426783010ccd00ae0188975004200e40fb821b042e257c4b3802b0e1900c601c8547015a15b43678031007202b42b6858f00aa25c403e896900be3654256403180720084056856d1b9a098c02a8971015a008401c856d1b9a090c4b0843912e601f44b4805f045a06dc35581cd12ce163c2a3848712de1b3c01840ad92f202b413d856f00aa25c403e896900be00e4010854702d205942c483a303ae25b40778973086e12b4684822d12ca01a406140ef804200e42a3856f03ae25b40e689670b120e8c02a84cf060a134c0b48165029e02ec05f896f00d203bc0d984a51a9e25ea056c97900aa25c403e896900be00e42a384cf0602258439283a310c6162203ec1c10041015601081c100720f4402a806d1a3d01564b480390042151c4b0805700aa25e42b28237035207340eb86ab12ce25b437a86a312fe37241d183cf12de151401980ef00e60db44bd81f708de2f7202ac96100ae15c401c80210b1e37340e6822d12ce01540d48569079101564b980390d5601544b789dd0e2501561dc803180661bd43518bc900e60fd40fb8214804300c403e80ad12e2015401c830104220c1c08c824d12d600844b9824b0b150466018807d004225cc02a8119007202b44b889dd12de0ee41ae818a815b01f4018802112e608444b0896b0232059c26784d302d205941c38439075a2b844b48181015a25bc1ad8041003e01bc4b284a50922227a056c973075a0e1c148405580fa00c401089730ab625aa010c211006201f408c8039060e0c0421080ad00aa093412981af12ea06ec4b8835d11961c5c010803d007e25bc4dd896312ce02ac23981f71a7906ee018807d035e25d4108830100aa334c056811902ca0e1c1d981bb008226f20ddc16702d2059400f8753098506be01c8211060e0c0402a82530b1e0934056803100fa0464210854703762f9c6a68d530b5e259c4b7897103ee00cc1d38d3d08e2261202ac0ad042200c403e8039035e09042b981bb1b9a07144b6811917ce25bc4b3818112c225ac0b3816912f208cc14f825712e20e9c3cf8055003e00f44b1425792da2f9c4b7857305f6132418284d306ba232c1e9803d19e6258c240829b050225ea120c03100fa25ac4ba8561035e0ebc01c41af815a00c403e821112c225ac01c8969045e015c0d78971036e1abc373824112ea0ecc3928ddd12f238344be4241806201f401c80ad042225844b48057035e25c408c8be712de0e9c3928b3712f106be4b5843f12f217341e88974815b00c403e811900721084108896b060e0c040b48015000a012c05681f7043a259c0d783a3048225bc1d383bf00e625c44ba86a1119603044b4824d0e0e092c4bc41af80fa00c408c8039000a05a421080ad043a00540b284c3035e25c446583d303c1))))) (q (q (q (ReplayFast.packedGroup 6 0x159402d40ef866a03ba4c3c3b507960f04640498589f2135a4c1c3a707662aa24c0c3bf156d25fe27485ae86bf0d7c1b084ff12fb140426b4979874625de292851d0b1125d62718b3f0f1d25761ad836112b910f627a843c8b67055c2d9454f8a9e193c0da4973890228ec24146478a7e191a4b8c631195125be27a845e8f3b066c28343c38a720f0c6e845379bd23742011c0230a6e1e72346c3c30d1908fe11f8459178925ae67780728c8f07fc323496995ee039452e411b82362fac090451189ee0cb46b74307863e3374183449f893e14424b3c27d04fe2e1a37dc061010d125e37d849692cb158c33b496384fe323a4afc4e70a0d2576272847e91e31344263847e90cf219c66848b389d611fa44ac001197e09fc63848738066150c691836e90cf11c464c481f89ca3392144c31f06060a223b7c31d0ce60d32396c33709fa340c6b7812d07f11c862b8839883430b8c0d0471389ca0462074c0270001035607380d514dd035e56280cd16d503262b380cf0192035c52940e381d2038c525436d884e0db2370c3210cb50bf617e82f50539180e0bf86028d9f0c646cb46cb81220c2207fc46b01fd0a060b282808c07060c11145eb8b3200822dec1ff03fa2c3a215c3210c06196a20bc5eb082e03840758a4c84eb13bc215427384e609d42de46bf85c6045466b46b382fe1aca07fc27301fd1ace0c081dc8a1f0c7c287437d8aa20df21b6c55106d909c61388b248caf0eec692464d82a635ba322c52308d9177e09b84a4858f01a403582c68aaf148c28b860a8a83219c259886a86a3003c1a840118022001409044bb89da180432b42538bf21dba02ec05d1b16094a211c5570c1902e647380b90a650526034814885870c2415cc2c3057106ce2ef84230f8a1f244488841067613f46b7812d19ee35dc68181bf041637b42ba862f0366336431285410a36065403f832503c205542c486451976010425d464588ba053c05180488bd7105c52980df1515177e211889110820cec27e8ded1aee169c3c444bb89762b1c0708a5c8977039c06c8b16884736c40d94421800e1b821ffc1571add0c4600380050175092621e842281730ffc00d80b88367092444883111a0635dc42084fd19ee06fc19d8d6f025a082c3178ded0aea1e4c0b2871303663364312851b0a5e14c42f58309064222dc25d81570a82108401f804703a222cc69683e508bd108612488911a0637b46bb8841067613f46b7812d19b215d467b820b0c4a14bc298854103661c4c0df83110a3605943c985eb06120c8445b84bb02ae05542f1862f03c21624696842100920dcc39044218156010427783e3084219522a0c3f9009912ee1928ba700fe00fc542432583be077404285888623169c13542498366092440882e50481092619781b3063a05946f68d7709fa09046818d6f04921e4c1848895057303e425d42498492177a0d9c1b3057222440b28ded1aee13f419d8d0319ee35bc0968793064a15044628311128d1506448833b09fa35bc0968cf71aee340c0df85a703321f243e283f883330b8c0cc807f03b90c462cf8315112235dc68180b10b721c4c04c890f06222382192c325103d12ee2f5827683670ae41978beb036622e4483888304c2167c18a8d7709fa340c04c85b919ee02c417288f1069e099c46d831183d20c9c35941b3865e0ae40d988d70d9e09844548ded1aee13f468186170b7233dc6b780b1123a049410288ef0b4e231a102c26f061e07a4193823b05e61af435f84bb0d3a1ad4365816d040a09f415741b385720b94188886d1bda13f467b88bd0366178c2fc82d118f90c4615c82e5069e099c188887b03d217e404c864486230ae42cf82e5069e099c1978beb1bda35dc2ba84fd0622138c04c83910b86373424380070a322bec0ce8ae304fe09f4439864c8573210440888611036167c130832f112a20bc15c88290b4e150215ccd770b7207a42cf8261062a1cb2124c2b905820c241248d708bbf0ae416083090bbe35c24adc4510e5d225616f88948a8317e42a0494f827601840b0492389f637122a0cc5d0a82316221ac4cd08691936188864c918f0b941a743d187a2253c2d088d687a316741e840ad864602b20d6c3230611030e0d682dd018510c62758433118e10c2473c019002602e22bcc33b02ca342c2bc8658919b005c00880bc919701d40ad48c786e2117a2bcc5a50af122ee2348624916f23ec168890e91672a5c57b80dd189522ae07c8d6e913f0ca45c148798622095a431c17f0302077a3f4c195014608923f2c035014d17ee1968d0c8be70e8c22f45a79aee090c6814515866a169a221c5f30bf61452123c5bb088503be0d680ef04a20c0c12347d5848609aa3cfc3090f2709242ef4791983e150460e478999b201322a0c54f0a8110fe21f87328f0f153411245ff89c6041c2ff477f8a2e18323bec0f904ed1dc62a4860c8edf138c14347538032002c053472785c20902392caf9153a03145aa429f8b7e0a7a390c62708ba253457540a9801e0014054471786421824276865a822f0dec08b8d308e2b21642598846872b0e541f3471384c22312388c5290a421892123c65d048d191618a82610b3e1c7c35b8644848f091c164470d848a2d5a385c4fd090d1b9e2758d548dc3001405e46278132026c46645df81222cba2b3c5df0c4e) (q (ReplayFast.packedGroup 6 0xc7401641098f2a042433082e5085d04260c1818502120c6408e8308821310bc084879503060614359802d805a0c22359c3430a3e14c4306875b18ba174c0ed8cc8885f04243ca85990a4e147c00580190d661e5c431859d085e1e2a359c1090f2a167c43185990a4e147c00580190b421fac217c58907ba0f7c052842e82131e5435987990632147c29881090c1a1d040bf8c5d0e7a2fba3ccc6b306991cf60ff873c8d671e540c181850d660c24084866102391ace1a186b2821306040bf81088f2b008468583190a3e14c4306800b0032029429685b10f2a2bbc62a80990eb51e56296851f0b6214c430680df04c21d6c58e402d8016004c00c80a5005917ae0c181850636180c2f583088eef0cb418e8d0a8ea714b428f818302fe1d4c2d78228892b1e6c2968527002600642738da7017a170c3dd8459195a02cc2dd87af1a9212543e0473b8eee167c3af44398e7610e2281c4590a051e360058019014a02b43a9478188b2142a3bdc26b03b91d6e3c085f90f2d1d063a085f90eb519862cf875a88931124330456780fe06540ee40e387f2340a06dc5711c0503262b380c901c6299c06d8ad68eeb260c552400f801e0014053476d822a207a227c3371a1d1116278844f071211123aec5491a491d66195826719b51d4609186668e9f188430f85328e8713d4338832f0ccd1a6e27b81c88c2713d42748667024619a223dc02700a21a6c0d5407b810201ec00f406b80d63752006c08b007a0032091c5750cb2163c09140d79afa11ec30940d581aa035a33ec33b0cf904a62798728801b0034094472d801a1cb2215c00d085512ee00684ba895b0034256429f801a0a7a1fcc00d07f107ce00681f28e7f00346674665801a34d2300c00d0c0112e600684b8824700340914533801a14ca00fc00d003d17ce1aa89648bdf00ec1bf45df859a1292214c5b708521202297c46708fd14ae00682270446022c6a1429b86060be414d452589da19d228ec4f50cc9133e27c86a8887b13e42514409862e05b216ac2d51ab90fee19582651a310d8618d8c56869319bc6b6420384960c220fac20303fa310a00ac66f01590036006801481770cbc1844015802a1f2200dc2770f3d00560fa8015033a200200ac01b0a3a14bc321860d0f4e17e427180150f420c3c05d852b0dee1cd4341816d0eea0cb41b0834906361e542d8825d0b3e31521b0c09904d21e5200ac77500361e9c18780bb036619bc40084e30df21cd4341816d0bf21474297860d0656005427e8d6f0132037c3ac8795035e33dc5db82651ab22df20fac2e50eb1006e16f83190a56006c3ac877518ae059419685fb0f420964134879503ea0c4c04c81e9048209c418488010f5a09b431e859f064e340205dc0bb0eb10d7619d820a86b713f426b421584ae167439986ed0811067633781b281771dd40ce80bb04290676080819d0fea0d6c08387a686b70b8c10a40bb82021474297835b01761fd467a848481770d741b080bb09f6177a10ac5f30fb6084e0808cd6833b0d6c1b084ed090102ee25787fa813b02f4681401d899e141a006c09d0cda02ec0ce8459013a0074274852b04260c0426782fb001a196410a86670bde098c026421389d210f205dc9c70139003600a800d1b4200b204ec01d0a56149428e835d001a0d6c00d84f50176142c282867109ce16242d783e303b2074c04280a7044a1f3c3a1809c8177084c05d435f865e046a05dc52b0a3a16bc006801b014e007422d83df07f600e41af873b087202ec39f80d901ca2bba39fca8f01be295a39dc0c7019a295a21cca6b01b22b6205dc015003602ec5d58d7687f7007422d83df001a006c053801507f60d7c006801b014e10e439d8d030eba1dea39dc015003602ec05e85a712d110e600a801b01b2037c0638a71017602f42d38a9687f7347c1d483fb12c110761328cfa8427149400e851d08b2162204ec78f0e661bb43a8874f013a1cfa0cec977003b17cc0ce801d0f65067600e852b0a3a0d74006835b00360f8422c8b1f0b5e1ee43e7859d00720d7c0538744803b1cec28e801d001a14bc338850b08721db410684f7065a368c283834b09d2139420e831b0632046c309819d0fde1e6404d85a10425067628e800d033a1d0c1ad886717da31e44b387a48edb19c421c875509d2142c20e8015003602ec3bd800d0036029c2fa875d8b3a1db23aac67117b517d659080c716e510e6338850b09ce116428385f509ee10e23a1c59d0b3e1e3239dc5f30a5614741ae852f06b61cec1f0850b0ce60d1c3ef84c31b4e139427387d70c161f4c2d785f70b3a32e462a85d719851cee39d83470e8617cc00685f5087213dc28384e909ce10743ef8da30fa61d2e2ce874581362c822fac5f30be91d0e1ae835b03aa0f9239dc2cf0a3a0d7400e801506b60d843a583e505ca0b7c16c873b0b66051c279832d09461dbc0da895d0e861d143ae875504de17fa39dc5110e7525e627984a48e970b942f9874a8beb083426145f38746149428e858906b625e42f9835d0bea0d7c4c5497f89f212922f9c5f312f11076295851d083a25fa4c4cc37176a080c5744439802a10e24bcc35d12f226241d383bf077232724c5c35b13160e9c1d98c9493170d741ad8c87077e32aa4c4c35d06b6262464083c518fd26261d983ad19110cd619b820a80b7) (ReplayFast.packedGroup 6 0x167421f8256850f237c18b828711860264384859f0ed10a1e14288df050e24bc27384f5111e0cec6818cb30a62110c2238583126e23e42dd86f919c2176a143c317050d110e18f828509ce0c5c27188df1966111c49b8487072216ec04884790b3233fa143c4430bc90a1610189430a7622944a88451062e138c681847d016224643ac89030bf21bdc13782d10e621ccc14386c50d2a05ac14280ed030e01d41b088d30b3e0a2c2c082e504ce079229dc94311d6229429d88d303d2026433bc7090d6e1c7a29dc31b065a0c5c27188eb09fa340c4a88487072216ec228809108f216641348226888716ec49b430788ae14ea101c20310bd0a261448306851f0a3c2214003851e000a332c28f0ced142605985bb05d1080e42e883f0cca1b442738203103209842844203901e07ac18d832b02ca083428880b704062eda368c84d09be167404d878f0e661bb414988528ccb217441f88270cca139c12f8509881a19c428485b9088e1cbc6d888188ccb209c426880f041a02c444382e88b8711642e1440b86560c6c0f58db7176d0bae2ce840a85d3167422a825f0e72176417582e919d919361ec847e8c0b151c2c946018b7602cc5ac427184e20d422ffc337089e35bc096817e8b6301fc0b141858646061224bc5751b310dce1b98cba86af15ec1ab40b9885e02e217dc4f905f50d3627c846709da195432c860505f70bd417d834d19d219a21acc571079e0e621abcd2d07420d560368d70851f0a3c1aa87ff033a1f1a1aac28f0f8e0a3c3ab828f0bfe1fe43b984fd19ee376c3d581250c3616c4271863d06b20d541ab84968bff0a3c3ab828f035e1dca2fac6750365048e32e8122897735c425d806d012605fc05e455b8116056c2ad8035003d02e605c89228b6313c43f8424185b609021a9c19b1bb5002e27e800a851f0d4c2d8828f0bea12cc3ec45f5895e0d4e14783530f6216c425887c286a70d4c2eec4e50ea90d4e01587f70ce213d4283850b09ce111c1a987e28b87139c28445b18b620a3c2e187b10f6e114c58f83530f99170e2d8828f005619c4403850b088e170c1a987d109661f8a2e1c7f709661f722dec4e90ce6141a2d8c4f309ce141c338876506ba1d222c9c6850b1114ce27a853189ce1e74282451f813a007c1bd8480895b12942bd82a486a70d4c1ab851e86030c0417d81848883075c0ea83e8851f0a3c6da89c70f9a13d429587b706a60d5c22a851e880b19cc1d4c4e902310a3e22c844706a60d5c14783a9080a1fcc28f87e0880b10342dc8459088e0d541ab84050ed61fb4106863d0162138c22086f3095a13c43f381af0e99101620685b9088e0d4c1aa835709c2026c20386eb0dda1bc43998441016208343bc831717250ea614784f50f9a1edc3de8765067618f429884f11ade1d2409b87c2851f13d41a9835506ae13a4336802b0f6e1ef43b2833b1aee0ea42dc878509c2168420286eb0de20a3c220453186a60d641ab84e101361b4c3758455080d14b627385028a57139c69b45278c4612a228fc59d12e913663388506897713ec35444b98a8a0f0429b44ad86ae0d64368449585a220b20fac5bd03e9015602f83a71bba376402a437d89d20d2432c865505ea0c842aa85931a510d2620c837c80170cbc18e84ef00160d221a6c00b06990036005800c80f7002c03d442f80161d3a091c00b02450616005818481c7002c071442b801614aa1fcc00b0e590ede005842a8493002c124429f801612ea0cdc00b09590606005829e82ff002c1fc40bb8016136205cc00b0e7d02760058664805b002c300402b801612e2010c00b0a65007e00f800b8056008400585270a3e06040bf8747005a0c9201cc2fd0c9a0a82016c7c500721ea43a3876305c61e8c13787cb05c61e8c2fc851f0a62183416784f709c6002c293818102fe17fc14387bf0202183c242833b029e0ffc0f04021801600b418d802080731d8c3e285590e8d00661908610801700ac00587cb001600ac3fe82670a5a149c2e1840c801700e405c800b00561f143b18747003212542ac875305ea027205cc2630015027610585270a621b6a00cc52d0a4e170a009c339085d002e01c826b0056147c29685b104b2149c00580130032029404e86750f06167c04c87090e661d8c3a386950e3a0cdc687820b0f7602c46968451057603b45848b0f0bba1ed41db819a813b147c29685b10f06167c04c8b208073004c00c80b9013a02e401c83450b4d02e6015803906360d14133851f0a5a16c40058019014a149c29880b90e7617d201cc0bb005614b428f873d007209a42d8473d82ca167c134875e8e070cdc0d646b3832e19ea33ec5710cc301c469646138c9e00c229bc0290a6d180e01483c119c517ae0048005029907d60fa8aea8af313f433e452f876a260a235c0510e0d0b5619482d4860b139429741f38a9206d20bec2ff03e5000e0be800284730c9c11c4273860a09ca1d4c3230af10d3627c874f0ccd0d263378751069108ce2358480830b19b4309418385a21c0a010c6030b32008405dc183030a02ea015c02b163e1f12015c02b0466099c0164233865609942f5402b865e19bc18e8d0b099208cc473878d18260d341a583a90b320754015442f89ea19a2119c1650eed0076264801c823b08dc1198bf482130f8c0ed83e0805b0cbc0848183030a))) (q (ReplayFast.packedGroup 6 0x2382075c0eb01a62da22eac4f70bfd0f260728acc80ef0e8c03b419b87920c7c0c9818b033619ea16cc26705b21d9c44f425b84b62ea215dc2bb0d890b2e27c8dc482cf059c165427782ca1b5207ec0fd04ed0df6336837c8b7b11a430641f583ea000209cc07b0272007a2d4c59f11350fee1fd81628b1704f467e452f995e32242018b0c82cf05a429740f78242059c07b4585890e10c2297c4eb09ae0fc4165451f973e1244652450998d607fc60c401b99e2006a05bcd0307f201fc171809f816a02dc04f41498e4605221bbc377130e14bc4c044df8b0a161c01044b7836216140f144a589fa1b6205cc46702ca13ac4c283ef017111de03882b2822f119c08b43fb801a0582175cb3505d50976045801e813f027c0b1417984ba05e21cdc5230efd09de2f6827686af108437d42b386ae043c151429b9a0613f419d82b30f26336415142179a36045418f82e30536182438b82170b1502e61bd8379017107ee4668d70806b00d428641f983f207ec572417d82fa093a165c4eb0a3d0aee004800502a10a4e149872d07f50a4e1dc83c5078e2aa2144cabd07662ad2132c575004109561898be484430fc400f413f85ba0b2a085c1950241027e0858111003d025e2338220809b025c04f82bb04ca01342888141041a02c4279802b081a1d0c33888510b721884424813f096e205c1cd8254809b099415d86710a220a242068743009a187c250817f0302142c041845a809b13cc1968487081a01342c7874a84ab0cb4026858f199a059412a428989b219c44038511041a13cc42d840d0e86026c310861f0942142c22d828902fe020c0c04289828233341968165090e10840268dcd1af2146430583850526095618d825505110a4e2528293163a11dc58142bb8576202226cc4f30b790aee0158671102616746d882ba85d329940698a8684cb0994174829710110ba6132884b005612bc00342658bba099214bc4f709ca1362149c5b501562b6a132c02b0ce2001c132820d0162001c14b859d05260e6c15dc5b501561d1214bc4af10b50a4e20685b9095e0ba44124265895e203204fc839012e027c402833b030a210c12b883a84331794151409f9072086440a809f0c86129426f870905261cca10cc097163e210a04bc2bb1082213c42a848310c21424414826507da1d64417821910f2025c39986ed052d120e0ce884085772104427881b036619bc42a82bb10c11196272848285271bb4149883a883b0c8c2d485490cb50fee64483c115790dde4c38774846313f419d8464845f160c634422189da344c1a6408386ee020c2c383e484332edc18d81eb0442107410c85af0372163c1fd411d845e04745a58231168512962ce85a11039128e2ce85a110dd0bae25284a2845f3114605822f16cd0a5e26f82ea844f1754113428d852e0a3206bc55501ad028e37586f101450d2e12f8261115905160a28623124500ee01d83848513199c30b866884ab0cb40b2831b0696121c144404d809a09522d2c26503d60c6c369422b8ca6169411545fd8bfa228a293c13d0a4d14562a3878689ab13e428a408789aa22ca033c4670e76019c043473b807600dc240406780c6019c35444a59b76129214dc19305351ce61f183e70082161c1c244298852120a016c58500591b4e20e86d30445174e0b1805907c9173628b8b388aa7135425144138826089c65785cd196d089e2e485d31961086610c82248443089c2a982208e5b0f2c1df8aa68e07222c05988708def0f8401d83e68de7119c25180711b891b6e2b884a8876f13bc1db44fb88ce12b6681813709f612b458946d583d61c0a369c03f1b451b461ba83e48d8b00ec022815a8d6f0f9c1f1854b0709185e30f861704ee07bc21746178a2e146c28c82771b0117962ca85ab81260fca24ac495106105de0bb88fd0bee23da095c4c50255129e09d84a682ff13ec19b8ce71ade05040bf45978dd22042253c131003d125e036801e88930b3425342a1859a371214dc29b0daa0a821d4c3610cde001a1b0c88f12860a1c00340ad8cda02b2143c66d075105e62dd8178840717a407d846c833716a42d28020814716ec2244007800e028c0cd826111a9066e05182030336001c1b0825f11d9066e4a280a38406001c14380a303360a1612c85e48337098446140a3850e001c12c8597050a0a1c0038203111e039406f844f09ee0cdc6b780b5033601fc12c893704ae24bc29587e9014624942d585830316162452a4285850a001a143c007050e098446942879286001c101825f06c223aa142c25f11bd001e00388a7000e080c14388d5050a251424b88ed18ee241433880990a761c4c2d384e70b6e255405585fd15e5125e04c8497114e31dc48287430c2e10342dc85110ab20494102891a892f02c468188a6850f080c14282870636103433887430736049c24b4287800e2512142c959000f001c14382850406099c2f2c671118d157627384ff09ad14ee3388118850f0a1c003843f05090a1e0038285050e10342dc83170bca2262143c007050a0a1c1014443863609a42fd443f89ce1d52143c32d09ee10343c48742800f0a141018287000e223a145c5db0aba18ea003c3f90012001c27a81c9126e11442718257125e139c2988583096624f41bd81130a3e121426885f1051616642cf84330146230a12bc31709c6) (q (ReplayFast.packedGroup 6 0x2af2198c0e714d1006632c80190ca90c861d483611826001a187c4670de637140988166860707ac18d832b061101661f2820908b20162178c44500dd089e20886e68347089c0558135010a068a113c13500de189c05585b507a2118422b8b0e840b089c20982050826172c2e88c5281971c9406586af15a90bbe0b1804c85d71914163c06f0b120e641bb42c382b6013215ec58300dd0a4e14983e900dd0ad6229806e8503383c701824c848b0e24037422b8cde241a100c3510bd602920fec98903fa2b7c0ff8b0883fb07f41008bd8844315e400f40cb81a2032c527420987ce0f14037417386ee01ba09ac48302230c84104811105ae0ccc1408173026a0244163822b01790446104819d05c60442104c727112106f61b2806e8307024c24b41438d6a1a74269406f80de249c0a18533123d050e0378183028624a20c1c06f163e249a0a1c257124101be0a1806f108d050e26184f70ce20912037c14300de13d41224143836601be3378143098619c418b81af037a01bc11089490b3e1c2439587330132098436381ed1742082408d82ef05e21b5c6ed88ff024a060a110c6e91191050e338894a8283059427a86e70282050c08b8220848b14c430a41bd88fa130a0dcc1b9199218b466a41b98c6618a46654147899a141a083c82f020e2162037c915098613dc2988909098620cc2218909122a130c20289171226167422a809b0b6a02ac22d8b0e802f06e415e830300de070c00b406f89f201bc21682eb01f6051a00bc245057a01bc0de833906060b0c6b48147002e0ad405284168587091415e81b905be0c0c0e28d03037e0a8c25083c507ce20da122c303037213e415e830f065e0ebc6da881102ca340c0df824503660a8c1a182c2861f0c0c15e82e6860706e427c81c5057a01bc0ab835d060606f417282e3061e12846b281bf1122306c4e385b701aa18a4075c0eb0bfd0c3e1e283e706ba130a181c35d1a722cd41ca83c5098506e670781c503860f9c181806f057a3564092830f138e06f40dc819f000e36d448482cf0c3601f43648cdf12520c5c27186490e121be432585f1117e23cc2cc850e861f0af4261842d098606cc27e8339124e092e0b2806f05ca0d0c36c824b1a7d0c0e0e281c307890bee17282d983ee167c1308790853f165c43642898cde22a213bcddb00d2340a131c30f11f505f619c818102f908ae181870c8337066c16c81b2833711f442040fd908211f427e8337005a23142fa81b305120c8c13b81eb02ca340c0e480b503360c8c0f585e701fa1aec115826308550a2627e8337005a23142fa88ab04ed09561f6844b080d08be30488408427079436681dc8313062445c4205989a171c62741898b3e241a071c5651bd500fe23982fa805b210413081f703660d746818ddb08fa0d84058812d121e026410288e101c624e423b8451005a16e43ea85c10b7e19745ac89470246186c2588c2115ea312461e85b3015600fc020833107162a541db8bc1185e12bc47d81890a6d00b61ae8361040a238449c84511bb611dc68180b5025a038c23e833b09fa18bc0d982a30cea048c66c83bb095e24fc04e82130b6600b4493845f1a2e0a22016c3750da200b42424213842624e4228892708be345c1174205885e11f4487832703d208b41ae836101320c4c6ed81251a0602c427e833b04c2059411d86bd0d6a095438f8ba11262251c2cc84ef086a0a7c30d820511f510be2dd8938878b0a241e383c5075a2ada144c28907960ed464e411f898a047a20ec4e9083910962638d6a879304ac5b7409f8baa113c03f809e860f10342128742842701ec0b1420d9a0a1e3a08dc25904ce09a408d81b3068e083445a88ef062a167c04c84e30e1220a439987350e3a1a0c183816d04262392106c19d023700ac133811b041a21f214bc4e70a75083641581af000e0a5c2fe411b84ce09a408d86711162095c45784e717b5046e338826904ce09642ee811b081a16e44ad88748237190c27b820d065a121c466842102360f244af85b48793167c590816b17090d3627381188603139c26b428d894616a443441a387a216d422e894d03460364587425b8bee235a0d1ca5701c22afa099c3c918b5048e420812308fa2242091c2cf108222dc44881118266376c09681110602243c12d8133085a048c1358198824704cc462835d12860264487861b1a06143449c81a311c217d413585bb064213bc57a812315e104466ed833b02ca04440a983f9046210b4146877a84b7376c096813304b6038c0888ddb025a04cc12d83018b62038a12dc9310156231404c83130676059447085e503460a6c1938321061209ac13685a1131a096a113c2270826173c2eb8cc085f70efc35886ff09690a7e370871714f1025e23384e909e60c041a6809709ae164417d842f053e14742bb872886d70dac112457d81161f921b5c36b0a8e0782269c4d302d90a76310857c84e713cc29542298a8e0daa10bc3391a5104ce37488911bb604cc6818609063e064c0d98675042e193c33d8db8842f085c27e8d03063e064c17186bb03420a741fe8da306a608a4049865304e518261ae889080db01b408745fd895e23a22f6c5ed110217dc44245ed8bf217f20e6c5ed039917fe54980cd169d07360e68c730c62331a2f6c5f10c52073431b8c748bcb23144a389310d72) (ReplayFast.packedGroup 6 0x19745e040d1804201d40008059176603441eb8bb9178618e4319862d17622efc5e0803f16ea0a542a7832a81a32ed402c807507c20344010800101b62ef421b838d0dca1c0404281090b0e2ec43188637009a0e8c5e08bbf178611bc1d4827306d1036e02c807507c202140848587176218c431b804d17822efc5e185e304ca083c2ca8275056e182a068c56b038e2e8a057c08b1b3a05fc05e407580b20f7c5dc842b00b202141f48059010a117402c83f507be2ee41ed8bb307aa2ed40e18ba3004214e402f855f07261b8c37a83670d6218cc2378b75082a2efa02cc059176a0e2c5dc807503b62ec203ac059176a0e2c5dc83651766152c68b86311781018e27986e680b30e742b8857b177218b45e040358a2e0e72010c39900422ee45e181710c5a2f0401a80850cba013422c83e6806b122c0108bb90c5a2f0431c8bb102e20e64257814910b201341b884eb006a2e2c2488bb50af60f54176403580c60b040a68d59046500861cc848b004208441eb83df015e2ed4000848f09222f045c5856f006a2f0c32e80dc806b055c5d880e102462b74374803480430e642458021071e01645c58491176a0f5c1e98a7302be0d645d88637177e271c3ae811503e5016602c82ce8043122c16b8399009a1164000848b00422e2c2488bb507ae29cc06880db165900861cc804d08b2139c2458021177e18dc5d882c11b4e052a010c56f08b2178c2a4802109ea271c1f7852d0eba0adc32e8074842305c41cc84af09160afc42c804d06e213ac1c7856f04222e2c1d98bb10c6e2efc6a782c503b908460b8839914e612445da83d304210ece6af82c1117611fa1c7c48b05af2f04598848f171619f45da42bf82e229cc2458019176a15c415f8b310cc22e2a15fc17114e6122c02c835902c105c62458bb90c5a18cc31c8bc1177e2ec415f81e0829305245c58491176a15ec5dc848b0c662f0c31c8bbf0cba2ec46a78bbd05ae153c2e28bba82932ee40b881490af62ed400c82cf810a29ca0b8cb7707162ed20a4c48b029103762488b8b091603740a4cbb90c6618e45df8d5f176103760268bbd07ba0f7c000843710aa10945688075977a122c03a8a7307ae0f7c0578085176a00042488437171605240b8804d0a56215203ac56f091601d45da849100322e2c02682cf17660f64213800101ba2b72167c02900a6180c03b8bbf0d0e178c06083ed0c4901d603a8bbd0ade0f3c1e98e0f1c0634b45d98001174607745968251009610ec167823710450d6600c8bb5071e0d645d9438f80b22e2c0278019176a15c4167415f80b22e2c0278019176a0f3c5d9857100ea057c167c2dd0c06353c5df405980320e845da4019872a00645d98059177e08441ec86331771016600c8bb3059e016420380751bfe0582167c8cb00b3101c00c8bb300a60e1c03a821107b22ee41c7855f085e01645ba802500ee1a1c6c38393059e122c5d88d5f057e15d45d183b3177910be108801917660f645998bb887db0a9c16283ec859f0b3c00c8bb3070e01d41ec8bb9071e18cc22c85d3177d0e3e5dc838f085718e45d8438f97720e3c245840700ea078415f8b32871f101c00c8bb300a601d41c78bb108560f6431c8bb888572f0c1c382090a9610ac3728701074618dc2378369177d10ae1c9856316550e3e02980191766101c2098bbf071e11d45ba804501ce0364066800115ba2fa4596438f874618cc37e8bb91b0e0f641c784510001104e1c3855506d211bc1d186fd1b0e0e4c2af856b17722e8c1ec831486d3178c1b48d24880f00645d98bc10c5a2ee41dac3d90423039c0004019870e00645e0848f17aa1b943188bc30e022ec41d483a3095211cc0aa8b7480330e1c03a836307ca15bc108802900a6161c3018077177e1a1c34585e31b0e1c0401083b507260e8c2b1846f177a1d742c784e90cba00621dac48b092218945c582dd058a0c92108c02900a6084436f868f00ed0da609a8610842308445df838700ea0d8c1f1802900a601dc3438d8717aa2f0422e8bc307ea0ed41b4853d08de382c5dd43ed8d222e8a1f4c459009901a605f80bd00d214421f3cb3d00010cae2e88bba862b070c0e2820885b3223416c886b0dde228216cc2d9062a228c300889c862b0f9c44642d9911a228443b811b06560b643b788a285b3167c13083150c86223443b832b0236138c38480990e661cd440681ed0d061a7c172820702da22042f6827d05b10f9e01588a0848b091415e8c9c8767017c2b180c11b0e06dc2dd83b284cb178c13243d18636049a1e5c8891116095c449412b898a04ac1668978878f0f1c1bb8365191d0f1e641833319450f162728972878313cc08f85df0791051e2638146877f309c1b28c34877b0e2c61143b997e60d945f84111822217d21dbc6e90df222e21d1c3a309690d9e1d1836686d30e8c1b443b5874636221c9c3a307250ece1d18d8e871b0e8c1c6438f87460e3a037c3c100dd0ec61df806e875f113403743ad896601ba1d5c45700dd0e9e1de806e874b0f1c0374399896201ba1cac3b500dd0e2e1d9806e87130ec40374377875a01ba1b9c3ab00dd0d961d3806e86a30e94037429f879601ba140cd470501027e171809e81c70a7c44840978cda025a02bc05701c5080e24e8202853b13e414e4343800a0dca199c3b900dd0cc61988b63019a)))) (q (q (ReplayFast.packedGroup 6 0x7b40cd824f040e1d6441a8201049607e4168882e801720440268829002a206c300800b10c10056026801506362044196886102ca13f4061882f072208c413840c388a220a412f80b309fa138c2dd831708f21664278804d0df21cac3788247095e0fac2c28858815f0e6402680af10220e642e1804c815f06cc27384f70a05027e6d88804811f0efc1d883bc81070bd46b3407b84c2205203bc51f0926123c5ce407587320d82035c28500a901662ab81cc80ab002413080e280a732446528373158900960478024809f2aec1a88ac280870024448402980822fa2004c0290ab213dc004816504b2014c1a5801f06c20cec6818ddb085a04b42108487046211dc1c886930126013c0aa812102a613940f184d70d0a11a431280e501be010a027c00900a60d2c0148259003e0cec0c28d0309ee0594243823107221a4c049805909ca135c234804f07fe01540e8842301ca037c52c863314a9013e004805304b200a41a5801f009e0d8202cc009005213dc029825906960cec2438559085a016466b806b03be1814112406b8012014c0148259069601640b1823109ee0cec2438693030a074c06f81770b6e2bfc31c8b1880b3340c27b833b0722024c00f8ddb08ee121c096816507fe105c02a819703a208fc1f282eb0602116a02ac33b09ee0ffc0c28559085a078411285470c0a2cdc29582a30e2216ba00fc4f702ca082c09b8cad0842233417a82ff003e0b8c02a812102b6156c6bf405589ca119c354818309ad007e10582ff195a04dc27b894f0b46058400f80af010a024c349812b09f603da029c2850053002401486e904be2382014c00904be098445a400984b2002413080fd0dd206bc36b802911720b9462b82f7063a030c46b88bd04de0b441298101009f335c1cc404989ca02741ba84810b7a1212004c049013e096419b820b001207ac14085d5010613dc295844306c2065403f844f016a15640b280e5031606140278711036a0fcc2d78249044a139439c81770a022b3a027c337030a0394041819509ee059412c8217054606fc1b58b8f030201041f1850109ae35f423481771576123c099404984b20cdc105800903d60a042ea819500fe13dc6b78559031601241dd8d170c4a084c0f085e90bc6055418a8465058e116c1a487e88093002419b818504b2082c0f582810baa0654221807f09ee35bc2278559054606fc2b3819903c205543028d151b2212143f4845b02ee0f1a004c335005213dc00480478a560e62021c3fb14a2123c52d402984b200a2004c33504b20024014c3610752231a004c5d501560964004841701020e62004c0e501be02ac22780b50baa002422d807b09ee0cdc6b7809f0052011c02182ef03a20f9452a83a10c5a296a014c0e501be02ac22780b50baa002422d807b09ee0cdc6b7848b04b200a40aa8049079a0f6452881e114aa123c0d8863314b6357c52c4029889e02d42ea800900f61a6c245855909ee059466b84b703ba0274701806b14a2123c52d8711112e35dc1f9897c804b10441f9402380460e941998a8680472a2c0378c24804300640bd802103b607140128029009e0e540378c3d00462fcc61185490ad22f9c3b08c3f15d230e4679852100a630dc0fe853f031e163423d86a10c321992027c025075a29ec5448a9500aa18a45438a971526152c5f3876119e629345488521009e2a3c029c4191bdd013e2b5805f02f614fc0c7858d0d4203042f98619035500a6012856f00522a241b2814f150d00a62b7839500de053c6114025804a2a2c1ca8c32804b0ddc1d28a88804730ec3148c3c804315c400c81db038a008453d8821150e0ccc019854515161a6453085890a8e15245478a930c522a5454b80230cba2a42011c17b0aca015c2c686ab0a260a3c5e54021838a01bc010882117e10086010806f074a00640bd8821184a1a645a38023018a2b9a011c57119e630b43148c2f0b12151c614869913f207141d6839900460094026871510ae104424c855c804b2d1c171865d185609442b28057046e1634289828f11b1008e24f85710b12146c67988f10046013417282dd0c4a36a418285248047089c390402180de2084618401980b229cc00c829f074a0e540378bb900022ed45d98571029d006600c805914e6013c028805317162e8c5da8021176207145dc862d00e9008602c8a7300a22e8c0298bb50afe013c5c586370c622efc6b08bc0803301645398023177200641da8bb2803301645398029004a00645e086311762008c5dc802100b229cc1e98bb5038a03c45d14025800201640738a7280330164539802317720ed402c8a7301a22ed400c804d00462ee40108bb307c600a4301845900ee2efc2c383690d1611bc01240d180462ee4010805914e60f3c1e98bb30052180c03b8bbf0d16152438083a308de03743ae40258e020e8a011c633177e18b45e08639176203445e1802100b229cc01283cd176600fc3468b750d120a5437a854f07862eec23780230b6e2b74328803d064203341cb80af165900963198bbf0c5a2f0431c8bb10bc61604010805914e60a4c6fd855516ea009403b868b0e020e8c23780da81bb271c1b440db86d2271c30540d18c5a2f043198bbf0c722ec42c0802100b229cc5da83e5041200641f4841280eb0e845e0405980b203441ee8bb900ea000459e8bc30c5a) (q (ReplayFast.packedGroup 6 0x304009841b045a06dc653839d013d004e0098d77197a02fc02b8b6c80470bd426540218a96161c01280230042009c03081c11b8e011c069863480c32a0c0668b44804f0084011802503b2071c5fc80d31689008601180250b0e116c1fa845f001e15342a585490a2e14d4681802703b2071c1ce80210771009e03080270e420c1403d8a7d150211c416c407b80de03345a04027804e2d040668a7c80c307046e3802705d203941ca8c228047145c2c382a5004a152c2a38061004601ec0418aa517fe03940e08c228107161c2a4854b0a2e0a940308547001e008c03d80a1072a020a03dc0250a9607640e3802117e1008e22d845f09ce321c01183951565018628b8587054a009422d83f5001e15342a585490a6a0d9401381c717f618dc602402780de018405040258b0e003c2a585490a2e009c01282a500f602840ec8c3b06ca30b203dc54b0a2e0a9405281d90c6e01ea052c517054a116c2a6854b014a01bc1ca863718bd029628b82a507ea14d403080838c6e2a62030c36508e229dc4398a9a804b161c013800f0a96152428b8025010602940ec839d00c10296052806f0c6e2d4a052c63714c5020e5a78b5d03b201bc53640258b0e117c22d84e7001e152c2a385490a32020c06380cd014a2a840508a5912f618c439080251b522b32052c45f08b6139c28c83990c6e18a4190896d149e2a64551802506ca36a454d40838a92151c2c3845f019e340c07480e709fe009c0cf845b09ce003c2a6854b0a2e07641ce825100f6020c32e866301de09341fe81f1092a01fc052855307320c82074c70301cf161c22f8671019d022e049808b0865033e2c3845f08b6139c4b78506814302845578365157502861ca806f190501ee60a8365182d01865a383651691009e0cf858712de117c010895f08b5008e0308119004500862c3845f0042340c33882590a8e097c130887101062192010c587001e153412c81dd00c2151c2a5845b08be139c011800900421d5403d40239b3a352c21940218b0e117c22d84e70a8e146428a87e9014200941108d9c801f003c0698020801f033c007858700dd003e0678023004e1a6401081db0a9a151c2a4853514be29ac0078a6c819f008407280ce81c30eb416c40cf819e008c0138699004207140eb81db0a9a152c2a3858714ea2aac0ff85c9155a353432e841b0e4209dc27c80830de61502067c1db0a962acc01180270d3200842a580cf16bd009e013854b01c200840ed80e51549009e01085470a96076c07080e71556152455780270b922ab432e86291561039e2c38394804f03840ed854b1566321c2a3854b01c23264070854d0a962f4c2c3854b0042038407380270c8e1a8406081b708d608b420d8c9a81cf07145ff81db072a29f2070c58700de00840ed854d0a8e152429a80e114ee2aec55c800f8066003a070c58706c9008e2a680db03b6152c0628001004207142a385490b0e14d4070802301ce2afc007c64708e21a9436e836f07ea003c02a804c81cf01bc070c0df19162a9c60086470d4203042358c8d1a22033c5ad40df81be2a9c1ca8c7e81bf01bc1b28ab481bb037c64540d198020dcc60140a981a23232010c1d70a9a161c010408381061aca011c06f1585003e1fa81c503ae076c06d854d0a8e161c22d8001015207dc28a80730d420304070802301ce037420d86b30106003c58840e796de1c82011c54b004503862c380db03b6075c054841d0a2a0fd422d851709ca003c6a480c90b0e0fd422d85490a96076c28b81d70a2a003c6a4804f0a9a036c00081f700e61a8406081c50a8e037420d86b3063e020c2d2817681bb037455a8a7f073e2b0206ec37301a211ac60140a987ea116c2a3851701c2100c1fa845b015202ac06e40c995160dcc61940a9854a352405480c881c3310c55f80df054a033c5b240df993e0dcc55f40dd94a60dcc58340db8b0e0eaa068c373074e3282027c04f19462b0c1b98c8e818b00040748033154d013e0278c8307122aba027c3a7009d02e614c81cc813f027c64983a51565027e199806f158d021e0d9886d02362e9414440678a5203d40f7406388ee0d541594015802a013401584fd0676376c681873700c6181468a859306f2021c006848480c713f4015804d0e6e139c3aa806300ce01d2031c02b009a139c3aa84fd0a0a1cdc0b2809f081e018c03a409f80560134273875509fa1cdc00a809f05ce333403a409f89fa00ac026873709ce1d5400a8399057a0d840a2849518c601bc54f4047986230fc1b98a96802b13f4026802b013e00540238360815f2b1c1b98ca6813f13f40b286e70282045c07f84ba805700ac27e833b02ca01342fa80af013e1b9c0a283f1106a02e406880c5105d034623384eb09c617e41688acb0202120204fc02b0bea02bc19d8ccd106a027c062c7590b5a031204fc8590bee138c417810716e100ae430804d052e210a005c0af00161444405802b013e02bc20685b908a20984397402b815e002c288802a813f02bc00585110ce2027c401402b8056204a062c82910aa180440d40c384c20a42057c00b1bb62042005c0af10ba002c42a40af887e013200ac671069a0132005c0af0cde02bc22888110016059427e8015060603e40e4840b0299005627e8861045a046c196881b04c2167c39780990e1216e433b873303ce) (ReplayFast.packedGroup 6 0x1db400140ff8e86000a07ec129000503e63c0800281e30c1400140ef8a22000a074c7130005039e5b7800281cb271c00140e3900e000a06ecb1f0005036e659800281a3306c00140cf9b66000a064cda70005031e3078002818b103400140c389e6000a060c4e5000502ce3368002815f19cc00140a98ce2000a052c459000502862858002813f141c00140998a0a000a044c5010005021e27f8002810713a4001407b89ce000a039c33318bd015614f83b1150d012e27a800280871dc4326402d96fe123c5bc402b87ca05ca00dc1370d51000e0018811000600b40d9866f0055000e01681b30cde00b4001847d0dd2021c016800308fa0a9c3748073010621b2001c089000600b437480550236010c1688089036600b4374805504ce046c1a38345067e000c13c804b010e02645d2816509fa340c03d8953090e006c2dd8afc811306740164055805a06cc337802d00aa000c0d9804b0132020c48e895311520b4422881af0752186c27e81af02ca0cbc17285fb18322b9461082f908ba107c20884870e220eec2b08248810702640168055000609e427187090b3e1ccc39a81ed0d06081c204827d05060bea025c02d03661ba402a800304f2235c6a088bd119e038c2fc83b705a209bc22881af1a06376c565872b0e621ccc1d480b1024a05ac363867f0d2a1c7430d807d01da0a2c1578047864e0172021c91d174a22f2016c02d11c203f4448402d91220cec49c81b30cea011c02584ed005a0c8c4878327000609bc0b2822d04f22104131804308a202cc2dd807b010617642cc865b0bce06b40f3823b05e61b0c25f84bd0705020e02381230366243c193800304de1c64363822f1bb609ec1d4404b927e12bc11789428007012c00181111081000e04180030c8600ac40840838096000c32186e90346020c1168ba510da0cb421a809f0b32022439988dd0be2340c0d0825b0a1a10c446840898d02012c374808300062e9443681b3035e0ea432180890e56237446780b30b760bc435f825b11a1022638e86c100961ba40418003174a21b402388bd064e06cc0d783a9065a0594116831700aa0c6431e86c71a06376c14d830901620494136861b04720abc2448235011218e42ed40898dd2022204fc04b0dd2020c0018ba510da011c45e8327036606bc1d4832d02ca08b418b8055063218f43c7872b0e6633ac363871d1a06376c14d830901620494136861b0472122411a85d901131144467408385c2046c36b86cf10f5012e0018643036623ec41780550dd222e40c48883174a1c2404c832d035e236c08d87330cee07b438e81e71202081c22880c3030e08342dc8ddb09fa0fe42c0824f00fe092c0f240038366020c09a894700e62184454831900aa1ba40b2832d035e1b5c46b80990752046c1168d03053602c4184826d0c36012c36b811b045a0a9c21683270dd204d446b81af05c2255c00186bd02f2254a001c4dd03d20c9c18982a70d3a1ad40a1867902da2e8432b84bf0c7e190408181050b3627cc0448002810706cc11588fa80f704b40fd40739152011c48e403b8aa200ea030c35d127a0e6449f84f70a5624b449a828704ae250202fc3a506ee0ccc552405b8a4e04f46e38623027d014e0078d16809f0c9400781de80971afc1cc404788fa2104666847d001500ce18c82df0b5a064c17e8031002500b601688c4804f01fc2ea40258ada00860078588802709a426d400f81b600842a58587004a371c0e3854701ba07040418013001e014c32e85c901522b02007c0db004215242a58587004a371c0e3804f001e18ac01340258026153406d80210002003c2a585470a92161c28b802518d6322c65c8c090066150c35080c1008e0e741528abf16ca37e4067865d005d011e00780db0042151c0128c6b0a9232e42a680010a96322c01985430d420304604858701ba327c0ec805f036e0284383807a804b004c010800f01b615342a585490b0e018402d841b0cba08b40258025008e01ca012cc1918c231940ec8024808f027c05281d9008e014c35082ab0ad2069a052c62b1891027e62381d9009d012e02d841b045a004c32e854d01b60084000800f0a9615242c385170a6a0e7415287211a921a9c062848b009602bc04f86ab0d5a1a8c3828191018e31b45cd8c6f0ad21784156861c813f06940d4856918de0aa45cf405b80c2153406d80210002003c2a585490b0e145c29a80a5073a0a9435380c5013e032406880cf16aa2d9c02d8b2881a301bc53f40cf80ae01bc56040c99802323402b8b5a813f1aac3518191013e1aac3518191018e01bc54e40c784fe2b0c0668b68814b036c2a585870142076406f40a1984a0d9461940618026153406d80210002003c2a585470a92161c28b853504b207fc0ee839d00c21a8406080a1014a08b408e80bf00120d5a052c25903fe018435080c10149028628b839d0836197411680a1015f2ff4606862b181d02962e48ca1036e302a050c1b7194a31943158ca280c301840c6809f92c6318203dc22d083632da009c0db0042152c2c381b30026071c6e3807a81070324612407b815e324a009c021001e036c2c3801280e72fd406881d914fd018601980730a12150c62381ff1971011e00080c5009e150c013cc6118ca00961b98a9c80271534000854b0a92145c29a8c931822225401981910d42))) (q (ReplayFast.packedGroup 6 0xf4252815101f6050c66281b8807b024411e80688067008c0068e0f0026058c0b080f300e20e84696803302a204a4074805880670ca416482f7024d008e0068e0f00260d1c0b1816101e601c41d0802300f602940648293068605441b882d50241008e006834702c201c469685210a460e840b180f3068a0cfc0578e0f0026008c1498087011200cc0a88165094a16ac26b846d000e027407a86ca8067004c16a839b0399008e1a3816100720e8400983cd1969004e00980fe80432a5406c80cd15ea2d4401e8da28027004c00dc0a9118d004e009824108fa044402980a504ce09a42da80ab017e01ca009c00d04ce0452006c00d0026008c0104013801a047c00980c1000e034423383d307b2010c21e85e301e1004e172800d00360584098813d0276058c09f811f002616d40198bb704d204842b985668027003400d81610262058c09f811f00fa0c6c019810b002501f609f80ab001a006c09f811f035e02a4062834f133601ce1468438801b01cc08f800d00020e1c06180c1000e119c39484cf02a610a2006c073010a0032039c2e500e501e6061803706f6005a039c16100e600ac25080fe80e705840b180f300e603040a04073808a02a41af406f810a0b0a003c6bf000d01ae486891104ae242a003c00700d633e400f83990751005e00b830e800f030408b8d1b0732001a035c45b0075011e27186f905a209bc2fc872b0e621ccc56586c70cfe1a540b5807d055e18ec02380ec80cb012c08140398072111c088405f8432340a02dc07b01b50156025809e807f0914445403b8182036a01ac055184e01bc5464031954a123c558402780be037a011c56f01fd007e0008387018601ec081800d08ce1cec267801701f9006e1ef8110801b0034054805a801b003405040178186129c24e803a801f01ec0a040018186000403d809f0152003a000c001010a01fc1c0837f006a0512007c35d00f2000405d808502920344071846708b6103c0844001801e007c0008023010a0754166839d039a03742ab40018002021422d801f00f201ec00d80270282005a013c0c308ce050c08681668037030c03d809f0396075403c807f0b4605fc00d8137195a00c425480bd1c16022a00fc00f0002007c013803f0046021402dc35d0291015e042845a807f021403f80c305ca0574253849b0076116a013c07f0186009c2688023098a03dc24c8159010a371c05c81de804f054c04280c30891008e04280c308ce050c0a982a0803f007c233814302a6133a00fc023039e007c09b803e803f030c4bf84c5013e02a40078085011e01fc00f4023801e0214047807f00460b9400fc01702fe007c1a54023801e021424580270952054c0118057190a18b46404057876225c2013c00f010a016c0328027007f005c054834e802f02140a4400f810a003c2c4857100a603f400b813703b607640a4803f0c6201ac60b403f80d630f2006c11700f6116a000c085023a12b400680d10002046c09981111111008e62f8c67007e2e02000c08507ea17bc00682b5000207640e98057037a01cc011822504161f94046822306362232039c085001a0fd42f782b5000207640e98057037a02ac04d81f515d601ac460405787ea015c04d8b0080af30942be80d316b5000604282b507ea17bc03c800100ae1a5c0394057810a0fd42f782b5000201e464483650d2e3272000c085056a0fd42f7800d000215f429783b1191a17146454001810a0ad41fa85ef0106000405380571b8e01cc1b28c9c80af0fd41d8852f1962301c5b180ab00ae07dc4b540a7991201cc166862d1921020e0e5820480e70e2c1d88c7e80cf11cc446404f88a2222a01dc07b02d21c3a01cc45508a224aa01bc4670285005e01080530db5003607380a1010601ec00b80370b9a008400682e300cd003605080e7010601ec01b814d01a2005c0a585cd00420f8c2c586130b6a08a40618161074200346b283e302c20e8469080bf019618c406a400d8262086c006803d179e0874053804f05fa181c59a403781ce034400b814b01420a4c0ac81530246382c0888ddb01ce01ec57688890896222a018c15302b2030c01b817f02ea00e44668120802f005c05080d101ce01ec3094017802e00c40ae80e700f6034401d8083029a03ac1f080730c6e0f1a0a6c5cd010a0082075c4a1039900c6068811d010a0b942568148802f056c09b80170062082425080d101ce2e4418880d50c5a0cc2018c01701a20db40b181d7082d005e0b1815b002e04dc073807b010603441498547006217342d7858905ca0b8c220852902fa02fc0bb80ea80cf039c04180c30206019c2da414b808a2e42033c08502aa048c32e80e701a2135430f865f00ce1b1401e8441082d019e2648b910526110426f8067043e105a0a4c3ad1119051e025866a80e7051c1bb8072828f31841b28c6480b315ec02c4145899e119c0a98144800725f40014027804e000a024c049000505161e2800282872e3400141418eaa000a00fc01f000501a60348002815b02b4001413f84e6000a09ac3c1000504ce56880028257051c001401d803a000a094c4050005048e1e48002812f025c001411f89b2000a08ec11f0005046e212800282330b4c0014117861a000a08ac307000504466da80028213157400141078a3a000a082c37d0005040e29580028203) (q (ReplayFast.packedGroup 5 0x3741fc80b500320eec44b800700090066000800d002e004c00a8009045a0d841cc8085095e340c19d8147037e090c5fb8021152a00b402e805102c631441ec81d1185e12e400c4017802a11f40004009802a00240004015809a004e06e8001001a016c052801306ba01d2009c001002a004c02d80a50759004e006883c80230594000c00d0022201419c801300ca009414e801b03d6008c00b814905960004267865d054a325a00dc00d01ba224c027801310ca010c2cf820d00ca0af2009c00d002500460068011002703741e54011801a21c412f8805002202cc07280ad01f2111c1358013007a006c01a4011801a21c412f880511260c5c0328011057a222c38185bb0bb61c6438d86f119be0bc437c88dd09560d8443f85f102020b62007c00b0192021403280c11a06376c13b82a300da04b4104801f0d6e00ac022841703ae335a005c00b01a20092005c0e1001a03941d6839900160d7400a883c801b0034007804c80870984432403d807a0412020c04b01ad004602584470021000e02580810da21bdc1018002807f012c681833b00be33642d5403d812e0092002c0050091007600e8dda807300340304037818211fa000c00102c100ce444835d001600cc257892c8067222423e890b06ba002c30d8d030162376c0928009009624cc0638007088e011c47a402b80820972013c04b09ad002e0058360804b01d4005c00d0015007e1f18026803b0a8c6818d770406024c044835a8037003400e801f0036116c012401f82ae000200dc01b001a076c0158361003e168c0dd8037006600e41ef845a80730034612806716f500ce00f8038805702141cc4025988218e460c401b82a60002009c0b30025005e006839902920d8403c81130186005a000c08500360e1c0008d1c803b007c03a401b8036116c00f800d00e9006e6ed8135003600341b080530039006e006813506c2376c00d8076804701ec02a401d807e006e1d7888a8027014c0128106801b00340884011807201ec04c400d801a050403d8056801b006c0068011068e0074050400d8022004c006816102de082400ec00f08b50046054801300220824052802b003a001c1708beb178a174c17e401d803a008c23e80ef094a0cb4074812d007a00cc2d384208067004c0088209014a00ac1c281210a36058c3be8844804704ac009801104120294015802305b60f44093816302c202ac17c8045025e04e404a8267017d008e00980110056003407f83bb02820aec06740118046028407c83cd0066010c03780ff05c20034697804b02320042021c33d06820b6c170801d001a004c0aa8071074234b4291877d0612) (ReplayFast.packedGroup 4 0x1800106ba0052001c00d002e004c00183610c3603740354003802a00040018007000a002400580a1010a197405b801c8013005c00080150006001c0028ddb025a225c38880150002006c05b82b0800b00540008003000e376c0968277067637b40a3800f021e006c236800519e1000e006801500260004004827701ba0cec1b0801f0006051c00783990b72043c223801b0042021423180110b0208a43b085db005e1c74012802300321c2a012c40301b200c2011cb0b13422c14246840107ee1302008c013002a000400880850112017c68180dd07ca00a40208023004a03643198b22804b18cc56640239636036456440038026000c22d800a8007005c06e83bb036a000c2b786250bd20094011401b8022000400a80130035009601d83d9006d008e0008015001a008c1b040038002005400683610006008e2578038800700040088015002602146ed8d030572007c19d803b088e018c01f800307ca0d4c1fc836301220c241858001001a340c05880dd06c2008404d84e1042a24ec47184f101460952010c013001a005406e8032803b004c008800104ee340c0318421017a007435b401f801a0d842578001002a03a401c401b811200fc0134005801a000400b801506c20e646ed812d1a06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23721 : (runProg 6 (evenMask 217) (s23721,get4 s23721 0) p23721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h44 h56 h60 h64 h78 h80 h84 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := (R u16 (R u14 (R u8 Z779 8) 14) 16)
  have u12 := (R u16 (R u14 (R u8 Z788 8) 14) 16)
  have u32 := (R u16 (R u14 (R u8 Z791 8) 14) 16)
  have u48 := (R u16 (R u14 (R u8 Z792 8) 14) 16)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23721 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4704 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,Z6474,Z1111,Z1111⟩,⟨Z1941,Z7589,Z1941,Z1941⟩,Z2978⟩,⟨⟨Z182,(R Z5240 u15 15),Z182,Z182⟩,⟨Z1323,Z6815,Z1323,Z1323⟩,⟨(R Z2184 u108 108),Z7735,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3335⟩,⟨⟨Z459,(R (R Z5627 u48 48) u103 103),Z459,Z459⟩,⟨(R u93 Z1491 93),Z6993,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2475,Z3729⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6030,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z7239,Z1761,Z1761⟩,Z2628,Z4318⟩⟩,⟨⟨⟨Z35,(R Z4969 u12 12),Z35,Z35⟩,⟨Z1142,Z6570,Z1142,Z1142⟩,⟨Z1966,Z7641,Z1966,Z1966⟩,(R u127 Z3042 127)⟩,⟨⟨Z283,(R (R Z5293 u15 15) u48 48),Z283,Z283⟩,⟨Z1357,Z6836,Z1357,Z1357⟩,⟨Z2235,Z7772,Z2235,Z2235⟩,Z3488⟩,⟨⟨(R Z510 u78 78),(R (R Z5709 u32 32) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1533 93),(R Z7030 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2511 113),Z3855⟩,⟨⟨Z953,Z6095,Z953,Z953⟩,⟨(R Z1817 u103 103),Z7390,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2750 56),(R Z4404 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5007 u12 12) u32 32) u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z6694,Z1182,Z1182⟩,⟨Z2000,Z7661,Z2000,Z2000⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5457 u32 32),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1396,Z6859,Z1396,Z1396⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7833,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3540⟩,⟨⟨Z551,(R Z5736 u32 32),Z551,Z551⟩,⟨Z1643,Z7097,Z1643,Z1643⟩,(R u49 Z2530 49),(R Z4070 u12 12)⟩,⟨⟨(R u84 Z1022 84),Z6186,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u44 Z1833 44),Z7510,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u127 Z2831 127),(R Z4530 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5049 u12 12) u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z6736,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R (R Z2082 u72 72) u120 120),Z7689,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z5537 u32 32) u48 48),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1451,Z6951,Z1451,Z1451⟩,(R u45 (R u14 Z2338 14) 45),Z3642⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5958,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7141,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2579 49),(R Z4196 u15 15)⟩,⟨⟨(R u84 Z1038 84),Z6382,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1865 u108 108),Z7542,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2895 49),(R Z4591 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4928 u12 12) u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R Z6490 u64 64),Z1119,Z1119⟩,⟨Z1947,Z7607,Z1947,Z1947⟩,Z2991⟩,⟨⟨(R Z218 u13 13),(R (R Z5259 u15 15) u32 32),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1335,Z6820,Z1335,Z1335⟩,⟨(R Z2188 u108 108),Z7742,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3352⟩,⟨⟨(R Z483 u12 12),(R Z5653 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7004,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2485 u80 80),Z3738⟩,⟨⟨Z901,Z6050,Z901,Z901⟩,⟨Z1770,Z7307,Z1770,Z1770⟩,(R (R Z2675 u120 120) u124 124),Z4330⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4974 u12 12) u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,Z6590,Z1146,Z1146⟩,⟨Z1970,Z7647,Z1970,Z1970⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R Z296 u72 72),(R (R Z5305 u15 15) u48 48),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1368,Z6842,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z7785,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3498⟩,⟨⟨(R Z536 u12 12),(R Z5715 u32 32),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1580 93),Z7060,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2515 113),Z3868⟩,⟨⟨(R Z959 u20 20),Z6114,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,Z7495,Z1821,Z1821⟩,Z2778,(R Z4470 u32 32)⟩⟩,⟨⟨⟨Z87,(R (R Z5021 u12 12) u103 103),Z87,Z87⟩,⟨Z1190,(R Z6710 u64 64),Z1190,Z1190⟩,⟨(R u56 Z2033 56),Z7665,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u8 Z356 8),(R Z5468 u48 48),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1408,Z6872,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z7841 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3574⟩,⟨⟨Z560,(R Z5774 u48 48),Z560,Z560⟩,⟨(R Z1653 u80 80),Z7109,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2550 113),(R (R Z4079 u12 12) u32 32)⟩,⟨⟨(R u84 Z1026 84),Z6214,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1837,Z7516,Z1837,Z1837⟩,(R u56 Z2844 56),(R (R Z4536 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5213 u15 15),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1238 84),Z6742,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),Z7706,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u8 Z372 8),Z5570,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1468 29),Z6973,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2358 109),Z3651⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5978,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,Z7149,Z1734,Z1734⟩,(R u49 Z2590 49),(R Z4216 u15 15)⟩,⟨⟨(R u29 Z1044 29),Z6410,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),Z7555,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2933 113),(R Z4604 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4932 u12 12) u15 15) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,Z6534,Z1131,Z1131⟩,⟨Z1954,(R Z7611 u64 64),Z1954,Z1954⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5263 u15 15) u32 32) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,Z6825,Z1347,Z1347⟩,⟨(R u44 Z2198 44),Z7746,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3363⟩,⟨⟨Z499,(R Z5661 u32 32),Z499,Z499⟩,⟨(R u29 Z1507 29),Z7012,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2494 49),Z3767⟩,⟨⟨(R Z907 u20 20),Z6062,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1788,Z7312,Z1788,Z1788⟩,(R u113 Z2713 113),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4991 u12 12) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,Z6614,Z1155,Z1155⟩,⟨Z1974,(R Z7651 u64 64),Z1974,Z1974⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z300,(R Z5423 u103 103),Z300,Z300⟩,⟨Z1384,Z6846,Z1384,Z1384⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7804,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3506⟩,⟨⟨Z542,(R (R Z5720 u32 32) u48 48),Z542,Z542⟩,⟨(R u93 Z1590 93),Z7085,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2519 113),Z3876⟩,⟨⟨(R u84 Z969 84),Z6130,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1825,Z7501,Z1825,Z1825⟩,(R Z2782 u120 120),(R Z4515 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5027 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,Z6722,Z1197,Z1197⟩,⟨(R u56 (R u8 Z2040 8) 56),Z7676,(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,Z3196⟩,⟨⟨(R u8 Z360 8),(R Z5489 u48 48),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u60 Z1417 60),Z6887,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),(R Z7847 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3591⟩,⟨⟨Z564,(R (R Z5823 u48 48) u103 103),Z564,Z564⟩,⟨(R Z1658 u80 80),Z7116,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2554 113),(R (R Z4092 u12 12) u103 103)⟩,⟨⟨(R u84 Z1030 84),Z6258,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1848,Z7523,Z1848,Z1848⟩,(R u56 Z2852 56),Z4555⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5224 u15 15) u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R Z6747 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2150 44),(R Z7711 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z408 1),(R Z5593 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z6978,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2393 45),Z3680⟩,⟨⟨Z768,Z5994,Z768,Z768⟩,⟨Z1749,Z7165,Z1749,Z1749⟩,(R u113 Z2604 113),(R (R Z4234 u15 15) u48 48)⟩,⟨⟨(R u93 Z1082 93),Z6442,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z7568,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946,(R (R Z4631 u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4960 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,Z6554,Z1135,Z1135⟩,⟨Z1962,Z7635,Z1962,Z1962⟩,(R u60 Z3003 60)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z5279 u15 15),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1353,Z6829,Z1353,Z1353⟩,⟨Z2229,(R Z7762 u64 64),Z2229,Z2229⟩,Z3422⟩,⟨⟨(R Z506 u78 78),(R Z5693 u48 48),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1527 93),Z7024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2507 113),Z3826⟩,⟨⟨(R u84 Z923 84),Z6082,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1812 u103 103),(R Z7319 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2734,Z4364⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5003 u12 12) u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1169,Z6682,Z1169,Z1169⟩,⟨Z1984,Z7656,Z1984,Z1984⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R Z347 u72 72),(R Z5438 u48 48),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1390,Z6851,Z1390,Z1390⟩,⟨(R u45 Z2299 45),Z7809,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3534⟩,⟨⟨Z546,(R (R (R Z5727 u32 32) u48 48) u103 103),Z546,Z546⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7091,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2525 49),Z3881⟩,⟨⟨(R u84 Z1017 84),Z6154,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1829 44),Z7506,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2787,(R Z4520 u32 32)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5037 u12 12) u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,Z6728,Z1201,Z1201⟩,⟨Z2067,(R Z7681 u64 64),Z2067,Z2067⟩,(R Z3208 u125 125)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5514,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u84 Z1444 84),Z6896,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2334 45),Z3632⟩,⟨⟨Z605,(R Z5855 u48 48),Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7125,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2558 113),(R (R Z4104 u12 12) u48 48)⟩,⟨⟨(R u84 Z1034 84),Z6354,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1856,Z7534,Z1856,Z1856⟩,(R (R u56 Z2864 56) u64 64),Z4567⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5229 u15 15),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1307,Z6798,Z1307,Z1307⟩,⟨Z2170,(R Z7726 u64 64),Z2170,Z2170⟩,Z3325⟩,⟨⟨(R u65 Z446 65),(R Z5602 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z6984,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u127 (R u109 Z2420 109) 127),Z3716⟩,⟨⟨(R Z774 u80 80),Z6014,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,Z7229,Z1755,Z1755⟩,(R u113 Z2614 113),(R Z4247 u15 15)⟩,⟨⟨Z1096,Z6454,Z1096,Z1096⟩,⟨Z1931,(R Z7577 u64 64),Z1931,Z1931⟩,(R u60 Z2959 60),(R Z4675 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4922 u12 12) u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z6478,Z1114,Z1114⟩,⟨Z1943,Z7597,Z1943,Z1943⟩,Z2979⟩,⟨⟨(R u84 Z183 84),(R (R Z5242 u15 15) u48 48),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1327,(R Z6817 u64 64),Z1327,Z1327⟩,⟨(R Z2185 u108 108),Z7738,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3337⟩,⟨⟨(R u14 Z466 14),(R Z5638 u48 48),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1493 93),Z6996,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2482 u108 108),Z3733⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6034,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z7285,Z1762,Z1762⟩,(R u60 (R u56 Z2645 56) 60),(R Z4326 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4971 u12 12) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1143,Z6578,Z1143,Z1143⟩,⟨Z1967,Z7643,Z1967,Z1967⟩,(R u127 Z3044 127)⟩,⟨⟨Z292,(R Z5296 u15 15),Z292,Z292⟩,⟨Z1358,Z6837,Z1358,Z1358⟩,⟨(R Z2236 u108 108),Z7773,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3489⟩,⟨⟨(R Z511 u78 78),(R Z5710 u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1535 93),Z7034,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2512 113),Z3860⟩,⟨⟨Z954,(R Z6098 u64 64),Z954,Z954⟩,⟨Z1818,Z7489,Z1818,Z1818⟩,Z2754,(R Z4426 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5010 u12 12) u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R Z6698 u64 64),Z1184,Z1184⟩,⟨Z2001,Z7662,Z2001,Z2001⟩,Z3158⟩,⟨⟨(R Z352 u103 103),(R Z5458 u32 32),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1402,Z6860,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z7834,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3542⟩,⟨⟨Z556,(R (R Z5738 u32 32) u48 48),Z556,Z556⟩,⟨Z1645,Z7099,Z1645,Z1645⟩,(R u49 Z2531 49),(R Z4072 u12 12)⟩,⟨⟨(R u84 Z1023 84),Z6194,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1834,(R Z7511 u64 64),Z1834,Z1834⟩,(R (R Z2836 u103 103) u120 120),(R Z4531 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5208 u15 15),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1228 84),Z6737,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2083,Z7691,Z2083,Z2083⟩,(R u127 Z3246 127)⟩,⟨⟨(R u8 Z369 8),(R Z5540 u32 32),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u84 Z1453 84),Z6954,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 (R u14 Z2339 14) 45),Z3644⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5962,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1712,Z7146,Z1712,Z1712⟩,(R u49 Z2587 49),(R (R Z4210 u15 15) u32 32)⟩,⟨⟨(R u84 Z1040 84),Z6386,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1866 u108 108),Z7543,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2921 113),Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4929 u12 12) u15 15) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,Z6494,Z1121,Z1121⟩,⟨Z1948,Z7608,Z1948,Z1948⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5260 u15 15) u32 32) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1337,Z6821,Z1337,Z1337⟩,⟨Z2189,Z7743,Z2189,Z2189⟩,Z3355⟩,⟨⟨Z488,(R Z5654 u32 32),Z488,Z488⟩,⟨Z1500,Z7007,Z1500,Z1500⟩,(R (R Z2486 u80 80) u108 108),Z3756⟩,⟨⟨(R Z904 u20 20),Z6054,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1783,Z7308,Z1783,Z1783⟩,Z2681,Z4334⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4977 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,Z6594,Z1147,Z1147⟩,⟨Z1971,Z7648,Z1971,Z1971⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5418,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1369,Z6843,Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R Z7786 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3500⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z5717 u32 32) u103 103),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1581 93),Z7082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2516 113),Z3873⟩,⟨⟨(R Z960 u20 20),Z6118,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,Z7497,Z1822,Z1822⟩,Z2779,(R Z4495 u48 48)⟩⟩,⟨⟨⟨Z88,(R Z5022 u12 12),Z88,Z88⟩,⟨Z1193,Z6713,Z1193,Z1193⟩,⟨(R u8 Z2034 8),(R Z7666 u64 64),(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u8 Z357 8),(R Z5473 u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1410,Z6876,Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R Z7842 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3575⟩,⟨⟨Z561,(R Z5781 u48 48),Z561,Z561⟩,⟨(R Z1655 u80 80),Z7110,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2551 113),(R Z4084 u12 12)⟩,⟨⟨(R u84 Z1027 84),Z6218,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u44 Z1838 44),Z7518,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u56 Z2846 56),(R Z4546 u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5215 u15 15),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6743,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2116 109),Z7707,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z5572 u48 48),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u29 Z1470 29),Z6974,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2360 109),Z3671⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5982,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1735,Z7150,Z1735,Z1735⟩,(R u49 Z2591 49),(R Z4219 u15 15)⟩,⟨⟨(R u93 Z1070 93),Z6418,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z7559,Z1871,Z1871⟩,(R u113 Z2934 113),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4935 u12 12) u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,Z6538,Z1132,Z1132⟩,⟨Z1956,Z7625,Z1956,Z1956⟩,Z2997⟩,⟨⟨(R u65 Z233 65),(R (R Z5266 u15 15) u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z6826,Z1348,Z1348⟩,⟨(R u44 Z2199 44),(R Z7747 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3393⟩,⟨⟨Z500,Z5663,Z500,Z500⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7013,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2497 49),Z3773⟩,⟨⟨(R u84 Z920 84),Z6066,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1789,Z7314,Z1789,Z1789⟩,(R u113 Z2714 113),Z4342⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4992 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,Z6654,Z1158,Z1158⟩,⟨Z1975,Z7652,Z1975,Z1975⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u8 Z310 8),Z5424,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1385,(R Z6847 u64 64),Z1385,Z1385⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7805,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3527⟩,⟨⟨Z543,(R Z5723 u32 32),Z543,Z543⟩,⟨(R u93 Z1591 93),Z7086,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2521 113),Z3877⟩,⟨⟨Z979,Z6134,Z979,Z979⟩,⟨(R u44 Z1826 44),Z7502,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2783 u120 120),(R Z4516 u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5030 u12 12) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1198,Z6723,Z1198,Z1198⟩,⟨(R u56 Z2042 56),Z7678,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3198⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z5494 u48 48),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),Z6889,(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2324 109),(R Z7848 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3594⟩,⟨⟨Z593,(R (R Z5830 u48 48) u103 103),Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7118,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2555 113),(R Z4094 u12 12)⟩,⟨⟨(R u84 Z1031 84),Z6274,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,(R Z7530 u64 64),Z1850,Z1850⟩,(R u56 Z2853 56),Z4556⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5225 u15 15),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z6794,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2151 44),Z7720,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3306⟩,⟨⟨(R u65 Z434 65),(R Z5598 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6979,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u109 Z2409 109),Z3682⟩,⟨⟨(R Z771 u80 80),Z5998,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1751,(R Z7166 u64 64),Z1751,Z1751⟩,(R u113 Z2605 113),(R (R Z4235 u15 15) u48 48)⟩,⟨⟨(R u93 Z1083 93),Z6443,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z7569,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z2950 60),(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4961 u12 12) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z6558,Z1137,Z1137⟩,⟨Z1963,Z7637,Z1963,Z1963⟩,(R u60 Z3009 60)⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R Z5283 u15 15),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1354,Z6830,Z1354,Z1354⟩,⟨Z2230,(R Z7765 u64 64),Z2230,Z2230⟩,Z3427⟩,⟨⟨(R Z507 u78 78),Z5696,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1528 93),Z7025,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2508 113),Z3827⟩,⟨⟨Z926,Z6086,Z926,Z926⟩,⟨(R Z1813 u103 103),Z7345,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2747 56),(R Z4378 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5004 u12 12) u32 32) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1172,Z6683,Z1172,Z1172⟩,⟨Z1987,Z7657,Z1987,Z1987⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5441,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1391,Z6853,Z1391,Z1391⟩,⟨(R u45 Z2300 45),Z7810,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3536⟩,⟨⟨Z547,(R (R Z5730 u32 32) u103 103),Z547,Z547⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7092,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2526 49),(R (R Z4056 u12 12) u15 15)⟩,⟨⟨(R u84 Z1019 84),Z6162,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,Z7507,Z1830,Z1830⟩,(R u56 Z2797 56),(R (R Z4522 u32 32) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5040 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1204 8),Z6729,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7685,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u8 Z365 8),(R Z5516 u48 48),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1445,Z6912,Z1445,Z1445⟩,(R u45 Z2335 45),Z3633⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5907,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7129,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2575,(R Z4114 u12 12)⟩,⟨⟨(R u84 Z1035 84),Z6362,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1857,Z7537,Z1857,Z1857⟩,(R (R u56 Z2865 56) u64 64),(R Z4572 u48 48)⟩⟩,⟨⟨⟨Z176,(R (R Z5230 u15 15) u48 48),Z176,Z176⟩,⟨Z1315,Z6806,Z1315,Z1315⟩,⟨Z2179,Z7730,Z2179,Z2179⟩,Z3328⟩,⟨⟨(R u65 Z447 65),(R (R Z5603 u32 32) u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z6987,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2421 109),Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6018,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z7230,Z1756,Z1756⟩,(R u113 Z2615 113),(R Z4248 u15 15)⟩,⟨⟨Z1101,Z6458,Z1101,Z1101⟩,⟨Z1936,Z7579,Z1936,Z1936⟩,(R u60 Z2961 60),(R Z4676 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4926 u12 12) u15 15) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1116,Z6482,Z1116,Z1116⟩,⟨Z1945,Z7602,Z1945,Z1945⟩,Z2989⟩,⟨⟨(R u84 Z187 84),(R Z5245 u15 15),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1329,Z6818,Z1329,Z1329⟩,⟨(R Z2186 u108 108),Z7739,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3341⟩,⟨⟨(R u14 Z477 14),Z5641,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1494 93),Z6999,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2483 u80 80) u108 108),Z3735⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6038,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,(R Z7286 u64 64),Z1763,Z1763⟩,(R u84 Z2664 84),(R Z4327 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4972 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1144,Z6582,Z1144,Z1144⟩,⟨Z1968,Z7644,Z1968,Z1968⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5298 u15 15) u48 48),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1359,Z6839,Z1359,Z1359⟩,⟨(R Z2237 u108 108),Z7774,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3495⟩,⟨⟨Z512,(R Z5711 u32 32),Z512,Z512⟩,⟨(R Z1552 u78 78),Z7039,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2513 113),Z3861⟩,⟨⟨(R Z957 u20 20),Z6102,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1819,Z7490,Z1819,Z1819⟩,Z2769,Z4444⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5013 u12 12) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,Z6702,Z1186,Z1186⟩,⟨Z2002,Z7663,Z2002,Z2002⟩,(R Z3179 u64 64)⟩,⟨⟨(R u8 Z354 8),(R (R Z5459 u32 32) u48 48),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1406,Z6861,Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z7835,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3566⟩,⟨⟨Z557,(R Z5741 u32 32),Z557,Z557⟩,⟨Z1647,(R Z7106 u64 64),Z1647,Z1647⟩,(R u49 Z2532 49),(R Z4076 u12 12)⟩,⟨⟨(R u84 Z1024 84),Z6202,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u44 Z1835 44),Z7513,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 Z2841 56),(R (R Z4534 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5211 u15 15) u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1229,Z6738,Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z7697,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5546 u48 48),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u84 Z1456 84),Z6971,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2356 109),Z3647⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5966,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z7147,Z1723,Z1723⟩,(R u49 Z2588 49),(R (R Z4211 u15 15) u32 32)⟩,⟨⟨(R u84 Z1041 84),Z6390,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1868 u108 108),Z7544,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2927 113),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4930 u12 12) u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1122,Z6502,Z1122,Z1122⟩,⟨Z1950,Z7609,Z1950,Z1950⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z5261 u15 15) u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z6823,Z1341,Z1341⟩,⟨(R u44 Z2194 44),Z7744,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3357⟩,⟨⟨Z489,(R (R Z5655 u32 32) u103 103),Z489,Z489⟩,⟨(R u29 Z1505 29),Z7010,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2487 u80 80) u108 108),Z3763⟩,⟨⟨(R Z905 u20 20),Z6055,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1786,Z7309,Z1786,Z1786⟩,(R u49 Z2682 49),Z4336⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4980 u12 12) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R Z6598 u64 64),Z1148,Z1148⟩,⟨Z1972,Z7649,Z1972,Z1972⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R Z298 u78 78),(R Z5420 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1380,Z6844,Z1380,Z1380⟩,⟨Z2241,Z7789,Z2241,Z2241⟩,Z3503⟩,⟨⟨Z539,(R Z5718 u32 32),Z539,Z539⟩,⟨(R u93 Z1582 93),Z7083,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2517 113),Z3874⟩,⟨⟨(R u84 Z967 84),Z6122,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1823 44),Z7499,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2780,(R Z4496 u48 48)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5023 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1195,Z6719,Z1195,Z1195⟩,⟨(R u56 Z2036 56),Z7673,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3183⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5476 u48 48),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1411,Z6881,Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z7844,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3581⟩,⟨⟨Z562,(R (R Z5791 u48 48) u103 103),Z562,Z562⟩,⟨(R Z1656 u80 80),Z7112,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2552 113),(R Z4087 u12 12)⟩,⟨⟨(R u84 Z1028 84),Z6242,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1845,Z7520,Z1845,Z1845⟩,(R u56 Z2847 56),(R Z4547 u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5217 u15 15) u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z6745,Z1254,Z1254⟩,⟨Z2133,Z7709,Z2133,Z2133⟩,(R u127 Z3293 127)⟩,⟨⟨(R u8 Z376 8),Z5575,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u29 Z1473 29),Z6976,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2361 109),Z3675⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5986,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1736,(R Z7151 u64 64),Z1736,Z1736⟩,(R u113 Z2602 113),(R Z4220 u15 15)⟩,⟨⟨(R u93 Z1076 93),Z6430,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R Z7560 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2939 113),Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4955 u12 12) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,Z6546,Z1133,Z1133⟩,⟨Z1957,Z7633,Z1957,Z1957⟩,(R Z2998 u124 124)⟩,⟨⟨Z244,(R (R Z5272 u15 15) u48 48),Z244,Z244⟩,⟨Z1349,Z6827,Z1349,Z1349⟩,⟨Z2209,(R Z7758 u64 64),Z2209,Z2209⟩,Z3395⟩,⟨⟨Z501,(R Z5667 u48 48),Z501,Z501⟩,⟨(R u29 Z1509 29),Z7014,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2505 49),Z3774⟩,⟨⟨(R u84 Z921 84),Z6070,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1799,Z7316,Z1799,Z1799⟩,(R u113 Z2719 113),(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4997 u12 12) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1161,Z6674,Z1161,Z1161⟩,⟨Z1976,Z7654,Z1976,Z1976⟩,(R u60 Z3067 60)⟩,⟨⟨Z340,(R Z5426 u48 48),Z340,Z340⟩,⟨Z1386,Z6848,Z1386,Z1386⟩,⟨(R (R u44 (R Z2264 u12 12) 44) u48 48),Z7806,(R (R u44 (R Z2264 u12 12) 44) u48 48),(R (R u44 (R Z2264 u12 12) 44) u48 48)⟩,Z3528⟩,⟨⟨Z544,(R (R Z5725 u32 32) u103 103),Z544,Z544⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7087,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2522,Z3878⟩,⟨⟨Z988,Z6138,Z988,Z988⟩,⟨(R u44 Z1827 44),Z7503,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2784 u120 120),(R Z4518 u32 32)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5031 u12 12) u48 48) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,Z6725,Z1199,Z1199⟩,⟨(R u56 (R u8 Z2046 8) 56),Z7679,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z5497,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1440,Z6890,Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R Z7852 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3613⟩,⟨⟨Z594,Z5841,Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2556 113),(R Z4096 u12 12)⟩,⟨⟨(R u84 Z1032 84),Z6278,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1851,Z7531,Z1851,Z1851⟩,(R u56 Z2856 56),(R Z4558 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5227 u15 15) u103 103),Z141,Z141⟩,⟨(R u93 Z1287 93),Z6796,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2152 44),Z7721,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z5599 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z6980,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u127 (R u109 Z2411 109) 127),Z3684⟩,⟨⟨(R Z772 u80 80),Z6006,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1753,Z7203,Z1753,Z1753⟩,(R u113 Z2612 113),(R (R Z4236 u15 15) u48 48)⟩,⟨⟨Z1091,(R Z6446 u64 64),Z1091,Z1091⟩,⟨Z1924,Z7570,Z1924,Z1924⟩,Z2952,(R Z4656 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4964 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z6562,Z1140,Z1140⟩,⟨Z1964,Z7638,Z1964,Z1964⟩,(R Z3025 u63 63)⟩,⟨⟨(R u8 Z263 8),(R (R Z5285 u15 15) u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1355,Z6831,Z1355,Z1355⟩,⟨Z2231,Z7770,Z2231,Z2231⟩,Z3452⟩,⟨⟨(R Z508 u78 78),(R Z5700 u48 48),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1530 93),Z7028,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2509 113),Z3829⟩,⟨⟨Z934,Z6090,Z934,Z934⟩,⟨(R Z1814 u103 103),Z7362,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2748 56),Z4388⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5005 u12 12) u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,(R Z6686 u64 64),Z1177,Z1177⟩,⟨Z1989,Z7658,Z1989,Z1989⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5449 u48 48),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1394,Z6857,Z1394,Z1394⟩,⟨(R u45 Z2304 45),(R Z7814 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3538⟩,⟨⟨Z548,(R Z5732 u32 32),Z548,Z548⟩,⟨Z1637,Z7093,Z1637,Z1637⟩,(R u49 Z2528 49),(R Z4062 u12 12)⟩,⟨⟨(R u84 Z1020 84),(R Z6166 u64 64),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1831,Z7508,Z1831,Z1831⟩,Z2803,(R (R Z4523 u32 32) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5042 u12 12) u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u56 Z1205 56),(R Z6730 u64 64),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7686 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u8 Z366 8),(R Z5532 u32 32),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1447 84),Z6947,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 (R u14 Z2336 14) 45),Z3639⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5935,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7134,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2576 49),(R Z4116 u12 12)⟩,⟨⟨(R u84 Z1036 84),Z6370,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1860,Z7540,Z1860,Z1860⟩,(R (R u56 Z2866 56) u64 64),Z4583⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5233 u15 15),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1321,Z6808,Z1321,Z1321⟩,⟨Z2182,(R Z7731 u64 64),Z2182,Z2182⟩,Z3331⟩,⟨⟨(R u65 Z452 65),(R Z5606 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1489 93),Z6988,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3725⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6022,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,Z7235,Z1759,Z1759⟩,(R u113 Z2616 113),Z4314⟩,⟨⟨Z1107,Z6462,Z1107,Z1107⟩,⟨Z1937,Z7580,Z1937,Z1937⟩,(R u60 Z2962 60),(R Z4702 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4927 u12 12) u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,Z6486,Z1118,Z1118⟩,⟨Z1946,Z7606,Z1946,Z1946⟩,Z2990⟩,⟨⟨(R Z189 u72 72),(R (R Z5258 u15 15) u32 32),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1330,Z6819,Z1330,Z1330⟩,⟨Z2187,(R Z7740 u64 64),Z2187,Z2187⟩,Z3351⟩,⟨⟨(R u14 Z478 14),(R Z5645 u48 48),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),Z7001,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2484 u80 80) u108 108),Z3737⟩,⟨⟨Z883,Z6046,Z883,Z883⟩,⟨Z1765,(R Z7291 u64 64),Z1765,Z1765⟩,(R u84 Z2670 84),(R Z4328 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4973 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,Z6586,Z1145,Z1145⟩,⟨Z1969,Z7646,Z1969,Z1969⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5301 u15 15),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1360,Z6840,Z1360,Z1360⟩,⟨(R Z2238 u108 108),(R Z7775 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3496⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z5712 u32 32) u48 48),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1564 29),Z7054,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2514 113),Z3866⟩,⟨⟨(R Z958 u20 20),Z6106,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1820 44),Z7493,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2770,(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5016 u12 12) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R Z6706 u64 64),Z1187,Z1187⟩,⟨Z2030,Z7664,Z2030,Z2030⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5464,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1407,(R Z6862 u64 64),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z7840,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩,⟨⟨Z559,(R (R Z5745 u32 32) u48 48),Z559,Z559⟩,⟨Z1650,Z7108,Z1650,Z1650⟩,(R u113 Z2549 113),(R (R Z4078 u12 12) u32 32)⟩,⟨⟨(R u84 Z1025 84),Z6210,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1836 44),Z7514,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u56 Z2843 56),(R (R Z4535 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5212 u15 15),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1232 84),Z6740,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2110 109),Z7699,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5560 u103 103),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1462 u124 124),Z6972,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2357 109),Z3649⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5974,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1733,Z7148,Z1733,Z1733⟩,(R u49 Z2589 49),(R Z4214 u15 15)⟩,⟨⟨Z1042,Z6402,Z1042,Z1042⟩,⟨(R Z1869 u108 108),(R Z7545 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2928 113),Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4931 u12 12) u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,Z6514,Z1125,Z1125⟩,⟨Z1951,Z7610,Z1951,Z1951⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5262 u15 15) u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z6824,Z1343,Z1343⟩,⟨(R u44 Z2197 44),Z7745,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3359⟩,⟨⟨Z495,(R (R Z5658 u32 32) u48 48),Z495,Z495⟩,⟨(R u29 (R u14 Z1506 14) 29),Z7011,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2490 49),Z3765⟩,⟨⟨(R Z906 u20 20),Z6058,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1787,Z7311,Z1787,Z1787⟩,(R u113 Z2708 113),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4986 u12 12) u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,Z6610,Z1154,Z1154⟩,⟨Z1973,Z7650,Z1973,Z1973⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5422,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1383,Z6845,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7803,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3505⟩,⟨⟨Z541,(R Z5719 u32 32),Z541,Z541⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7084,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2518 113),Z3875⟩,⟨⟨(R u84 Z968 84),Z6126,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1824,(R Z7500 u64 64),Z1824,Z1824⟩,(R Z2781 u120 120),(R Z4514 u32 32)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5024 u12 12) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1196,Z6720,Z1196,Z1196⟩,⟨(R u8 Z2037 8),Z7674,(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z3195⟩,⟨⟨(R u8 Z359 8),(R (R Z5483 u48 48) u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1413,(R Z6882 u64 64),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z7846,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3589⟩,⟨⟨Z563,(R Z5809 u48 48),Z563,Z563⟩,⟨(R Z1657 u80 80),Z7115,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2553 113),(R Z4088 u12 12)⟩,⟨⟨(R u84 Z1029 84),Z6246,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1847,(R Z7521 u64 64),Z1847,Z1847⟩,(R u56 Z2850 56),(R Z4548 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5220 u15 15),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z6746,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z7710,Z2136,Z2136⟩,(R u127 Z3294 127)⟩,⟨⟨Z406,(R Z5579 u48 48),Z406,Z406⟩,⟨(R u29 Z1474 29),Z6977,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2363 109),Z3677⟩,⟨⟨Z767,Z5990,Z767,Z767⟩,⟨Z1737,Z7160,Z1737,Z1737⟩,(R u113 Z2603 113),(R (R Z4222 u15 15) u103 103)⟩,⟨⟨(R u93 Z1077 93),Z6434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z7565 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2942 u125 125),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4957 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,Z6550,Z1134,Z1134⟩,⟨Z1960,Z7634,Z1960,Z1960⟩,Z2999⟩,⟨⟨Z247,(R Z5275 u15 15),Z247,Z247⟩,⟨Z1350,(R Z6828 u64 64),Z1350,Z1350⟩,⟨Z2215,Z7761,Z2215,Z2215⟩,Z3413⟩,⟨⟨Z505,Z5670,Z505,Z505⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z7015 u64 64),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2506 113),Z3823⟩,⟨⟨(R u84 Z922 84),Z6078,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1800,Z7318,Z1800,Z1800⟩,(R u113 Z2720 113),Z4362⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5002 u12 12) u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,Z6678,Z1167,Z1167⟩,⟨Z1983,Z7655,Z1983,Z1983⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z343,Z5436,Z343,Z343⟩,⟨Z1389,Z6850,Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z7808,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3531⟩,⟨⟨Z545,(R (R Z5726 u32 32) u103 103),Z545,Z545⟩,⟨(R u93 Z1593 93),Z7089,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2523 49),Z3879⟩,⟨⟨(R u84 Z1016 84),Z6150,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1828,Z7504,Z1828,Z1828⟩,(R Z2786 u120 120),(R Z4519 u32 32)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5036 u12 12),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,Z6726,Z1200,Z1200⟩,⟨(R u56 (R u8 Z2049 8) 56),Z7680,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,(R Z3207 u125 125)⟩,⟨⟨(R u8 Z363 8),(R Z5501 u48 48),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1442,Z6893,Z1442,Z1442⟩,(R (R u109 Z2328 109) u125 125),Z3620⟩,⟨⟨Z599,(R Z5845 u48 48),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7122,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2557 113),(R (R Z4103 u12 12) u48 48)⟩,⟨⟨(R u84 Z1033 84),Z6286,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1854,Z7533,Z1854,Z1854⟩,(R u56 Z2859 56),Z4564⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5228 u15 15),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1304,Z6797,Z1304,Z1304⟩,⟨Z2156,Z7725,Z2156,Z2156⟩,Z3318⟩,⟨⟨(R u65 Z441 65),(R Z5601 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R Z6981 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2412 109),Z3686⟩,⟨⟨(R Z773 u80 80),Z6010,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,Z7207,Z1754,Z1754⟩,(R u113 Z2613 113),(R Z4246 u15 15)⟩,⟨⟨Z1095,Z6450,Z1095,Z1095⟩,⟨Z1930,Z7576,Z1930,Z1930⟩,(R u60 Z2958 60),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4968 u12 12) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R Z6566 u64 64),Z1141,Z1141⟩,⟨Z1965,Z7640,Z1965,Z1965⟩,(R u127 Z3037 127)⟩,⟨⟨(R u14 Z267 14),(R (R Z5286 u15 15) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1356,Z6833,Z1356,Z1356⟩,⟨Z2232,Z7771,Z2232,Z2232⟩,Z3456⟩,⟨⟨Z509,(R Z5708 u32 32),Z509,Z509⟩,⟨(R u93 Z1531 93),Z7029,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2510 113),Z3830⟩,⟨⟨Z936,Z6094,Z936,Z936⟩,⟨Z1815,Z7375,Z1815,Z1815⟩,(R u56 Z2749 56),(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5006 u12 12) u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,Z6690,Z1180,Z1180⟩,⟨Z1996,(R Z7659 u64 64),Z1996,Z1996⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5454 u32 32),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1395,Z6858,Z1395,Z1395⟩,⟨(R u45 Z2309 45),(R Z7816 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3539⟩,⟨⟨Z550,(R (R Z5733 u32 32) u48 48),Z550,Z550⟩,⟨Z1641,(R Z7094 u64 64),Z1641,Z1641⟩,(R u49 Z2529 49),(R Z4064 u12 12)⟩,⟨⟨(R u84 Z1021 84),Z6178,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 Z1832 44),Z7509,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u127 Z2828 127),(R Z4526 u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5045 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6734,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7688,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z5536 u32 32),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u84 Z1450 84),Z6950,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2337 45),Z3641⟩,⟨⟨(R Z615 u108 108),Z5954,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7136 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2578 49),(R Z4194 u15 15)⟩,⟨⟨(R u84 Z1037 84),Z6378,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1863,Z7541,Z1863,Z1863⟩,Z2893,Z4584⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5236 u15 15) u32 32),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1322,Z6810,Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z7733,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3333⟩,⟨⟨Z455,(R Z5612 u48 48),Z455,Z455⟩,⟨(R u93 Z1490 93),Z6989,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2469,Z3726⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,Z7236,Z1760,Z1760⟩,(R u113 Z2617 113),Z4316⟩,⟨⟨Z1108,Z6470,Z1108,Z1108⟩,⟨Z1940,Z7588,Z1940,Z1940⟩,Z2965,(R Z4703 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23721 ok23721)
