import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s36840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7852597305) (lf 57349) (lf 57349)) (node (lf 31337759285257) (lf 1008893184392323102) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 6641611585233067819048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 135249460641806) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 22541129293831) (lf 3408159) (lf 22541129293831) (lf 22541129293831)) (node (lf 24741763391493) (lf 6198790635077291409424) (lf 24741763391493) (lf 24741763391493)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667))) (node (node (lf 112711552868493) (lf 3539285) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637881001) (lf 6420169582758764707864) (lf 15637881001) (lf 15637881001)) (node (lf 114912455614601) (lf 972878684984377400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 7969741127546529169444) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 819734300642795536) (lf 14161207443) (lf 14161207443)) (node (lf 95669055717520) (lf 6715389547731715719196) (lf 95669055717520) (lf 95669055717520)) (node (lf 14027382927) (lf 1153030365385375752) (lf 14027382927) (lf 14027382927)) (node (lf 59930564993069) (lf 1153051259327840312) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 1335443) (lf 16376496348) (lf 1335443) (lf 1335443)) (node (lf 119309428007049) (lf 1008898681950724136) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974313) (lf 8265060171711282511912) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 107762072190996) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 92919001325703) (lf 3457321) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 7895909104260166680592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 10403037198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1826911) (lf 127555697705016) (lf 1826911) (lf 1826911))) (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 6420223625954293252120) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1071984265065775208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 7969876235535350530084) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 878296495538143256) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 7527091322972686172188) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 114358605185036) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877742) (lf 1153056757691367492) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 10478020865789331144716) (lf 900827139535339566) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 8265042159511796252716) (lf 417835) (lf 417835)) (node (lf 729113) (lf 8707691946493453205524) (lf 729113) (lf 729113))) (node (node (lf 1138699) (lf 3473719) (lf 1138699) (lf 1138699)) (node (lf 8486322021408760414342) (lf 7895963147455695224848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 11007123492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585320401457348696) (lf 127556637229126) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062944631225090188) (lf 7379481339386699038744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 1153003977105915912) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 8781695104366632828964) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447000599) (lf 878294296783290396) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 6420241643651337650206) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 9002749775282748817420) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 1153055660595642472) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 2617434119) (lf 2617434119)) (node (lf 105014031999119) (lf 1008906378532118582) (lf 105014031999119) (lf 105014031999119)) (node (lf 516151) (lf 7896125293534955274286) (lf 516151) (lf 516151)) (node (lf 761939) (lf 6789140491931134230550) (lf 761939) (lf 761939))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 11342766245) (lf 7527082309176361648144) (lf 11342766245) (lf 11342766245)) (node (lf 48933166948361) (lf 16510050422) (lf 48933166948361) (lf 48933166948361)) (node (lf 827427) (lf 129757942218856) (lf 827427) (lf 827427))) (node (node (lf 114908697059469) (lf 684626310546522128) (lf 114908697059469) (lf 114908697059469)) (node (lf 16040583343) (lf 6346391615862070296604) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 1153011673687425032) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 8707908129171172032550) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118209782145171) (lf 1008913529384468508) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 7896017198347805163550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262711205956) (lf 8560262104693537964044) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 7986667575)))) (node (node (node (node (lf 1106053) (lf 1693418338862825528) (lf 1106053) (lf 1106053)) (node (lf 10330573028832560988180) (lf 774711505823563816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813353) (lf 8264925063722461151272) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653084887) (lf 7305649321597894688782) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 22541666230281) (lf 3522847) (lf 22541666230281) (lf 22541666230281)) (node (lf 88253503491431971867082756) (lf 7379382255796850196496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 738675560167014408) (lf 1663171) (lf 1663171)) (node (lf 794717) (lf 17181212708) (lf 794717) (lf 794717))) (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 7895909108658213191704) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1071957876786708536) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 9002758795676143108132) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004465171) (lf 900827137522073616) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 6641611578635998052380) (lf 12148170899) (lf 12148170899)) (node (lf 13624729743) (lf 8707908112678497615880) (lf 13624729743) (lf 13624729743)) (node (lf 15906726093) (lf 8560181070686570725444) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 872488965) (lf 210014103650366) (lf 872488965) (lf 872488965)) (node (lf 7969822186296669536392) (lf 900827139401121836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 7527055302971760164908) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973401673) (lf 129752305074196) (lf 5973401673) (lf 5973401673))) (node (node (lf 110511187370117) (lf 3457325) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 6420178585559972954128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 10403086356) (lf 1630279) (lf 1630279)) (node (lf 778327) (lf 135252279214136) (lf 778327) (lf 778327))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856059404) (lf 7527028270378879615000) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 8560181053094384680996) (lf 16443547813) (lf 16443547813))) (node (node (lf 6641530511650192507012) (lf 900803493190197272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 8265042150715703230492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 130851279847436) (lf 6510223433) (lf 6510223433)) (node (lf 7315726417) (lf 1153049061244076102) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 13221601413) (lf 13221601413)) (node (lf 85837127663780156267462668) (lf 1008901980485435427) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 6715425586424339398702) (lf 1564843) (lf 1564843)) (node (lf 5973286937) (lf 1153049057888632852) (lf 5973286937) (lf 5973286937))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 22542605918217) (lf 6715389541134645952528) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 13153894427) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025179345) (lf 127557308317776) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 6715425574329711493144) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 107761266884616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 9076861023945032040484) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 878300893853155356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098977826827436180) (lf 7527046288075924013086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 712787) (lf 8781478918390379118604) (lf 712787) (lf 712787)) (node (lf 958565) (lf 1153056760912593012) (lf 958565) (lf 958565)))) (node (node (node (lf 10134560903) (lf 3162391) (lf 10134560903) (lf 10134560903)) (node (lf 999903581552459918) (lf 963880277192015939) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564855) (lf 7896026217641687826484) (lf 1564855) (lf 1564855)) (node (lf 778315) (lf 8781388851895389683734) (lf 778315) (lf 778315))) (node (node (lf 42334217805837) (lf 3457353) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524455) (lf 7527091316375616405520) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874249) (lf 828752501791981604) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 17181769832) (lf 1925349) (lf 1925349))) (node (node (lf 114908697043081) (lf 702640711203520528) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384971407) (lf 7379409283991684235292) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1153012773199069192) (lf 121509793800333) (lf 121509793800333)) (node (lf 1049465172316979368) (lf 9076689898154307928120) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 783715955963707422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 7896026205547059920926) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262308438036) (lf 1153052355886694412) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 135805928259766)))) (node (node (node (node (lf 1597573) (lf 1693417238545760312) (lf 1597573) (lf 1597573)) (node (lf 101715094462613) (lf 819747502097350696) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655849) (lf 8264952085320225423400) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 1153022669206519822) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 5829873768000938803216) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336097181701) (lf 1044920334828765192) (lf 42336097181701) (lf 42336097181701)) (node (lf 761885) (lf 118758396592166) (lf 761885) (lf 761885))) (node (node (lf 7527046286980976582794) (lf 3473755) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611234443) (lf 6420178589958019465240) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1044942876092203076) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 7305739405685070168100) (lf 7315693605) (lf 7315693605))) (node (node (lf 1946361877) (lf 963877532305375248) (lf 1946361877) (lf 1946361877)) (node (lf 8929043885775664726162) (lf 7895990175650529263644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065159878) (lf 1153056753664835592) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906480301) (lf 8781587035567761784900) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 253979) (lf 1008900880973979692) (lf 253979) (lf 253979)) (node (lf 12416524441) (lf 7896017206044386557996) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348761) (lf 6125057704176870785044) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110512261177481) (lf 3408175) (lf 110512261177481) (lf 110512261177481)) (node (lf 100616656707719) (lf 7526983229984559317008) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 972862741596012564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843423) (lf 118760409858116) (lf 1843423) (lf 1843423))) (node (node (lf 9731956875) (lf 3285391) (lf 9731956875) (lf 9731956875)) (node (lf 15906218155) (lf 6641602569237720039448) (lf 15906218155) (lf 15906218155)) (node (lf 15772262603) (lf 1152999579059339272) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 9076689887159191650340) (lf 7047274567) (lf 7047274567))) (node (node (lf 810733704834072708) (lf 963877532842246168) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 6346436652957855711262) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632368042000) (lf 6125057699778824273932) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 202317522337872) (lf 8707908152260916215888) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 1105927) (lf 3358987) (lf 1105927) (lf 1105927)) (node (lf 120956816408716) (lf 878301994975412276) (lf 120956816408716) (lf 120956816408716)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 123709622395033) (lf 107762206408726) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241161) (lf 6641611572038928285712) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 13959913552) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345441489) (lf 135253889826896) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 44531361898505) (lf 3416479) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567594852366) (lf 7896026202248525037592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 127552476479496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 8560118003799113007142) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 900805692213190684) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772796951) (lf 6715398556030482104350) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 8560172032700990390284) (lf 14430134419) (lf 14430134419)) (lf 16443547829))) (node (node (node (lf 11208351879) (lf 3522841) (lf 11208351879) (lf 11208351879)) (node (lf 352291) (lf 963882476215304259) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 7896125296833490157620) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1153040261929697302) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787531) (lf 3440973) (lf 112709673787531) (lf 112709673787531)) (node (lf 128105521160359) (lf 7896107262643771342864) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 1044925283906158628) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 135255903092846) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 756694357259911184) (lf 1204243) (lf 1204243)) (node (lf 11745468585) (lf 6346436651858344083484) (lf 11745468585) (lf 11745468585)) (node (lf 8707800064226900869260) (lf 9076626821371245559816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 8781587028970692018232) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551489900678) (lf 878301993499017246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 100617327796375) (lf 8265042151815214858270) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1153003977508569102) (lf 65426915254343) (lf 65426915254343)) (lf 1112522164304265398)))) (node (node (node (node (lf 1597575) (lf 140753864851676) (lf 1597575) (lf 1597575)) (node (lf 119309428007063) (lf 918841537642201128) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639449) (lf 7527172394363048755240) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1153003977911222292) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 79791760605869320014209030) (lf 3260711) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6641602578041397330052) (lf 6641530507245635469328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 9395462156) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304989) (lf 107764488110136) (lf 15101304989) (lf 15101304989))) (node (node (lf 17043571204107) (lf 3375457) (lf 17043571204107) (lf 17043571204107)) (node (lf 15771984011) (lf 7526983234382605828120) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035209) (lf 1044949473161969744) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 9002839860469435924516) (lf 15906709733) (lf 15906709733))) (node (node (lf 3557007381) (lf 1008913528579162128) (lf 3557007381) (lf 3557007381)) (node (lf 29140480991253) (lf 7527082315773431414812) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978771065127054) (lf 90169349013516) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909415) (lf 8781695121958818873412) (lf 909415) (lf 909415)))) (node (node (node (lf 4630683653) (lf 3260675) (lf 4630683653) (lf 4630683653)) (node (lf 1302683) (lf 819750793317302307) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 7896026213243641315372) (lf 499755) (lf 499755)) (node (lf 794713) (lf 8560027921910960783380) (lf 794713) (lf 794713))) (node (node (lf 7379454313395251101828) (lf 3424565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298439) (lf 6641584550441164013584) (lf 127005875298439) (lf 127005875298439)) (node (lf 118210990497927) (lf 10066550806) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826975) (lf 135253084520516) (lf 1826975) (lf 1826975))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 11611185293) (lf 7895981166252251250712) (lf 11611185293) (lf 11611185293)) (node (lf 15772246155) (lf 9002677715489687502856) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 8781623046772594769956) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238247673875) (lf 711654507528044572) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702322573461) (lf 7379454321087469649950) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206729) (lf 7969732107153134878732) (lf 15101206729) (lf 15101206729)) (node (lf 13651122103080490516530) (lf 1153051260938453072) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 4764803079) (lf 4764803079)) (node (lf 10551960965571011592206) (lf 900819985864613942) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 8264961095818015064110) (lf 4094009373) (lf 4094009373)) (node (lf 119311374549144) (lf 127553416003606) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 24740957888523) (lf 3342661) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999369) (lf 7895990169053459496976) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 15838961772) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214564942032) (lf 130856380121176) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1225023080250851336) (lf 3441023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16040452267) (lf 7896125281440327368728) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 6125057697579801018376) (lf 114912724082829) (lf 114912724082829)) (node (lf 860233) (lf 1153029267886997542) (lf 860233) (lf 860233))) (node (node (lf 118207768879239) (lf 918841536836894748) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 8264925058224903012382) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973254165) (lf 7969930265536739541004) (lf 5973254165) (lf 5973254165)) (lf 974951))) (node (node (node (lf 13356032135) (lf 3473693) (lf 13356032135) (lf 13356032135)) (node (lf 1400995) (lf 1008923970718318659) (lf 1400995) (lf 1400995)) (node (lf 2105529) (lf 7896107283534492270646) (lf 2105529) (lf 2105529)) (node (lf 1827027) (lf 107763145932836) (lf 1827027) (lf 1827027))) (node (node (lf 86321394720901) (lf 3375445) (lf 86321394720901) (lf 86321394720901)) (node (lf 15637749925) (lf 8265105194513416765456) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147973) (lf 972868789379727398) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 17181884534) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 10134659219) (lf 10134659219)) (node (lf 1433745) (lf 7379454319987958022172) (lf 1433745) (lf 1433745)) (node (lf 14027415751) (lf 8560172030501967134728) (lf 14027415751) (lf 14027415751)) (node (lf 16040943787) (lf 8781695115361749106744) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301653) (lf 918821190502998046) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 6641602578033813061672) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 108861181181966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986815065))))) (node (node (node (node (node (lf 90117) (lf 7852466233) (lf 90117) (lf 90117)) (node (lf 48929945329673) (lf 1008895937332641822) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 7379481348182792060968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 17181032462) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 40133315338247) (lf 3440927) (lf 40133315338247) (lf 40133315338247)) (node (lf 55528357437477) (lf 6346364587667236257808) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 8265105225299742343240) (lf 680003) (lf 680003)) (node (lf 1663131) (lf 130852890460196) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049477) (lf 3359063) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637749897) (lf 6641530511643681980440) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906183) (lf 1044936279022436408) (lf 128107668906183) (lf 128107668906183)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161436819) (lf 819744752043212816) (lf 14161436819) (lf 14161436819)) (node (lf 1466419) (lf 7379472334386467536924) (lf 1466419) (lf 1466419)) (node (lf 16040845521) (lf 1153035862943596552) (lf 16040845521) (lf 16040845521)) (node (lf 7315693613) (lf 1153052358839484472) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1597587) (lf 210014640652382) (lf 1597587) (lf 1597587)) (node (lf 828746454143238280) (lf 1008913530189774888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 8265105207707556298792) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 114359142055956) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110511187370119) (lf 3375405) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 8264843985735028801552) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 738675560569667598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338135) (lf 129754720993336) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750411) (lf 3514795) (lf 25840603750411) (lf 25840603750411)) (node (lf 11068316684945203691532) (lf 6641584554839210524696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 1108013062084804712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 8560172045895129923620) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 878297595049787416) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 118756651761676) (lf 6510223437) (lf 6510223437)) (node (lf 7449976937) (lf 1153035867104346182) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 10478164980977407000588) (lf 918841538044854318) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 417819) (lf 7896125292435443646508) (lf 417819) (lf 417819)) (node (lf 6510288969) (lf 7969930269934786052116) (lf 6510288969) (lf 6510288969))) (node (node (lf 1006739467) (lf 3178809) (lf 1006739467) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 8264898028930557345808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 11141341222) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348688) (lf 135253218738246) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10671480967) (lf 3375481) (lf 10671480967) (lf 10671480967)) (node (lf 1433647) (lf 7527055291976643887128) (lf 1433647) (lf 1433647)) (node (lf 59929625501773) (lf 90169080578056) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577798375) (lf 9003056033251550101540) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327059) (lf 878296495806578716) (lf 30238650327059) (lf 30238650327059)) (node (lf 828761849185206420) (lf 6641602572536254922782) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085556881) (lf 9076536751577721241612) (lf 123709085556881) (lf 123709085556881)) (node (lf 16309182643) (lf 1153056760107286632) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4764917767) (lf 3522833) (lf 4764917767) (lf 4764917767)) (node (lf 855771350710796430) (lf 1008913531129298998) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 8265060175009817395246) (lf 4228243487) (lf 4228243487)) (node (lf 761931) (lf 7305649325995941199894) (lf 761931) (lf 761931))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716168335525) (lf 7896017190651223769104) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 2097179) (lf 57729259970569) (lf 57729259970569)) (node (lf 843843) (lf 130857453863016) (lf 843843) (lf 843843))) (node (node (lf 9731956873) (lf 734170311808974864) (lf 9731956873) (lf 9731956873)) (node (lf 16040452239) (lf 6420178592157042720796) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 6789149491433807593480) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 9076843010646034153510) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985488007) (lf 756694358199435294) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 8264952079822667284510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200349672228290580) (lf 8707908114877520871436) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 135805995245751)))) (node (node (node (node (lf 1138821) (lf 1693418338862694456) (lf 1138821) (lf 1138821)) (node (lf 10330573028832560988168) (lf 878296496611885096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 6715425583125804515368) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881943) (lf 7969732108252646506510) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 40133852274697) (lf 3178789) (lf 40133852274697) (lf 40133852274697)) (node (lf 88255274378863047984037892) (lf 7526956208386795044880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 747682759421771784) (lf 1728707) (lf 1728707)) (node (lf 6510321741) (lf 101166210285606) (lf 6510321741) (lf 6510321741))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485291) (lf 8264843990133075312664) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 891820488761327684) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 9076545771971115532324) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946329107) (lf 918823943845543952) (lf 1946329107) (lf 1946329107)) (node (lf 16308936883) (lf 6715398554930970476572) (lf 16308936883) (lf 16308936883)) (node (lf 16040681615) (lf 1153049057083326472) (lf 16040681615) (lf 16040681615)) (node (lf 15906726061) (lf 9002902928456405270596) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1409359877) (lf 1720439936224313406) (lf 1409359877) (lf 1409359877)) (node (lf 972878684850667656) (lf 918841537910636588) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416622761) (lf 7895990184446622285868) (lf 12416622761) (lf 12416622761)) (node (lf 729175) (lf 134150351650836) (lf 729175) (lf 729175))) (node (node (lf 110512261111941) (lf 3506477) (lf 110512261111941) (lf 110512261111941)) (node (lf 88859811120682653817520134) (lf 6641539514444890226704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858498) (lf 738675560972320788) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6376054815) (lf 17181376568) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11068532865973856010252) (lf 7895963151853741735960) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5167996939) (lf 7674476113383164837896) (lf 5167996939) (lf 5167996939)) (node (lf 15369543845) (lf 8707755005684329529380) (lf 15369543845) (lf 15369543845))) (node (node (lf 702645114753925252) (lf 900827138058944536) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025196665124454420) (lf 7896125283639350624284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750363153) (lf 134149814779916) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657385143260479568) (lf 1153055658313941062) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 11074183301) (lf 11074183301)) (node (lf 121506572181645) (lf 1008901984982138926) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 7379508373079091216430) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 1153051256911921172) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11476770955) (lf 3506491) (lf 11476770955) (lf 11476770955)) (node (lf 57727112241189) (lf 7379472327789397770256) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 13154607172) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345490649) (lf 129756331606096) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 11142112669538808283150) (lf 7379508360984463310872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344237589254090412032012) (lf 108860778528776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 1153052357497307172) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301523) (lf 819744752848519196) (lf 87421443301523) (lf 87421443301523)) (node (lf 1098979476296204436) (lf 7895981169550786134046) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 942163) (lf 7305793435686459179020) (lf 942163) (lf 942163)) (lf 7852564533))) (node (node (node (lf 11208302727) (lf 3211543) (lf 11208302727) (lf 11208302727)) (node (lf 8191210140077751713934) (lf 963880284506996808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564847) (lf 8264961099116549947444) (lf 1564847) (lf 1564847)) (node (lf 778267) (lf 9076536757075279380502) (lf 778267) (lf 778267))) (node (node (lf 81000833945388945089052676) (lf 3293515) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11342766217) (lf 7896026197850478526480) (lf 11342766217) (lf 11342766217)) (node (lf 57730333745161) (lf 882795697320525860) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990885) (lf 130857722298476) (lf 1990885) (lf 1990885))) (node (node (lf 14026940557) (lf 878287698908119056) (lf 14026940557) (lf 14026940557)) (node (lf 131404458746023) (lf 7526983236581629083676) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 7674674271766769500168) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541313192) (lf 1153030368606601272) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7895918115861830975622) (lf 878297595452440606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711091220) (lf 82472901722126) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 135805928128694)))) (node (node (node (node (lf 1138823) (lf 17248985325) (lf 1138823) (lf 1138823)) (node (lf 119307280507029) (lf 878301994170105896) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825655833) (lf 7379517376979811090472) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 1153040261392826382) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517145063557) (lf 6198808649475800924176) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899512325) (lf 1098963530357309448) (lf 4899512325) (lf 4899512325)) (node (lf 6241755165) (lf 127554489745446) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15772000427) (lf 6641539518842936737816) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1098986071620747332) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 7969822192339821985828) (lf 7852564549) (lf 7852564549))) (node (node (lf 3556974613) (lf 1008885487810928656) (lf 3556974613) (lf 3556974613)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 999913480043151502) (lf 78074720927756) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1067481769849749676) (lf 1153035866970128452) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 2483134469) (lf 2483134469)) (node (lf 221203) (lf 1008913530458210348) (lf 221203) (lf 221203)) (node (lf 833265998702641304) (lf 8264952087519248678956) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973401673) (lf 6789140490831622602772) (lf 5973401673) (lf 5973401673))) (node (node (lf 110512261243017) (lf 3457327) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 7895918111459421437968) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 1044920335634071572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101321375) (lf 127556503011396) (lf 15101321375) (lf 15101321375))) (node (node (lf 87420906365063) (lf 3375473) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 6715389545532692463640) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 81372987424776) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 1153030367264423972) (lf 7047274535) (lf 7047274535))) (node (node (lf 810733705035423876) (lf 1008889885857701912) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025331) (lf 6420223629252828135454) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432137) (lf 6789140486433576091660) (lf 14027432137) (lf 14027432137)) (node (lf 202317388120144) (lf 8781695128555888640080) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 1006706695) (lf 3195149) (lf 1006706695) (lf 1006706695)) (node (lf 990878240020267148) (lf 900827139937992756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104465551409306) (lf 7379517380278345973806) (lf 104465551409306) (lf 104465551409306)) (node (lf 123159866687688) (lf 108861718052886) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 6715398548333900709904) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 14496235547) (lf 57730333745223) (lf 57730333745223)) (node (lf 9445746397716005191888) (lf 17181573200) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328850567594819598) (lf 8264961083723387158552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114897932) (lf 129751499767816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 8707691956389057855526) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985504407) (lf 900805692213452828) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638441930791) (lf 7379481342685233922078) (lf 34638441930791) (lf 34638441930791)) (node (lf 1089988771729391762) (lf 7674737324360576057356) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 134706416615604))) (node (node (node (lf 13355835527) (lf 3375389) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 963882483530252364) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265060178308352278580) (lf 12819226783) (lf 12819226783)) (node (lf 1810643) (lf 1153049058022850582) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3457357) (lf 95118293049483) (lf 95118293049483)) (node (lf 128104447402121) (lf 8265042144118633463824) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 140748495478820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 17181818990) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 878294295977984016) (lf 1543675923) (lf 1543675923)) (node (lf 1433773) (lf 6420223628153316507676) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898132620) (lf 1153022668803866632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 9076734934150581715000) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 900806791724818462) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 7896125284738862252062) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 90169483231246) (lf 48934106488855) (lf 48934106488855)) (lf 7986913385)))) (node (node (node (node (lf 1204363) (lf 17181868268) (lf 1204363) (lf 1204363)) (node (lf 101715094446217) (lf 963862690173468712) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 7896107275837910876200) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 90169885884436) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 79791760605869320014209028) (lf 3309863) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8412526040113757855906) (lf 6715317483540607893520) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713432342661) (lf 10403020812) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810637) (lf 108863999754296) (lf 1810637) (lf 1810637))) (node (node (lf 25839664226315) (lf 3408225) (lf 25839664226315) (lf 25839664226315)) (node (lf 8633859947400709554314) (lf 7895918115857467949080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 140751448268880) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 9076626836764408348708) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538930286629) (lf 7896017197248293535772) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071978770662473870) (lf 91268860657676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909359) (lf 1153049061109858372) (lf 909359) (lf 909359)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 4630814725) (lf 4630814725)) (node (lf 1269907) (lf 819750800632234030) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 6510288921) (lf 6789149498030877360148) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379454317793297612932) (lf 3522869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 6715371526736136437776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503909063) (lf 10403102742) (lf 15503909063) (lf 15503909063)) (node (lf 1843297) (lf 17181474884) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3506545) (lf 96217938911371) (lf 96217938911371)) (node (lf 15906218149) (lf 8264916047727113371672) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 1153002877594271752) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 9002983975657512042532) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830433718291) (lf 878288799225069596) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973625493) (lf 7527028273677414498334) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 8560027917512914272268) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 1153049062452035672) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1543626759) (lf 1543626759)) (node (lf 10551960982613777399830) (lf 900827140072210486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 7527172397661583638574) (lf 1564735) (lf 1564735)) (node (lf 1008925627905540248) (lf 135249997512726) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 15944059559941) (lf 3162439) (lf 15944059559941) (lf 15944059559941)) (node (lf 10920940896786378440740) (lf 8264925050528321617936) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874309) (lf 15973179502) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214564909264) (lf 134154915053656) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1225023080250834952) (lf 3473791) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819226791) (lf 8265060162915189489688) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 6789140484234552836104) (lf 130305886871749) (lf 130305886871749)) (node (lf 860201) (lf 1153030367398641702) (lf 860201) (lf 860201))) (node (node (lf 118209782161559) (lf 963856087936163868) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 6715425577628246376478) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852466197) (lf 8560226075896518934540) (lf 7852466197) (lf 7852466197)) (lf 974935))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 17181425848) (lf 8265042165009354391606) (lf 17181425848) (lf 17181425848)) (node (lf 1827019) (lf 108862657576996) (lf 1827019) (lf 1827019))) (node (node (lf 112709673787525) (lf 3391829) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160357) (lf 5829873772398985314328) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 1044926383417786406) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 6789149506826970382372) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 783715955024183312) (lf 12013707411) (lf 12013707411)) (node (lf 1417385) (lf 7895963154052764991516) (lf 1417385) (lf 1417385)) (node (lf 14027415695) (lf 1153029265873731592) (lf 14027415695) (lf 14027415695)) (node (lf 1071986469458493610) (lf 9003056044246666379320) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48929945346069) (lf 918841536971112478) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 6715389554328785485864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 114358739402766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986815033))))) (node (node (node (node (node (lf 155659) (lf 7047159865) (lf 155659) (lf 155659)) (node (lf 48932092846101) (lf 1008893184392585246) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 7527055300772736909352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 6125057700878335901710) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 13745036271621) (lf 3473695) (lf 13745036271621) (lf 13745036271621)) (node (lf 29140078338053) (lf 6420151563962208682000) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 8265105227498765598796) (lf 1614019) (lf 1614019)) (node (lf 999920077649821850) (lf 134151425392676) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112710479093893) (lf 3408215) (lf 112710479093893) (lf 112710479093893)) (node (lf 128105521160329) (lf 7379400274593406222360) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 1062950674377408539) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 8707610890496253411364) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 878301992559493136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7895981168451274506268) (lf 3691421747) (lf 3691421747)) (node (lf 14966988943) (lf 8560262102494514708488) (lf 14966988943) (lf 14966988943)) (node (lf 7315497005) (lf 1153055657374416952) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 7158066364012550996100) (lf 210014640652350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 972861642219094152) (lf 878297596391964716) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639145) (lf 6641611587432091074604) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 118757188632596) (lf 1777753) (lf 1777753))) (node (node (lf 110512261111943) (lf 3391789) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239724216359) (lf 6198817656675055681552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 828747553117241358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 794719) (lf 130854232637496) (lf 794719) (lf 794719))) (node (node (lf 25840603750407) (lf 3539297) (lf 25840603750407) (lf 25840603750407)) (node (lf 11068532865973856059428) (lf 6715371531134182948888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769480) (lf 140753058881640) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 1153029267752779812) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190661) (lf 810731499300347928) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 8264961085922410414108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 127552744914956) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976913) (lf 8560262136579375169606) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 10478164998020038606868) (lf 963865983540641827) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11584834534455200006170) (lf 8265060173910305767468) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287234073) (lf 1153035863748902932) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 5033287691) (lf 3359035) (lf 5033287691) (lf 5033287691)) (node (lf 1384489) (lf 6420241635954756255760) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 12348489755) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 17181491270) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11745222791) (lf 3408249) (lf 11745222791) (lf 11745222791)) (node (lf 61026049810471) (lf 7895990173451506008088) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 91268592222216) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 9076843009546522525732) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 783715955829489692) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098979476296319140) (lf 6715389548831227346974) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008921229187940496) (lf 1153011673955860492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 1153055660864077932) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4765048839) (lf 3358995) (lf 4765048839) (lf 4765048839)) (node (lf 999886538786652302) (lf 918844280247222339) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516143) (lf 8265105211006091182126) (lf 516143) (lf 516143)) (node (lf 761883) (lf 7969732112650693017622) (lf 761883) (lf 761883))) (node (node (lf 24740957888517) (lf 3408201) (lf 24740957888517) (lf 24740957888517)) (node (lf 92919941079177) (lf 8264952072126085890064) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 2097307) (lf 57730333810761) (lf 57730333810761)) (node (lf 106994141370981130044981282) (lf 134155988795496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14026940559) (lf 684626312694005776) (lf 14026940559) (lf 14026940559)) (node (lf 96218744414351) (lf 6641539521041959993372) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 8560036922513145774088) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542568) (lf 1153049059096592422) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 118209782210711) (lf 878294296917508126) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 7379517371482252951582) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711205908) (lf 1153049057351761932) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 135805189939383)))) (node (node (node (node (lf 1204357) (lf 13872483031964266987576) (lf 1204357) (lf 1204357)) (node (lf 10330573028832560971784) (lf 783718705078321192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655861) (lf 7379508369780556333096) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 8560027918612425900046) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 40134926016521) (lf 3195173) (lf 40134926016521) (lf 40134926016521)) (node (lf 88255274414891845003001860) (lf 7895891089861657165840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 828747552714588168) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 108862791794726) (lf 6510321693) (lf 6510321693))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3020251147) (lf 6198817661073102192664) (lf 3020251147) (lf 3020251147)) (node (lf 114912455598217) (lf 936856485035114564) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 1153012775078117412) (lf 7047258149) (lf 7047258149))) (node (node (lf 3556941843) (lf 918813493921603600) (lf 3556941843) (lf 3556941843)) (node (lf 12282388627) (lf 7379481341585722294300) (lf 12282388627) (lf 12282388627)) (node (lf 14966907023) (lf 1153052355618258952) (lf 14966907023) (lf 14966907023)) (node (lf 15906676941) (lf 1153030369411907652) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 2483101701) (lf 2105569) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850651272) (lf 963877534184423468) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416622745) (lf 8264925065921484406828) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 135249863294996) (lf 5973401625) (lf 5973401625))) (node (node (lf 92919001391241) (lf 3522861) (lf 92919001391241) (lf 92919001391241)) (node (lf 88859811120685952352403462) (lf 6715326490739862650896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 747682760227078164) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 778271) (lf 108864805060676) (lf 778271) (lf 778271))) (node (node (lf 87420906365067) (lf 3342691) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611234469) (lf 8264898033328603856920) (lf 11611234469) (lf 11611234469)) (node (lf 12175328511995280900106) (lf 5534662808028219293704) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944167) (lf 8781541981979301953572) (lf 7449944167) (lf 7449944167))) (node (node (lf 810733705035423890) (lf 918817891968114712) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568025198314593222676) (lf 8265060165114212745244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 135249326424076) (lf 5436416017) (lf 5436416017)) (node (lf 202317522370664) (lf 9002983999846767853648) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 13221666949) (lf 13221666949)) (node (lf 86321998758028) (lf 1008901980485607470) (lf 86321998758028) (lf 86321998758028)) (node (lf 1466539) (lf 7527082325669036064814) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 90170020102166) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13624254603) (lf 3522875) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174537) (lf 7895981161854204739600) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 13288128539) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961617) (lf 130855843250256) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567594852390) (lf 7896017195049270280216) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 114358336749576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 9076897052742051069988) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834835) (lf 819740898585133084) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 7674728317161321299980) (lf 679955) (lf 679955)) (lf 958517))) (node (node (node (lf 13355786375) (lf 3277079) (lf 13355786375) (lf 13355786375)) (node (lf 303139) (lf 1008916274136809539) (lf 303139) (lf 303139)) (node (lf 1564831) (lf 7527172400960118521908) (lf 1564831) (lf 1564831)) (node (lf 680011) (lf 7674674279463350894614) (lf 680011) (lf 680011))) (node (node (lf 81000834017446539126980612) (lf 3375437) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637749927) (lf 8264961079325340647440) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485877828) (lf 891802896575283236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876163) (lf 135255768875116) (lf 1876163) (lf 1876163))) (node (node (lf 14026940553) (lf 734173610343907344) (lf 14026940553) (lf 14026940553)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 8560117987306438590472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108407095464) (lf 8560226100085774745656) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7896026205551489900690) (lf 810734798842003486) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669479) (lf 7527172388865490616350) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 6789077437138304417806) (lf 1761367) (lf 1761367)) (lf 1112522164304265398)))) (node (node (node (node (lf 1204359) (lf 17248985309) (lf 1204359) (lf 1204359)) (node (lf 101715094462601) (lf 900812295390167080) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638497305) (lf 7896026211044618059816) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164759) (lf 82473304375316) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 6346382602065745772560) (lf 99517413499013) (lf 99517413499013)) (node (lf 6778626117) (lf 1107970729612066824) (lf 6778626117) (lf 6778626117)) (node (lf 15101305037) (lf 135251071254566) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980976582788) (lf 3539291) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745452171) (lf 6715326495137909162008) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 936857584546742342) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 8560118002699601379364) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004465157) (lf 1008895936393117712) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579237) (lf 6715425576528734748700) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074081079438) (lf 6051198665889813790732) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1957999) (lf 8560262135479863541828) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 221195) (lf 810743593928343587) (lf 221195) (lf 221195)) (node (lf 516157) (lf 7379517379178834346028) (lf 516157) (lf 516157)) (node (lf 5973401625) (lf 7231862348601457147924) (lf 5973401625) (lf 5973401625))) (node (node (lf 6198790635083801870468) (lf 3375413) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 8264852992934283558928) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 1107970730417373204) (lf 14430052551) (lf 14430052551)) (node (lf 1827031) (lf 129755526299716) (lf 1827031) (lf 1827031))) (node (node (lf 9731956871) (lf 3408241) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125925) (lf 7379472332187444281368) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 7674512142180183867400) (lf 1925323) (lf 1925323)) (node (lf 7986864231) (lf 8560262117887677497380) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 6641584558137745408030) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 7231862344203410636812) (lf 15101206733) (lf 15101206733)) (node (lf 1990771) (lf 1153049061915164752) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543577607) (lf 3244301) (lf 1543577607) (lf 1543577607)) (node (lf 1302559) (lf 1008905279020490804) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7527091332868290822190) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 114359276273686) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 57728185999397) (lf 7379481334988652527632) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 14496784472) (lf 48933166964745) (lf 48933166964745)) (node (lf 1013431976714764496) (lf 127557845188696) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11745452199) (lf 7527172385566955733016) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 135249057988616) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 9076626837863919976486) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 900827138327379996) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 7527055295275178770462) (lf 31339772698647) (lf 31339772698647)) (node (lf 5570600981) (lf 7969885229540465754124) (lf 5570600981) (lf 5570600981)) (lf 2023543))) (node (node (node (lf 11208417415) (lf 3391773) (lf 11208417415) (lf 11208417415)) (node (lf 1351843) (lf 1008918473160097859) (lf 1351843) (lf 1351843)) (node (lf 1564857) (lf 8265105214304626065460) (lf 1564857) (lf 1564857)) (node (lf 1810635) (lf 91270471270436) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093899) (lf 3490125) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416524453) (lf 7896125277042280857616) (lf 12416524453) (lf 12416524453)) (node (lf 114912455614661) (lf 828753601303609382) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 135256305746036) (lf 1892547) (lf 1892547))) (node (node (lf 5570224147) (lf 774708755769425936) (lf 5570224147) (lf 5570224147)) (node (lf 11745468561) (lf 6641584557038233780252) (lf 11745468561) (lf 11745468561)) (node (lf 8707854107422429315212) (lf 7305793433487435923464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 8707836081472738623544) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 900806791725080606) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 8265060166213724373022) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 91268994875406) (lf 65426915254295) (lf 65426915254295)) (lf 7986913369)))) (node (node (node (node (lf 1335435) (lf 17181868252) (lf 1335435) (lf 1335435)) (node (lf 119307280490633) (lf 963877533915988008) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511025036863824265240) (lf 8265042157312772997160) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571222) (lf 91269397528596) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 84122371432583) (lf 3326247) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 7379400270195359711248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311429) (lf 828739301008433164) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 114361557975096) (lf 14832738461) (lf 14832738461))) (node (node (lf 17043571204103) (lf 3440993) (lf 17043571204103) (lf 17043571204103)) (node (lf 1417261) (lf 8264852997332330070040) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1044953871208480856) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1153022670682914852) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 878288798956634136) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 101164465455116) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1153052359644790852) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 9463472261) (lf 9463472261)) (node (lf 1269899) (lf 878301994572759086) (lf 1269899) (lf 1269899)) (node (lf 516139) (lf 7527172396562072010796) (lf 516139) (lf 516139)) (node (lf 729161) (lf 7231952420594004721684) (lf 729161) (lf 729161))) (node (node (lf 7379454317793767399558) (lf 3359031) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322024707362447522) (lf 7379454313390888255504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430036103) (lf 738675561106538518) (lf 14430036103) (lf 14430036103)) (node (lf 12986944728738600517712) (lf 114362497499206) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480971) (lf 3539313) (lf 10671480971) (lf 10671480971)) (node (lf 15906218125) (lf 6641611576436974796824) (lf 15906218125) (lf 15906218125)) (node (lf 42336231399437) (lf 82472499068936) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 9076770951952484466724) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 756690501989851164) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 7895963155152276619294) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206673) (lf 8707601870102859120652) (lf 15101206673) (lf 15101206673)) (node (lf 16443662547) (lf 1153055659521900632) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617368583) (lf 3375377) (lf 2617368583) (lf 2617368583)) (node (lf 10551960982613777399822) (lf 918834390481076278) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 7896107279136445759534) (lf 4228309039) (lf 4228309039)) (node (lf 123159866572952) (lf 17181098006) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 24740152582149) (lf 3211591) (lf 24740152582149) (lf 24740152582149)) (node (lf 10920940896786378440712) (lf 6715425569931664982032) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120437257) (lf 16375832692) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214430691536) (lf 135254426697816) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 79724190736521) (lf 3506559) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745419407) (lf 8265105198911463276568) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 8560027915313891016712) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 8560262118987189125158) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615985488019) (lf 963877533110681628) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7379508364282998194206) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241689621) (lf 8781587004781436207116) (lf 6241689621) (lf 6241689621)) (lf 974903))) (node (node (node (lf 1122313) (lf 3522845) (lf 1122313) (lf 1122313)) (node (lf 1351717) (lf 5756068777307456864272) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7896125297933001785398) (lf 565315) (lf 565315)) (node (lf 1826971) (lf 114360215797796) (lf 1826971) (lf 1826971))) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447385737) (lf 6198808653873847435288) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013063) (lf 140748629696550) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925283) (lf 7231871364596804927524) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 878297594512916496) (lf 14161191059) (lf 14161191059)) (node (lf 1417361) (lf 8264898035527627112476) (lf 1417361) (lf 1417361)) (node (lf 14966988999) (lf 7969885227341442498568) (lf 14966988999) (lf 14966988999)) (node (lf 1941613) (lf 9076843020541638803512) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301641) (lf 963857187447791646) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 7895981175048344272936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 118756785979406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986683961))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1693418338862825560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 48932092846089) (lf 1008913529518686238) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 7895990182247599030312) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 6789140487533087719438) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 40133315338245) (lf 3490079) (lf 40133315338245) (lf 40133315338245)) (node (lf 55528894341157) (lf 6641512492847125954576) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 10402988040) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 135250937036836) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835717) (lf 3424599) (lf 112711552835717) (lf 112711552835717)) (node (lf 8560118005452542083208) (lf 7526974227183351070744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 1071957873766367259) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 8781397866791225835556) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 900799095143686160) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 8264916049926136627228) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 1153040260990173192) (lf 16040730767) (lf 16040730767)) (node (lf 13429720636300764741676) (lf 7969885260326791331908) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1089541) (lf 210014640521278) (lf 1089541) (lf 1089541)) (node (lf 972878684850667668) (lf 878301994438541356) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 6715398563727063498796) (lf 12416639129) (lf 12416639129)) (node (lf 6510288983) (lf 127553281785876) (lf 6510288983) (lf 6510288983))) (node (node (lf 84122371432581) (lf 3440941) (lf 84122371432581) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 6346391609265000529936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 1044920335231418382) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338079) (lf 134152767569976) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961376916589078724614) (lf 3162467) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11068532857727317475340) (lf 7379454317788934766616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262142083443753096) (lf 140753998405750) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 7969885242734605287460) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626117) (lf 878301993096364056) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 7527172387765978988572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 129751768203276) (lf 5436448785) (lf 5436448785)) (node (lf 7449944145) (lf 1153040265150922822) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 10478164998020038606860) (lf 963877534318641198) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 6510288921) (lf 1153040261795479572) (lf 6510288921) (lf 6510288921))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31338833174565) (lf 6641602564839673528336) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 12349300792) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401323098192) (lf 118761215164496) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11745353871) (lf 3424633) (lf 11745353871) (lf 11745353871)) (node (lf 34637770711055) (lf 8264925054926368129048) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 101164197019656) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1153049058962374692) (lf 15638257831) (lf 15638257831))) (node (node (lf 84022336846697872777953286) (lf 878297595318222876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 7379472335485979164702) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728595) (lf 8560117989505461846028) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 1153056760509939822) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 9597689991) (lf 3490067) (lf 9597689991) (lf 9597689991)) (node (lf 999903581552459926) (lf 918844288233209928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516127) (lf 7527091336166825705524) (lf 516127) (lf 516127)) (node (lf 778323) (lf 8560027923010472411158) (lf 778323) (lf 778323))) (node (node (lf 42333143932933) (lf 3424585) (lf 42333143932933) (lf 42333143932933)) (node (lf 128104447402149) (lf 7379517363785671557136) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 747687708499165220) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892581) (lf 135255500439656) (lf 1892581) (lf 1892581))) (node (node (lf 9731940489) (lf 878285499884830736) (lf 9731940489) (lf 9731940489)) (node (lf 131403384971431) (lf 6715326497336932417564) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 8707610875103090622472) (lf 130306960629957) (lf 130306960629957)) (node (lf 1049465172316979368) (lf 1153029269094957112) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782145159) (lf 878296495940796446) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957911) (lf 7527091324072197799966) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063285182484) (lf 1153051256375050252) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 135805928259798)))) (node (node (node (node (lf 1335429) (lf 1693418338057388088) (lf 1335429) (lf 1335429)) (node (lf 84122774184073) (lf 878297596123529256) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 7896017203845363302440) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441649815) (lf 1153011674090078222) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 8264825971336519286800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5167980613) (lf 972862740790706184) (lf 5167980613) (lf 5167980613)) (node (lf 761933) (lf 114360350015526) (lf 761933) (lf 761933))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 6346391613663047041048) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 972885282054144068) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 7231952429390097743908) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004497941) (lf 918841536031588368) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 7527055294175667142684) (lf 16308953267) (lf 16308953267)) (node (lf 16040648847) (lf 1153055654153191432) (lf 16040648847) (lf 16040648847)) (node (lf 15906676909) (lf 8560226106682844512324) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 4630585349) (lf 4630585349)) (node (lf 237595) (lf 1008900885470511148) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 7379508371979579588652) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288983) (lf 17181081620) (lf 6510288983) (lf 6510288983))) (node (node (lf 110511187435657) (lf 3359023) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617059377319) (lf 7379409277394614468624) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 828747553519894548) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101321431) (lf 114362363281476) (lf 15101321431) (lf 15101321431))) (node (node (lf 96216999387275) (lf 3244397) (lf 96216999387275) (lf 96216999387275)) (node (lf 11611234445) (lf 6420241640352802766872) (lf 11611234445) (lf 11611234445)) (node (lf 1679563) (lf 78074452492296) (lf 1679563) (lf 1679563)) (node (lf 7986815079) (lf 9002902910864219226148) (lf 7986815079) (lf 7986815079))) (node (node (lf 810731505810817156) (lf 918841536568459288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 8265105201110486532124) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 17181016076) (lf 6510223377) (lf 6510223377)) (node (lf 202317522370640) (lf 1153040265822011472) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 13221798021) (lf 13221798021)) (node (lf 120956816408724) (lf 1008913530592428078) (lf 120956816408724) (lf 120956816408724)) (node (lf 1466523) (lf 7896017207143898185774) (lf 1466523) (lf 1466523)) (node (lf 119311441666201) (lf 101165136543766) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999399) (lf 8264916043329066860560) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 13288824902) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345474257) (lf 134154378182736) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328842320922066958) (lf 8264952076524132401176) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 118756383326216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 1153056755543883812) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879251) (lf 878301993364799516) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 6641611579735509680158) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 7969876222341210996748) (lf 16309215443) (lf 16309215443)) (lf 16443662517))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 8265042163909842763828) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287955020955674) (lf 1153035863883120662) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 86321394720907) (lf 3391821) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168335497) (lf 7527172381168909221904) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 972867689868099620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876131) (lf 17181802604) (lf 1876131) (lf 1876131))) (node (node (lf 936828446616682632) (lf 878288798419763216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959233624260750) (lf 8264852999531353325596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 8707691939896383438856) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 8707800052675719594040) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026202252887867526) (lf 819741998096760862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 7896107270340352737310) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 8559964868217642598414) (lf 48934106587207) (lf 48934106587207)) (lf 135805122822326)))) (node (node (node (node (lf 1335431) (lf 17248919773) (lf 1335431) (lf 1335431)) (node (lf 119307280507017) (lf 900827139132686376) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639465) (lf 8264961092519480180776) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 7674521155976508391444) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 6420169578360718196752) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 140747891343368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843421) (lf 17181229094) (lf 1843421) (lf 1843421))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 15772016811) (lf 7379409281792660979736) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 1044943975603830854) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 8707691955289546227748) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946329093) (lf 1008885487811190800) (lf 1946329093) (lf 1946329093)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978771065159822) (lf 6789068428839538032652) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 909419) (lf 1153040265016705092) (lf 909419) (lf 909419)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 2483200005) (lf 2483200005)) (node (lf 1286299) (lf 878300895061114926) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 7527091331768779194412) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 7969732111551181389844) (lf 6510288969) (lf 6510288969))) (node (node (lf 7379382255801213173892) (lf 3391797) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 6420223621556246741008) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512007) (lf 140747891441684) (lf 13490512007) (lf 13490512007)) (node (lf 14967038111) (lf 134153572876356) (lf 14967038111) (lf 14967038111))) (node (node (lf 10671497359) (lf 3457393) (lf 10671497359) (lf 10671497359)) (node (lf 130303739125901) (lf 7527046284777389129752) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 8559955857719852957704) (lf 1663115) (lf 1663115)) (node (lf 7449927751) (lf 8707836070477622345764) (lf 7449927751) (lf 7449927751))) (node (node (lf 17044108140563) (lf 734173611149213724) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322573477) (lf 6715371534432717832222) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 7305649320498383061004) (lf 14027432081) (lf 14027432081)) (node (lf 7986913395) (lf 9003074071839315427408) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (node (lf 52228882882575) (lf 1008913530995081268) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 123159866687640) (lf 118757322850326) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 24740152582155) (lf 3227973) (lf 24740152582155) (lf 24740152582155)) (node (lf 57727112224777) (lf 7527055287578597376016) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 15570526312) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153045214564942040) (lf 129756868477016) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1225023080250851340) (lf 3408255) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11745452175) (lf 8265042148516679974936) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323595) (lf 17180983304) (lf 130306155323595) (lf 130306155323595)) (node (lf 860263) (lf 1153022670817132582) (lf 860263) (lf 860263))) (node (node (lf 100615582834823) (lf 918820090991370268) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 7895990176750040891422) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852466245) (lf 8560181039900245147660) (lf 7852466245) (lf 7852466245)) (lf 974963))) (node (node (node (lf 13355901063) (lf 3440925) (lf 13355901063) (lf 13355901063)) (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 2105535) (lf 7527172402059630149686) (lf 2105535) (lf 2105535)) (node (lf 1810587) (lf 101166076067876) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835723) (lf 3178833) (lf 112711552835723) (lf 112711552835723)) (node (lf 11342749833) (lf 8265060158517142978576) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125765) (lf 882796796832153638) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 17181868148) (lf 1892515) (lf 1892515))) (node (node (lf 82814444134824463330082835) (lf 774698305241579536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433769) (lf 6715371533333206204444) (lf 1433769) (lf 1433769)) (node (lf 8707854109071898083468) (lf 7969876220142187741192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 8707908139066776682552) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 900827138461597726) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 8265105202209998159902) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 101164599672846) (lf 65426780905495) (lf 65426780905495)) (lf 7986913337)))) (node (node (node (node (lf 1597579) (lf 17181802716) (lf 1597579) (lf 1597579)) (node (lf 119309428007061) (lf 1008898681950502947) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 7896125290236420390952) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 101165002326036) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 110510650499207) (lf 3375401) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 7526974222785304559632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649893058) (lf 1044920335097200652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1810589) (lf 118759604551736) (lf 1810589) (lf 1810589))) (node (node (lf 25839664226311) (lf 3473761) (lf 25839664226311) (lf 25839664226311)) (node (lf 59926403964965) (lf 6346436649659320827928) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 1098997066737025112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 7305793448880598712356) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 756694357796782104) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 7379517370382741323804) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 107761535320076) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 1153055658179723332) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1286173) (lf 900815587817930787) (lf 1286173) (lf 1286173)) (node (lf 516123) (lf 7896107278036934131756) (lf 516123) (lf 516123)) (node (lf 5973286937) (lf 7674674278363839266836) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379454317793767399556) (lf 3424567) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486285992611741450374) (lf 7527028265980833103888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777927) (lf 1044920335768289302) (lf 15503777927) (lf 15503777927)) (node (lf 12986944728738600517712) (lf 118760544075846) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745222795) (lf 3539315) (lf 11745222795) (lf 11745222795)) (node (lf 130303739076749) (lf 6715398552731947221016) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 7674521149379438624776) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 8707908128071660404772) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 756694358065217564) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 8264898036627138740254) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 8781388846397831544844) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 1153056759033544792) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764852231) (lf 3408145) (lf 4764852231) (lf 4764852231)) (node (lf 86441664369572064459407374) (lf 963877534855512118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 8265042160611307880494) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 6125057705276382412822) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940896786378424328) (lf 7379508356586416799760) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745221) (lf 16509747227) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 17181638744) (lf 843877) (lf 843877))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 16040452263) (lf 6198817663272125448220) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301381) (lf 8707601867903835865096) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047028777) (lf 9076770953051996094502) (lf 7047028777) (lf 7047028777))) (node (node (lf 118208171532435) (lf 1008892084880957468) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 7527082316872943042590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852302357) (lf 1153035863212032012) (lf 7852302357) (lf 7852302357)) (lf 7986667575))) (node (node (node (lf 13745036271623) (lf 3359007) (lf 13745036271623) (lf 13745036271623)) (node (lf 29140078370853) (lf 5829855753602429288464) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 1728715) (lf 118758262374436) (lf 1728715) (lf 1728715))) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416524425) (lf 6346382606463792283672) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035271) (lf 882806692436803640) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 7305658340891777351716) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 810737552788455440) (lf 12013723795) (lf 12013723795)) (node (lf 1384593) (lf 6420241642551826022428) (lf 1384593) (lf 1384593)) (node (lf 16040730823) (lf 8560181037701221892104) (lf 16040730823) (lf 16040730823)) (node (lf 7315742765) (lf 1153049060304551992) (lf 7315742765) (lf 7315742765))) (node (node (lf 48929945346057) (lf 963877533244899358) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 8264916056523206393896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 127552879132686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7852597337))))))
set_option maxRecDepth 524288 in
private def p36840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ae11082ff017943a61978452a1cf407c46e50e580120054871c3bf035d438648b889a906320c446950df8e92401c86ec6f90f41436e19e856b021d41c630586050d09188624384fb20e1187e30f86790c41436632e84b50cad435e39390729fc712147f150d58e7617dc25850d3808a006c06583b108a5434604b884d922e2132867c21700d202ea201c74f00da1302200c401088e100a4a0c71b0ed1230e13688c2912f225c42dc94110b5433637f86f32197183c26050c9801a00240f450c7801207aa498c26f059a0aa48418096913309bc0b981f907aa0aac0e4889910db24c44364305860a146c05e50c58d6a12d430c501d80f24072861c6b10db1430601e80b50026043a0f8c1f11c3e080c74f41f18402081c71241ed83e200540f650bfa17e430474082d31d41430616b82d91ced42fe6a88d4705aa350a85ec275008e0a6285dc52f0b2542e60bc81a884a303d412850b78dae145c36c48a9927222a2068c5990b2203440a448ad91a222b285ac7710f4142ce064810aa16304f401242c388e211cc16150af88de0fea856c17903d542ae3738f718dd21e827b6cf6d1ee21e8c7b74fdd9fba0d42854c239022a099a853c0e317590a2e136803306420a2a852c7bb200d428e0bc81aea14303240a4509f8d6a1a123f7c0c9021d1fae3f586f30fdd3fd611c8ff50d0942763a882c28dbb19c433a859084cf1ae413346db8dba19c436d509b92be233622288d1119942661f1909792b222fe4a488be84d311cc1345095819204321d8c3b103510c4613c83110049424e64987f5191d41de02c9076a1230f5c15548db909220c641888db095d423e00b8702a11b1cfc257c47f095d127e242849e86c30d843d0508b88fe01942585089870e114a843c04d0355421613b874d0e05420e7ef8848a103060430285d2a0ff0bbc3a6806b057d41f60339054a0f70254446c88d20f3253c42548f7a0d623da83bc47f095e025483ac8db129a21224a9c95312aa23e247ec94911f941ce242851120e3010c252506f809a1292836c7410ec9251e48d86c0907f20fc4a3449788fa125a255c47f095541ae4a688daa0d319dc341856ea0cf09b4145506580d202da3d5c5af0f55418e03c8592a0c30ecc229505f99c233543fc8cd6a0bb11f438584db092d416e297856ea0b30cc422946d58d621b5282bc7bd0d09230e1ce870d006e0a32449c893129a230a82ac30f019e052208ac17903550446088800b02293f962388fe4a0a708c422f81bd04b5198e3ed88228aa708e4133454d8a9a198c2a941b38d36207a0d6c81d103e1eec3908702817f06b400681b2817b02fc00480bca0a301342504835909620ce0038835106515660668559021d41163618f5f90523a367e789189bf32474437c94910dd37d638e849e9bd709dc1f582f10581020602a805700b2014c02880811bf2394c746835d04ee413c7608deb0ea23b0c3fd8e9b05d20fac15d4deba09e3b0413b904505863a6c1fc87fb1d85020e386828a8103054c02a8053010239542c08dea8103054c02b805300a202046fd8e8f06ba1d4c8279023208a3b241fc8e9d0ff63b42040c08100fe020c02b805300a237d43a9903d208a3d7c2c0904f20a237fa7afc753208a40f41ae8f5f20a337f44028df6a08b09dc828503d890e40f27afc2770ea60d746ff84ff05da41147af505185d20fac1605045a08a0b02827c2770e8e0bb415f4365819e0d940a4504d8e361d927b1c38f08a53d7e24384ff0e8a13027aecf5f1eba1ff47b14f5f900a1fec7af504b870e0ff2824c04d035d411e0bc81eea08b076c5934df58b0237d2821c55f0d09410624284a70b6612922bec5790afa184c342503f929e223281ec60f09fa130281dc17b08a540e602583c1035d034e11e80d2a06f0d6c1aa8452a06b151c60c50278d2a14bc2da856e908b22243618845124921fe813887ea0671d44160503184ee0b0a817c17f03d140b60bc81e8a05716fc36a50298d320942813c955123140962c3858f1d7909a635c8239028e09a280bc237202d408e13b8753058521564a08854a04308dc128492f928224ba45dc8451175407e4a788d4a03b1d4c160490392aa240a80dc875123522964a888a49213248c4845019907e241a808c2372021405e34e8250a02b1a6c2ba487b8d3a21ea809c8b9129221da808c69f04a1403e49b87aea01b25640da883f117e0f8a772c7430ec53b6e3ee8ef08edb1db43ff88011d3d1db675088031da91dae3b586e70ed93a9e7538edb100a3b92805c417201309fc73b50078e921fa2423c9530eb6211c49987b0926f254c4aa89329083210449b5005889a0dba801c10504a1400613c827b08a53ffe3c888209ffb1d6c3d84ffb85963a1a7fcc84110c2055a43ac95110e93fde32085e49feb060413348b792a222da7f9c48909161a127f8c62b0b9217927f7c5c90bf93fb61c38feb861e114a7f4c5c70d093f9e0d1824e9fcb08e40e982669fc71c9c2524fe191163f7e4a68892924f20c449386e49fbb20a47edc95b116724e445948af92aa22ba7ecc17900493f5e11c82689fab0a4c1834fd392aa21fa7e8c95d110f248c4434fcf92aa254a43dc23702120942421c84310f53f3611780df048e055c7e5c87512a2217a363c6f90dd21a7c127882103461f4a127c237049d1b16363865f0d89) (ReplayFast.packedGroup 6 0x459e471889d055145962ca913986be44ae3a682bea247448c79384c51e41448e26c84cd1e3d444678082cf200543f635890baa007382c79a8f011e7a0174801809aa1eb07ac0f7847121c71ae47eb50038e66017444d88e120063c9c26784aea1ab13942668f28a1a71d4c260506f8e8a1302803c12310653fb636a86b11fd9400e30b87fb1e793f363a490069d4f1c8488849559fe645a24a8c48520dd253e11e90d2929b0ba48b2493180ae24c24a4c4591f9924fe3a4916692731cdc87a492d80ca44aa3b6c76d1d4d24ae2429194924700f48c6492180ce460a48bc21f21c524563a091549227018489149118e3243f2487c06521a924360329138876305ec1d8408384da020a331c6a90cc50916117824484bb08c412e48d18d3a400a147c26d051d0a261368288851b09b41464247845e091a124c22f049109061178240848708bc121425f8462097a12dc23104b509661188258855b09bc15642a784de0a9a258c47f09610aa613782a8896711fc259488991a2222243ec8d110f921c6468887090c7234443148c79246231a41cc923107123d64918920919f248c47a483d919e20f2427c8cf109d14b648b852c9077245c41d48e1922e2382479c93911e523a649c88e8914324e4450486192722182473c94911cd22e64a488b890cf2544433485192a22142477c95111dd23264aa88c882ef25540bb40c792aa031a45ec9551179214e4a78852905f253441747b9927e1ee2372c92d0dc9242e49586e48cdf245433748eb921e19ba465c9110cdd2326485866e918f244c3374867921a19ba296c8eb0a591116465844490cb23242224851918e11120bbc86502ed20e64338176818f214406340079072001a41bc837000d20be4178006907720ec003483d907a001a88bc05f222d439610f90e4a19b01dc866430584420c1287dc06521f5100e2438402a227135488942c384ee0b0a145c711051542062459080a11b019484648c385aa230a828c48520a137d62428df4a07b01dc81e436580e20d92814c2372051061611d8184863709e418d42bf84ee0afa15ec2770579093611b824c84a708dc12942a184ea0a8214fc275053d0a6e13a829a853b09d414e42bb84ee0aea250c4850941129e24284a68983121c260439184f60e422e9c48b0ba50a6613a829884cb08e4132426b847209aa131c23904c5128e24284a287f301d41fc46178e9e185a6f5c0751bd5445613c9114a23b01c488e502380f2408a7ffc69b1ffd46562b184a2a327113422483fca323009437a82bea31f072c012518d85fe462e0b380b4a3130ee4229518780d609dc175835d057d461633a8596a3070bfc0b180b4a30306a400d810aa2ff1414243860d080541fe3388fed8cea164a2b4c7230ad10dae359865a86cf11bc7f642c185de01ac13b907f0e9a0d9c1b582c0a2fb0e4c0d7517b80d60bbc881489d919e2272890c2cf224145e6061812685830b048bbc3e508a545d62978572a08b1d243f350338d4a41121fcc27707f240ca8b9c67f0c4545c61a1812887db09dc1f68751057945be35c916d8a5e16428b2c27722ca0b02128c69d04a1440e13b9102a2d7246c47dc95111f5456623f9158a2d3415c34281810ba5459e86e87e6a2cb0afc1f29036a2c709bc1a482a8855709bc155512184de1ccc89051158eea445287ac26f222e0d2487a48db8e62236a8b0c14d0129427603a827707f242728afc731095d407613b901ca2bb00ac1018096a2b704fc01251598be612c2483c5f90cde241c4a4890ea03b0fac80e51038ea2440a8a5c21b2295432e03b90caa2af16343424617890e01dc30b84c09133018444c515586061d9a8a9c3030ed5001600281288b3311a41ff45958b2a19ec2cc515184aa07aa42bc94d10ad453e2979070a29b08748a5c03f017543e638e90f8894b121402484a4a293030409448c592aa231422251058e8a44128a3c6f10ec9451608481aaa2871eec3f35141a252445a89fd13b012544ae2f9912aa27b1c6404c513b909e233c47184ad88fe12b2895c47f059a1cfc895913987aa43ea89bc21d226b00fc05b50f180ca43c487d513384ee4072898c20f017543be03290eea1e343c444e512f8e3641b2896c485094944ae87084b0a25304a442d88dea24f1c6c892c7430ec9441e33f867b0c31235646a894f00ca441a885c74705e6144c8854869929a21a2891c6e10dbe44861ea82aa8ad312140248568a1df43bc870809aa1e701648798096a23f14bc2cb409b84de026a133c2672141432e3a284870a06432a88ec35d209d446e37a86f70049435623f83dd21aa43ec870d0e111c1446600d800d021515a62b584a28abb15a42ae8684a20b1c7488251178e6e12ba88ac3570662033c18d511380b243ba1fbc3f307ee114a494c94f12521b92888d0590f25443e13b82c0a21b1d1427c910b8e3a1da2884c3bf0fa5441e46e908ca12343cc049473d84de015c04dc73d212102663b8879280030264000809aa20b13e43b1510387da0b02823c211208d43e624290f8a2030c5c2295079a0f2235287cc04d21f143fe3a390fd85da1d9287dc26f0e7e0aaa6f5c7471bd543e628784a4a1ef0f342f687eca00f1cfc137847f200e1fac37c85ed0f4212c41a190f591c2438415450f3909e43c646788e3211943be23f873b0be212c2876c35f209d)) (q (ReplayFast.packedGroup 6 0x20047838f0b03763c22719c2c51cfa3c8c7418f111e1e423438590f111ba0f3480f81ef003605e43d48e331e2e00e419e8f329d0701741628e7d1d060aac04d8f2b879a3caa799c4970a76043a795c8011cfa1ea43f58f4f1e92204c7a64e839136238484687a910023ccc79588131e5d306e6e1896105fe029c05280b3058a130c2888c1b19e23ca47818f151e6a017c877908d12723c8c8788f4511c63d041e68749113a07bc0f682a90302386e1a1907f0d721dde34287770f41306e17f80a5016602c405582c5098639f460d8f111df643c41e681ef0036436c3d48f169837144470d8511014a02cc05880ab058a130c73e88051e4e43c41e681ef0036436c60d4dc385fe029c05280b30a0a13ec6e191991e263c3c2ec8e329b8739f46e18e809c3720147804dc3900a2fba60dc7a91e6d2fbe3fd8f3d10023cec3dd90450f4e3ce24b0c2ff014e029405982c5098639f44b08e1b1d0645946e18bef1dfe448c77e4bef84de306c5f7847d1e3d370e6db8db100be24e48788dbf0ff60f347e68dc297df030c02e8f2318363c7c01a8beea2cb130c16280b31c3614444028e309d073c4477d8c1b1b6538c67938f01183636e270dcf291e0636ec60dc05d0186053c84690f111be0f3442d81ed04aa049a4b0c2ff014e029405980b11cfa141427d896097df2bc44698fdf105e0aac0b883cd03dd25864b091991c3639dc1028e7e92c346e487a896112ca05c40bc8e7917de38c46ca8e3900ba030c01a91aa97df39e44b08965007246847808db91e6a01748d640a7814e01ac5f790d322c92fbe17580a695e300d48d249f39e5e06ee3dd9044814f454c05340ad838212c2053cdf3014e02b457881bb17de27cc3ad8e8097df029c72641bb83762bc405382ff058a393473d8e75235239da0ddcaf1015a029c73e806d2366465405e80bb0296009c021803d007e06ea4f9d19f235e306a0ddc2651c9a016c74191c717de27d40dd89f3018636628e3c05b1d0239d40db81bf1b3239e41378a69235b030c8d54e8380b626a473a8d991d06473c061834910b204a260dcb27183606fc5dc519f964e306c0e08c12a32b0bfc201919e9cd3399c3d38e68906f20dc0944fed8e3a128a578c0ad0cb22bc2791c7330e7e3ca260cc7430ed12bc673e919500da41bc8d640ad95e23c8c60c80ad014e454c01e8fed02ce46ee03582eb01713fb611091ca95e33c8c60c80ad014e059c73e8fed15e247342d78c829c17201470551af88e2098a8d4c3d521e13c8e036840320de3c8c110919fa33e39da86ac38903093c8e036906f080646ba60cce7d183247248e88e7c9cd70bcc03580b8983339ac60c80ad007a128485d86b10ca539ae60c80ad007a39f48dd90d4983302b401e91a8815b366473e80a7238e3c8c11091d5237239ac73c8c190a8239f410e8e792372165483f874120b62bbc05689411c36177c7424c199b3239f48e38f232372029c11091d51cd639e42a08c18a35746ac8d24c199cfa46e42ca907f20b62bbc056809d1cee3a0460c9139059e39d2735c06d080641bc86984011cd639dc74091d31ce927ce09389f3106d47568e491d19cf6131473c51c980da41bc73c84db1d0120de42d88369e473c8c8e391d10e3639fc73c85d71d0920c601a91a50e6220c28cdc2eb00d644e2891c73100be00d441891a49e47448c10d8e7d2372466c8e38f23014e16545788e77015a027489c91c91ce9448e8e39122a337471c201919aa3a70f541678c13015a2b9a735ce671cc21fec735519ba246086c8cd51239cfe468470d4f23a24601b48378f231e42136c79a51d1a37e468a8e7c05d04de386c6cc8e4d02e600c4061883295e32bc48e6ce7b1cfe17cc72651c7a362471a8e5ce751cee47268e483d51c9947268e482cf1d0147268788e7aa38f010c83f912d094247163919174a3873a044028e76a3833c4c79a82cf1e0146c602191a980da46c28ced19d235146fe036906ea37b1d042ca51bb8e3a44b28d1c9150b29444629980d284cb1ae4132500387aa0f5c735436b8a82125a053d1a306d601a4888906f200600f40538e7c86d701a4888906f2006010c0068e7d2246085c0f581ef08e20dac7eb51ab905e234a888d111234701a4801800d21e944468d18e7d20060034021803d2222029e10b80a7235646e66f9814f1b3146ae5788fed15e6189c73f51a3a006003403490f50c2e085410b919ba33646aa888c0691e46468c30b90d321ea085410b8f1322223cd28d1d1a31e52136c78f4f2389ca136479151b78d62196a8dacfd304b546ce3a584c0a3631304373912ca007400c03491b10176085473b51b185fe39da8d7ce811cfe1fe474351ad9d02139473f51ab9e2646a678d87f91e29469e87090faa34b150482e51a3899e1314791500380d2400c05d90cf041e466c83785950e821d9c70d8e7f0e3a46862ec8e78a0070c0c8015167a2ce4232801d00300d2466c10b80b7234201a417581671be643d473d8e751b32017c0b8817908fe09bc84680c31c3623740188832a343185c8cfce810ff63a1a8cec7fd100a3d128cdce7f100a3a028ccc17921e9400e80182170cb1465e33c867f0b25400e8018e7ca32b39fc2668e7aa0070b1418182eb21aa185c80184e51d0146360778024a30705e485681ef08e245a63598fd6a1ab435479384cf1e69) (q (ReplayFast.packedGroup 6 0x2314451832892a31c744a84db1808e0a72371c84910d23f7c425826f1e220f540b986e3054e401c6d851d388ee114a8e8c39d0511473e46a8496a39b2234146512b809644aa6ddc7171b75472e35b8fd6a393002414f51c78f7e0e428e1c72b009e39a28e0c07507d6443a8dcc04b0e520f0414f51b3920a17e28d6c72b009e129a8d5c31b08a51de63bc831aa35300bc04b51a58df21ba43e94f4586ba3d128b0c02900a645828d0c5092259467e30784f721a54676395804f225946562aa855f2305462e2bc91838c0e18043424dbd809236f28bec3490aed45ee103800092571c74285892aa2f3013c73c5165809a3f8a495c049125545660179076a2af23cc465515189f244b273cc2e71cf116262c49156a2570bec38f912387760a7a82ec39f20b9448638d8762a23f1c5c24b505d8e2a0a321b5c71706d5400e28587669f9b14c43bd4f4d8e8a1d9a7a4c38707fd3d160b283809e87130c3b54f4182f2154a79ec73905513cee4b088489e731c7428787689e6f10041ea8c129e6b1ce402b81510692025484182a89e6714543b54f318e8a140c3b44f2f81860d240944f2d80ea39e2795c94d0dce0a7c14e83af065a40dc22983e905753ca63a982be9e4f0cb42294f2380520534790c053222e41d40494b2580d602ea449c3d516491076449841c9e3f00e41ce828c9e2301841ea82aa91d723f44754f0f8e520a7a785c38708de0ffa784c6e705393c1e0e781849e0301a410a80ba85fb0bf4020806b1cf13bfe38f829c9dfb1c743104e8585123a0e4b0888a9cf71d043b14e798e8e1c7c734d10f057e0a7c1b3829c9ccf010c28680b89ccb1cac14e4e63a3361652730c0430941397e19c829c9c9b010414c4e39907a238c2594e378d6a447a71ad03f081a0a32719c06b05d602d2718c6b50c31382681f828c9be701b428380b89b8b1ae42a94dc38086144c05c4dc183461a741274dbd8ac612826ddc03b22fa0a322bbc73305a20aa22b8c5710cea15da6dcc6710b210db61b6874d206136de1b6912a9b6b11c41ff4db182e607e40e34ced80c64562001c0031be5306e2298337866e248e3ba8bee8ffb22a4432473b8d82219c48d42c1870e0f0a0ddc751057d029e18b87028007000c0538e7d058206ec8bd8e870e76146c73f87f51d0a1c6c87f473b80be130c8bd8e870e7612bc46e901f05de01ac74089231cfe14441108e7915e2381c6cc41bb858212a400180a71cee306c28d8e7f10061ff40dd4c1b9cee3a043fd88011d0e36c474249f38cfa1a0c2c948f7a1ce445a160c003014e27cc60d88f719da36d416085949b6b3c443fd88011e623cbc6d8c751228536563bc8bef81960c6a4f9c9f317de39ea60dcc1b1e52146c7934c1b8a0a141c79a48f791ee029a491c9231d012fbe05385071d0127ce00187551247470c3fc917b1d0d243e1348b4691ef141473f417188da438a052c7411c19000e6f980a70006146c73f8e09014e000c28380a502e239dc40181ba82e31ff43fa8f19225e1652001c00302e239d474080a709864234471889d00be39348908e091ced20c629f905c82e3029c0b885051cf505c647b8e7e800723dc05280a7098639f4034890f1c0e46e44f9805f1246000c78188311b61000e05384a9091a147402f8e7d08fe01a470391b9098609bc39f908d11ba237c471901f10b622746dd81711b86049c001905d0a7e36f432b91831b2a177c6e288131b81248e4918f010a223bf2491c05f095211fc0348e07098609bc39f908d11ba237c471885b113a36ec49185111b6a05c48bc49239c62248c8e049f393e63bfc2828f0093e727cc487806904de01745f785051b6e3ca25f7c05d04de3cd46e18db893e727cc2828c1a93e73c9c27d8f20921f085c10a8f3517de3c4a47bc9f311ee029c312848d0a3a3a043ff87f91d0e243c74249f389523a043fc87ff037706ec2ca48f79cf2029c27d8f290ff21ffc4f98f308b63423447b85b09c370cf48604e0d8e321d920b8d01f00ba09bc12a81eb03da42b40b883cd055a048c4198e0d1b6a00e46ca4e0d95e200c471a4db79b8636da491c069042a248c6dc80c3024e09540f590ad02e2383471b4dbb80d2381c6dd80c3024e09540f590ad02e238e4706c031107906ee74381bb1d090f9e1f381ee9c1701848904e0988f23a226e1c47d01862bc401a8dc311a5381e01e918a9c0b11ac23d4dc390ae20bc093817122a1029618180a49837144478f49f39e5e06ec2ca490f8e9e450a0c0c6470c5e2a32052c0a7058a130c17f80a503023c0c78a91a91e52141479a919d10061d3c8a18f428303029417f82c5014e130c4878e051c0e0f5487881811c11243e05280a71cfa243c17f8e82921f0bfc16284c313e6306c788890f21e23c6c1e687ea98371414789919d0ffe1d3c8a18f1893e7016c261912111362384846880517de14143fd87a71e6220044f98f2c814b0bfc05382c5098602947028e0d1c0e060470487fb1e5643c24b0d06b211906062828e0a814b0bfc16280a7098639f40528e5f1cc201740c08e6321e239a41e68fcd2005060673382ff1cc214144028e64814b0bfc05380a5016602c405582c5098625846e18c1b1c6633c47948f031e2a017c84689391e4643c44718f41079a0f5c44e81ef03da3d1415481810e92386a719ce7d1c663a0e77d87a70ff6) (ReplayFast.packedGroup 6 0x3442655ccb3059632aa67bc33b255132b667c8cf70bb232b29c2c71f05f21d9a9c1c88d11854e067f09066895f132c257537f808a042a9bec3011e654dee89c8596a0f741ec83353798d0619f411e823902920d8c2c853778d0608dc33b823d0222042c024856c80030b640fe8000a6df0d74038913926dd4dd61648094a6e71ab412e537199860b4466b536f8d0619f47948590a6db054c64d4f2980f23ca29b5c6ad24a23f4482953698e321d9a496c4d512594d9e0ff85f323e94d9637686ef00494d0639180430a1a4d02667cccf1995342e26784db1a154d8e11d823d090a010c0125361898a3442565caef153a03a4565535f8d0619f49aec0a50b214d6e3a38764a6b3062c41952238d5a488a60ccc190c394d5e3a393569963177c2eb8cb0a6af0bc43b25355847a08e42dd8148a6a71c643c986f10ec54c7e025931ea6a3189c4c853438e464d0a9a7c0e915894d2e391934aa69b14249a1534b8ac20262258c05909614d261e081b0a10b1dc48425347847608dc0d553458e464d029a1c561093d4d062b084a2a67b0164169933ca67f0b3499ec207012d446e11d823d22354cee38c85150ec54ce647084b2a66f08ec225844f047207ac0f9821907f94cce999828a987b2b2c5c180e118794cd602a81f70121333e66784c919ad4cce448884d01014bf635392fca6631d1c15f532f8c1a0ffa996c4870b354cae398907684b306fc12c51c38ea601e48e15329877a0a6a993c0e9048d4c96346921ca647404402292e8a6431a94117868d10cd4c7e1e092e6a63b1f3c3e88702a6371a949318e8d0d814c66044815aa62f11c435b81e50aa54c5637986e70fa54c4e23881d304c54c4635b81d50aa54c3e23881e304c54c3634692f6a6171a3497b9309a0361b02983c68d25ee4c1680d86c2924b1b140ab886390c62492981c72722ca44b4980c10504a54bfe33f867b0c394bf612e832b90fe1b02193c32b08720c9a97dcfcf1fa6119c95d825d0f2a4be608b859aa2e71ad48b9859aa5ef116406f8246a5eb14bc2ba52f3826a12f42ca52f185621002977d1830b254bb62e4862d0bc94bae34f881ea5d31a7c12752e78e520a82972c69f1fcd4b8e3e285e4a5c31ad425e859aa5bf1aac23385c90d1e1f3492f52dd8faa0ff296dc1d904554b663ed927aa5af1a647f352d581aa229a969d0110aca06ca952c69725494b463a882bc830b17440c252c588c60c2c090879b25894b3e2358380a59b09fc20b875b08f23c52965c03f01714b2641691faa58f22bc45152c586a222cc4ad92baa58710b423d52c180e20aea2dec6970b794afe18582a506994af63cd92bb88ce1ab441452b98f9a1d6c40852b788d2114a95ac1a500494ace9388810a56321043d943ad88aa09fc20b83aca55f14dc06952ad83460932955c5a3201d4aa6392829ca54f20b440e881f23ab1c848ea8792a54b20b440f52a3a306166a86ec6f321b94a861859006a53f1f741c2909b104d4a761f5807520594a6e34b882d0b794a664059215104d4a5e46288a306494a5634c85bc914f11541c2840904fe0e94453832aa5271c9414d52918a9e19a435e528f8f362092946c8af06a14a2e3a487a0a5131a2431c86bca50f3c5414d92858e521c94410528381fe405a940c6390bc949fe1858328a4fb14bc2b648a79172229a93ac8a5116e49d225fc4bf0b2949ee2e4862b0bf949e632c92778d5e1b6293ac32908820ea2939c6670bc949c645d894aa4b714dc92d526f856a42ba936c83b121549163549244a4d7250c407526987f60ff40ed893ea4cf24242fe522ba01e1ebc334922b126949967e792638d4a4832930c5c924bf18ac3ed85e512a6209a92ec79b1051496e09880d2a4b31c8c89652579176240292ac7d5036a1002929c2b107f54946356920ca49f1a5c40e524d8eb6203a12fc45f0d5607143ef825f07c622fc441524b8e9a0af2924c7dd104e4854404524790fa2402922c7db104d490e3ad87b2a48310c4050822aa47f404434f833d103d48f614883c4a47721043d840fd81fa404291cc7cd101548de15283e0a46b0e143ee82a507c222fc4ac920c98f31f7463c45bd8b7a430a919c6af0c9a1b5a918c79b201d48be35886d6a45b105c3e6875b1ef5230645988c0a01f403c414522b91de153a914c6b31fc921961c282a510ca489e459834ca4271f841c29212a44b18bc362522388ce209c910cfd104b9487e82b87d2a43b063c122521b8cd2153a90cc7dd1f8d485e4059215907e2562909d09b1055484634c824ea41f1f84413520d88c21f74413520b870a23128abd1570a91482622a868f01d2481e0cc8248921324244ae52058e520a6a901c0fd204148060258298a3ff06d43ea83fea3fb1c7c14d51fb88d2109c23d51f990c222128fbc46f22ee0dba8fac05709aa1cfc04b9075096147ce10790aca37f141c8df51f184023c7c4468000a3df05e41098045035d3f660378fd8a3db1cfc15451eba1121f4a8f4c8f90bd1479e0bd839086db01c41b651e58e1a00b44258849207e3f7c041828d0aee115418591e48103025c0408000a3cb1ccc02b857705560e1422e8351116621928f1d077239f169c8e743bb877602fa8f0c71f0ec9477e287912ca3bb052c83b4db780e236da8edc71f20d947661c9828ca3af01140d890012319475637c87d2a00f)))) (q (q (ReplayFast.packedGroup 6 0x8dc410878d0f121a142e78702a6bf11b4988535d8d16168c36153278d264c9a9a6c68d08ae191c360901b26494d1e8109323021d4d162338826a66f0abc857520f8d52483a994c18704814c0e29785b50b2d47c624f869d2605471e34892f6a38b1ab47e98fcf04b60f644134d198d2634628d7c473028e09aa8b8c6a50d81459e8e2856ea227246436051038d461a3436050e183ca46ba868c6950b6a1b4a849c25d23f20562847c6ab037e096a834c6b920c704dc7eb505f8d82407674688269e3f189c7f74e0d83a611c41fd4dbb8a5e16d42b94d238b4e055a690c71f0681345e68b85969a3f1e440d94d1d908a097268cc0e1048d345e85080730b21345602082f719ed0cfe023833f0541344e29786850abe165a2b3c55b0ace1a12258c02f0e62190404b884920d618ac2584d1182f6471a2bbc0570aed343e81f8dba9a1b01342534d0b8e8e0bcc3b34d0980d205e410781ee9a0333b48708f10990719243238635190533fe30687ea99fb326c0a68ca099df01dc30b8cee99e71c8c9a64cf185ea4ca2677c60f266d33a62d990ba99cf0c048924a17847608f450b8a150049332e6858d150992343264fc065193d24e60328938997b00ec38b9066996b08ec11e8a0d141e0092659c2e7000932c600c908e994f142c9a24ca3992608048688890993f1cfc8b34c958e2e47c2649c7171e3d323e6478a8703222a62647c199032629f2434c88b10d20722645c723009215ac2534c898e16125a60cc4f5268919f625b807a800b011c60c400399b2001433e8c8f191633cc6478c8b000611e46444c8b858a1c6419d8cf71916011c70686f10f2641a4648c5b30ed5323e1628cee991b012c67b4c8b809e33da33ec67d0006204c64b467d800632b438c82c5224a424c64a400599b232b400182c519160014392833b265219f49b88c91191e1ffc649467d99b2001439282c50676322c9948cad19ee013c0258009220619f46878cb11a3d19f6646867d1969323633e87f9196519f62ec8d110ffe344a002c005270d05969b7807102c90fe6038905e800b000c65f8c8d000a00240388ca307f2052c0a68ccb193d0fe61628cad1916000c65f83f9197a323468e800500f2345c2f984d519e200b40ff8055227d00161628cad1916000c65f83f9197a3234678802d1a3a07fc02a867d0d02440c691861d194e00144248093098613548698d16800b17d40ff8055058a41ac42b88692226345c794913306860d741e68ca3000a0722653c003197e323411b814b20be328c0a68151193e3464652c33d0aca04421fcc23b0cfa1a0411c807507f20fac80e861903e505960b2905e991b0b5c6604c8b8006322c646935f2711323664693611921322e0018c8b195a0b1467b833b0096011c0048027009e44e46738f45190e000c64582c5194a329c0298ce91a3a340c64f8d1109c2081c061814d01263c844248d1710ae45c47944ce985b232bc67f85d91a01339e64582c5001244e49a34cad80060b14341867726c633f4673872519ee0cec023804f0ade32b4645936f1a11322e6748c9119160b3c6464d098d064d8c67382c519ee002433e937a994f342416c8d20994b329c16c8ca499cf33f49b18003058a1a0c33e8c8926de418c646936119ce3242831d363058a000c67e8c8926de1a0c33e906319ce4e22831d363058a000c67e8c8926de1a0c33e935f19cf446c28185929913339c6448c8b058e323267ed36300060b14341867d20c633f438c935ca0c70b1433b872526d133f616286830cfa32fc9b7937b0cfa1a0c8318cbe999708dc11e8cca99e733cc1648cfca7171c64656536986764ca48a3c479103932b68a38caca6bb3cc49ae53478cfa1a0c9b7859699f701349a34cbf99f64da46484ca3994e0b5c6514cbd997e0b5c65e53878006321a9b1c003190e4d8c23c8ce4a6c70b147998cf5998e0b6466b4ce9a6c64e1a673cce905a60b346734ce999ea0b2467453899a060b5c674535f85b24d7a67dd38919f60b24678538985a20b5c67353879a060b4467a536999160b2c64453658e46127a9b1c2d9059a33ea9b0c2d505b232229afcc9105a633c2654cca91a314d060ed8226a2371d1c9b4505f847a08e41ae81489e9b083c05a4cf9814a0dba665c33d02153066392833f0539000e60c8003198624463a389108007000c66382c5058e332a66eccdd05aa0b3c6734cdd99d20b2c67a4c1980060b146638cd705aa332a001c2c50006088466e8c192206417c677c71926b53066001821504420b1433e868119f233bc38c8507183246fa67cccef058a1dac162851926bd3376162806700d601b466e8cef858a33ac665cccb1981337633e8683014a166a654d3611a2d000e1628ccb000608ec11c8cbb00d207ac0f483ef07d633046548cea9997010467b4ca98ed619f434085070a361862001c003007e010c6658ca919ca204c2ef8cdc995b1c643c94cab8e323d32001c1b5058a1a0c33b8cab195a248467780bb1c0e02d488d8cf9000615bc9a0879306ea1d94162911b057e33ac6605341847608f49b240038cfa1a04289851126c613ec30d827719d6000a67cc23b047a1bec37e802499df01b44908cab13e533ae66182cb19ad32b61628cf6995705b49a082c5017a02d428b851900d64d1c6568cf7195633ac2ec8cef05963472675cceb0596) (ReplayFast.packedGroup 6 0x220aa5ec14304c952ee3ed9222a9732f649b58b46a7df119c35693ef25750f5e74b83d71d5552de3ed8c80a96b0e1c1fd54b3977e2cb49b58c16a96321bc1054d3b83f634eaa57c55300de3f5aa56c1a702060932a55c23904ce098aa54c03d0169529e0a18262a94b19c433a859aa94751743b254a18a5e166aa4fc06903d152763ee9222852f0a5c892549b896a526635a8590a92f00f405b542fa85e35a29d7c6b5275d2486033814900162482a4ac47919ca11e474b939d1d120b2c1648ee91aae1dac28c85130a0e3b4c75d8ec50e2e00ec8e754938fba3bcc86f8ef8a8bb0a5c38d83c499eb33d464353d7870e4f5ca2e54758ea201c415f53d784720e1c0e981e32856413c79390be9a5b34b45a38c590112103c6a34d2da8ea34b40908b1d0f36103c7524d2d9a5a4f5c1ec8e00a92308f46618cdb02920d24650548f981251545df544b8296512c62c8beb16a60484044841b1bee351ca46c067290e02d2a25c14b0822512c74582a5168e02240de8d471c9e01a4817942aa9171d0c3f4548980ce02e4a43c00b0291512ea258bd8a90b16b43ac87b0a8f351e4a41d47518b151e60a59479168e2f64044840f037a393c6a39481a19201a405a5479a8f21174745840f28ff511458e547d8ba61a12a3dc2c91ced51e61529474a8ef1aac233920f038a4fbaa3ad45517d551ce7939471a8e20b4c1668e74a8e335141638d42a8df51bc16782cd1aa151be74982d91a8951b66048c17177e1174a22546b9dae3b643d18ed4a8d31dac74054678dd61d92a32d3db2829518e2d681589bdf22f44394ded8b663082696cd2d1bda0b646f7544b854a512aa15c069285602d2a30c38703a6517470654158d72154ca0a8fd6a8bf0b5473a545d87fe1d4415f807104c538ce719942b852a50aaa2dc3f9194151663ee8ef8a8af1e84779545588c65112a29c7d510555146234847aa163114c85881a50621513e6638df708a601bc82a544d80d6443aa25c4111d155126236847aa88f004c08654458f364e9c7e892baa4a7078c92954438d52459a928c88712ba4942a20c4731fd53fbe3168feea87f07941ff543d837a0f8aa1dc1b50aa550e60458649041950de3569052a86b01d48b95433a32e186aa18c08901163072a17cd610596362aa16c759012d50ae01f83c2a84f509c0f75429811202345ab5427871205e41e153fda7fa305aa12c7dd18b1508e8e38bcca843050c7eb541f8672504a947c7dd251d0d161a28824a83b1ad4869541b85aa3692a0cc6830ef54ed603e93b4a82f21cc8e3533fa67e0f0aa0ac1cb0285504e2978575271a467225fc79f004a456c25f54118b4e32129dbc317276d4ebe9d7861aa81f12d428f540d85260f0aa05c1870d220912a04d1c71875501e8e38c2ca80b02cc620540386120d2aa00c34110260f2a9ffc691048d4ff69288bbea7f708642a953f9862a114a9fbc4b50b294fd60ec84b90c3d4fce2ca913306dd4fc698193ef9fa2096a9f6d30323fe096a9f5c6730cfe15d29f4c32304fa0f2a9f3cc17238a2efa9f2c1d5235d4f8e1898452a74f1ab49d3518f83a2463a9d9c10927654f865b7812117254f7e0da818700fa088a858c45307860a541884ff99ff222120a1c14321610f861c188c4868b11041a283e0a7bb118c12e515b828a456a0a0c64f045504ee0a0813aa7b70a540d283caa7b3069c98053d79bee4b0474553d5854a3a2a9e9c8a910f14f465c98d1918c54f3e85080090fdd4f3603a82bea797067c0d38024a793074c8d753c7889a40849a380130192443c1b753c58b3a416a8a2c04522894f0e1848452a783113422880a6a77f11341e2413b82760092996c48926594ef62a98ff503dd4eee1e283c72773012c14e53b78a6a1dea946d28d10e54ed608b8154a7671a7412953b1833e00929d7c67f0b2114c6298853306354dde33b868326ee15ca053d001014e114a9d6c383089a0f84151836ea757011c77f53a9a042093c02287eea74f048412e53a58dd61b9c3f643c987160f229d1cc211a322df29d0c0b50a414e7e8359116a73b0ebc793539b8d3a3b4c2b29020a73301ac15d539788820d329cac0cf06354e4e1d78452a72316cc06a9174a71f21d468c538d8b6645d29c4c351270f045c7eb537b88e2114a72fc0471cbd4dc60e286ab04b54dbe33f856ca6d31d6c774533f889a0d026dac3871b694cf635a8596a66b038c98c46e3896a187a030c0610dc548c62329230a39f16b48e7524988c24922795c2e31e5512c626484b09a1714646854d018e7e3402999c057267d4a0626a933ca4bb00cc999521d8d124a028a0c05f22813cb61738f2ca3e31c9c8f8516788ca497278fc52f22cd332e3518f1e9953332c65444af80b212ba12cc6ab04b147460159334a2fb115c90e40818052020286dc03723a1400e38e900287cf015c8be436b80660daa0bfc17f07cd20e602490da846b08cc41c4177846605da063c235018d14b6240852ca68b116499353038d5a4d12907c461241d4a763589302a1a31ac48684dbb8d2a36ea652c16b194933c63948cf0a23f00ec88f50b58e9242d288dc2ed223547b603291ec8423084494e51f380d247ca8cfc077233d45a6236916891a308dc46851af8d7246ba19fc725067d34461dc8d109a1b1c9c6864e65809e39929b1c69f1039434e03c90d2a6c3)) (q (ReplayFast.packedGroup 6 0x3140a580c701be04ac0bb88172562255c22c8599047211b46b1838718b211843ee882f104e49143508c650a5e1a142a9935f20e218545a386411db94ac60b28875280d20be0a5811118c64f446d5882f1b39358e9e18d62905f169c43c8801256112564ae8887211d070e6d58d9d10e61fdc7e7930282ef208434d81111b4d04ae3be878510421a6c63140c582ca30b406f8459149a292406383930296206c40e877d0d0e1a6c8e38c6310e621e42d38861115223cc4a4854f02b6153419483270cda0314029802d092a110413e83cb078a061c1c38c5907020b14146888b10ae20bc09581c302ed502e9e98328a7ff0a8c1fe53e990ea516a96ec06f03d122f620d808904190d1622e8fcf117a0d14462528d80ce02d2939c459061649cc1c18465118a037c22c88731146502c9f4527381be358e22c83c5078e09f46b1940a9fb7428400490b2818f059496e846d018e2e1c5c9830b08ca4ffca6083511166256c2c59443104a2e945d787d5070e50fa063d2dd1fb61f140b280c727fe4a3493954d58f363f762328fdca7b71a449ed54d38a7e447aa67c465284b1e6c1a8528d8616471c232879b25194f6e0c886410bd549ce59d84650d220644320879b04d6516c21c8351116222cc47d895b0bca199c8b3426b90e621dc7e788fd24e620a2063d2dd08da08e43e887cf1fb61f140b28393149229345a38c2d0d2206448e3864110e621dc7e7886f11fa4f6c2f286b70cce533c1358117018e0c2421e91eb284a209aa68c0891811533e0da81e50412104c62c415588da3f5a063c0df08b21a440c891c70c8221e443b8861115223f40aa832906461794016808900fe1e0c146866d0b9a222c063882ea84716b40ad54038eb21eca9ffc46d21c5497e79485949fb71f140b2814b25ba11b49af838124be500c18590e308ca4ffca608baf06a23f6c33154058d723f929ffc0df08b20c2c3cd835127fe22c2871c11721c53b6e3cd8edaa8072e4c632845901be471c31587db10e621e443b8fcf115220fc9228663100e10f43d18328a4bf2e1c6168c470d22172431587db28861aa4232925f12b2061c80c883f0bfa201c0da8759280a088a96ed4cf0b320c2c0b2846528060e1c234945516de508c439879b1f9e22bc1a6882505464b72a01d45516de508ca018bea8b33533c5c991c710e63f3c7e98bd90d5a119c12d81b526061f543ee8c59070e1662a67c165299b2f34a2a8c2ca9971f7c2e4862b038a17f2a64d1c71087210c4ae4835906a025a6b2d4551799358e9e983229ab3358c6ac82d51ac9531e5e680df16dd5316a5a81bb07fd528ea378d471d160b447505495877e4ba297cc8ef10c2153c0ab852925f152462a7866d0bc94ffe43a93fea8ff1714769522b8b4e11943cd922aa8f71d5418354799f96056aa2dc69128b5425685080092129511ea54803d288d51ce899859a83a3074413254659012176c407545d8d3e404419e8820a8b70644122544f85963a2a15cd31d004a0ae40f194b4a897075c937542ba8fe2d1a14bc7dd101505961bd837302ca11e414b8c0902ca107c60b842d165a347c610868f247e2df40c880e10486500e43994019f9e162e22e928e852f059420f842d08ea11e42c58d1f28065004925935b052e1d6c3cd8ee2a803059423a9494a7b72d1c5c98c651c670644976416586e605922c5cd1f27b505962c5816518122cb42329445177e08e42369401070e4c5c87484531c66308c808832d030e49145be83c512ae1f1447d869125d95006604879b182e4f5e3ee8413225f3aa486f8ea482cb162c0a58165047211b4897940128560e1c9eb845328e63a2c196947b1a8d50ae696944b1a8e02245a982a50f36531c74554019b8a50ac034844d295202d414a803f2801512ea628c58a25f51240b24e3388a60cb41e14d2d8822106c5a9429798b22d1c6318b930fba10443ad81910d221904a5f880f107e21da0b2c58b029644bc23b8d2d070e0a5c719945d217e0cb419c845302ca33f46434297870e052c1fe94b528560a5c663944f1a8e43a40a68d9c852f51c414b946ea7334fc45ec4d2da8f20a8c15e924b25a24b0415d93990e8e01d4696512fa25e11ea9edc2370d3e4d8c975878b067a3a9c1dc8252a25f162c22384692896408c92592c12732528c85f833b294a207a858c74d0f41162e0a590b108da4c4423d912f14463024611944308ca1e6c3ed895b1166162c77887eb070e4c4c706811705460d4a2c5c23920024c4435c94151fae154c9ed858b102a2552897c23920024c44a2d949114c6316464087eb0f361d6c3ed8ee71de244bca325491870e4f5c706545ba622516aa36c75b08223a82a2dc3cd0fd61f742088ea8a8071f443c7881aa16351b4a6484772906523c1c3814b2806281c5ec90b10f361d6ca2e8ee319ae1d34934d3e30f4142c61c394b524d2075c0e694912161500e1c3814b08ce4fc4151945d299604849d3945b110a114c4599402a9974b940a58b930eb6335ca6590e908a60384196833118c60f0c85f869b034a4e348dd545da8ba43faa65cda519ae43a2a64d46d23f6520aa51c7472945531e9258ea4a8db0f34a3694c5879a1044a61c7dd0eb63aa4a338ea0a7e31ab4233838707fa52d43ea81b527e1519e3a194670fd153063cd8b92a97f0384121467b8cf603cc06954b1a962) (q (ReplayFast.packedGroup 6 0x1a6c8a3814b02ca05dc0e1842b29ba0efc1258b5329b22e940c88d32849705dc0e1842b08f2052c0b281110d36537440f8ca51aae3b4ca9681512939070e0b281c3018a11ac1bb817729e2324434f9527071611341c188210efa4ba4646819f29ca331c800814b04be095c8608d472a5a092ca6c42579bee052c3c685651d3a4fcc0a894e71a8e0064a54424b88be37dc9748177018a05940a590c12a36351c81781511c9e071412b824b0f2a403a648d4e5198e4004062816502960444a8c953521661a6c226838b10421e342b294e727e5070e062846b02ee0ddca788cc7200211ec0b2814b102a204c75181c325d20ee4229831506b24d1c75287a50f463a746488ea0838705940bb94ef29e21e143e7814b29ba543c6a38ea51bda1e9474e4177a5ea10b48a792e502ca05dc61d8ba517d6502406f81c282ef059421692f5018a0ddc0bb869b2a4e0e2c227827b10421e34235914f25ca47146ce94c708be51dc3ee93c72606488ca738959022e22fc9d651c5aa1a544c20891c482ef4bd40b280c506ee10b4972814b2a02538ca86951327ce54740bb53e7885a059497280c506ee54043be95132a1a538c8e391c510f221849f394fb28e54bd6062846b25860ddc216914f02961f4440a88132a6e545ca098e67034a113c1e14e67aa2e4e3429791750012069497a8e67045a088c8388652aa6f031423592c3102605941bb842d229e4b94a8094e32a1a544c6d3951da38a1e14a39c41118fd453e97280c502ca052c2168377229e08f4227951ca29f0314235842d06ee052c972816502221a6ca9a83892a6e51cc00481a5007a08b4111914f03e554de0a58165018a4b94235842d06ee54d41c5900102221a6ca8c950f10421e34a73550f82ca052ca8c80c50fa2539aa39c14b25ca0594085801321660314235842d06ee54d41c5844d2002044434d836f221e1b9ca3988210aca543aa39c14b02ca0314972846b085a0ddca9a83890716113480083b90216004c859836f221e1b9c06681112a1e51cc2d986b50172194c0f98224aa6b4fe4a8e55338d723fcaa98c59b096a1712a97c7730b3554b658e8089177d54ae00481aaaa5310d441355278b322082a92c9b50836288aa91c1150e515486008931d2a3f0f1c02583c4aa3b4dfc6d8425f822e456c5038a6304be4f1aa8dc0130012043aa8cc01f0022042aa8bc69b0a5e4e348969014a81b5034085823d08a55456356846704b5544e61d841117fd471660b8bbf08c24714a0b53e7aa1a11648e3887310f222a41948327087a0b4c9f35511807a46ea9b9c46726e5543e859810b27e6007ca73550d96fa10445d254b1979a30ec59d94db286e06f432094b0aa17052c08894e329bd542625a9172aa0f083ca82c72900820f0a956c1a31b624ab2a81c6410c7a2d5aa80c14b0222538c6ce53c794f61ad47f9424b889a0dbc8998595049615649e394730e8e1ad485f8c22a8e751cc1b754ff86de44cca504e0d847240dc70654fd859e35a2a7dc5a701c6056aa7cc31501ea4442a19c71f0e360f2aa18c4b528531ad4a194deda85250c40448deca8532cb45ad85b3285153de3a887eca55f0c5495754f5a4a62efa7e8d4371fa2209aa79c8410f5953c66968c1708262cb2910d2bb08ce1ab4910472987861ca414e54ef96762f34a76d36b187553ae3569092a9d31f84415493d908620a2456c8ad1279539e3ce879f0e05078e3ca92ba83bb078c0ee8024a9cb011402383caa81b113418a810b008a5032a68c7dd174935166a88d450596350aa4ad4d1168d0316062842b02ca5252a71d0a7170e0384622549582960e023bcd49526c5033e0678778a9c32c2c0448b7ca9bf11e46d754dda95200f4009810aa9b72cec0448bfea9b32d4c0448c16a9af3714a15c069295150869228b5ca14f037c85353d98d3a4f62a03c87525ed4f5e3be882ea73324242fc42518ba21a120d3c1a72819031612880c50d3e08dc23692e9264640040cf8d658d723fcca104251818a1a7c11b816502963f9c9cc84652856359497490112646067ca6b8a03140e1e6c320940717ea0944297802527ae0e1c2348453070236541588ed9296a41c432b53d7a7ae520aa6bd455273150fe35a94a0a80f038c3c293ed8d1e48aa9e8c2a307f54e66062869f1fce08dc0b2814b1496293ca5c8c59070e11a49cc845325d24044991819f01960e041588024a777220c9d8c86f04114e2611b869d11a209449d8824ea6f71f140c392ec9b631ca46d883c2a5633aa49af87eaa4e72f645a3943718b1494e35684671fa63f3c9f6472987861ca41e350b58faa188a854c47107f93f5623892529ac70e1c9bd4a2f830e4ba2417c3c508a609f418483248b330f1439293ba825714c422940c79246114a062c0c5172605945c3830b018e5154232879b16de08e423686b9025620847eb8117222a0d4422988b3070e256c9478ba4852722cc9c4412b8d0e1a6c5d680e30f0a48aa062c22f018e03149398165018a031c0a594550f362f34236812b10421df41c085991676185461d8387078a0f1c14990a88c2b1f742098ea9216a3a922ccc16528aa2f34236879b08ca28bc519935f188e438c3549245201e256c2d688b3108231041a987ad282a02cc15187551fa904ae236814b0ce21a6c0888c450b4e03847eb8da10b0e36a2062c165185a) (ReplayFast.packedGroup 6 0x2efc23382930f960ddc5df80c51822037c22c86ad07b230849d186930f0a169c439887910ee25247e78861115223cc42088b902320474a7d83290a9a00bc2208189143e1ecc3fd8826943f11647ea43d9977e471c34d881d0f8a06cc3be80df0d5a0314608845908d621cc43c88771fa63f3c45488b926e6096c1948327022e046408e830908820a140c483a9080e287c60b83b907b2308c41586b50f2a53fa50fc1b30f1a1a6c40e846b24a61efc3e94189943e28840c78189106621ac8524d9b8efa207a3e5c26905270a4ca6682930f962dbc9628b928f970a4c06287cb1a0b2f8c9628c508f9734143e591c705262f646cd81170d5a119c06f8459045e21cc43c8877198a3f4c7e788411172110412d81b510524c0c3ca87d50fb61fec3fb8c6522e612d462f81990b5a0eac853c31f0f65341e3fd87b28f9734141498c091a0e471a3e3c7c70f961b92852c6ad08ce3f4c7e7825b248a4c0c3ee81c89a0f037c22c80c5029621cc43b8fd31f9e22e4683843117b21ab4233825b036a4c0c3ea87dd290611a41ff83831fef06647eac7cd0751341e9398b47084a3fda682c30b01be08bc2328d07198a3412683c30b0526119468388b11102255c06f8459045e4e9c5df879b069a0a8c85284311faa21cc4628383070a2fac23483fd0faa2092852c22f018a052c58e818f228e090421288732416520a817c8750839401e2e485e29fef063c8a34d0781be4712682c0df08b208bc1cb82408ffb3f3c8b34397873a0e5c3fe8322998b11548174c9d8f9a3fda30ad27f27a64c9a149c29317fe30b43cd861508f21094a498c3a8c2b30b43cd80c51866185461d840d0fba44ba30acc2d0f3603146199317188e1f6c1cc8419280a2cea1ccd2b51d490d463dd93150fd10a4e14994c116fa0d44212847929a20e6477c8eef2a163bcc3c4928a86a30a4c5c9830b018a2e7422a814b266e2e941c2840d06a2429c30a935f198a43045d746158d362e94a608b0b29a2185464e43bd877a4a3a1a8d4c1172611941a8877d0f0a2eb434d94d1193b3a9441090a51d510d461858329200e228c6838d05193a22bc652877102220d4435c852f0f42045c3a58592a66f0a4ca6080c5173a5014585931708322ebc97acea50fb64ad649f8ea887331df43c281b317590a4e23680c501be0a4c6088c090616119495a42938732253c14952b18d424e1a4a7c46508c23162149c0df08da052c14992b1086211e497a8b47031e36bc4a78e2ea56b4714458879b21c60d42149c46d018a3144635879b06160a4c94752b181be03140a592f518b24ad43ee840d25614bd606f846d21c60c2c8e288b128490e6621280df018a052c1cc92f508ca314297ac465280a4ad65a3818f0832451a1ccc46d018a4c5c1cc8c5118ea1e6c18594430527256c35c829287334c5c21280df08b20e64632924512ae256c43a88610482061c0c78b4703a64c4c9da822287331094236830b01be116411780c5029647144ab83991fab4bdc32f9166873321cc43c88c511520e0c72783231faa36741cc94ab03a6451a909c77d0f0a06cc63951c588b208bc43a88a510a209041cc83229b37366ca0b5181a76221da8a7c30b18b1253e4a7937ea28f367470f804523010da61c69336819f0da406750c188ba1e6c3549212a05f21cc43c88c51152393a7e8c3fd1ccf0a8c1a64e4f88820e541914e0d88c21f8484c920e9bdb10642068b529b531c7c14f4d9b9fa64dca1a9c41718650d3e1a9843d069d324620b841b169d107622b8691033209121dec38512ae256445b88bf107e0ea41f181fb101506a601f81a88773117c9b8435990ea09120e1d013075105de00680150169059600e800f021903160bb841f018a0ddc0a5816506b203140e181768573513c75041c3a5d20e1c34f9527263e11bc11b8453062a4d1c0cf910120024c8c80892e504ae40dca5a82b9038639dc74582c92856351a15cd4b5070e0ff4a92931d004a0ae43a1806928de4fc45df435982ee107c0628377077a052c0b280c502ee0e1c23783b908f60d6434d95271026107411d86830aea399484383c2883b0e1c23790012202114c81b835707fa52d4a91800d001254843f290f486b303140bb846f08f60ef40a58165070e0ee4a71950119365494800910108a640dc1ac83fd296a36a420e83c7078a012c08a441d90264c746d387430f4636921dec0c506ee052c0b280c502ee0e1c23783b923f638341de869b2a4e204c20e823d04761a0c64d8575298e121473293f1078609dc15a92b4883b05940bb83870d36549c3e8814b1ccd0ef60bb814b02ca03141c3846f077207d41e683430726538ca808c9b08a640dc1ac8357296a366c6d48d932a0e017439c8d29055a0b3420e43b98772042ca06823d2a690ee602380450785097e0888dae84af1de423d4177818a09a40bb424b8fba52da0e1c34307260ee498f8813206e114c73b8ea31d160d5c1ac87111bee3a9402e87390552225481f828d0f4a00ec74e85631d3105de0e1824b02ee11e40b29011103a1a6ca8541778386092c1d98165018a05dc215901108f20ef43e2840729623394a6f8e89206e531c06f8e9729661ab45d282cb2491092e0e19011018a05dc0b2837729e253bc6ce94c701be119c3568ba5161653447e841c38386092c23c8778849705940e1814b0222))))) (q (q (q (ReplayFast.packedGroup 6 0x22c63cd86ad04620e1423093e70616255c44088b11056096c1ee834ca01b031c1bf837b06ee2b945678adb08aa1194185900d156a08c43569447084a4a7c5765447818e0dfc8068ab504620dec567837715b60c2c2328ae508aa51445768385119a257c2c5500d818e0dfc1bb8adb08ca2b9435c846d2892101c2128aed0aa60e143ee900d0b1551161c293e6a87b075c15a8400a86f42f4900824ca84b0fcc81b4c919922304420c8b2ca7e3117c9f84ca3805e328aa10c36507ed4b3e9b892cf0e054ffe0339487016d4fce9cb92dca29f453c61d53e18206068412653d5842a154a9d3c04101694e5e00d801502914c060a98daea5ab0b1c73e52cf9962007c0a452b58e32206a91bc75b082e3c52905c4610fc2482c84b9236a40f115c903528fa5d2066c9f99312a40f1a44903523b854a10449cb9236a4271e6c60451f9845e08c45b7512f830e4b52860c75b177d42e634e81a126010da60e683689bcf162c90a880e91830d341efc8b312b6162a1a7c5531fae06d408b83df11820d3a6e2c1c51c193316215847a872f0764033822a850310242329234831308bc66283970491031e1408189018e48fc68f8de6818f03140c480c718220a0491f80c51a3e31cc5ce8693256a169c6e28b4f0112056c42f8875225d379e0628be318e64ad4490837318a1248623393a7024242e21a9c0bf06a638ba0c4c281247e0a041b98189050224846e28d1f23f2379c04690c117262f6462f84571a32119c35688731fa63f3c12d9245260606d463287d5228f193c37150c18b4e06243cd8465288a2dbc22b8d190eb648ec43c4de78b4e379c22b80e128f234626e2c46d242611ea490c281018e48fc68f83731b8a24846ab952d28aa5252490c0c5031232440a58eab017a2484a238e031b5e053c3ad8ed30a323ba26e2c189018a11b4a248433262e37146ab94e1292a022422b846516b64304a104dc5a62e052ca6b8dc51b5e0fbc8a38c84a427109c236935f251e32043f59146a3f32fd4a2a8c62a24b11b46e250938242424a85cd1f91a45379e5d68b9316de4f842d3846529d515ae23293a686a7064c0cc8b0a850710249ea4281818e03141a98c11224a03146198c1102962e7406f940d2426379c3ad8ee91d1236bc488871905020a0c0888ca50ad63a5c3b28ed31d761d148e78ec49bcf06cc0888de686a70d4c06380c521722ffc892c75b26c64bac3908ee9262a1d9285cc0c7018a503485c8407224a4bac3be93630f8a1a7c22a8237018a052c9628c230fb60c341c0895704d24c0c5df52c58e424ffa85cc0c5018e503485c912584fe3a2285cd449018e381496243b1a59e11ea1a9c189018e50943ad83b118761f741a9950b1dd23be40d9878d22490d4e0628189018e50941a98eaa8763031ca1281890eb62e1c062846908f6109ca6d8b3b031e542c7748d571c5e06cc3c6803f122244941d890b9080950ae2138eaaa84b0624062941784fe3a24a06d2052526206a962cc09258a2efaa04d0bd1ced21961858864a7ff1ad43e986f920ae14bc3c940c7858a031a186d01125d203540c3927481af0c3406b8328a7fb045c9e953f3a64604ea906c1e5235d0d167e783450cd648320e8c14303a20092976c19325d937b66f69436a7e3220c45f8d049bdb220c45f8deca7cf0c2c22a88509bdb1f74682c385081650f21dec517226d031e063818906f60ddc44293630f8a0ef421894831a0a103475543bda906253c68294b91bda51545e68b1d08aa1f741de449588ce125492242538e4208dc3e986f9071e094a9e9c6b52a624cf2129c25308a5248e20583a884a7248c18d82530016006c0d74d05818a341461940c7818e06229e3d2e9264606ba063d2eb26c608dc236944920224ba42128d1106ee0dec063488588d2109423d434b9102221442888b307064ffc1a553b58d7208dc800869d11a214bc7fa8d64a7631c9c3e953a388ae070c20e538781ee0d029bfc12119414dc600e801702914cde20583e2a64f404c8be43998f8617441c8418987320dcc0c45311871e0ff28c2c67123094bd628080b6990b32140708baea56b2e740708c72a51f516498887eaa4e7006c086512f832252fa1ccc399225e523a905c6a929d147168178880868b0e141a24fd190e610721ccd12f1fa2305c3ee80c5182210341c28c0908ca2df422b822f08da06243cd858b068a256443988bf27460f8c68f81b508f2154c35a83989fa344bc8e294051fa14716604879b08f24c5c8e28ef29fa303148978c1118122cb420c879b262e4bd4611444188820e0c7e851c5984624fc8a3c7db1df144be1bd8188838706640e150c190863462853c0bf0322387a852c38d07fd0d163ee8344943f3f3c9224189831242945ff4229816608a2498c4d50e7e24c23e5c18f10ea0902149c77d0f5906261498a1f214a1f2c0c494c927f922e608b92228313062485287cb177e1ab423380df08b20a4c062814b08f222e40888c21274654043c288731b4e3f3c40988270fee36aa45ccbbf182211ac29790c103321ab42338459045e0904439887910ee33147e98fcf108222e42209373104e20a492281170fee1fec3ca8c23267a0eac2ce90a6a18311e460884591b3a06641208e1f10e60114a7a838d036142961bb829283130a4c0c48a1f86ee2df21ecc7bb0fd106263e5829306ee) (ReplayFast.packedGroup 6 0x80404b47b78096448a39ec2cd0e791d9e3a087668dcb05b405e43dd84de1edc1ee86e5055b22741564d9382da364a997d133265e434aab0c05503fa46a2aafc02f1061557689d8096aab71d443f341b9837220caaaccf3b22b93cbe02b814d1e5d469e8d3908aaaaf011c19c955582be1fba9a4c04f2691554e3d18eecaaa300a40a98094aa9f151c24b51a989c646a2aa6c7db18ad297e3ed8a5eaa971b348c1554983564b0c0d84e759a8a0b5c1688e74aa8f18e43449170aa8b1e6c81955438d6611b42a95541837a414c20593ba9a030b1c680513180d200fc898488d911a4172a9fc44f08960feaa9ec2f92a794dd60169374aa7b0ce49d551558a324552845c73f211554ee73b8e8b0592351a965c6a70d863a349814c9199224b2a6afd53b1abe35bc1638d66aa7754ec16982cd1e0954ee78b82c91ea54076352901c95df16a42d78aeeaa570054a955539a0361afaa9bc6470d8954d60de845f065554c6416881caa5b16e436a55258f5e5476420891eaa274aec74686c49f9b1e247e6551188ce4912a87c75b1d41543613f841705b5426e185909b22cd542e35195018c5e1b02a7dc457048953d60389330a9e7119450d54cb85320a6c00486e7221d52fe35594caa5031a4ca5f44b180b212c2214c02d25010da62148368a9e3059ca8853258e364d5a957c457264904fe09f92aea76f1e749db54ef805a39f28f2c2d123c94d8634f9360a6b311f49ac52a78d2e4a9a977c6b525dd4bee35692faa4c31aa4930527588aa49d294fc461253d53ae48d9170a9d31a247afc6a51ebe1b02a72c60f2991366e3238d9aa9c7191c58754e188b2091aa6fc6370c4e29aa52dca6b14b651dc4fb519184ee4642a6dd44317653c1e0ce8f06a4cb499448c54d98d4e1b0448c8fcf25754036090900ca9af01d485654d18d6a166a9eec12127b9533627b865a99cf1ad430d46798cf2339aa64c0770981531e00980090215530634f92e907822082a5cc4e9157952de31d8a8086330c643bd54b38dce130280ed01d0d8552c6925930f057d52ae00d800d021d52762a38da0a92b05f40d554938d3e20827d2d31b17892ab698d8aac8c87190c3238a8895934c6c5644d638472358a7cad3cb049d3e1e7c38f9509963e926becf871aee13246be4f8789ae138c7c34f078ba23c1aa47c1db2969521e34f93a8a9071c6c38f83c4a8fb1a9436154798d124c6aa39c5a50b5618ec5aa546f8fba2e8a54dd31b1535516698e8820a0bf4efc1a04a1b8d4a417a508ca1b13c651dc50854518d3615b21c4c389071651f290ad2151021513e34e856ca857119c97e540d954e2a449a28ab0a58b03845b040fb81f60092783c3891e0d128e02184a285730ae473b52bf9c4617647574f51801600240a44f039daa3a441678e9e9df721d49a24d2f900a3692694cd2f1a5236840a68d4c9a53053c0a88d289b2701b402080b89abb21fc12d4d2f9bf6364c0a98d2e86571a9c195825a9ab7038c06f8b6a9ab3357477d8d5b05960b5c6ac4efb9aba0b641678d589ab7356c1688efa9abb357478182c705a63562781cf51059235b26aecf151e060b346ae52b58c8e190c59352359d923a744008ecea417130437985d2a29f06740d2915aa25f01bc03894b4a0d321fc12e500d88c64bf27a5c7391131366e3178b3899cf19fc2cd4c91802a00240d8494f8b42500a460c6ff0dda1f4a3fec7fd24fd219623890688c2b03a43c2861486a739dc8fe8ea084a74034063835304a63044572906325062f8c639837918a21e6c1be875b18660d3e95d8785061b53cc4ad4253a01a031c129830d06fa0dcc5768385158610242308adb0f360a949058af90d6a0d3c6738ab4869f11b41a7430d84a60d4c806830d20c64a0c1bc894f10ca23043568d9b246a32426cdcc59185a318c3c292e9225e4042648d14f187631fc13f84550f0a513a460cbcd17b22fac5fa827f08aa3d2c1858785192121965df8c1717fe302411886ad070a4f9c6cd430d84a6031c576900d018e2b0c204838104d22ad4356875b0f9a4922129c253247e0d4a129c46906a60c348fd83790d3e4d8c12992ea861b11a4186840708f50c36063900d070209a455a8467159e115411b869f26c64bac3e2877d061a4b144ab924515f10d4e80692b520c60d4c4328c1117c631ac23388c09e971e6c95f48c186fa0de46198c510f360a9418588c099cf1ab491a4865a01a4ad4831835306fa0de44a791f928a2339c5d28b871726530422a886499cf403495a906306a60df41bc894f28a23d2c5ec8c59185a1ab4204827f19cd3d2e22b900d256a418c1a9837d06f2253ca2891f90f3650ac356940d1e9630ec91ac409246951468fc8bff1812305c1c293e712ae162aa15cbcd10ca2faa49ecc091162305a1a9d2b506a62e748318be30d5a119c1be83791866314449e91fb258e2d3a49ec79b12794b1e22c945a86a747ec1a94d9b92ae459a648d2c706490d4e1a9900d192119de33b8d9b00050d4ea158352a89f0c943fec7fd11453d2e13f879b0eb63d2c7b88f46a56b4034a274f4f8f0a03a41934ce7a81a1f743ad8f1d1e9e49247a387c5256a339aa27c0c715862b94a278373282e2b3aa27c0c715b61e6c561875b1dd23bcc7b8d06d0e823dc29d1c7cd2745511e31a81bf2776423a6f6c4611bd9418e35c846d20c5)) (q (ReplayFast.packedGroup 6 0x1d543be80ff2b424ba435086b523e61eac6bf882325761f544ff85f10b5e3b1a3d5c95b1082424c3d5896ea127119c344909294b709a46be81370ed21bd43768487091627dc352846725762574443825b036a339c5358a5b211e26ac972842711821d8c3b652378df61bd43d082691afa04dc3b487950912121491b957513ee275423392bb0d1a1a6c81989570b3a372443a856f2b560354a708a28aaeb1bd43768487090a16cc28f851d2aea541e244848526a24e3e3c89450a6a3122424295190d3615ba91bc6fb0dea1e841348d7d026e1e5453192372afe4a5e77d86fb0dea1e84134879514c61a9481986c3086a119c48d896f13764e3c4fd52379afa04dc3b489f714ce119c2d19032a12740cc9a88f5e83131a740c44f799ef2147a834c0e11b5d3de637a86ed090e121428e80b30ec93bee2d19596995f1a346574e41ab12121c2428eaf1d7a13247644e3d8df6007c229837d063538ee3438a63046e3fca528ca51142609fc5134e1d93fe291c353846320d21afa6e4c5af0b522622577c5a315dd3716479891e8667130c1994dbf9df6246a529c9ab13aa294c3238cae9b2f09fc4e192af134128de4e392af146d32be35f901b255d21fe43f86be94f708dc34e8ff294ef107c23d4a638d1a1a2c4ec4a5788c6424a527ca0f13ca51544b94a339fce2302511c6470c5e26c2503c6b92b41278634889b58f9a3fc24ccc01f268d0cd620e92470bc90cce32e8768831303fc2b74137826e27840c48a7b2af20ccc3ed92e514ae23046e24333826e2784ad086b9136a062453d8495140d062609b89e10d6a568209bc13708f20cd209bc333149e04dc52b86fb0dea1bb43d0879b03120dec5118765082e1d6c7bc41898666293c37686f50df61e6c23287a1026e295c22b823f045e004451982a10616298c1bf89992a32037c6e48dbf03120e5432f909a94c71bb437a8a230eca09fc91b433386660cd609b8252866704dc1bb8a571446105c3768011053e1bd43b2875b08f20dcc78a827f146504de09b8a2306fe4a5a09bc2c5047e008c00892972a0e06ac199841f14c60de452782a50dea006488781371c390ccea8389b508360b1409b86f500320ccc531910f1c760a941bc8a4e866704dc65784851c7a1bb400886ff070e11a4ace91eb07861ca419983352b56365c720854714ed541e16286f5003210b41bc82bf2aee0e1c23494b5145e0df4a835577858a006437a8379057e293c21686ff14c60a943f484110fba3d5294bc3932aed28be16286f50dda00640088379057e0df43b2829d1ab104de09b8a2f252d56560c3824ea52f56544f04f99899635426e2c7cd1de929be1c2840d1b8904de09b8a2f2b4d04de94b8a77145e278437a86fb2b4618940c3819914ae10b41bc8a4f0f421e6c537864f015e04dc53d822322ce17243ed81b524cd29be37686f5090a29bc3b1848f0eb23e6294bca2f13c208bc0c395ab14661164ad495ab1466004421683792b4a293c232830b2b5e1df440983cb078e09f41c19296ab5f122424295ada8a205ac80a55ab891212143c8810120295696216837f2586111c1be8728ab47061cad18a5703324ba44f055a38ed229bc37a86ed090e121497295a52b4e10bcad155a7ab4e2782ad4c19914ad56964f0876914de061cad295a7833255daad2c0af0459568e05787650a45568611b869f1fe5567e7c985471bbd56761c3841f078d566e1c3841f08d20feaaccc5a314cd565e2d7898eab2b06444da559388ca3d7aac5cce51fe554ee6ab82c91d2d36660a580df2a323662a38d4712a7548be2d286c2a397246c35e45fda87617f27c4ce8d0d793e1e34a85b50da935fe95d896e9afb20b49174d7788da472a3b4c63d0ed135d634c86d68ed31da46ba83031aee3b526bcc671049d35de6bb84c9090a3ac26bbc4871d7d1da62438ebf09861bd43768769090a3b542648eb09aeb12142438d752b163e1c26a84eb09c23e226bac6ed0dea130c6ba8485090e35f43b18d849aeb1bb437a84c3090e35d42638d7e9aeb121424384c30dea1bb46ba8d7709a61d8c6bc4e31890e122c7185591938603845154d7f89be1d8c6bf522f8d2e48baac7ceb11d7e132c6a7557f8dda1bd424384852afd563635886848c131824abc4fe19fc24172ac5c4c32b09562624384852b123ab42678eb2ab13131426d8ec0ab0f064471255858dea1bb43b1548f8846523a996c75d011a1ec40ac8795022e4cb2ac1c6a10d855606138827310a104de3568137140d55fe2dd851f2aea147209bc5bb026d55f62d9898eaaf718e436255798dea1bfc3f34137890e122435c81370b2555de4cc80c514ad3ad62a28eb4aaeb02c43b253518c4e18ec2d789b1015e4d42ab9d16f259d55c628c876aa2ef0fa48bb554f8dce1bc43c9507b96ea06445914eb780d6452a729c14d012138ae029815109d20252387c0550e1d02b67ef906b015a0aaa710c059005a41ea387c02d03fa0b4c04b45f5818605348a045f38e1e553a2f8c5f11ca617d476145f18be617c472d45db8bb638842eb8e2a8bb7176c2ec8eb6aadf1fe475448d5898a2354a69556d8a261c7448a556b8eb61d6460e55318d2e54c2ab4c50f23393d3611080ba9b2701a47a645018a02364aab3c3630b25559602f915eaa9f00d4aa74d09879a17b468455638e6212ba891c0590056) (q (ReplayFast.packedGroup 6 0x8c008801f06f24644058816d0dda0a742ce8db9026e1bd43b281131416283c35292310efa1e140d98a188227008c37f8d59197e109c21683911c7902c62a380b1022602bc24284870dea1bb46678520822702c42a3811301fe1bec37a86ed090e1bfc24293510d3a093c7bc821d0a4226243b240b18a8e044c6dc81370162268409c897926a229ec2d786a10ce254dc48c8fcf22ce0ddc51241399b7204dc05881132506270c34689a10a8e03fc2438489293645bc2ca8a2d13ce045c318942a8163044c6dc813701fe121c244848513b20354058818926a2266c346845929c221e4a2888a90efa49fc4d181390b290626058811313b203542a38db9026e06244b385af01fe121c244949b0b2a288c08b89248163044c2a38db9026e03fc2438489016216bc3048189293645bc4c8849512dd182608989d90a8e4d4406a80ff090e121450b86090a3d285e2448db9026e03fc2438625293645bc2ca8117142e1a344ee84951375285e50b94e1285626ea50bc87529d502c6089854701fe1bec37a86ed090e1bfc058867113130ddcab985948163052c08989d90a8e130c29d80ff0dda121c00884851d5e3af47668737131239f414e82c5016245646a64989a23e234c835911702be37ea2a3c11313b2285c514854713124d4453d8db9026e372476386b529bd262606a8db9026e1224242928313aa1a3422c824710f25144454877d24fe0de45204547942e28a408989d901aa14ec6dc81370c4a28acac28a6726a226246e485471b7204dc07f8487090a35347578ebd1d9a3b240178c8911a64e7c4924a6781aa36e409b928313aa1a3422c824710ea246c6dc9171026d28ae07f84870db9285eac28e4093b31224242856f195215c2304c15d0b29151e00c9506822736e409b81130a8e16a4acc45478a8e3b2c37d86ed0f25151e30481131c82151a304c1132b09151e514878514cd044e37684870022121450b89d90a42044c73e82f70539044e37d86ed0f26285c0898487090a27642908a1701fe004400f86091bba3e3c7d98f6d14561e6c2a38a251bb6165409c810e9edb004400f83211ede376a6eec609090e12144ec85210df61bb43c98a1701fe004400f8fb108f23db416a8f9106423dbc6ee4f9181fe12147c88011003e28ac50585470162043c6ee4fb18f4618227b7c167021d182624286fb0dda1e4c50b89d91f62121c66c851d1f723edc40a8ff308f23dbc3fd86091dd93ee640084791edd27664ec8485090e147c37686f506061d92089c011090a007c9758fb90226567ca808dde93b3549431286ed0dea1d94008801f021e1bec3768793142e36e409b848520220ddcabc89d90b0628aa4ecd57f13b25626352930aaaff12142c15579931e25e44be86a50f0a48c2a92c6f50dda333aa89d59112f1285e24380ff0dba55e4a9284892936544c6dc8a16aaf3121c07f8595022e12242c886b92a2618946dc813714c650ac2d189faaacf27ec4dd934513cd54966dc8efb026d544e6dc81371df603fc2438595090a058c28f5507a26e093aa80c321145536e607f8487091235f46dc86cb0da216426dcc0ff1afa121c2448db92a0138f623a83791c7936e63668db8aa031ac4ac549b18d2e430a4d3c4870916269c4d886b703ca188aa4ec6a51045513e31c8f5ea127150429f8da6831312242428188999f0dfc3b24ca98df61bb4519c69b0f251eae3c289d88ce31bd43768487003200442428a328b073abca4e8eca81ff1bd437d87a10b06121c2448ccf01fe19c437a86fb0f42160c84987ab0c4a1e546548136a74354943624ca98b5e052c35295072a261214244869d0ade0354a27877d2a0232a44f38935114a403c94bc43d086a0ca2654c489090a513c3be87ae81ff19c437a86fb0f42160c3d587952126189437a86ed090e121494b80ff12de4aec356895d11ea27fc09b86b10d2a19443b1898919523fca4ffc6890d8103fe84984870912121409c907f0b2615bc35a86b101fe04dc31289ff08ce53a294bd0930c4a121c2448485252e04e483f85930ade1ad435880ff026e27fc23393a11ebe1a344cd49ff937627fc3318e8d22054e8623384951ebe1a344ee5297891212144b7896728a21e449a895a10d6a12544c84ccf8d62559a52fc7dd14bd32b615688e294671d949d046718df61bd4abc8670942f1bec37680fd0f26208451986568ce31bd437d87a1142e19c43588137003e4a5c1b99346942f1bd437d87a10b06121c24495668b071bd437d87a10f561bb42438019002212142c18ccf0da216e436685b51fe61d8c40f8cad01320dc450b532d9a32516c4b34d7f83224a02667c6f50df61e8409b957f0b061eac3ca8ccf2b424a5a667c59d0b6635fa50bcccf142d35fe13481370c4a1b1448c891f1f9e21844208d7f2b1209a4243848925f64cb41bb89e4ab13121c24492fb13ed55fe37d86f52af30de43d0461588b21852abbc75b1bc955d6243848925f6279a7bcc487090a3de2a80c489090a1a74084856ea46f10d4a2d5093890e122435c81470b25296e7fc825c8f571e5437d86f50f4248dc52d82691afa04dc3d586a52126257444388f526ba35f409b86a5090e122c4fd846704b606d46738a730d125402849cd7d026e122c352882325761f54862866313fd1eae6be8137090e1224242869d0b66147c28e944f0ade) (ReplayFast.packedGroup 6 0x1a2c07f801f01621a9436189191f9e459c1b9897c83a74feca24418981fe08e434d953281ff00444b780b11b7204dc244848503121a243c894510b3a03fa0c4c01112de36e409b8011131e1a2c77d80b101ff0dcc4be84632a89008e48c86c4803f36e409b80ff090e16748b78efa80331a344b540118022281c008801901fe02c41b986fb0dea1bb424386ff259e52947f388c128b9006600880b11b7204dc244848500461a1c345818900321ad400f81090f2215d200fc9fb135e12545394019816203fc24380190912007c2cd8373029106266dc8137016221ec35c8e3a8047004450380b106e636e409b80ff0df61bd4376848709121bfc967859b0b2a1a8435a859d0916288c8b889191fa63f3c011818902421254523418984b23872011d16713d500460088db90d1204da008cdb9026e18e46dc81370022008c05894f306e61da2008cdb9026e008c00880ff090e122411c86b90b3616440a3859d1fe61a1c34d86390d8a246c43a94f31436271c52184352659008e37a86fb03121bfc37681d3259e1f5400880ff090e008c00c8489091626142cd86b514be07ac4b3c4691311122e4ce94551345074e008848b0fba074a245cdb9026e06244b387d508da08e432389851322297c35b8ff30d0e1a6c2458efb0d8a266e48c89999f9e1db24c8c41f209526166dc81370b5e54dc48c891b1f9e21d451b876d8d4a459a0e9c7d50fb6269a0c4c37301610046058837303a6264437a8019057e062437687650faa293c3b68a5f002211e49b44011949e1bd43768019057e1d943ea8011294602e43278e308edb11a4213840107fa464ca518217089e26143b641898faa4d7c0c48a5e93230dec05849798b5e25ae232954483a7074c058837312cf02c401180190022007c1bd919083a7074c4b386f50dfe4d7c3f3496781620dcc0e986f50df61bfc37692cf01fe121c24494d10fcd1da66dc8137138e27ac2d7868d2595074e05886f50dda0dec1b9876503a6283c3ad8ee683a71bd437680b106e603fc37d86ff03a64b3c304ce951de20d2470041d39b7204dc37a86ed01620dec3b285af26be0624773875b03a5122e51e863926350cce352922e8273191c98d41139f12498a058c769066618244b58139066636e409b80b10b3a044c3b4848b12ce246c43a89191f9e18243529167132225e44e480110dda0a844b5801906ee02d44e080891b2e350a4bccdb9026e02c42ce81130ed20ccc245860912ce18ec48d887512323f3c352916713221da40118113002206ac6dc81372636273c20f838706ee1ca2304cdb9026e02c42ce81130ed20ccc245868d12ce246c43a8609258e25e2304cdb9026e02c42ce81130ed20ccc245868d12ce246c43a89191fa64bdc30486b50d7228b44b989e68c1336e409b868d016216744b3891b10ea4bdc48c860901fe121c2449575028e166a4b3cdb9026e02c42ce947c891703fc24384891342266c4b3868d25ee252443a81171236560c2cd4333816216dc8318db9026e1da4344811301621674199957b1232246c7e98fcf10ea1a944cc848b2ace119c981825b0faa06d44c485bb14a5262620f8f488917122c230846713e1122e00c802303d21bd437f87e90d4a121c2458989104d26666dc81370d4a044c37a84870046006437f848b08b611a441387e903d2262652f86b50c451da6058876902d640423b4c69f133256843508db9022602c42ce813713121ae435a865529be1da436289ab13ee29ac48c8467037e46d24c4c5b30161261637686ff08d247aa4b9c467211d1fc6a1782c905ae3d923d5d53b1d1105fe0bf8452827336e409b868d0296044c058859d09121214a8c899b14c654dc80a891f0efa21043d987590271151ea03891a8227044c00886ed13120a74058935f08da16746dc81370dea1bfc35c8fe50fe200640118011003e09a48c88a5f03a63a1c74a82c705923aa49ea8d5483a7287450992652449062621381d30801044e4c48113016216746dc81370dea1bb43b289bb2a32151c23589d508f60624505897313821a9406f930b1a5e36720c4c137130a16742a395190dea1bb43b28011053a00642448485217e02e428b89dd0312270c3b6875b10261eac77049dd80221bb414e8cc705723a8474f94252add062609b868d217e145c2ce9519091212143b68813202a27944ee86a5260a06224f2d5192a261d6c6d249dd9b32037ca0d49858dea1bb43b28011053a167400c86ff221e1fa44ee90bf057202e428b89e508223d745138985058e36624f2c411139d27764f289c114261a344ecc7dd259527564c48427085a11e437a86ff0fd20044376829d1d123be43ee8a50931326244ddc1130162004400f90110d3e4b940878565118220824c8c97d144a4bdc4e349898226007c37d8377063602c42ce8db9026e1bd437f8547047211b49af84530fce1a941c1899113111eae80a87aa932326ec4c889c693771a34304499181fe1194aa2879b0d1a3bc43ed89dc931325e44b5897d045e1164338c4652135151e33886890a8e25bc231897c8ce31a242a3954512f9151e2a386098d4a1b0c48c891b1f9e21d498691671449151e4e39455137506264bc896b268a55f209cc5b313a9044e1bf80b10b3a36e409b8489090a05b41bc816b022611e45178a0b141e1a94918877d0f0a405450c41138032)))) (q (q (ReplayFast.packedGroup 6 0x7613b8275003a3a5c74482c708ea3aaa00ec01706f21bf437b87a11de61e6c1bf8a0c802f005c1eb810d12da258c4ca868908ce0d8400e8795289d007613a90011982005c007801d1fb21e6c4bd8373021625d41bb8c9b0642000c4b843618dfa1bdc380846b08d20d844bd89830fd23b6a4bfc79b1de5258e41680170dee09e4380827b1316258c96489830fd21f74693845308d625fc4bd498b802e20b4086896d04f209ec9b58ce5256e260a4bfc3430dfa1bdc3cd945687af005c37e86f70e0239b4504846b130625ec3d0879b07ae265441687e924310f5e00b810d12da39b4356846b12f628244c1876d12ba221c1eb905312c50f5e00b8e6d08d625ec3b6895d11ea255c086896d0d5a08c4504898308b64b944bf838527ce25d443d935d131505967fd8e9480431a9c6ae85af1089005e01080171cda05942d784772022052c37e86ef133e48fc9cd879282cb052c23b8a62802f005c1b983770296003c00e810b08d6400437b86ef04ee09d46608c9b137e1d946754017821a008400b8a4b28aa280a00bc10d0042052c37e86f7002e116c23487a102ca0f5c76689b70b3a41ea1ebc10d002e11a40b2814b26e2048423b8e0282cb27a44e28a3b0d1a16bc4ec4017821a052c9b886fd0dee09dc13d9001002e1e842d78cdb02ca41e44f4868d25961f541eb847907f905966618ca10692336a00bd001029604349b8800f002e059433b847b19fa321c17f8cb526fe278a4cfd2eb02c91fb622b8d188dc7192c37143d78fba1e6c51d4021905a0084736869702961bf437b801d021a11ac91f93710f424a749a34021905a1a5c35886d7133e193470e86f700421c04508821704423de43f6827707ae272c8348a5c94231bdc35886970db216e436b899f0c9a3874377876304ee09d46a2810d142a4b24508499f8d621a5c36c85b91c3a267c50ac6fd0dde4a941bd8792933f09d413b814b001e005c05b86f70dde1d8c6a28a15133e1d640458d50821b08e47d940218296003c00e810b021a1e44377800f002e008438086b10a5e3e1c2da9451225a192c27b85d314be157283dc68d2a893b3600b801d029209dc4f4896d140616bc6fd8e8f06923b32775cd5d02423fe2771ceeb1d9a1ea477150798f362712186c30d257540d630085d29fe711e474b4fd984f209ec66d84529f9b172419a43d787ae3be2738c6a720a5391e6c38e7103ee391a7dcc0df04813ede31d89fe9f6711b48004fb18c76561a73ac6951c3907ae13b8017004209ec0f590a903dd27064e0958e9a8b39d46a28e9305923a027cac5bf0da50596007801d0216347c0b24f918d6216e43694f8f8f363a927bcc6f704ee1c043f384009cdb08dc8004a09846e282271fc14d1aad385e0d88222941311a480049bf9412037c4df4d6b870a4cda69fc7dd15d934d669a8d3f1cda080470b4d359ad634d40fe8e3e9ad707e40fb8d6a9edf03145794f6d802600240864ce98d6a12d4674417f88da1acca57954322d208e4952882d08f644540bf466d8a9619b42f14f5d862e3f327a6c5b722e93bee0df8631065539e63ca85949c8350a42ca81b50f2a4fba71ec7cd24c138ee31c89fe9c6b218c0ac4e318c621b0270ec6b10b6a1b626cbc6992052365c1274ddd8d4627fa6e4c6a3123627fa6dcc7cd0bc9366631891029b2f550c52891689abb1a9c9ee4d4388da4ed2697c4b519cd333e31385c90d7e45ac2f24cc78b4a1aac3458cbf8d8632a648c8ca39f9e544253dd3bb04b50cd63488199066929ce26e899c94d700b4164805727020aaa533c7430f821c0a531c0c71329297e9bc89f294a702a4051802494a303240228010949f13848bd4a478ee21d2c3814a4380a600a47294a419da238040a88d54947b1ab42338fd31f9e4dcc41481170f2a4a7251bc6950b861b62517c6a71aba1afa3f7c74d06be45dc15e416182c21fba516c0491916129c3938820802300447ec4a2b80223e52514c01128b1289e008914e944b00449e541dd802207720e8c01103a1288e008918e943b0044a5e4a1980224a3a50bc01129cd284e0089388941f0044a534a0b80225052503c01122b5050e0088142897f004425f413b802204ea053c011014d27ee00893c093ef004484249f180224d824f5c0112639279e00891d68623004418841ad802206b2381c0110e050096008802493cb1374a6949dd8e66015c169802d13ba0aac4f28413012d27963868e351095277602b870d05a600b444a889b207e21341468419012d275619e9554939f138c81a498980ae47944c449c982a241da4e3c04b1cf1270e17091c28a030bdc28049c19382352c2638d489383138426a8eac937701ac175914c935f06ec1ff82ba935700b402a8096934f05e4107803f1a1d268e16c84b093431ccc44c4931840e24c2179c06b05e645324cec36b20f255424c7c4c71a01262602b9374930b1b4432e497d85de3d324b7c7cd051923063a187e68ed30bfc372416982d2525a37fc75329c91bee37387e68487064412146f5897645ca376c44d078515d6061914081f709fc19340f1802203c407d40f9802203e48c6448b832641ea244cc8b27622082243c00d218d12163c28b8684b309b438b803b24d906261c39252826f23f447840ff8b5e1b12058c5a91f12459a00fc2d319450046058837d1b7204dc0088189131e) (q (ReplayFast.packedGroup 6 0xb2c151805709ae13a47618ed1006e01242bf8dad134e222c7ef89150551269e252828b134d00de60c8eed006e0c84495cdbd1b5900de0158ee7059638b401b82a30106222c7ef82a90afe24562c0860891b71ea476848978f4e3b4236fc2e9227115a646d9122894b3b740158a3b1dcd09868468e9481231ffc77a407789d21604768402b894a1c7471680770a1e15a40158d551dfa468a015ce2d094a01dc2b48ed11c0200ac04891bd1e71024638e8f30805705440158053058a0c0417c82ed1d523a1c74a8261073a02444258061207e396c14690cb0dbe3b0c3b3c4d1139115a62878e0112564df46d68ea9006226546aa82610ad20b1417c82ed1d0e0e745044569925636b438e90030ece44343a38ef11d863a54166889680ef1294700871d1c5a3b7403b8d551dfa010c2898303122a3b0c778847f00be1cdc0b7892b1a1605b46d68e95017200c4061826f00d2396c2f881731c7105be77e871d0a26468a03bcedd094a3804716807d00a600ac101807714060b1418082f905da3aa41168e87073a28247688a4109ce024c4b0884b1d8640fc27c828d15121c442b4816e94133a547008053125636b4729884b109240fc7ef8289051a0a2c18e86df1dda0aa49a586089407380438e8a031256142c3b3910d1b5a3bc476184d51e45280e700807d1da229042738961221a3b0a4b0c05301262124835908d1e423a548768ef080ef38b476e820300561294700805300fa00244b08e5b00ee01d47618e9509aa1cfc5018a0914824242504c71d1256142c3b38dad1e463bc2501c4d50056014c162830105f245744e48ea91d0e212c768903f1256329c86d8dad06423bb24b0ce2d1dba080c01584a51c02014c03e81b5044a2584162830105da3aa474a8061148602446d6892b1481258603e8edd0b0a3a1c44c8e9500f60b243a284f9164e400c2738ed091333804029807d0e8e01e48018ec30be2290426a913e8b0b01f476e8e012a7a36b40a687b500f6187c2f88747151a400c0b744a59c5a1294004806700e601c46aa8ec31d2a00ac4b08e8705f23bfc6d495691dba282426a889920ea422a252c4a51d0e1614ab48edc8b0b33842528e870f6a3b0c8bc8e95009e38b42c28d550056135417c8eff1b523cec44ccce126663aa423a939c8f6b13e48ce45858a264672252ce2d094a447474a44a59312355416485851d8613e4837858f0b0217b47788ed10e721e947768cab06023aa4252889909ce325472d458593123554164803704da1c74670847f0e7e07bc768892b0a1636b42c38ef1140633ac26a8edd26fa3aa46828eed0e220c84145876f14d6222c49383d50f6a396c2c2857b093e42048214d058a1615846fa4ceb859243ca501c20104063aa49be8edc83df1cfc4c48d55059207bc26891dc92c326246aa82c9005a1c74004806f00e6396c761936723be3b720f7c8391dce26246aa82c903de0c047548961098613442738ec31dba41bc2c790f90c1e17b47788e2d1e96396a4b0c8391dce07bc1808ea91312355401680570592098404b8849220a16364b08ec2894b26246aa802d0592015c1308097109640fc82e8ef5109241ac7ef871d19c217b48458ec309f245942c7858d1c5a3bc41ce8739093e0a3478887111cb63bb4309856684c3081c1008edd21f238b20f7c8391dce26246aa82c9005a1c7467584a509f2143c7618edd26ce396c6828e2d009a05e40f785ed234e47d41e681f5205a098425393b5035507be41c8ee713123554164802d094a13e4761850f1dba4d9c72d8ceb1a0a38b40bc805719c234244249551012e36b40fa8a03215a07bc23890009a1320e477389891aaa129427c8ec319d62582682c8391dce26246aa82c91dba015caac44a590723b9c4c48d55059233ac38e8abd02a612946d64ceb8e3a13442738ec31e623b724c4c06702c60c0c6e14839931236b4064815f10721ea47764989822e337c6758d5509d2054c3d3898899d7019c0b18ceb0a22292a67ec4791df133ae02180b919bb0bfc75488051dba336e86b8cc390023bd2660cca11de132d62c78e008ad315a47764ca18afe3b4264dc57f1de1269e6798eec85571cfc03289a7112a23741558d09211532563078edc964b0b646aa4a67a3363bc475482d51d0e3454aa94a63900a3b7252ec06b00823caa525cedd1477201450acef908f23aa2508c99d003e36b4506ca511c59282603780730be1280e10181ff1c5a294472d49fb8d2206642f246558d0a460c364865493d3010459249e38e824e1244bc3491e5e225c8f649e18ebe023431e8d8493b31674a1849cb8f2a1bba121c691048527160cc89e0937f08e4a2049b785b25582227cdb7089d09ee13d8a66933f00fc6c9499188d22642179c51b05e50bbe1778eb6932b0c0cab8498b899e55924c1c44913f525eea5793bc8883117491d443b887611024bac2391ac925c622393ac92db00e49ac444f8e9a52c21c4c44f0711258e00795208def10dc72744bf8dee12fa380c2d319291bf622f8d048ddf14bc2db933c87af32a49124361a7364baa13cc38d039a42ba086c1b5070a383200ecef30692380a00bc01d08ee1bdc00e86ef002e0b143b2827704f209ec13a845308f2337466b4017802e1bf437b827904f60434229837906fe1e84506879b19b5043623b801d84f209ec00e8ce508a5) (ReplayFast.packedGroup 6 0x355428681ef1da108d60008d55006e14340088211046a398c74a4235802200046aa80370a223b742f88e5b0372238c44e808100ee3a1c2618ec300560b2c70591a70ffe3aa41e68ef504360efc219421180ee3a1c0008d55006e143476888391d2a07be8cd80ac837302040008d55006e143476885111dba130c0088ec30e6200ac676898b1cb638040b1899e8103000466e8d5480ef00dc0008d55005601dc77a8d0d263e0f048dc887b016602fa03bc0370002355428884a4802300046aa8efd09f600dc773400180023b9c03b8e8700221ed476140118056000477380771d0e44ac7548ce1009a06e472d8f2d1d2a0b3402b826f21f23b741038275030e337c23f84d503de380452880111b5a03040148081106a24c48fa884b109217bc4298fdf21f60f4c1e78235233a46b4285853b1da2054c07580ed08b20c2c22241ef80ee3a1c0008ee719c200ac02681b91cb63cb474a873f21f23b7426a912b1d520b3449c8ef10e820be4a9e90031b5a3b440148766837300ac0008ee721f23b7403b8e8722563aa4103807d19c206d411581b91d8624b474a89c705ce01c42c241b98056000477390f900ee3a1c8958edd1d5213e48b2809190063bd203bc02b00023b9c38e804d00ee45447614077805a00ac0008ee721f23b7403e84d500ee0b1416482d31d2a3aa488e87471bd638048018e5b148207fc44c896080ef00ac0008ee721f23b7426a8059095200b403b8e5b0be207fcaae407781223a5401580011dce43e476e84d5005a01f46f580751d52081c03b8ef522ca142c88e8e0114822582048c02b00023b9c38e804d01223b44285912c812300b401580011dce43e476e93670e7e396c3b38e0100de07ba03bc715005a10a41cf82d32399000601580370002343477a80770a12129203bc0011da20a2c8d68e868003084474a80771d8600dc261807d005612641338ed105163a1c04881b900e201d47548e011482396c4c5907500010a2e1088e9500ee3b0c39882d7005a1d9c70080710121099e01b84c3005614242b185611dba36b4776828b1d0e0b5c92e81f503fe099c72d428b8abe158c01b85090932084474a807d0056013404881b9002a01d411590210355084667e821084cf01342b1855f20420452108c2d1006e130c0158ea913ba3a1c13382111b5a0ce498f8cc284cf00ac4248fdf1c16200472d8ef502f2343498f887b26910846014805709865544999821080ef01e403b42119da2142476e41b985c61eda048c02b009a338404882d905ae3aa47958e86812301dc761873104ee00dc261802b19c20244778874d06be44e436f82e11d523a1c402802d1dba142476887671c0206e40a581531b5a294413382c3214106e6016932a812301dc761873100fa00dc26187550056013467081b91dba14944028ea905d23cac74380911b5a084472d81ff19da41d44d5421184ee00ac026817904220fac15d8343027617d4700409183723b7401585631a1a02420dcc9c9006d01de01b84f51da201dc056c7a71de101de03b86df1d5101de01b84f714c500de01591651dea200403b8ea9037200dc1748e94806f3aa401591651dea12940dc82ff1aaa015c39982a9006e00ac0268ce1043e414492c8eed11b60bbc2b185550abe05f40bc8dad0caa396c145925d1d8602b444542a9837200ac67082ff1aaa13ac26b84e91dba3b0c768821f05de41440be85550abe19520dcc02b19c206e46aa82a91d2a15a427584d709d23b747618ed1283a434c30085810afe344c828456985523a5413b80370056459477a804d0ad21c24828912d24b21b9c374865d0d2a1f345148c0c8e1300ac8b284a51de90aa601591651dea0aa42b4c21f09490aa601591651dea0aa4252c7ff1db90aa615481b91aaa00ac0268ce120a244b437384a509ae13a47618ed1232a1302252c02b009a496477690510372355402b8733006e338459388db05de158c2aa855f02fa36b432a828b1d86222c05681791cb50aa60dc8d55006e00ac026801505523b0c03982ef20a206ac7688a41250652e2177c04d20a206ac2b1855f20410aa600a80570e6600b401b802b22ca3bd438484d7164e0aa476882ef1c0201bc72d80ad1116476482442ef92723bc41778abd029a24aa177c14b02d638846d6831d06424d2c77642a98e6600b415441b984da00dc015804d05de3c048a5821b1d2a396c028806700da02f47008ec308fe1b940b38ed11b5a133c4c580c300662c9c46e81b921e100de01582c5094a3aa401b8e8705ae0b2c6aa82ef1d2900de39587b6805700ac7738cfd1d5215a401b84a585aa01da01bccfd1d5200ac7738cc30ad200dc7618cfd1d5212940158ee71c5a435c6aa919d09ae448c9c18e868ad300dc7618cfd1d5212940158ee71c5a130c2888d5505b201642b44037894a13dc01b8077a33a3a1a01bc4a519fa3aa40158ee7006e336c6aa403790d233f4754802b1dce01dc74a803713b901de67e8ea91c5a01f40158ee71186224442682d5094a13dc670919f283a434c72d86010e1e474403b814b148215fc2bc954b1a261712434ccfd1d5212940158ee71c5a338439887330e5a3b0c74a8ef109ee270c8cf90d323360d7c7438e5b0bda355481188c300aa07dc0b983cd10d127262848896934f3bb448ac8131df10aa641c87671c0100de261802b1dce))) (q (ReplayFast.packedGroup 6 0xe0204ac7190f4a3bb2031cedd001e3aa40088e9500c23a1c9be8ed10602000475c80a51dda1dac4f285030b1a234a030cedd001e3aa48958e2d05f61c7c0008eb926fa3b448368ef10f4a3bb401ccef90bbe00ae4098ef4801f004474a805700023ae401782cd001e00ac44d884d11c24ccc04b8edd03fa396c86580ba801f003c74380011d72130c2658ec30e8a4e12015c0111d2a0b3402b80011d7200bc01588d311b2213c99980971dba07f472d90cb0b1900ae0158ec3001e3a1c0088e95059a015c0008eb9005e01f401c8e01010215fc7688a41012a018c72d891300c2125c716853f05f23234776406380023ae40158ec3001e3a1c8658edd0bae3bd403180938bb238b2031c2f9237100e60158ec3001e3a1c0088e95059a000475c858f1de21ce47888e5b05f254f48658dad1dba17cc2ec8eed191a38b2015c00f1d0e09d40088e95059a015c0008eb9005e24348f690fb1cb60d0c1e6803911c6213c999802b012e025476e8e2d03ea052c025817900c6050c9f94063801e3a1c0088e95059a015c03e8a41010214544f1403980220982007c0111d2a0b3402b80011d7200bc38b8039003e38b4007884b1092407c81f906b197a0a3482e831d072a0e6c0318ed10126160405dd08d1d85024e77a871b063a000475c911f0a7641ac7ef80111d2a1c5c137847d19be380404080991dda0c7c3c0857f1d861cfc8f6908b124e0d1c2e488cd0f71020674a8ef10c123cf2031c0011d72447c29d80111d2a015c017899d13ca36b47768045227a27547788f351c01003e0088e9500ae000475c8039003e38b41668407005e01f4999870f012e025476e8e5b03ea05e48658ec300c63b445208a11001e07ac68785ed11ba422a031c0111d2a000475c87170a2a3a0c146905d07263bd498a91208073004474a82cd00ae000475c802f0986132c27084dd1d863b7476887452196160472d912107aa3bd482e888b1fbe0a9c2bf860880230bb4008402b8996448a008c0011d720044716802b1aaa00e4743911d1c02014c0408ea91e86007a01cc0390056355488e953d1c0205346d640398176018c0158d5500023ae40088e2d00721d1c88e8e0100a6024c425903f02de3aa407591e11d0d03ae1698c9281273d0c04940bb802238b40008eb90056355476884dd0176020475487011d0e018c01c911d2a7a38046d6805301861504049884b203e214c24b80eb0dc225b205dd11d148102060008eb9002238b42ef812e80c700ac6aa80111c5a08040fb8ea91bd6396a015c0011d720044716803919c20bf40358e8726620d0c0158dad223a380406189951da215040a7919b1de2018c07683211dda446c26185070aea3b0a031c85511ae1e941b58eed0986446a015c03d00c6000475c806b002238b42ec8edd0a3625f405d80111c5a1d1c113802b0a36250477a406380023ae403580111c5a381c10b80378bb23b72015c0010bbe3ae2008c74704ee338400885ed00563554179806b289a00fc8df8edd266211bc2f8817907e24fe4012402b83723b440008eb919c201f401784dd006e396c02a802b1d0e44ac4e391b91d5201c477a81fd14821c4c049884b203e125c29f85411dda32cc6d6402b806e396c0dc8ed1142a000475c84dd005e00ac38780631de900de0dc8ed10e8e09dc67081791bd601d49e68ea9138e0d0c0938e87006e3b0c8658edd040e02040008eb909ba00bc029815114e6025c6d68849008a215c8a48024806f338403a89c71d0e37ac7548747279a049c0bc80011d7206e476884dd005e01f413b84a900b229cc5088dad1482011401b80950a3e212c1098d0e83731d1c0008eb90ed6145476e85d7209a3bd2015c70f05a62232008c011005605be0008eb91e6605ba028c5d71de900ae0008eb9002244ac7438ed100564cc4794805100d63b0c6aa84cb095a237480f89e51dda1c649ab416f9dba175c097d3251de900ae768835f1de21e9401540379da2446c1af8eed0f4a3bc2008c76b002235547548ce1006e3b0c28184ff00f23ca476e89c7024e3a1c88e80011d72175c77a8d551da2290452780639096407c4f289a6806f130c0008eb9002235540178ea90e8e12a402c803729ea4cc49e682bd1c02396c98781fd00c6290489f40638a2a08ac30f8b45163604842dd8a8c806f447475480111aaa049c2618063006d049e67082d31d0e012c77f8da906b60ed47f540638022355402c84c31d52000475c85151dba12b4471884f0bae10a477a91b91d0d00de6aa805900023ae40178a4122760252008c27700d600fc9988343002244c40bc899f0986141c012814b025e3b0c0608e0100be44a4256401180d64cc43a3944d08de338417e8e871cb63c2c1ff8011098614642838ed11d86018c01b4081a23a380201bc0011d7212b446e901f29a600ae4888eec802300fc13b806b0e8e51341c68025089a4cc42378ce11cd6279c92d40018002355401b8ee70022442c74a4011805600dc77390f91dba00046aa851300223b0c15180650e7e02048988e5b0be22624ab6816f0c121b9410d84b31d52238c1ea82ac810300dc773800100ef0c0c6aa403780223b0c0008d55005600dc26180771d0e02040dc88df10b60844700805f046a01a4107899f1c0e052c6d680c3024e09548f9902d0bda0f340f78e950596469a0f7c0370002) (q (ReplayFast.packedGroup 6 0x1440078ee70022245477a87ff1dba141405d402b801e3b9c00887a71da23be428b8edd0ffe00aa009c011001e3b9c0098eed00c23bc402b8d550f4e3b4403bc5171495015e03b8e95058a003c7738ce105b20b5c75480571d0d01de00780771dcd01860078ee700c23a5403bc2d10596355468a8e8680c30b140078ee719c2018402b919b1d0e0b5c6aa40138022003c77380131d2a0b446aa8a4b0a2e236a009c011001e3b9c0098e8705ae3554525919b0a2e024a009c2c5001e3b9c00991390f463bc2030c00f1dce3aa45338b2480270b140078ee700023ae46708013001201c403580791c02355476182d91d52018419c832d1b5a1fbc03b85f280c30a6414e83af0dce1ba481b82bd063645da02bc725067633dc14d800b00120ebc4a690370de20c6c8bb82ba80ab003c773872d193500e681f80011d72003c773870b051a1f340154011801e3b9c0008eb9002235540178039203e322429d903f0e161d6c02a8ed10a821e9c4188dad1de23bb477c833d0ee2204c3c98ef50e4a1f341468e8680ab003c77380551d86338477c80571d2a434c2bf85791de21e8c77688131dea205c3ff806080af00446aa800f1dce000475c802f0eb6015476182a300ae025476e8641010102560088d5500ae0a8c0078ee700023ae40178ef90eb6015476186d10cba07d4040c5810afe025c841808080ab003c77380011d7200446aa802f0072407c644853b0e161cc402a8e9505a212c476e80eb012a3b42075c02f23c5025677c86d123ba171202ac00f1dce000475c80111aaa00bc01c901f191214ec04a8ea91346200476e8ef51df2204c776955f1da21b442f980550b8902560078ee7012a3bc444b80951de20ba40078ee700023ae40088d55005e00e480f8c890a7640fc07580ed1b5a049caa78f45238238048088e5b0bea3c8c1a181f7057e38b400a800908f211d4aa44127801e3b9c0008eb9063a0cec74382d7197903b6174816b067a1714aa7951b221e107c95340eb801e554c773409585d200446aa8059001e3b9c0008eb9005e00e480f8c890a7640fc670874d1b6e1b7c1af82bd1c02004c00483e507d2457c471884f012a3b440758eed0be636b40b590e9021d03ae0008eb9005e003c773870b19c21dc467b8ea71d0e3bd416b896e812b000475c802f001e3b9c2a088311c5636b477682d7000a3a1a02ac16b1b5900e60078ee70eb6003c7738a4b1096000475c80111aaa00bc77c803903ea025c02b805500b23a5472d86ff1d8502460078ee706860d7c2bb8e948073212c0078ee70eae024476180951de21e9c01c409580023ae40088d55005e003c773858f1c0238ac650409191ba000475c8011095e355201cc9851da100460078ee700223a548cd8ef10f463bb401c8edd0ffe024201cc0011d72003c77380111d2a466c77887a31dda0bac035914d007238b2049c8971de1018e1c68184806b53c41758f29027e0d6c1a19133079a1d4c8c38e0121a617b40358277001e3b9c4dd860f1c5a396c0b9805b006a3aa499781f9071a0724012886b008240fc4618e86806b53c46d680c300023ae401a847d19c229748758e87029609b441b401180223a1c0318d151dd9018e0088e870082003c77380011d721ea476882f70a0205b43728ec30172018c80f85f31b5a0ce4a8d94c71b820a62031c06511ba457a008c00f1dce004476180631dda1ea43d18cc080c70044761806d00c6024648a8ef480c7000475c800f1dce1ffc2ef88011dba38b475482ff229901868c18edc80a3000475c803b001e3b9c165870b11ba407c81f8c8901060a3429d831d0f0a0e4c3e68eed23aa3bd201bc6f90f2500460008eb90076003c77382cb0e16004417f8ea9006e2374471903f113a0a3420690fa806f003c773806522bd004603280011d72003c77380111da205b48af803b05962374471903f113a020c8f6831d06860e02008c0011d7200ec0078ee705961c2c8e78abd02ce058c6d68e0115e2439c4c5400f80023ae40088e95001e3554030805100c63a1c01b8e2d0122086c049914b017a1b9403681671da23b0c6d6908d21ce0daa049c0111d2a018c743800f1aaa00dc71680910436014403080011d7214642838ed11d86423446e88d5203e3bb488f836b0a7636b40b38e1a812300dc71680631d0e01440078d5500223a540008eb91d520b1c0498edd0122141c7618d010556396a048c0631d0e004474a8ea9058e00dc716805100c2003c6aa91310121024e0318e8700223a5475482c7001e355401b8e2d007e0144030851b219e024679b8e5a806f000475c803700c2003c6aa851b0ed501de47b8ef080c7003c6aa80631dba146c030876a80c701dc716912b00c501de00085d91d71018e754806123720242028c061001e35540008eb900a23b742638ec309b23b443a2816d22aa37cc38d803f0bb50186007807680a3130c0078d5500023ae40288ec3098a2654768405180023ae40078d5500da1d148a689411c5a177c77a400f80023ae40078ea900a2138426e8edd26fa3b42028c06100023ae4031871b00a1018e0008eb900c201440078ea900c60c0488486f30ec9018e030800101263ae2030c00f1d52004474a805700023ae40178edd00c23a1c164830126fa3b444ce8dad00c63bc479a8e0102be02547988ec3193e23541a18eed067a) (ReplayFast.packedGroup 6 0x1aa446444f5890611fc27a45278832202a286c9592605141621486a90d5a276c11a89fc89df1d644034445890611fc24086a90fb6241a1eec6a907b910a641684290d5e1a5c222859d0db112c62418481096110a6277842909fe1934312847d09064a6c4c689650d2206442f1890110fa4b1c4bb882d1a3d13be357850d0a7e13bc28289d689df13bc2ce86af0a4d14fe28684ef0b3a10a4357898d0d2a1422286c4ef0b3a1abc28685278d321422286c4ef07a616844e944ef888a13ba285c68f0a0f152c09b85e287d311f423f83e889df13fc31283d308fa11fc27788ff11d2141c28583e914c9142e21484ff0c4a0f4c23e847f25060fa44c3450789de23fc47484ff0c4a0f4c23e847f07d2274a277c4290d5e13bc4eb89690a0b20b451b44ef8d32093c0c384ff0c4a11f4283442989fe1934312847d0a0210a4285850d135a13bc47288fb0a0a1a5ca9889d7049e1f140c383468a1b10a4222450b885214041e98a65088b1a3c27f862508fa120c24092a52a621df43e28444885314040a583d30b5a10a453245058d2213fc312847d090614142f04509905a1b62283c3470a0b1f14a984501905a39d227fc6af09f113f63c480ec89f31a5c41686d687bb120c23f83dc89ef1f341a344f585ca46ca277c47d08fe022c27744b18d5a2322257c7eb00011296250849f001252ca24cc49f26ca1c9c40c449791d6178a223c04300da02da222c549026e1782214c5a10b4e261a1fac19b03a10fa63ac84ec866b1f3419a43e5890611fc1f243e7a73249121f2c7db248a1aa49cc43dd85ca24142fd43d5a48e516a1e9c5b9079f1a5c41690c2843320b434b846d2a861acc23d86d70432192c0bf436b8d5a119c1b5908e8737120c23f87e10bfd078e1cd811704ba488c44387d512ba078c2dc83c7896a441ca4d436b8c6a220c80c836a87771a547ca43af8d2a40aa1cdc4b51c810e56170901912b254421b5c48308fe06fc2fd435b8112105410643478bce19842f542fd8f8a204217dc6c510c64c6217ccf7f1b160b347b242f5870e0f1a179cc1f0f0a2ff2177c2ab20361fb2174d17d1bde35aa172c4810906219a171c5b521f90b86330865f0fb617e216ec78901d50b5e4ca8d4e812b1ec449b92ba80e701cc837409181220252164c19b01f1026e163809a8587011493981aa84171d6c044841b24861ec4105815905be0b74408880f0ede1e6402d871507b90ab642088a110c21d6c04493190836490c19082de85571a2c19942a985920b4c7aa42a79ede31ba14dc44720090a6635885b522d90a360328cad21190a2e2d7930684ef09dc0c98199160909de5cb8191169509d63b8952e82bb0574a54426f85ca27a200bc01714a1099e00b8a5284c3005c5234235802e365a07cc01701f103c600b80f0844f005c5154213802e28a2108c017144d081e00b8a2483bb005c0ee41d1802e07420f7c017144507ae00b8a1c8373005c50c41ad802e285a0c2c017142505be00b8a0e82db005c5054165802e25d20b1c017140d050e00b81428277005c09d412f802e27c2093c01713d503b600b81ac81d7005c3814025802e0092061c18f0177106470f40ad8616533a04bca33103902568498d9e81271a6c82d40918b06424c75a40819dd20b2c74b40798fe250bc78682d11e8d00d67e78fd30d5a00d412d40778fba0002030c7db000101560da90b480a3246494440399fa63f3ca8a8035a4aa4c0a015ce031c7e36ba009c69b104100461fa83f108a5003e02d80c3106d00060008eb9001e3b9c00884c30992136c27184df1d863b446aa8edd002600d428081648027003c77380011d7200442718d5509b63b442648ec300261404743401399fa3aa400884c300023ae40078ee709b63b442648ec300aa137c76e84e31aaa004c10b821d1cb638b4461888b1fbe3c4401a8e94802733f475480110986000475c800f1dce136c76884c91d8601542718d5500da137c76e803502da3a5489b80b71c5a0034461888b1fbe3c4472d860f0b0243d2008c0011d72003c773802b1aaa00e47688cfd1d520044425901f2abe3bb477c88131985004600780010056004401c85211da23554773801300a202b2009c00f0022000401580390a42149c6aa8cfd1d523ae477389b71cb6183c01780131da238ac70080972aa207d41008dad03d6283201cc02b1aaa004c00880011d72003c77385b9007221247ef906b2ac63b0c27e857f0b0212d476e8ef11c020f9c74a88050c7218ac75482e9184500e60158d55002600440078ee700023ae401c84fd0b0212d425b8edd1c02014c2ec91a91c5a07d40ff91991cb500e600885bb0b72000475c802b1aaa00bc009800f1dce3b0c29180590e6212c483b91a922be07d446e88e3203e40fc44e8c890cae1ad401c8e0122c236b40308795012201dc3c280831d0e0ce41c082f505c23aa474a841321e101de00885bb0b7216cc2ce802b1aaa3bb49d08127194a0314a5593c680c3003c7738ec30056355402c915f11ba40fc00885bb1de2166c3d18eed024e32949918558807300ac6aa80110b6640fc009800f1dce000475c8ef90b7600bc2c38ef10f463bb4093803910263a1c77a88171002177c9d48ea9077638b202bcd790aa501460298cb48057003c773802b1dda236c008800f00ee3b9a015cd151d0e00ac778919b1d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125e2408ae31542125c24fcaeb00ef1fac03b44978d5a4d34546846b06ee109c56084171fa2494c1c193a28903120424b8af925ae2a349b58aeb08de20b412b449789021a7c7f381810d12125a240c49f15f211ac416848108f5127e550868d093d125e2338496893f119c31c8497a6360cac50d847d15d5120e6df935c890310b420f8a8d26d62baa224c44924a511fe44089572606545423ec7d5036a259a222c64f0c3d0b9634d857283d71c9c24f412d83d61a94096868d0906120411786390e7507ae172812d08fa120c34881eb136606442228997018a295420e887711fa11fa222c12d05ca07ac4d981910d2211f4241844511f211fe32085e2888b0b942589063140907ae096869105ca08bc0f58a0526be29e4315844483d70b94096869103d621cc20e8a55018a265c1bc8a4d045e120c24086ad118e0f1e4ae92bc83d70b94096822f0962281429f935f14f1075625a852f0b665262096c2e5078e075450289df025a190431589b314f24ba4972847f030e066c52a85490f9a125c0f5447f878e0b94096863d14da18ac53c86411366075450284670d5a277c312901125d24b940c3819b14aa1f340f5849710f604142a08a31097208ac22a861f080e1f544138957116e11fc1d487e3070a298223fc2e5078e29543e6812d0c7a29b44ef869f0c4a11f423f84890a463e2c28587d283d711f424184b123d107561e382e513be04b4320862b136629e497481d50342066c0f544b1846212c221fc46d0d6e10fc6bb4551a5fe4cf22a5c7430a0b142c3b24137826e47c4282824c8a93076429345418146149e08290108a1b08dc34f852f0d0a17442e784b5097612f409791f1020a093480a81a30e421f4a082c0f5020a0092285c71b0e32524a1e9c4bd19cd0f1e31c812c8737209c41487d50f2a0f1a170c30b1fb904de026916524b2524a096c12d05c24ba4352818708fa120c1e9412d85c204b409b41d18dfa22fc286413785ca29e428581371366106c20c8a2114aa03141bf8996826f0b9409b8997018a11f497490112646061c0cd80d5073629d407a80250a4e0d1c47c86b503a214bc25e92fb1409149e17287cd14a904de172869f08fa120c240920314624ba48089283030e035453a84970bc61e1409b450b85ca08dc23e850b13661a7c97490110a4e3ac474f8c8b08f24baa293c47d08fe087c74d8e990c02181c2ae8a2c8a174ba417284f5140a061c172847d0906142c2f184972506265c06283b914a9142e356823105ca120c24088f912023f4c4648871092e083494189970ad60224526837714411416645949289eb1adc6bb846d20224ba421fc0170aa50fa6a56814287cf045c674436b8ba2077c0cf90d485c30b944ef868905ca277c3528483090213d409689db05ca277c4dc931726362732096c12d05c226e41b583e7280a2732170c12d05c209542a042e1825a0b9434489de825b0b94170812d07d2265c1728a750d3e093c810818701aa0e6e2d3839a87d30dac17083e925d21a8c23e848308fe061c0d0819b092e178c47c89030bf606d4241848103d627e411888c887d30b84096843f0d4611f424085a50d160fa4808443f931a1a2c23e848325d2061c2f188fb1b910f9e354848308fe0f9a1f4c0d507d10fd60e681d701f104b61b582e1087e125c09692e92022061c06a83f513f2168c1cd43f5a5d24044077932307e904b6974819b030e4c8c172847d090611fc50285e3025a23e453089030d521f842fc449785ca1a243478a74887f0b8421f868905c210fc35591130d5608c42418481119110fe355823105ca11f4241848114ea4ba43478187092d04b69898133025a00920b6c46d02d90f96239813b04c50b861b5869d1fce4ba40c383e505c10f4e34483d30bc50b86172847d08fe29543e682e1087d13de3f987b286d70dac17289b307cb1a241f2413382664c3a27ac2310e750fa635e8dc50a950f763ed852686d70b941b583dd13be281427a83e8826f04dc2a844f585ca11f434f8429049e40440c38c8b00261f141a388f91f9e483c5308471276910a634f8a2d049a013468684a70e46524a1f4c5ed05ca11f432b8eb087bb0fa42f683dc87d31a2422243dd85ca11f423f8cd3199a533466443d391f6251a1dcc19309ed0e6e23e84830902142a172c47d09060fa43548429045e1a4429f88f907720b9431483dd09ea178c2f081b50fc2061c0cc87c52a8627bcace89ec85cb1aa4172890507a627d4aa181b507ba0e6c3168a59245226a21dcc3e90d5210a4348822f05ca220441683d308ce423c28289a9077247ec52c450588520fa4348822f0c521112214c82d1cea10a41f486a90abe0f4c23e848309024a943be93650a0a18a45328cc922ad1416a9887c5254a1df4354847d090611fc24085e111f223fc481853f11e617ec1188549036a550c4fc442987d220b423e847f0d0e1a3c2148e7513ae093ca9881870f8a0b861a388f912060b82214c68f105a0f4c31286290db6274c9698a6487d320b421483e913b614142b4868f0ac115a6214823513fa08c481480d5105a157c23e84830902232c479854b0ac339d453843e98d2210a41e98a690abe11f4241863d2a621f142f088ff11d20fa22afc82d0abd10fe31583e5888a10fc1f2455f8b3a26c22a0c9b9046211121f3c4610fc20f9a29fc4830902) (ReplayFast.packedGroup 6 0x408441680d510920604060c3730133096442a4051a6464ba434f9021046e060444b8051103e4d8c39080c107621de4219846907020424063809925a61b6c8f789172212439498a817b0f76253420240998d3e08dc04c41098182225c02883b10ef210cc1c0869f103e4d8c3909021046e06042d783610133521c9a38099019647da060c69f00a2207c3be902101aa21240c088850182031c1bb87eb000215dc39384631cea1c5a060c37704b1014644b92e9030220b4060805116ba308c623841b018a480427b8c7480a306042d788490d4a060434f902101aa20b4060889703a60424434805105f5160e20b84f784fe1762028c46b00a211e41c642fb8302212444b80c110d24ba434f902101aa20b40e9810908d6061c11b93470fe2032c48c891b123e114c8448fcf114a22dc43088410706056c44182fb169a2cac5ac878501f50bee98c8c0f05e64c0c20c845509ee0ea20e9c7eb0bd61a9400085770b5e0bec9444109821216bc42a40c186ee20b444b869f20420354424818110aa030407a8259084a160c2d7885510022264775885d0c8e3a7c0e98e9c91332f5c4cd95368b0710942348237044e4224158831b23261be437887e684b31fac00085770e4e16bc77540c1830221244168855112e1a7c81080d5264608dc9a385830182032c234842521120cfc38787f110ae200448c891b1dd6191c7e98fcf11de30ac630885d124a5454981868b0f0a53643ec87d71cee04740db854d0f2e096244bd23f06f621ec34f902110920604416870f06e6042608488548b07160c2f547178fd600042bb87270e2e04842d38a5b0cbe17c2400c80116b90bee48c891f1fa63f3c430815b05f6498c5a842fba0a6022460a410981aa214c44b810910d23bac5a2864705f5225e3f88857123e3bac4309319168922361bb885491072ce40448bfc90fb16748ba870e90e3307c5fe80e3292121a658d8bcb177a54dc156891e8b071a9438788570b063f4c48c87f08b0735742c18b4490cf0acc1c0401b803605ec8d5485d968a1064627485b9bf20d6a42bcbf30d16161242acc6528aa2fda429cbbd28aa301a425d2531231212634f884588da20f6127932302c90cfe973833f292520ee31c864116b9059635c8f4102c920e643a9206906f4b4c36d4835972251545b648338c7a20c63e688109033005426046f7914a1bda401d26318d1200658d8eeb16891fc615586c50c8e2d623f7c10300490c9e2d78360850f1e0c14383268ea70a1414387528fc707243e3c86d000d120632084808f831f340c9921c8f7b038c3c283288f731a343458baa8033313c00c8b9a8f1f1e3c3c580ea8f6f0e1420693a28f6b1f7460a47a787ee1f04a7b467b88e60c3c9f0805707ca04ec0f7867b1fad015e0e5819b00ad0f7e1ef80ac8f03115c12347678fd61c9c000471582221c546d7475786ee2dea296c52d0df91d4e35986fc8e671f7461c47318fd651bc000472d8eb6105c408472b85b253f2393c7dd2a991c5e3ee8c7c8e2b1c5407180e117091c5662180df17551c4e35388451ab91c3e2d794108e132ebc4bc8b90841721d4121407780ee2d42096c12d0415003e096800e84b304b412c4703825a20d2380c12d0f8d001e09680068dff04b441e46fd825a242a370c12d12511b7e09689268d6704b441d4687825a20ca32ac08b28c518b632089fa8b074f748298c56812302442c14629947a21ca304c08b284517fe1bb8bfc8bf73fe49b945f59d761b4475845f3891a17822f8c12102ae217442f8fd311de486c9ee45ef827653e22f5c0771901179e35286c3123621d44b58b91255e313a2efc5af12d630aa2edc5af08ca1a24aa245d988f239da1c6cfcf26061f547e99515036a100415a9253071a04122ebc63b2615163698d8be88b0b25e45eb434b88ce08c42b581210616488c3ea834a8aef1f745f44265a5820aec03a82648aeb1d6c1d68417256515a65f784528ac353e4012455f92ce535c4c8455da5d2005c808449fa7e2414a24bc69b1ffe14bc3c886850f7a4fac8ba8727208200342e94481832636e20c0c18109022acc0bf86a515f1074e2d9865a83031204559818115f205fe359846d105a05fc0e984f88303060434f8481156608e4236824f20424c8c24b887b01e62bd49ae89191f9e1db49318ad915d60c3c0ee845302f60f9224bc48115660e2623686b91a86521c7eb418189022acc0c0855d15e9060624f8acd0a5e1a6c2408ab30d722a840c0845715c6125c48c83891f9e26fc8b38ad8893f2a8422c81818d122a842408ab30abe1b040c09405093d157e48c891b1f9e21d49318aeb280a516c546455da6ba157448c453f883a21d429f455d9f9e459c1348ad88a7f246c71d44b1905a48fa240c48115b21e6c95e895d11ea256c42084b10d5a125c57a935d15f24a943be87ad0eb60dec56044979a3e20b424b44b189022b64566830b0d5a119c11892bd0f36255c4ad93ef1fba21d445981b5022e0d3415184b115421a7c29f8aeb116206f45718fe7151914fe56c8acd08d2566c57193e707060fec212838089630a8c0da8ad908b218543388af507060f6c57584692b360fec2028ae3084e24fc546929d255e2be224bce3b15f1120624b848109620dcc5718acd08f20ddca1b900b1581125e24b8af9090220b4258c373159a2b8c1bb94171581)) (q (ReplayFast.packedGroup 6 0x528c85f8f29065a0044311485d865a474a42dc1e10622004242bc64f1a5d21561c2818f1245214e0c9863b10b61afa423c68d28b618eca9c472b8e563ba241ac5a312d5200e06a892490031e549fe47f78ce64dba3f8d0c902291fbe31c870e8f8f12d49d747bf8cce38ea3d2c97917a91e1e3a2861e86c707541b18ce88e6f197476342138d36084a395c4c91d8912ae05f8c8f1c5d0db635d872a80bf12b484684ab00be3a5c39b8e0306da3bca3abc7cd15311cce54e841d15bd1cc60e781d902120c449c3470f8d761c3a395caef28fd1c9e4b58ad4893b127438bc71709923e6238bcec109c6352a24ecead1d66135c6a44451820e14bc3c88fff0d364054a09849d06821f4c228905684a308ec128444f8b5e3b4a07bc44f01ee0092388cdfd029a368a387c5c50e1d0d261a48e908e1f2bbc76347098d4e3472381d1970c4517fe73e826d00a653bc38145df83b2073c2ef448191f612022f5c78b0bcf4694a4945df87624042199c1b50665113e22780248bb31cac17c45859c6a1b122a8c5cf0c3913de362886302b5113e1889110888300fc1264405a1b215421f4c67919cd04260ec8108876303cc3f7436ba1b2188a199c79522e50bee3ca93d2820719cc2e89021049e040c0d742f380da4bd2156d1a71d2104ee35b84731fae154c0ef813a841f193c31c8ede8417193c9fa41958fba11020c4c1d9248104260e7802481b71f34060d2630fba103490b40a18c9e009413392da81330dac1f4401980a200d468f87b90302028406d83730f721aec38786a50d86246c43a89190b0a026410787ed08d2006420f818881430dcc23681810d7600d468f870f00a21ee4384809901424b0c8fd80c128f902860c080510d7600d468f87b901421c2206dc6bb06e61c22050c6bb0e1e1ee40508099066625ac48d820b168900d60288181105a036c01a8c47175e037c0848c47018a31d42f58427280a21541bb8c230eb609fc20b8ea11cee4eac6ce4109830220b401a80db188e01445d780df08b22d740628c75031e090443988791f9e22bc43088a90bd604245fb888d2576308c98c87a501f504262348269188e0654632403581b601440c080350211065687180ac806b00d40ca842708d21a342d786a512d64c1c3618c2b123224741bb883f280a2f2c929838705f506560ca82690d4a1a342d793070e664b2c5e541958d1a177c97b8873041e161423685af12924ac49834035970a1a942d7873108d2109c0ca837716f61d6ca028b6d2512119c48c891f006a494c45082a3070e54345cd4195a80a20d2084c18100a2036c0ca868d02122ce42ef8d9b0b5e25aca9b891f123a2184450884110de20fc09685fe821316bc0844195970a2c2420285af2a6e247c156875682131a9498340db86e620b4028818101b604242f5940510a9042623c882d0302014406d8b5d175e031463a8419031e17ac42a8c650f36387c752837b127e113c61184010112267c6a340db81b60ec41bd81090b5e1a94346842708d20f340fa82f30d860654a02858485e751841c386a505e61612084cb9116f61e6c3b685af108d036e41683b108d2042420f80da821310142d7810881b71014346838701b6062435285850d361e4432b883b05e63354874887c81b70e1c1c9868d063a08e46b190e906620cb437683c50cae20ec0c388151dae39fc6d1887d0e22036c070947d051e246c4478875125e09143c384350ede40ca202cb9116120c9e3b685af064d0ec63f587310d1a00044bc8726864f3a34a9b41958d1a246448d8fd310ea4dcc6ae811d02322914627951529f605cc0e481950f8d0bce42586c2841f3f4c7e78d5d24c6315a0c4c8550d4a1c3c3dc88570d861c2404c891912363f4c7e788751aba1fb462792630312315a084c68d0bce25ac5a240c19232246c7e788750fda200a050cc850e1e1ee438480e1013325ac630405181324d8c34f881f00a23f9c42481810142030473a91d48183026491f40a1a6c61a7c40f8fe7018e028419391d4814347ec34f902101aa030204cc1811092014434f8fe7204220b4084809908d2109c050837726460cfc974819b01aa1a7c11b820f0762041401280cb019a3d8c2e986850d420bcc63a8c232016311a1d8c1d724de50f415a844d071e1f5482288b906dd0bce97481870e1e1a24361891b123e23bc47d886102b601f41799471217e0adc28242f38d12303c17986390f9a21c217dcc3117fa105c31c92b8841f2ef45e5900b17c102860288099084e11a434f902126463f9c084833f105a4ba40cd818701aa21240c083810142041410740a18142075c15883fb08020c1c1c788c0841f215410786a50e1e1a2477585df0d86313c630891b123e4b2c3c287cd1082341c93a420f8d12161204cc109105a1a7c028902101aa3f9c4248181013211ac17d869f1fce408406a882d01324c8c19f85eb0b5e11e43f5800125d2066c34f9021020a0ddc7f3823707624c5468890370f6a1d6ca38821d041e1504036813722423b0415c8e931d023acc76a898f1cb10ec6a4985651d3a1fdc76742fba5d2096634f8237268e032c0e9c453006f34448f394930dd600da084c05125d2066c991869f20423f9c4248237030203cc012810908d2109c1b9837b03ae517419e90e906724c5436387bf19621f9c285840100d642fc42941098d3e) (q (ReplayFast.packedGroup 6 0x54e00f828f0a42129c0248152851f007c1b6428988d23d8a0acc11d02321aca0a7c39910ad017e1bd90ab20da0a2402f83391eda44e40ac405f86f642ac836805f08da11a423a887f06f6007c755836d1c063ba474b8daf096a0b3c0a7827a80bf42ac1bd801f00be11ec6728e031b5e4e7414f814d0082355a02fc37b215641b486e805f068227dc0accd7702b10a2600f923e82b30dec00f8e8906da020425a85af04f5034e43f8f2907e60fc430d405f865a0cc4197831306f6007c85880d3072642ac3d0906d0e92264477780330e0e3ba2019c31d0bda36bc744836d0066130c25a828f1d8a222c835805e81a70cc4189801f0f424c5440d401f86e6007a037c427080100a615b88cc803f01bc9af80d3272e3d440148117003e193c2ce837b08f211dc1cb935520aa4284229888f20221a24a3e891f10c2056403e822b045a076c0d883b510fe51c2069c01f096a01bc327847908ee0a240ed93410456215c2ae94b5007e028c33f85d10622034c0d8428986f600a42ce806f26be007c25a827b08f2193c43f82d684f71a24256406f805211dc23c801f06f60a24245806f258253d403883f9262e0afc7a890550dce02d4844829f217d01be25a8479066609ec037806707a6187ca3894a30ce6449c19d882084f711e4199857b0b0e4d54340947129460cec196871f10ba1dec3b2827b0de643143398821076e1f4a340c519274e0ae2245c289003e12d435d802908ee11e41bd848b10fe14942ae85170a2a42fc196861b19ea0fda30dc87f22e63d2489c90ab2391157635a861f0c360fa41f987510d0249a2292c87f0b6612d435a909d00ea44e4827867927a61864341851710c5122e23c82d70667145c28a94a285af18e4156ce9f1d22223416682d68513007c014859d06f60ccc08b82ad0d120a2436289191fa64dcc43442ad80520dec00f859d08f20ccc2bd8117096a1ad423b84c30472077c2a9931710fe13d40da85ed0c721b14492891901aa3f3c398848b052a0ab48388817102a417a156ce9f055a3afa199c4b51aee1a2414483330d890ab620982ac895b1a94361833392323f4c7e788692596545495d87d50665122e362891d10de02e424582088513191c38942058a4a147c38e906c80531cdc014806706f60a2400f84b50d6a11e4256880326be03442d7820523b61572401c06705124e9c2d7855d9d1e4b5474e44ad88f21cdc014806700fa0dec1448117003e12d435a84c30bda12b49af80d10b5e3af474785851d3a469c87783cd21be0002256c06700fa045c05a8043007e16bc95f858480530dec39b8289003e11e425680290b5e225a256c4b50d6a4d7c3278525281e0e5c38e906d01a10a2635a92c1262e1272014c47708f21cdc00f837b0b5e12d435a84c30bda3af46a68e9d00b212b446e88e3207e227442791231c4600a42a98e55093a24347474029863a005c0bc855d1b4200a405f81ab07260a541448e7c8e6f35dc00f84b50b2a0dec45c864f0e6e146c3a080690c225204a5493a708f2466c8c983410b5e22423a0c4b513e61d0239bc7371a511d0646388c28e6f12d48cb89f319d21ad43a047318eda2c8224ecf291b6e01c406842e5a4c6304a05cc4130832302a00fc37b003e02e407bd48926be02f205cc2e5003e161c08b86bb0b8a14bc2ce837b0ed611e43c88fff00a642fc05c935f1ea21cdc7f186251006405205cc76b0d764ad432e946a803f1aec17285c50a5e167435a847708f20dec00f807d017a1e447ff805308a202e48dd8fe30e6201b4970901521ba42ac06a87d309ee523c31290df0c3d007e35a81550d760b942e2852f06f61dac23c801f1ffe1a6c0298251217e114407b8fe3097a12746019455177111463c8810708a2069499f47378f221ad4115822d0e620694228401f8d760b942e2852f0d6a0dec3b584790f221a6c1288053217e197400f40538d361e44a0f401f8d7617143b592b51a9e3a7c6fe8ed51dae014c0a687a31b463b6419c91450ac615fc73f8e251d62270400f42e586f61dac23b84790e6e045c42694891ea216bc74e8ec91a9a201449280d511ae14bc3c882e491af1dac7648e9d05b2128475789cf1d9622464099234909b1ad43b5935f295e154c98b80bd0576528c2d792b51d3a3b2476386110ff71fec000473786f61dac23c85ed0e6e02f42d7884d042e087472a8e231122466c92f48919d923a747478205134121367648e9d100a3b1a39bc76b08f20c746948339067a42fc2d78dfb1d923b2c6a68e7d0e0e014ca7790671122213439b81f528591cde35d92b50e6d23563a69172919b1f9420048cba6062c42464c4b900f51d064608595145a1ddc3a08520918f1ad44608595232e188c3f2877691871ad42ca919721be188a460c4b520fd018e0f0806291731ad42ca8593220e14d494541e9a1923db40f441df8d6a154c0ef814283d349cc0f442b98572226e44d82cf28bd226e74082c71d2517661678e9685f30be42ec8d7305a23d5a0a9cd571b5e054c76942059d923a741678e8e83e307c46998d47040a353a44cce9f1a9e0b3474848979d3a35341668e8e911f1a2443484670e11223676a82cf1d21220e11d903a90ff408c960924b05764b44a1a487d8d4e21fc6ae48718c6e2d02434c96b17651c4e590871316190e661cc845281a700941d880d290c7) (ReplayFast.packedGroup 6 0x1ad427a82950206083c1f583ed0f0a05221f9c78501c605260a493a087e31e14071929682931e540a443d3822e0552041c0830b460f4a041c5a30d4a16ec34586c312320b5c831837d08f20dfc1f78cd126464044434955502ce020c44b43ef8d161a944b58bc109062d8a1f6c24316fd040e0818a9687d70fac07080e316fd0fae9a78a9687b3119458843d38b763b4a188c31128e50a8631f82a087931f3431643b98d3613f219cc6a30671017e86e805e867f115c42a40b9883602e2023c047067d0ede3138ddc873719041dc4389a0c60e220e7c1cf0a910a3639f828c873311a48444019803e00621b5c4fb23610d0627d844686731a2466743338d1a1afa18cc5a918b50c4e2d48b54857f1e6c15f43119f9e0e6a16bc46705ad0be635a870280a7191c02942d7896a1ad47e98fcf04ba096c08b81b527ee465c3ca94530c450b4e31c8053a5fa3d7c08b8052857f191c7af42ad836a045c14f42a1891e0ee214fc4b50b7627cc46342958d1625aa073c6a70d161b0c48d887512323f4c121945b01ce10d4384825b036e003a147c5bb27ed083e5979345160108163ac848f09e5077e35a8829104e1e543ea92f301f207842e8836b0c3905762dd949a82271a94089414992364be448f4103a68a2b1207bc5390631034e150804b008e0932048c03d0881020635a921e80bf42ac130401f86e6007a029c79527ed007600e8e96803f0dec02f8053003e03dc107876b26d1014e02f837b00a6193c040887f08d2040a040c053003e1a24040837b00be4d7c048864f08f218e478140918d120242029c6b500be0dec00f876b029205740ef887f084e034c02984512375077e00f837b02921dac23c80530571057635d868915de1714393875f1d91052634481488207076c43f8f290aba51d430f40f79a3e077a040c05f0c9e12d435a837b1ee2020442b861903b6519a040c4b500be4d7c00f867f0cf2526c08b859d0101024655b8aa50f3618e4a6c408181a2119c07b407988d229da02fc07906f6007c02f887f08d211ec048841f020612aa02fc07906f6007c68f86890c72077c02f808108d248fc23d841f0955020603c8edf06f60204769833302ba10ca040c01f00f20dec10281d51ee23ba404087a91d120cec777415d99ca145c23a939d0f55054e05f8e2e812321fc35a8f2907da0fac311407988f2007c1bd809102a63ca435d887f262e01e405e806b233652340ae85250b2901e600f863908f20dec0488153051e0a54069911d0e8e145403c40d390fe4c5c35a847708f242fc19d832d19ea21741fb908901a6218c7a886731e1e208214ace9f1a9e0b641698ed51cfe1c7c87f428f8d761dac32e87ef00a642fa13dc465042b1e6c32394e8840b4c6c2d18ae88123007c1bd81530c721aec35a847908ee081432e90d90666024428d82150571024619994a328e23dc4287833b065a0ce4029871f0b221b7441080910d121d94341931b0de647ac57442059d3e3a4410282cd1a9d054e3448152842b4e9c03380690e81081605e84b51d3e0ab474888b9058e4a340208e7e83bf2adc55f81bb8d1620d20aec1bb11aa0afa0a9cab7296e053e3cd959282932af455b85a912d503de38480d192d62aa203cc4b513e601e204cc50b0ec5020e9fb874d00f312d435a93f71182465c3bb405f8d76190c019c65d0e1d007e1b9801e804f360c73781f71c89007e013801f1a3d009e1bd805f003e1ad403c8117004e03dc03384b500664d7c83e814901a208f428c814f23f64b0404c8ee90bb23aaa019c37b00f2009c07b84b500ce017c00f80b5274e3d4401f846d262e11ec21980330a362654a4d91070e86020a019c079004e019c1bd80b51ea211b400f93a708f64c5c219839302ba00ca041c7e907b20f22019cee91d121c340194027804e020c03c911d26be3d4408b801f02a5020e013935f00f2045c00f837b0d760264041842725823ba46ab82d11d2d020e7a886b505f24b0403883f9093a3ca4a10885b088a1712013c079022e007c041911d004e3d440a9c37b19ca355c74b8099059a1eac755832d1b5211d49c940998b5e223a013c37b01061dac25a84c300f2447400f831d08da4c5c0ef847b0866009c1c982951d2e3b143d58e851d11020e03c801f06f60264041909519ca355c9808204810701e400f837b063a11b498b81df08f64b040138433052a35141b68ee91fe63a2426184b501063a0c762409980f2007c1bd82370132054c2ce8205822e355c774888f05a20b6474b8eab25820d948bb4153803e113a04cd449262e0264219407980be007c35a837b0d764f4c33f867500f21dac25a85950a2a1864893881c80f3017c35d93d30a6e19fc03c8153040a1714054810910ad054e03c805f0d764f4c33f801f0d6a0dec05e8177096a165428b8ce70c3235dca4f846907de11ea03cc05f0d764f4c341867f003e0dec6bb81530b3a15e413d802b06720cbc35a807910fe45dc1fb8862840b017c0a9c01f0b2a12d41b640a58e7e12ca02fc05f0b1e161c1bd815326be3d4410280f700ce41f4850821520da029469042158c9e147485584a6829f109c2168475042a053a102c37b00be161c2c78153051e193c102415386f63dc402f837b0b1e161c08b815300fa02f4033829f0169054e02f858f0b0e42ac0a9429f8086147431285af0b09)))) (q (q (ReplayFast.packedGroup 6 0x10d421e82ab123a20fc437891f10822284430891b114a16943de851686db0fc41b6416581a20aac48c8fcf123a20fc437891f1082228443085a50d1600cc028944300660144227863106f60dcc096886881a300cc02886310d16113c0b2838900661a2c0288631089e059435286c1123e210455385a30f0a13ec06841658d3e4c8c974851d08da059228ec6a50d16168c35e89191f9e1db41b98aa889231f8493344838eda2b4a1f7c0470b4612441f7851d0906147434586a50c621b04295891b114a24647e783f187e24912295c68b0d4a18c4360891d107e21bc48f8841114221844b58b7f025a0ddc5b8451d8d161a9431886c1123614ac54a851d0f0a247c420924306ee2a4a295c8fb10ea18c434585c90322090c990853d0bc5120e34586a50c62120c36043ef8b460fbc13484910a561a2c1b986a50c621af448c8fcf123621d4223851c8a571a94318868b0d7a247441f886f123e2104450886112323f3c241944306f604b45b9451d92d62a5a241c9191f9e246c43a8482892300cc22243ef8d4a1a2c01984450c62113c360891b123e247443a886111422104437883f092250342d2851d07dd124601984450d1618c422785a312d60dcc34586a50d82246c43a8b631afe2aa2241cd19086a4912222c181006a006438a43f986360dd619b85e6836f111448f404786ea418c023412986fa4044974831301de0c6c19b82070bcd011e3528033008e4d7448c8fd309ea168c345896b0d4a00cc1bc8c5720a62f5a023c03306f20dfc352935d123e21042d1868b12d60df4023844f17820fe443440478d4a4d7448d88ef12323f3c7e985a30d1625ac0a58bd7148a30ac9b993032a2a1e1402d87d5036a06dc4b39011008e313c06a854f0a9a14ac09488590d0e0a142488e7d0b7631721bad06300660dd42d1853886eb1a941ba86470d16163434595351746168c4b5848318ae0dcc61c43758d4a0dd4323854886eb1a2c5b685a312d6120c5eb83751795152634586c112323f3c7e99515260606d43ea89670b4625ac1bc8c4f195e2e4229cc68b089e0de41be83ee880b483c20244f58fd60182227c4671df5111e91b9244880b510c5e8436da8862f02169c7db29e500ce019844f0d761a94223801f15162cdc2d79307160e13d458c84050a7100ce0198269088e00cc227836d05a62ac432385af0d8a12ae17e84a786ee2eea1b6c6a5088e007c22782d316d62f242eb8ab085a7111c323836d0b3a2bbc34482d286db00cc1bb86bb0d8a24647e9805509560db4a8a84b508f202f42534547a58e2f2229cc9192a8d0b4e23382d28a4b151c36244fd891a1482259c41308aa0e140c98fd4889f00cc13480330966113c34586a5088e007c53f8b0f0b4a4c1c57d869f268e0c5431c831302262c52259c5a30d76111c34586a70d86101448c44ad84a24f1a227c44f09fa169448f884110c2246c47784470d161aec2598033088e007c48f88611142210448e886f107e12b427e85a506860ddc28b451d86860ddc2d28517268a4cd45af4517a9c604b45d844fd895a247c4208447003e00cc55385a30f0a13ee9218377154912b622384ac8967038c3c2854f02ae1ebc294880085fb247441f891f1082490c3ad841b0efa0bf2256c9190d7610162558fcf26061f5495d87951fa64dcc08b9515036a1012255c16f0b890db60b7836c894f3a740fe8d4c893b52ac0d7448b88de4222228d0d900a90bf617e9492880b101402a444f8d4a4d72223c37900650c462d18310888b210492144418b460fe63c2924287e7547435e43ed88b203a41a4c7850b460c64455927e86331a2c47a88cf25210c4e974823708d20e6444193c686231a947c48822829306f42098a7a80a71194a2240338d1200cc029831115ae16bc00f8c290d761a94361930712322e3c27a8fd31f9e1e949b9951526064aec08b81b50faa1e549e9814921b24bfa188c6890066014c00f8295151618e459b846506222c1c806838916310c4635292f726164c1c43986250b3a0c4215fc79b1ebd0a8635286c103bf246c43a92c6820707944b340538d1200cc831810317aa1a9c5a186b50d76119c0298c5b0632191480e86c5029228bca9a87d51232246c0da8c551f9e21d44b38c4d255e2e3c808869f278e077c2bc825080a7119c2dd805282071a2423290630066040c15f8b18820700cc14a876d12d625742ce8313110e23d4081429588ca0afa081c6a708c6097412d86c1022e06d4081420581c64b120b7c4b500a9040e312943081cf0794031816e811f04441f58dae806718e401940838c8e21c2019c083011e1aec019408f8b46020c35d865d011e40440b58ec6811f020c35d865d20c6052c0818295011e0dfc073876b0eb23b52073cb8d147e039a047c68b0d4a1b0448f88e9123623ec1f78bd316c6044c24782a1040a2f449ed8bcf011e1f1420f8387247a2eca14ac68b0d4a1b0448f88e916822c442478759029212a4276410381061aec32e868b0d4a1b0448c8fd320c611947af837d06fe0fbc02a93731e520d22041c5a3020618e434584b50d4a1b0c48c80550106034400f829507d9040e31c810280ab3f3c7e986b525f6545402a930287db1a2c35286c30d6a05241f98bc082931a9436189191fa61ad497d92cb2a2a015633f805482071a2c35286c3123621d4041801f096a) (ReplayFast.packedGroup 6 0x1e6c95e83f927de255c0de8875083a31aa30ecb4f16a622c45a344f398b237b46284415a6d60d3e2798c7e855b1a0c1bf809f00c60ab43598681082a18640df42ad86fe034c9b580b918d6402460b406386f2018c05d82ad069e11fc43a84950d364b1c1fcc6ad172618cc5d7434f8d5a119c5a3830b0f364fbc41481b512b6566c4598e66855b018c05d809f083e0e1c234849508fe494c43a8933258e1ab45c98bad175e0c2c3cd8785129e4fbc7ee82ad175106fe5c98bad0f361d6c1a740bb883e0e1c11b837f0d3e0e6497490112a4e36540cf9039066e05ac0b38bef0fa21bc43b290bf24263b8a031c37904a61afc34d83f90c3a06fc35680bf0176018c628830b0f3619147ee46bf87f2187412986b3017702fc0c9847901751ace6398c510c2a2e720dfc46708d208c4359830b0f364af49f7895712b606d40df88b318ea0d349f3825305460e0c23c83fa8c3b1ab42338b0b168e1e6c414861d12ad0fe61bc901101de0fe2359c49518c90fe680883f906251a0e23c82528d0330245be8615184119f645b833e8ceb489c4ad46738d6a094230cc18f04fe186470f466184fe2efa078c52f01e116364e292570b19191608b805e8c3b21d430e4643822e272a319c79b061618b67ee81170a5e1ad4078c25100bf1ad42db86ef2176017c25e80f08c3f062c3f1461d883a2d3a30dcf5d056e049a30cd2011ced03c607891748bcf1e3410944f389e62e92069c69f250a034a0a0c0af028117663ed92172885175e3f5824b000116ee11186110459153e211854e8b4b1e6c2ccc0fd0b15165e40985988b1f12f402a4449889a11222c6c4571fed070e22b92070f9a070a2c3d207248e27122bcd31520990c261848e672325153e1c392ac8a9b1f7ca5f862b120649aa2a2c5bb0c9e1f1a295c19d034a0092284c69f1fce4bac8ea9362851f0a3c3b544f39876185462c44ed8eb61512139c5c90c560cd2138c27104e6231223ac6af0d2e10cc23a84f887b3119c1ec436fa05254c49528721105a1a5c9a3954f0f26032c06686f90ee20dba219c6970a110ece86e85d2841f49144a9820e867b54443ed863312b220fc27740598eb2123c31e854d11da23c47e788e711fa4c0c95d84ed09e60d1c3ec87d70f2e01643e493390df907969e8834c832b1a3c71e40fd92b622cc4ac88bf032901ce039859681f71f6c58440f9849e067c07c902081a3242493d409f83ca03ec04f8373168d027e0f2809f151e03145a78b5b28aa2c7423686b901a23f5c5858117095503ee0f2809f151e03145a78b5b0b4e2cec3c280e308aa03ec59680fd163a243c07187850a9e1ff207ed45506ee2d1a07dd243115a03ea04fd06303ca2d6c04f8b0b01fa0df459d40fd8c2a0cf204fc1e5163a079480880ef01aa2d6c07e8b3b0d3e027c19ec379168d027e23386ad0f0a0c2c95e879b0ffa48c47ee895b27de11542d08117116606d45a78b57069a089c151809f0cf9083e315900683cb4a6c1078373254a1e2c4169531067a2d0c5459455163208e4236954302fe11ec0f2837b1d4e0ecc219433da53614ac10786b1105a1a5c86186d70b720cf223ac57b20e10cf64169531254a0dec19e833106761b94799847515fa41a454044758cee351485f917708ea4184219452ba54a083c19e9028841f4a94a9887210f261dc44168587041e25fc5a1420f8b0e1a5c41692a52a9e54c439087930df21dc43b987750af21df494d81110a5637a43cd820f150a21e42d388411bbe253c2dc8b408b0f1a5c41692a52a9e54c439087930df21dc43b987750af20de4088858715162cdc58380df06ee1d94abb8b288b0f1a5c41692a52a9e54c439087930df21dc43b987750af20de4088852b1b5d15e6814836f86de08d481482370d624a543428d7529564f3c95185d286df08dc235837908f6546c9d4894d06dd153e32f922a8a8b1eb42a28ffc8a930d44a2e45398b72192ca07452b8a56038c0708afe8a5729f40748a82895703846918fcb0fd9124629c917c88fb16bc56b41c18faa10ea099c6310d4a11843f081c10cc2286a094c033008e11f409484f508da034463e87b9027104a6094847d08da0344344804720c618c4352852b1232247c48e8fcf12062184450884110de20fc3b6813309221f6c8d781b51fdd12465c78ad7261630a2099c04706e62b5c1bd85af025a3012094c033008e11f4248805102660de4094449197561ee435286470d8224647e7876d18c20de41b981812616310a23ec47d095612422a3c5af156112ae3448631008e113c29589191f9e1db45ea8379156216bc255449188fa011c0198bf30c8e1a240198051008e1244a6c447d808e11f42a78549089e14ac48c891b1f9e21d43b68bd506e6151a23ec0470d4a00cc3dc8bf308fa2eaa248c3790f3631820e0d20f0382124229ec53d10e5157657480df186d153e346849516d515262278b6a88fb119c323931b269a286c1958c7d08fa31c229ec9031fdd14e60c791808a571a8c718451d82be404228bc41f058111160198051088913ee21a8d1888430cb437643f18f9a4bb21f7c31509150a461c3842105220f0c9bd923c86db247441f86310fb6106491c42aba14642940d74165887a1ef2068c69f1079011e02383ef0d3e2114068816500660144345844f055624647e7891b114a510c1b6924506ee)) (q (ReplayFast.packedGroup 6 0x2b1454b86890541033e323801f019e1a94346930b0d8205b448c85af0206211c7e787d52a51033e11c83f50c8e007c352868913fe04e448f8b8b10c20e648708117019e19540ea8b8c8623406c98642d38d1a3664173891b086a4fa20c2c18507ee1d9a0b6c139184d050e5428b0126162cba005d06300160064193801f280a13d2005c32726be0e241c08431289200d49af846d028608e40b686b9280a002c006831b05a60c4218dc52f0d361a14276845306361be42e944ed8f860e42193c32707c3006434483e0864f050c1c48465064e085454343278d4a0c9c598828b16050fce208924c866f3bfca384143a0c6050c23692c326be0cdc01a4143a0c60fcc0a188490bb629f221fc6890225105629782390d361ae434285c700261f143e789550bc2174c131848d001a42cc80a414382521a6c23684150bb6191c3b6895b12ba22cc47a86c50b3a16a454e86b90a5e3f5c7fa8117028602b424d938f152910566a18128852f12eca1f415588260a5a09ec46d0d7205542a994af027a081c12695570582509a19bc4650d4a49144ac90190d720cdc2a943f987ea00ca1fbc46d083e44bc98743f58d3a093c21f902087a70f4c69142bf88ca0afa1f9c4650d1a0afe31c82be85a718bc34682d286232e643458b9b0c5e1f6c18843e18c5e0b4a1e1c6a50f361e14955438b8c76189c5a24353a68a2ce2188c79b06210d3e1f987ae866f06d496c42f98d120b9ea858a1f12310b6e3e285f285af1f84907890919950b5647a83b685a3483c5c042cf830e4eca166c3e124a507360e690a48597003400481f2858f0b2c16682d5058e3d82166cf3f059e3c12165cf771e2e0b2c7a942a5854a0ab615682cf05b2359a156cf61059a3622152cf771ade0b447a9429f9c4a38540ff8d32851f2f343308be2850305e4843403786fa00da137c0011c4a1fe4713426b8d5a0b5a12ec7450b29079635a81090c4504069388832817704043c880ba837f04043c88f4c82d7172431585f882cf1a4c174415f817e387a07cc52f2b5902ee34d8f4c80c7107c1c394830eca4d6c3a1899080bf1904418404f84621ab494f4037a0c600dc031804f06f230b4216879b179a1ab423192bd27de256c4ae81b511662104443825d022e0dfc5ff805f1ffa10442ce8c3b08d20e1cacd82a31e520d344f993c2809f0de401b8c3300c6013c9418b8706fe2ffc20b805f084e1edc61d405f97fe1d6c6168ea11ee23e3a027c037185a30cc0318bcd188a1ab43cd92bd12ae256c43a884106fe2ffc3ad82811ffa13b41868c3b0a86109c03d8781170d00de027803700c60de45ec879b25ca2dbc30a8bf506fe2efc135842d06f22f64232830b25ca2dbc22c91f908d20e1c8fd81c10b2e21cc348824502d6061c0ed80ba809f0de401b8063085a0dfc07c85d71e0e17b435692e502ce1a6c8fc83f908b206fc2db805f026204d40af852b004a416c02783c2837f0e0c1c5867118b230243ad84110fba3a84a45800082cf0d3c34085d708221f743ad800124463a8486f8117051d03e621692e508d20e1c8fd859701f21a6c00987c50fa211fc92988751286059c2f681db291e0fe487f89af08b2002404e81e5053a42fa0b3c38702ce11647a680d5265236c20b5c459070e0914a70818701aa0b04a82822d1cca194c2e0857082cf2df45d7875b0fb618ac40340f9870e10b407c847f08b221d49a28c630f361a449f78245036a061c05dd505044500de031803701760de45ec40bb97c60dfc5df875b04fe105c05d842717d60a9416d9401113d00de1bc803681fb1f340cc841d20260eb201bc16706fe00dc941868308ce05ac22c80fd18d613cc62840fd817624f201bc68306fe059c03180fd04a608dc974901108ee00dc077845306360cdc363416780c611a4213837f02ce4a0c118816b08b2079405d81bf18a107961188c09037f119c356830b0f364af433893ef12b60e0c0da88b303c905ae5ce80bb16f9059e03d80fd8d661a0405dc27f082e1d6c1a9407b846e4ba4808851d07ea0b240b58167017612f497982f900f636541fb40f9837e1a0205dd2e9202210a428e83f5059205ac0b3822b0ca612dc2ca8f710a41018e0318bcd01762ceca76837908d20e1c20f925312862cec24a8c47185a1e6c95e93ef12ba06d444389672b364dcc3ea8117053e31043ac864909de203c3e2841b03fa0f145ff826f05ce19746c240bb96760de46198c2d0f36125420c94ed257a4fbc623895912ba06d441f888726e6045c14f8c410eb220ca031c37901f2018c5ec8465163a02ec5b7837f01f907067e788af118a070441240fd8c2a2fd434d879b177e03f4135c59917d503f61c3841f2a4e1f14320819104d502ee03180f917b21e6c05d8beb0b1603f41bf8bbe81f3018c58e8bd917c6106407c8bf525062dbc5f1837f177e094c23c861881f311543cd830b0f0a18545b7901101aa0ca445289350f5a0dfc860406386f2018c156861d08ce03e434d936b0d5a316424a830b0f3618b464040f9882a1a7c07c936b0d5a31fc62c8785092a0c2c3cd900f1fba32049f7859d022e12f40da88c28c3b119c04f8b53168e4a0c585845909e71e6c18586ad0462162c9f7867112b60f6c91342ad86f20ab2135d2c70d2209aa24fd053093e550444087f50cf90ab603182ad0d361874941849509e6) (q (ReplayFast.packedGroup 6 0x18e432b8cd507320a8418a84872a46043c80843538726011c1bc80b5088901de05a8076866700cc0b6835316110c9e22c940b29c1029e053839303fb0de402340eb8dce1ba42f340a78d76029c32b86391dbe03ac20f8387014e18e435d86570726011c1bb80630b2e4edc109879f28d503ae05386390d76195c76f80a7016a00d2053c2910726011c35d83630cba18e476f8479014e0d8c32e852f0d6a0ddc23c8cd50d361a1412880eb03fa0d741af91330cf103ae35a90c90c26058c07590ba83fb197405e8e9f1a9e3a4472b889903fa224a18dc35d056a1582188c3372945029e34d8377070e549c3e887cf014e0d7c30d40a7870e11ac1fd89910c221f9466a80a685f30c4419942d386b2246a15fc5190ae102d62f684f480d701ac05a42b388b21a3412242a1870e40dcacd42978b4616bc54540eb8d3614bc2be943f0d0a1e7c3ce85cf04261e3407542918726091e134804683bf118c17c40d9a11e3f4c06c41bfa50601420c2d309268905b60948b58826b16ac43e413181920092057c64f015d04b69e793d281e31b0c9ae8546815f16dc25a80af19d2147c09a81310259016635a869b01e1011e01180318d120afa011c05906fa008c0b68b89184a1a340058023179e0574011868d00162f3c3538a35008e07d431c8e3b1232246c7e98875263654549b9805b006105b601180470c720164344800b179e034c97490110592119c173931b143602746278c490faa109c1bf820b18021dac85f40598046002c5e78ad100b2309400c816d17121a340ae416d8016008c5e7887b198e313202cc02300162f3c353805905162e2202cc02300162f3c344805902bb32a4a8540598046011c97481870c721a2480880d5146a002c5e78c4f2636119c7af8a1b18924bf43ca87d503b6045c35a91730a1a12d462685af18961e1402c41438b4611f2096c49b0049008e023800b028618e4011842d0ece11a41c3812c80474b9434481f502da008c1be86a70d82246c43a89191fa617b40fa84672636286c9b995150faa016c0da896702b9008e35386c112323f4c21694d9263654543ca8b8b036a15142348387004505b634486a70d82246c43a89191fa617b400f84672636286c9b995150faa016c0da89671716057651c8031184d050e31c814317ae1a8c9728b630d1a10b4a85891912363f3c481887505ce101422d8435048a061c96c959d036a1f3c4b3955b2969050e34492e516c610b4352931b1c762f4448c891b123a076c7e78875114a20fc4b387d50fca209ca4e843d086a1e5412281872b3a0b043e2812704fa201c27785350f462f4c0ae8325003e2f0209ecca301b324641db403188b2538406c82450062187a023c047027a313c0238b3d001612545e7413d808e2cf4323812900162f3c233813d25062e243468132827b011c59e800b179e04a434d86470d4e007c5688c2526162e2409cc52f02571ad425640ff9f125442023c00b01fe2c4402383d902562c0434682e7168a00cc31c8133a9b2190c97e412ba50600cc34482e7168903fe023812901fe04a434d81bf250604aa011cb8d24a616a4011412b8c8e04ac2348387083e04b6353884b13fd04ae353864702561a3436081df02d904ae9b58b8a81ff4a0c5b1868d0c8e1a94360891b10ea4a0c5b192c706fa2f02023c047025211145888a8501ef16bc1eb4047808e1aec07b80ff003e195c1c5876719aa11a41c3841f07320dec210952b215a531207fc6a70c72050c7db84670d4e246448d8fd31f9e21d473888272a2a1f540da89671716309c9868ad281ef08dc02386a70c7203dc4ff89191f9e232c3ee80ff167d03de34480f681ff107c224839881ef011c31c849508ce014497e8117065606d49ec869b1ebe286c3ca87d50a5e1ad437a92e104a204bc09380250f1203da023cb111552191c2d786c5123621d40238b63261a04b45e040479622191c55485af0d8a0bf45d9837b0d4a1a245888647155216bc36282fd176610ac11b891f1082246c452891912062f0498d8bd108d20e1c023843501fe014496c81b512ce566c159914327ae524a07fc435046e11a41c3812b07324f6434d80ff00261f4435a951704a23654082912f25c103fe5e0877d0f1220bc3d78127272a1e5414b4047846e4c6c5e88399155216bc36289191f9e1a6c7af8a1b248a1e543ea805112ce14bc35a89910d0a0d9430986788017002c07f804682071f7c1f940ffa6be033ea028766808f418c00580cf167a03fc0238c4c81ff002c0678b3d15a216bca9b891d107e246c43a89191f9e191c352869b1a862e24346930b184a00643c88fff248a1f6c3e2843509de091c9c88c4a819f002c067803302522d0c5a28a850d16168c351862f02261af459f89191236107c7e78875027a491427d8b00819f08e40678a850d4a16bc6a18b010d1a4c1c3618b2f1236007c00c887505ce10d412386b901aa125a067c0cf0716040c43d801901fe0b4c54b40ff871603fc096c019123a20fc437891f10822284430891b11f604b448d887512323f3c223412d826616bc3448b8b025a0a445b941038206033c56281811a862a5c0ef8d988207033c0c280ff1232246c7e7887502064c342238c2a8207246c47d891912063f3c236823917221a94931868925b22e2c0da839904c610543c49394819f0fd400f8647019e) (ReplayFast.packedGroup 6 0x3941bc814f1715036e3448379062102be03d8053008e036c94192e920221a24057818701aa027407f86a5042503fe3448bed029e03bc2538bd481b7014c344807b008e02bc06d8689084e076c1bf83790282053c5b18bb317a6066407740db80f6011c0298689015e036c1148b66815f03fc5ed81130b462f7c34d80ae81ff1a9421381db06f2008c058814117b902be08985a917ba1ad4057407b80f6014c02380ff25d24044352818701aa0714109868b0f0a168c0db831912ba54441bf8c0e838b404406a92e9030e1a940e282138d1604063c285a30d7a246c47788fb0201071634581b706fe2ed207fc07b0d160714353818501fe06dc1bf8b7a830b1a9c345818481ff1a9c34585a301fd071603d8053008e07141098b6d07da03a43c285a317ae0c641bb893b08822ef2109c0530d461a2c2d181b70d7a246c43a9209042507163458b6517c20fb43518023036e03e61bb8bb480f703e497481872506014c35d81c505e20e9c3e680c100f631f21d3c689136a328c47c42f1a5061a245f987cd24c211941bc8bd4838b011c94180530d76071403dc37f084e0de403d42db882e09fc3ad8f1923fa3dea109c37f16bd07166338bdf038a31c207cc0f90452084c07c837f06f21f3409e8b7b17220a4e20b875b242a1db2109c0f900a61a241098293084e11a41bf8379045e11540cc87cd05b62ef45eb83ad061611943cd81c111690b6e3e68199138a23e44808fcf11760eb4a6d429380a61f34352829301822fa2149c2d70b922f9c34d82db06f21012109cb6d0f9a0dfc1bc8b5f16c6105c2ec40f980a6011c07c821302960392109cb9917361a242e4837f06f22dd4011875b2a221e6c4ab830d11f6084a07cc68917be2f842e4837f06f22ed401183670eb61e6c4ab895b11f6210414980f8831b0de40114161823204743f141098f9a17340c6921c82031f34a4840ef8f9a105c3af81010759027697490110592027499180ef0212066c214864f0416028425c851f0a4605842a582f111910e8e345859f091e18dc1d1891b0d7a19a43338506874723bc47d866c87171f343964389882e0e9a1b4c52f010102be2978251015d0d9e3b6802286b340bc48d42b38dc221aa072c6a70d1a1b040a7800f92323f4ca8a891b10ea1a3422c82b329c203940b98fd30462119c138800e866f1dac7dd4311829e008a0f7ce4307463eb20e9cb9715be4c34617405780ae11cc11c92e90d3e06e49a3831503a5014e1c480528397119471e4057a172015c0e585ef03dd015e239805707c90be647d89b4848f45ac4da4229883a21d448d86390f7e0cd2029c0530d4a14fc1234053a80a4d7c35c826900161a2483186a508da18e42a986c1036a246448d8fcf120608a496c803517222e8c671805285eb483c5ca42df8e42020216dc19912ae257443a88fb264223d490385e30a521af406a848d0b3a15ba16bc385081a1632168cb7f04fe2dca114c2d11709084e3be80f880eb01d494440f98d36208416d80f8838b071416b41b78f0a168c0db86bc80eb54743d94047872601d40234205824252ea0ecc393008d069e346846305cd068e217838706d20d94a2581a7004901d61bc837700e9062ea8881808207193c1144075835a4b9431c8103035a01d40d182690d122ab40d6868903462a6c0d681a30d4e1b04564891b10ea24647e982b329c2039498d83431302062c007d515001e4dca081c639035a4b940ec86a7040a06b44ff891f108224647e7810300ea068c03e92630d4e4c2c5bb85af0eb6490c2c287b10efa1e1408b8795276e2e8435a94a10976084a102c1ad00ea068c10281d90d4e06b421689ff123e21040818f0700ea068c16f81a50ed651b417c42df80fa2fec2d7875b2486161427b87b10efa045c06a80e10aba1e54a1f852f01d6188480a4205a8f22e020ecc1ad00ea068c03e82690d12076435286c12616247c5af8b671142210420885af0eb6490c16f832109ed07661348fa48207040c0d6842d08d604f401a847a820701d403e82690d1208140ec810316da037c2d784f682071a8ca85930b123a2d7c5b3883f020508161348bcb1762542c48e883f03b2040c5e241d9835a068c03a41a58152099c09f816319d204420d1c42d070e07cca82419d840a356c5e44075835a10b413481ad05ea08ac116819d034a068c0f9807503b20c4488786e70e8e4ee485f41a3835a0bd411681f3035a068c31c82f883e70e1ca2583650a5501d60f9835900ea0cda17ac269035a189417a92e505f211ac1b381a504220e2c77f947106be1dac28a85030b290e2e85f94a307820ed4899835f294a549a1b3c1ad0d76088c1b3864f0c16183c3b594a306be0d741aa859529fe17121b3c2cb06b250cc77f90ff28e10be635289ff12323f3c1a983670b5e0be49318b7686cf498c5fd42f58c4a06b435d846f070e512c1b2852b05ea0b043948e65044606d40ed865300c611ec2cb803506ce26443ea91430e9e14842ce86c51232240c6654367870e0adc1af903706aa50644b14365847a0fba1acd0bf294601d40f9910f001a3c221a9d26315750a460008e550bee3af2053c0a7003e0e4c023829106ce1aec32b863919a90a4605380b5003106b6053839306e6011a087c52f02c612ec35a81ad0b35029e053803305220e4c02386bb06f20ddc1a98387083e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c406980c10d1207d42d7805b013a16bc023805300f601bc05880d30182404406a92e9030e1a2431c87cd026a15d4028864f0d4a044c944821312323f3c8b380cd086202cc1bb822b03b62f42066c64f25d2066c5db8bbb084e076c2a0822a81831a242d780c128fa24647e7951102de0142060c63925d2066c80893230d121a94089928917b6246448f84271f9e21041b38377176a058406d40b1808e014c03d806f013a02c434481f50b5e030402dc6a70d86246448d88a511f618e40848fcf1fa608c42d7845508ce4b2ca6c81132a2a4dcca8882710fae1f643cb805b0232072443586870dc2037414340c1813a16bc023805300f601bc05886890c721494060897916c5030634485af0c7214943e686a52512247441f872d06ee2d7a058c6890b5e02c431c80c10042008a060c5af0d4e1b0c48f884105160ddc08081b724862e643be81b308ce0b9c1b1803481631a245b286390a490276023807b00de02c402992e9030e404406a80ef023a11540cd93230d1202740668431016618e43e68467018249840c0864f014208ac07a81db15d20d2456940cd813a01ec1c0409d808e01ec03780b100a64ba40c3901101aa03bc08e863906ee1a9c80892e90336061c99186890d76062c0c087cd0aea030455d8427014203d406480cd157e0bec04e418ba5d2061c1d34161820a150418d943d0a96356208ec6890c720c4431c86a725d2066c0c3901126461a241bb8ab9036e2b8407a81050a821a2423381630b6612dc67484bf00a2141427e820e81df1a2431c8aab08aa1f342ba8aa506ee2aa4352830b08ca0d2407740b180f6047403786a71c7624647e780b10315047603d8053008e0b4a077d261156253541f38180816305bc48c406f80a603bc03780b100f6011c069901101aa4ba40c386890c720584353900d1c76246448d88a5116e23ec0c687cd136a36e408483ad0b9616bc7e9900d01aa07d40e28377147e044ca6c92cb26e6545414387350f2e047415981c8838b3f3c7e980d503ea1aec60182e508d64dcc213838d09ee04642e285fe831b008c2d7837709ee1dac606807d217e1d6c10f8ed482c318e497481870d122f743e685af0d8a246c45b81c5075a0ddc5dc41358d121a8c16840ef80de02c403d80ef0b561a2431b86a70d7a246c47d89191f9e3f4c09a823125d2061c80880d5026e1a7c0fa818d08aa1f347f88109068e124c233811326e654541388160831b16ac11b802306ee1dac3ac951109ee3b2476a8eb300a201f48c5871681df02c49748187008e01bc2d586370d1201ec029818d0d4a1af448d80ef11f626d402841e580e21002077c6890c6e4ba40c3901101aa0e8c07782b50f9a247441f81e485a30be48e542b59776053c1bb8bd483cb4ba40cd90110b5604140e7811303ca10c41bb814f09de2f443ea92f083cb1d645db8807029e109c3ea943d176506369748187202203541d1819b0b5618dc3448bdf0eb21a940a78113020a01d435e802317b61df448e82b5084e075ca49883f08021f143ea84ee80df02c4344807b00a6011c31c806f155e2b7c35387cd0d82246c45b92e9030e0eb455e8377029e2b52072c4bd03c901be058807b00a6011c9748187202203541d186390d12039403785a90c721a9c97481870d121af448c891b123a3f3c47d883f01de26d40c087cd25d2061c80880d507461a243ac8833100e101c20687d5031a2afc0a7837715ad0636974819b202204140e7818d029e120c9788ab6831b0ddca1e835280df2b842d486a70d7a24647e792e9033640440829511029e4c0c089818100461f5456e81cf056a01ba072c6390d122aac0778aa506ee053c55440b18c7201ec072804700a60634114804700a60634058868916d21f3435385af0d7a246c47d81090b5e1a9c35e891b116e24647e78fd305a211ac4e8845526e64c0c95d81130232047439a87d70f2e2e7c3a9842724a60ddc1c1838916f102c63448a9d155e2b7c22c80b082831a24058c19901610396072868900f6014c02382f102820c642d586890d4e1af448c8fcf25764c0c39a8fd326e6047422a891b0462119cac095150bda07d43cb86890d7a246c47d810902261f5c3ac81c900ea21ac3c186e0863316ac34486a70d7a24647e781350a4a1aec3299511172200d43ac8377066d05062d586a70d7a247c47489191f9e04d429280232a222e6c1bb8055028212a404642f18d1216ac29281850b561a24352814f0eb21af45b1891d107e0ddc419841716bd06160c28b6481cb01ec02980470d121a9416986c11236247443a883f01ca10740a78759152e20cc1bb8417152503960728a9885a72aac1148a9085a31a9c010828b171907164bc8bd2831b2e5c56f8bdd0d4e0a2a0c2d58915550236046875d09e10506352810195720a2c5ba40ff8e8e141203dc63900f5036e5da844117bd02c635382d30d8102be98d8b94813b1e142d1834e80f702bc03d804701b64a0c06992e92022061c06a809d0a1202c41bf876b01fe1a2c353810081ff4b34344814f25060de460240b18d4e119c05883c3031902c69418c6d0d1202c40c640db815e1a9c06d868b030a1e142d181b724620dfc1bc8b7281b701ec05780db02960394023868901fe109c0ed837f06f205040a7876b171e0b445c68b730d361d6420b928681ff1f3406086890296) (ReplayFast.packedGroup 6 0x18e421f4075811a00840d6800b019a01d41348b1280eb00840d6800b06e62cc429d8377164614bc01081ad0066119c11889a50b5e1a7c352814b046e0f5c3ad8051012a1ad43cc87970d0a1a2431c80750b8e1c2496587830e7604643eb852c819b002c237808d0d3e03341279017264603d40ee83e504c60d5c44140cd8066052c06680510b5e00840d6800b06e6034c06c80f1023b0d8408e85831619047601984670b5e00840d686890c721c2496590330656043608b87d50f2a06d409740f18b5e052c35d820f163e1d6c04a879503aa2cd432e80bd0ed62782066c0330b5e00840d6800b06e6034c2f680cd01b2033e067827f0d7618e432b8e7e81b30ddc00540cf87ae2c32066c3d7041d023601081ad0066052c00581fd02520144046826907ae2c4a046c00b04d200cc0a581fd00a20084094805307ae489458c820f12361a2c1738455114a0592041c2690015016611b848a8043002c1b98020806705b4019800b014e0084011867b00b100ce0b68393001609a402c8023030218e453f80330d12536423392fd06561e5450d8117036a1f5409740598d12542c48c8fcf00a60084a888a7e80a70dcc00540238042053c00c400b80461ae43528053016214bc05880230472002c34d8fe880171a24011800b0c7600c60c98fb70062246a029c6a50046020c02c9063011a014c066801880a7014c597828b1601033602c8083004617b406780830046002c0d98b00811b008c831846d0d72020c0058a85011a00841bd9405156e154c56984090219023604181c91509020e13d85db00b2008c0059063011a29f422b86890726323c0418244811b008c831808c81774d7c1fc40599092008a018c8fb1b71008e018814f00b202ec0118b110d4a03c49a68b62817709ec02c803103b2053c589816d023a2bea041c99910e5016602c80230d4e020c9a6803100b2020c344846701b205740b68b910c7604ca041c0590062053c0b68b01004605740a78229019a10745a2808310e617041354059806202ec0d380590d1a0a5202cc15d029e076409b8059022e4dcc44383c6826f2d3408ec76d01ef210c20e40bb81e200c423181df042a05740a78b090eda02ec02c895b15fe045c45980ac81e305b4018408d87c20082018c0f70b5e00c4078801900421a942ed802317822c44344863b1f6e023448d891d10d222dc437883f032611543e684b308320ea45e8820910160e0c234842523fd03c601880f701e2047401085db0046062c588411d8b5e3ffc3e285db004606dc19c82cf16c503c607881c9023903c635280f700621a2407889191f9e0d9c8b38bd505de2d8c34f9595042503de35280311552459c4ae88f501ee00640108fb714fd03de01886a501ee2aa2018c1d9006103de0a091668063050c07b8031027a1a2400c80210b5e119c01186a70d8640cc48d879510ea04dc05f8139255e0a2c597413980461aec5c88b0103aa18ec0c9865d1c4904de00c802102720142097c2370d3614bc35a81d50dea4b843428251026e04bc08282df27d504e634d813881ef03dc018413da8aa00c60a180310d1204f400c8021150a060435a852f08ce008c353863b03263edc0668f5f14364bf4195891b152e1a6c3ca87d5022e06d447d82370dea1a1409785c725c5050e1239455028607f40c183d718c1060e01181fd05de060c0288b90848f07f40c0824702860f5a123c68908c607f417381808453189c06642138d12091c71d420f80422c3a0fec033003e00820f9c38b1525072600c8020838b08a457d405b80b60a6a053c0a7150d06eea639496836f189c7e641b38b9218bc19a418da50602c20c5c6a306da3eda0b6d28302bb0de40a7811d02da053c019815d0fb60f5c3178395244616742548117000224fc2ca41838d1605720b6c379029e05b40588b190d1600cc58d83d905cd047601980b1168a06ec08e416d829e00cc058886500ed05862f681c8829f0df4010414185aa257209ac42303e5017e20c805e82530a5c04f411d806605b2089c6911c65040635492d881cf11c407340ef8c72540a06ec02318a1036e0fa81ac8167060c27640b183ea04a2046c68910a5016e22687a6803708ec00d40218c72008406e92e9030e1a7c07780b30d121aec3e6846724c2014402d9487268e02c4a6c405b8d121f3423392e9030e4984028819b20224c8c353810501ea38ec50d891b0faa23ec6dc85c701c9008607780b30d4e1a2402d8047158e18e42d780211c76008c48c891f06ee4b2c1eb88e917f2036c618808d02de30ba077c05b01ba18e49749011059202cc353868908ce0b9c71d814f06f224642c78c2a81bb02cc353868900b6037407786390d82246c48e8875107e10743e6872d152a2dc4010837716fd03be02d80b301ba1a9c3448047158e38ec2d780211232246c48f802310ea23a496583d701b630c41bb816f17f203040e940dd816607f406e84570c72050206ec05b0c721f341bf837916e20a4c5bf40db9fa6545425485f700aa30c2066c457028103062d78637011902ce029805b01662a9c2d7863900a6011c5e187cd0d4a4a2448c891d1f9e20fc8b3872d17820ddc5d840b380b6014c0238bc30c721f34029804717860dfc1bc8bb105262f02058c79500f502763538cbe80f714dc9e9406f873e0e7419c405b808e014c03d806f013a)) (q (ReplayFast.packedGroup 6 0x2cea0ecc00b1325074e0058aec8397002c56d41c9801630b20e2c00b17b106fe0058b468373002c52441b780162bda0d9c00b18b106b60058ba4834f002c63541a3801631ea0cac00b175d06360058a008317002c5f8418580162dba0c1c00b17e905fe0058bea82db002c5f1416580162ad20aec00b1865053e0058c72828b002c572414380162d3a0a0c00b18e904f60058b5c8273002c5a9413780162c2a099c00b16ad04be0058ace8257002c61d412980162f3208ec00b188904660058b2c821b002c61141098016304207dc00b181103e60058bfe81e7002c5df40f18016305a072c00b170d036e0058ba881b3002c5d640d780162e72069c00b1545033e0058b7c819b002c61040c580162b0a060c00b183902ee0058a8e816b002c63140b180162e4a057c00b18c9029e0058af2813b002c62f408d80163102042c4591f71020e11c817f2a8611d48b440818d5a078a03fcd5703ee38ba03bc7dd0eb2379a038c6410291016603684c0806f002c01b405780160a3a019c373003e014401980478c9a13fa019c04700664f8400f80510bbe4ba480885eb033603cc0128549084e1f9411583970f4201b41f44047a8ba002c43d85eb2022007c028803325d2066c1d8821d043e193c1bd876b2ad617149af93e10c1a4c5478787a10b2a01c46ac8ac3177e3084604879b0b4e0252019c01f00a24044974819b0762082c43d85c501e61a7c9f082370d6a12f4072867f0b2242ac040945c803f007c134804725ae015c00f80330346153a02bc04725ae007c187867b00b200ca023c01f008e48440cd81a108d620b4952953108f60dcc8ea8917106d011e0058047003e0ddc608875b00ee31ac208854d17c619ec02b407780160ddc608875b0c56172435487db25d24c8c0dc819b17c654444ac895b203220fc42081630bf2201c25487c529261df43d9830d0b3a39e2018c03125d1011e02385ed00b7002c2eb40478016007c1b9837725d2061c02d81b9179a011c5df405ba5d2066c213801f0bda08dc03b8527289650f41c79045028a016a03bc01f06ee0dcc03b92e9030e119c023800b032a308203bc00b0d562ffc3e6862b082e01863ed84672531011e3e6862b0ae9007e00f92d72a624b241a880608043007ca9892a5046a4b5c01091d4803f002c00f804701ba014c56d404780ee002c0234077803e4b940058ae5040a2f8a029c00b018900ce00580c5156a51dc576401f803e00cc0294067881a0d1202ac0670209014e005801f008f17b4a0285d6806748a405a403184b24042011c00b0495007e00f802300431a74127819b202e17b411b80208047007c00590b90d3a093c0cd901701ea00940c3887b0726034c0118bd9185a1f6c31587cd14de544419e857518b2256462f8c09084e20fc2a082b128f6201a011c00b08ca1a741278187202e035443d86a900462f348b3862b0f9a38f422a89570bb2199437b8670804708c4102800b0d522b3c8b384550c561f344ab86710dee176200fc023072620b400f402380164ba40c380230062318c96f8bd88063002c974818708ca51540ca8bf48047002c56d8af70d1e072a010c52f0d6216d434283b31a2d007e91f92a68033002c129400f88d24ba480893c706260dd400d400b8016014c023400b80ee1a9402a800b006618ec31380230032029c1458b30801701540198031004201fc0058083017e1aec0c28bc31f62007c32b400b80fe00c401080bf00aa1a3435286c1123200cc227801900164c2c6188fb10d761142005c03300160d0c0078ac680ff008402a86a50066002c053828b06e62cc202ac0330062015431d862700462c0a02ac07f010a00c40198689001601545b2920d015d015601880330d122a642d7801f0d4a1b0c48f88e9123621d448c800b02de01540e984a906ee03045ba4085806600c458186a50d122a642d786c312323f4c5cd897301062d9203fc00b006200cc3528689153216bc36189191f9e008c17a93c9013a2d92019c639006601de1bc800a80df195c712405f8f2a38da019c6a500661a341ac86c080671a2403786a50d82246c48e88a511f621bc41f8077011a00cc29d801903260d6c018800b0832017c3e687c107360424a1c820d10161cbc38585cb00fe02141bb8c89137a2dc446988d90dfe115436f877f01ad023601186a50d82247441f803100161f34396837715f901de018800b123a20fc1bb81f280df06cc010868900a600c405f86a50d82246c47d80770bda1aec32b806f03263892037c6a50d82247441f891b114a24647e785ed006203ec57f85af05ce198c3e6880b100e115421e87a300de0c9203bca7d0eae4bb2019c6890d4a1b0448d8875006602c4018802300320cca019c0210d121a9436089191f9e020c05880312a220712018c033031a020c01840758a5e427a018c033016214bc03a869d01b607d409586a500a200c47db8032806300cc31880db0062002c48c8fd312e616bc17e80f880eb00c401980db01622aac23386890c763bec19592fd29b201d450d40318c7200c203ac10d037d00c6344803301621a7411b852f031606fc35a86850b8e1a940184033806601d401080bb00ed00ce03a808d006616bc01081ad019a2d2458987dd0d124b2a066c021035a002c01985af06ee0dcc06980cd023a00cc2d780210296033c02840cd9666) (q (ReplayFast.packedGroup 6 0x190405e851b1ee9005e1bc8373025e031400c800508d61df40e880170f8a1d6c02f80bb08360084320804101a6204413f823710924ba49918943028a05940cf91891f9e03ac3e795111306043c0c0405f86f2031400c800500be025620b8411028a023c0e9405f86f2001400c8373025e1df40e88017018a1d6c3e2878508d6010413f814501d6017c043808f826a0b02043c1d3041649247be86ad0fd64f940b2405f818a449c3b580630eca43fc261820b0e8a3d547b482a903c635c428c8f72808303143ad8f15224e1c6c78d876521fe082c8259314804303143ad841b08b21f143be869103221904408894510ea23ec12493db01aa0c842468f151e263ccc2b8401986f20dcc23c80c7025e0314203846b00421f1400c842d083e02ec3ad825701a619040208877258d010641f820b1019008623c801906f211e406380c50eb60dcc097877910362074069869b036e04449c580e91bc900161bc837308d6001423c8cf1018e031400b800310364a4c3929393062e025a00bc77d004100161b98005002e4a4c902804123fa017c916815c80bf4a4c90280410f0a012e009814f0f9a0b6a020c0f90f0a004c0664017802e031c1b98005217a4a4c9008e4d04020104a1b91fd0096033c06f8da68097354c75182d91dc101069498cd91c9a48048fe80f903ba0a9411194cb06aa004200bc373000a48149498379002e008600981d0802f00141bc8145018a0dcc9028e4d240247f494982a529960d5400b8f811c960e847e2401799b208040088223017500160298379000a0dcc00b81d101d61a6c72f9412802f11ac23d8269000a0de4062875b06e604bca6080d3002e3bfc14e80eb036e04440748de2802f001466c8379018a1d6c020804b040202ec00b838700c640dc1568f76802f088c10582cb0b763bb2002c3731cca09f41bc846b0efa00149548c8d08f6093413488170426014c062812f01a60594105930312ae256c45288411e9e490c9e281b6802b00dc0e580c70396014c0078479004202c407d80dd002a105c0cc8e1e802b003c23c80fb002a002401f804b28e24cc485f401581ba003c07d8417001e11e401080b1002e072423b81cb01f6017c00a888302f605e41968331065e26bc6ce82b928e203846488dc3057e02d202fc0210361008e70f8d4702ee06a2010c017039211dc11b901125d24c8ca2e832f2312220c01981ae802f003c18e8380801f023c1bf83770396031c23c847706f60724096800f002e167442480b108b21ae42a98fd7036a045c01081bf00a6055c06e87cb10bd005e1bb808f06f60dfc0e580c708ee11e400788490162072409686b90aa63f5c0da8021037e014c0ad80dd002e030a010c6b926be3f9405781b300461aa4068920e801f07240e5812d038a021c02f92e90d3e404411b81cb039204b40298095004202bc25a80990f2a43746ca922127de114c4418117036a0e448cb8857001d02669fb81d52751025604e85ad0eb217ec04a8ec9022e1e5412e809880bf07140e481cb025a031c058845900a603740ad81111fb6057c04e85ad0eb2062404a805f015d057e6748587015d056e02980dd1b42169c05a869b22ea204c3e68daa825b035406f90110161021e2ce81c50396072412387990f2e1e5409680b100a6037404381bf02b3063c20c815e810f11640c480af00a603742fd86ad08ce06e412581e5030e090443988791fa63f3c0b7886111525454413809d02b60a1c3eb863d066a021c37e817502b1092e3568467036a076c12d92510365079602980dd044601f40ad883910bd0626a88849512ae256c4ae81bf10ea2184443824102b64f7ca8a412d838a04b4010c021092a06fa096d0112646156434f81cb015e1ad4128809100a64f1a048c23720224c8c2ac869f0d6a1a14974819b25ca04b42b28105039e524c0c492e10122180c0f242478b3a1ab42338095201e1d643c2809d0b6602d2047c3cf06ee091c1bf8083049640a4416837b0b6a023c5ea424b905a092c36d837f254a54c4390837b0aca3294127c24f0f25092e1bb837f0d2e4a94a98882d06f6430c2b28ca52a9e52aca8d9211264622141de931f122e40c499d8306848f20b473a837b04960dfc1bb8253254a54c439087930a6a1dc43588697105a430c2ce824f04b2166c08b82470bf5096641688850ece1ac427c882d0d2e430c8c592a708963312127c6b109f214d437c8697049e4a92129d2a52a621c843c985350df21ac434b882d15ae13e4047824f846e40a49d48685295640d413a424b86f60ddc41686b101062f0427c8885184e4dac597864d0ecd091e1f580df171d08d631a83dc84571be45f7828883a34a940db8785025d024668891a50ad101ae048806a809f05149749011030e035402781cb06ee03140e88373025d074622a81d3081a0e143ad827f114e0e943be88b7292625143e2820b1011013e0a281d1025e0c2c22a884902ca013c0e941d1828a074c4248165006602ec10581d0840311e47518d53040238a2114c0530285087e8e2856a843b1dac1028ee8842b524c60d901084270e1c409841f2a3d083e1c38469083e1f941fe82b710cd027e0fa823f214d002e005809e841b002c153420b801634fa104c00b09090816005956a818f002c06341fd801647e20f9c00b1a59078e00585b083bf002c58e41dd8016) (ReplayFast.packedGroup 6 0x63c02f824080ef08e434d80750b8e01549af8057017e050c34891c7033221dc47e87b70f9a36e407e81390bd21894077811901ce12342d980ab281d01a60c780750482171c02fc87711fa0f22007c057029614ec02f811100c6003c9af853b0016015c0638055262e01a4095815d081601ae23c8d9c80d31854001400f80ae017c031853b02960444007820900aa035c22a8269262e326405881ad08ba0e14950406381c2038c007405f80be4c5c6bb8117028e015c9af853b00161adc23680692876018a034c4ab0359018e03180b108c21f740b3406388ba162c3ee90971ad5017e98b805700aa035c07086b706e6069c06e858b12b621841e9405780aa4d7c01b81450176212406986410f9a015c4af894b120205541e481d30cce48348b381ca80af22ec19f931703a5015601b80531aee09a498b81170396074c1ef804b825e0dec2d280c4808b4c5c0d640418f1a0b7201ece731b1607dc7244039800200c63ed87b48053460c9054025853e00940fb82031cad00966a781fb1a79008692c84a11fc6004a00cc419288d005e98b8180802b17440d74011858a11a41c38697105a207c33b90590701003e072800f16c200445c286a92a8606d43ed80d1001e2d848b38014802300445c1800f16c24c5c5c0935f15fe18fc0078b61082601dc00ac26916fd00460078b6104320392007c00f105a0392007c00f15fe00440729531254a1a5c96487210f26553c5c086f90ee21dcc3f487dd1a4e3f1c3cd8b7f08d6440435892c301661a12008ce7501c9003e007846701ca12545c280058c960012007c00f170600443ac80e5105a4a942198e752a9e4cec77440118d620392007c0e5092a13fc5c240058b720202001c0150006003c00c837906e611ac0208011023200140788017047e4ba49728031003e0684808819b0042042407a810d0d5a103405087cd040a492200bc01700a6042200bc0f9019e037c078840d070a070a002c0c706e603e400c800506f211ac047810908aa09a4079823108ce005c06791c710e621e47e78039059a2104981835f06ba017c10280c10b5a500c18f9468802f0de400c837301f211ac01e8005011e042413480f308ce08c422a823725d2007c0d09011030e04340b187cd03b600943ea942526060fec4ab895b07060a6c45b884110a20eac3ca9485063e03043d7864f13b1004600c800506f20dcc23580570022005c01e804525d2007c808805103b600a42828055034208dc01e8025284a226a012c01f00a2076ca1e8401020a00941af807a808b11ac00c80c7007a0014047837906e601143b5841702ba035c134816d00961f543ed803503b6451a025c45900024c0c893874312ae1d9443a87191a32012a02fc7d50fb600d40ed9508808b105c04780c702ba035c3ad80df057242fc6d28cd7284a53c40d280010fb600d200bc011082e08a2008c057018e0064002837308d600440ee875b008a017c9749323002e050c966854b0555005e031801680bf1d6c1b981dd003200141bc94dd0b06050c03183871a0640dc6ac4045a02204dc06f8db31b8e09fc03181428023006402f80112a1e001400c876b008a02a4a388d471b3a0d740a68df6808b1dac2358019007a0014047813f004a099c0eb8e16807b08ec13c94250399004600c805f06f20dcca8791190ed60de41b981110d360064002846b00d200f4085823d062a14cc00889950a2615b44888cf88023023c70b801128e100f60888045007a088c116851528e224441aa9377002101a6002801906ba0324133947080bf00641bc801f00a2076c01485052a1d0156808835d290e01546ac4057803200141b980c700a6015c20b815d0b0610440d340579cee015c13f94c3034d015ea61812a80830054001800f003200141b981f50082017c0f9806900a639dc0ae812b1bda015a034c1f500be07cc0298e7704fe069c9b5805784d2015a02fc0f901e2104c029805b26d6042401080f3031e037c09d8e1f008a3672020c0150006003c00c837906e6014c020805f011208fc0fa841b1a8e02f4a6e875b1b3a3a8406f80e1132a144c049811c80bf08fc0fa81590211010600780150006014c1e681f5018e0064002837906e6010402f8109019e106497490112646125408680691d4208141b1849c80d3142c3b590ff098612d4745828d1d35017e02f80d70b06039202fc05f28e203fc85f405fa5d201ac4cf82b90a961002020c02108360104424901100ae5022020c26903090086067884901e5005e1b282c1070e08dc10382a1206e01a46ac4003801e00541bc80c50006005c20d80ba802f000c1bc8019000a02540624003802e0064002837906e604bc0628003028a09fc78b846b08f604bc062827f10261f3478c400386f2031400b8019000a008405d800305820f2c3e2875b1c0a204c1058087224e3bb2001c019000a000c1e28379004202ec00b813503a60314105846104d208443ad8165061a4c0c3ca8959117e25c2001c379004202ec0028019002e0314001846b23120c541aa852b0082204c23d40419abe0b1c051876a8043008400c800507961f141bc82c103a603143ad924904d21ab40b24021803211ac23d8379018a005c0018019000a11ac01093bf078a0e641c181d3041611841348165037a42649814021818a000c8c4835503ea03144098d5f058e)))) (q (q (ReplayFast.packedGroup 6 0xc3c189408788d2001c424816508aa15d4062842500061ab4118879b257a19c44ad88b3087500ce003884902ca1ab4118804f08d2051411b8033025e000c22a83430ce240441c18453042a46945f740618d560182042c37b018901c6001807106fe014c0b24071868600dc1c0405f81aa405c04b40158a7a516a008c08d0106017c038808d2a624a943908697105a004404a8087002a02d405f931507721d8c04285c324f209ba042c0150e65017e038805f0022025400a80ab01721a4c8be80a715bd01c6046882d002202540438015015602d494080850172347c20e8c2e80bf021c00880931695004605380af012a0234043882d00220054055800b1512347c8e38b348023119c356808d2a621f3c952882d012a00540558191258e090c24a8071013e004468f8041041e30fa008c08d002a017c1b9837b00222af4a2a8c02815f021c58b8095011a0054055882d03224b1c5e38d1f17da4a040538aae812b0234049809501062f7404680950106021c58b95310f8a21dc47e886f10e63f3c00a80ab03221a4432085e50cce02bc55788bd17720ddc8b38bd2815f020c416837900f203445e94095811a21cc7e78fd3015e02549b992bb022e1e541b9929d254d02be04988731fa6029c04a8adf0ad6312a053d29b0119025643a8087012a036400540958c520232049c08d105a0e4c0438015015d023604a8087026600540a5820d0036106400b818b011a109498b80cc811b052c0438133018202f4102876b0112024c6b64087811a011c04692c9010d023604680d3018e029a069c08d06fe0872046c08d105a005401b801a811b0054055882d00d6023422c842708d200dc0038003069650140c5401581b6038c96480e301b6034c7c386590d5e11a446892110d3a08dc2da852f00ee094497780150a4e107c89740e381a6036c04386af105a4b4c21940d381a6036e424818b006e005c05340d9a6d611fc04f40d3905a4a5491f836e80431e44010917481a3162c04f40cf9cea002a066c65b19063a7a064c0cd1f8203247e440cd819a1fcc3ff8fbe819b3f0c3fa8fba81931fe47de40c3a53600da05cc41d18d902d60c3921104ed02ce012800a816302c409b8199028502c60c9819101ad017e02f8c3c8157036c41680db01564b2403c80ae815702ac5b480db08ce1ab434b881f0462027c04387dd0d5e011c93b80010dae2c149a186110c06189482981bd0292394465d8685111217542ee85290cdd02be13b81528157020c06d409f834620b40d185bd013e2e7c0d192a50efa20b457380ab1a3e0dcc63b808318a61a4c07085a70be22f92055cae7013e2e7c61a80df034620b473a825e813f068c95295310e4220b404f8e75049d027e0d1902901aa21245f2882d15ce347c1b98c771242314a010d27d020e008204ac037014d021e25787db18f1013e027800680d7027c01b801b00061e6c001809f006e001ca2a8373084e0254162806b1d4a3dc4a87406b80d6025416280ab010e05b2035d40500d5025604a935f00b6501404ac37b0156042404f80cf006e001c04a80f2815b481c0c240ab813e00dc054c053000d028e1c384692989027e01b92e5006501ae9af805a803701ac003801b030a028c91181210005012e03380028037001c00d817f00a61edc0b6401b800e005ea2a8002800f000c069801702ca001c0a286ad01ee459a003c0d3002e059400d81d3009607643cd847f24424fbc43a81250246107c2348387036a0fec1ff87510d22516c1228187032e05ccace8007228621b40b0404b870e107c23484390d5a1e6c9f781b507f60ffc15187d50151006e00b816501a60f34001820b26d61ab4a3b879b017606049f7801b08b2012a00dc691036a459c4ac883f12ae21d42d280c5086208bc122818702060dec053812f0eb219c41e89464802f02b40e980ab015a074c050801712ae459c001401781a6064434881f511f6006c0a283f1002d006e069869100361f147f8809e8037107c1c3846d04725674a8f83c52a5604540d5959b1b6a1d44007808f0fce39a437c82af247a006a056c0d3013e000c2d280c50f36028423087dd104e256c4598959203208bc1bd812f08b20c2c338834d07b60402055d405017502a623286751055028e3ee81ac80c7052c03140a18d52027a035c00f00b5018e031806b0239027e0078180813b4c9c19f409982da212406b409780d6038c4248182812b087c00140238112008a049c479018d023e37586fa810f105c07940818102106420b81188103042420d814280f71a5c01b40778d2a14bcac6406b80d606dc07480d280d7038c06f80d880bf0c7402f8acb01be2e9a034c73922c5017e0318aca80af0dec3b540558d9a41c2022c083001f212402b800f01b208e434d80750b8e4d7c09b805501ae011432087cd083211843ee81552532251432f848080af017c02b805526be0dcc1bd8003018e11e498b8265017e01a40a181a70212103c04f406980d204e4141811880d3063c05c8e1e80bf003c02b805526be08e403480df02ba077408e869b00ea171c02f841c80d3003c02a935f047201ac0ae81dd023a1a6c22b806880d7003c02b814b00aa4d7c06380770016053c088841900d501de03b82390d3601d42e380570296015403d91c710e621e445788610c1208346748117028e02b406e407b88b2) (q (ReplayFast.packedGroup 6 0x3e8401d8f8d0b0215fc30b80ef1f3900ee37386eb21f643dc052402f8e361c7c38e802f027e04f404d8d611b0200ec82e806500b9026e09380a080bb222c7ef906b013643ec0528d91079a17b49d2402f8e361c7c38e85810afe04d401780111de6160438d871f0dce042c02e8e968217384c707903d023d017602e810b1d1104d6698813b1ad1047e08580ef1d2d042e44a903f20ba3bda077c73900ba3c446f8407b8ec2005400983010e3e1c7438c871b0e0a0b147c28f1d1ece3e0401d830305da35cc7ab80d31ed616042bf8e1102163e0a00ac013023e3b4a009c11f0ec201ec009801480f71c6ca98406381860442009c71b0e3201ec2858037000e004c32e806b0222018c6d0407b8da204d200ac11f0e3e1c7438c871b0ec201ec2858037000e04d40098e7d002a01ac08880630606376469580111b99005602f800b017e03bc0f78014825f04bc7574127819a049c2fa413d827a363a09fcf5b01a635a209ecf9f01a63eaa09dcd731b1a363c6bd8d6100ba00ec7f040cd819a039c0088f8c819b36040668d7a8273034c7d340a580ca029209bc607236d04d601b80130b8904ce8c58658825f35340698ebc825b35240718eac823f1d8407b871b018654c4003410f823e043c6a480f11aa1043e060810e825702e46a8410f9d6603d408741299aae3aec093c0d31d890496aa7881e80631fac0008d450061048e0748d4c824302e4774411f821e353208ec19103262d92072cd4f01ca352a08dcfbb01823eba059c0b31f2e3ebc07a8d86816702cc7c980eb1af502ce05980111b05035e0578ede818f107c1c394830ed63b941768990816b3b4c07a8d56815b3aec76980cb1d8902a675d8ee901e23b4a053c0a9014e3acc0658ec0814f03c406d8eac8123063c00a405f80be019a038c6b912f5017e00d805f006e001c00b818480cf00dc003405f8006003c0ca86a9280a04dc8b38959107e024c06b87cd0469012e094814b031a000c03380c706860c2c02f877d0f0a11dc23c8381023a060c049869b002605b43e284550f36012c11b92e9030e01c41709167023e046c4ab88a5116e0244191844304660a141d486870832103443581df038e007c0e78cb88123459c4ad88b30f3604a4049816d08aa119434d830b068619c494f838302fe114c1158bef06121ba437883690fcd01c611b852f00261a6c04986a10d52415c34280a7095a4c548d284890fee1e84048404b82521e6c22a830b0686052c0fe8fdb00e21aa40538ce9009501c68b3895710ea02b2033c0c708f211dc094805f00060c2c033818508b20c9c32f87fc80cf04a4185807102da115419488a30f361ff4033866b0169047602f8da7018e11e423b800306161e140c180930d3640440b681fd08aa1e6c9c6804b817203dc3d88933009602d605a817e80bf052c06f805f030902a675e8eaf01a23b22030c11d006e0474030813d009e050c005827310f604da030c11d006e047409e81dd015221240ef86ab000e18ac04981430f9a5444030895d0102221c9ee8377037d02a608e8007027a04dc06f85870152050a08ec501001503e66c580f91af504666c38d8b01ca360208ac1151bc2375c0668dd0822b04546e780d11ba9045607280f91b95007e00f8050821f3b2407d8eae821b04346a48d5101a2352a084d17f021104360868eb301a63b02086c0e901f63ab2085c26d0e7201743b78895113a1c047044109a1a61002083c0150131041634c801f24660142081c74b2991040604a80b90f6503f607e82211af903fe07f8ec11daa033475940ff81fe039407c8eac81ff3afc0688eb081fb109c07e401b8296006a07ec0370036086c974401189c2004207dc4e3002103e626f801081ef16b400840f589ba0042078c4db002103ae273801081d3135c00840e789aa0042072c4d30021038e268801081b7133c00840d9899a0042069c4cb002103462648010819b131c00840cb898a0042062c4eb0021030627480108177139400840b98eb20042038c84900e1028e20f80a280d3143c6fa405d80ba01a203dc07b104102d623281c08167136400840af8c7e004204ec18f08be06f404e865f093d027620c809d09221fd417440ab9aa23b240a88dfe814f00d440f40a1818e001a045c08b0021027e73a836e812f089405940958b420042049c037009d01ee03d8697009d0236008872b1d75021e3919072802b014c043843508ce11940b680dd001e46bc0a081b50d521f6c00a408780a6005c0b6800f028218d40018053001e0504922895b1082256480c87db0d521e6c043814f0b4e18547fe815d06f60422043c6b908da08e434d852f0d0a171c2fe40858fb60602027c053000d00ce2478010800f02142348033083e001c001884902ca0e1c11b804f00d64f8c7938087078a01443cd93ef036a3d243f28126809f00cc0428003025e0c2c003804f06861a7c97283132022021c0658d9517de0144a6a82270a6a045c97040878176001c424849502c9013e356804e810b074c23080070d3e00cc4248fe702ca02ec10581bd08264c0c4ab89592042229445f883f01aa0f8c320843702aa0fcc3e280c510420ddc1bd877d039649fc097404f81420592019c145009e1f3401980bb0c82064c003884902ca119c20c86ad25321f54043812f011a4af44ac883f0e5a0212046c0070396) (ReplayFast.packedGroup 6 0x1bc08c80c501ce3ea2037c097002101a600d8011007b0544064401b80d212a401e806f12a2006a034ce5d00d2052c6c081ff00df0244030c00900c101a60a58fa680cb035404f814680b30f540894047804603fa01cc05b011900c60188dd31bae03c46e540319bb603446e6402b818602f2011c0090cb1008630781ec803f54ac89a401d80961262006c03b010a0082004c0470292026c09f80c3001a008c00480cb042e449400e830302b6029a00ec0cb0ed6522405380590e9604b2004c023001a052404d801f132a0234004800d0292007c10b813f0136011c869857f0b02042400e8766803f00c400481490136011c011810d21a6528c006801f23f633fc01c401f8292026c0118031021a003409380470b02030c00f837b02222214015800080630524011800d0136004e00987450251008e0a4809b00464d0c08240238292026c00681f5024e01a2006c0090292026c023805b0162019406d800d0046085c0714023808e052404d80090162019406d800d027e008c0ac90728047011c0a4809b0012016c058806501b600340378022801b4674081910521a60dac00683072a7e00c206dc065029202c402d80c3027e026c02380cb042e449406d80590a5e03743a58d1681b7052404d805b01b6019602380c3006a052402d8009013607d400a80690196085c076829100ca029a076c05b1d3a46fc20187fb1d91032e065814b021d01a603480ed029e008a07ec7db0aed0026061813f0292026c0238431084e03f43b580090702041419d803080131dac79482bd05761b9c004912d0219007e02380c3003d04fe235809906e64b0c09380f8814b02942ab8684825f008c679810c824711e404040e581ca354476a80e71d81014606180508047008c0ab40e3805204f409f80231d92048c81240cb819604ba06dc0a7005300bc09f402381b6038c0608ec0801b00ec011856724b2054c00680090051055e75e81231d91040e081815682bb35ec0608f9a82b73b4c77480f101823aec1b58d56814333ec05040738a5e0274039813e82b342ac09f4157a33e43342528cef0216420401d858882a7156c9b2412da30a005a06dcd5101b6352a06cc15301b204b40718d8a82a73ed47d180e91b0504b606d80d8819704b406580f51a95028602780a520a201342b1855523421a14375815302fa02842e94155810a002a0a9c04d204252520a8c08503d5025e042861720a2025a03bc60100ed008e0118077009244b437586e71032174a0a7c00b0142129209cc05b024d03b62888e6081b33ea40608d8081a7034c0768d8101b2360a076c0eb01ce3e8a069cfaf1b0e038c7d3407b809603b2008c07b00223eec07d8f96819b3b1406680d101d235ea066cd8b01a63e6a01ec0cd1f2e04e46c3402780fa009c060803c829b121c83240e581ca03140748ebe82971d140094091802601943c340078122001a02ec05d000d05266be8006819f033c00341478776001a02ac055000d01de03b80068107020c0034005800a001a023c047000d051629c8006828710cc00341418bea001a09fc299000d04f6171800682770ebc00341358dc6001a093ce75000d0486a968006823f54c4003410ba53a001a083d0d1000d0416952800681f34a9c00340f38daa001a077d0b7000d0376813800681ab1abc00340b18d96001a052c6c9000d02863268006813f192c003409d8d62001a04dc651000d02664168006812b16fc00340938b72001a042c5b5000d020636d800680d71b6400340678da6001a02dc6d1000d014e3678006809f1b34003404b8d2e001a01dc695000d00de7c38006804736ec003401b9c8e006c69d8d408037080c0ff8e18802f430c003401581ee025400c40138ed6004c3b1400fa0de00247f6400780ce000c00d8037000e01ac0424007800e0184007801703bd001e01d8053002a016c01b8006802b052c027803b001e001e0838419000607d40a58015000e012c1bd802301e500ee02981f50006005412a80810296000c02980bf1c3e001e23c80a08007000c0a58007013e0282003d23f000708dc0019493000e026c23b92e9202243a419783131a21001e0a5882d000d000e416814b0006001e03580068007026c416831d007621ec3be8093109208fc04e80990306169c001923127da1e6c32f866701aa1ebc1268935030e23ec64e4003905a000a04ec82d002d026e416809a8103020420c816d28aa0ddc06e409b8296001e4248007010b02140014091a49e207c3c787bb0aa10216a2a804a802303140088f9a80f703e46c3406fa1f2088a032c76b00263b9200cc01915c2001c416806500f22ba2032c00700de2ac435687dd260625644ae9019110e52fc0c0804720a6002a00cc06f156201ec0058085153e063c04e8ae908d2119c032801903010216003806f156201ec0058467083248440c39447030237b4574846900c901ee003807b25922ba203dc007105a011c082818105ae2a7a037c083000d0196003882d0d5e13e4219847b0c964df409040018fd60214000405f8232361c6fa80cc80bb192c7c8403b80161e440ee4037a80a00dc0278849017e02c498b806f0c5620ea017c76b002639ea016c00709620dba00ac09100bd004e03d801500260c0438f871d0e361d8416280c306060bb40178d7b1f3e3d64792802d20ba222c7ef906b0e7a))) (q (ReplayFast.packedGroup 6 0xdec00c40058002001c0fa81ed013e022c30280110096041408f80910e42321c02a80a500250006002800700064ba400881f5004a003c01b808d0c82000404b8da28003003c32080110006001c01281f525d200dc046837300fe0002007c011001e0194057808b1a9d003e008800303e2048c00781710022024c2c080530116017a007c46d02e2001c0fa80f3008a15ec038400781060014007800325d200440038017003e10940108b6516be1d6c3e680151a7215e469b4021800a005c320800300223894699808b002a027c5da82731779007e00b80031c3d005e0028016801f001c00284190836000c9748b65176a06441bd83770096041408f8099196e03e439087d3007a14c41444007813201e2001c09903ea001c00180be800f000c0078007083e07d4a959047224a0032003c00f003e001c0fa9449001e0084a9590ad00460dcc051800c8047003ca248023023d008608f9449001e0dec010802380d200348a180668043003c003801f8046035a00cc76b0255003e08f83bf289200648b280d7002207d400787f10c1e031c0664019802207d400c8281028900660088019009a051200cc1f5292a014200bc00302390046008804b01320172008c1f500560dec17f82eb002e11a4008904b2622047c98a8105008203e2008c01703ea00ac17b800300221f9400f8517023e469404c807a8023020c0fa802b06ee01dc181808f0021005e0fa8083002e01b401990c90132003a00bc00303ea020c0158377060601dc006837b015201f400b800303ea020c015837b01520ddc03b807d007e398200bc03f000a0dec00180a7012e00c401c81148023010c201813d09450036257800501f9001e01d8016800b001c00c8005001a02bc008876b005e016424a810500ea4d4c1b88046800b001400c80af011600443b580990606355a008c0b91dd202e476a805b0021006603080090016001404280190021004e3b98792802302e40538ec8800f001c11f800d0026004401180370025004601b852f007619cc04280090042032c035814b097a460c0148c8719a200440394021807602a4024808701b90076297808500760264083800f003a0084838860f03ce020200ec023020d004e11f8063014e0024005808b006a007401686ad013602e46148377002500d60538daf006a3682006c0930121001e006800680271dac0158d50800f024400980090016022c04c80071aae002412a809d001d001e08280890132015c037804f000d0226004800b0116321c1bd86e480df0024037837b005500d6005808b015e016c6d18d4f011205a2009c04b01260484004809f001602641b98495047e01d40098c60801b00340934029810a02e4050400d8d5a003400280350fb65444a5d8959022e406409e84a902d5005e04a8016800300046a74019829600a2003c4bb009615f400340138032004a000c7110001004e0098000803f030c00f409d81860532003c09d000d000e00180008153030c0dd40a781ee0002050c0ab0001022e04580008137295c0004097833a0002048c09d0285023606181e8806b030c01a408981863db2040c0c314bd01fe06193f280ef030c9ff4075a8aa0002039d36d0001017604e80ee807b027482b4033818602da016c0df0001007607080008033169c0004015811200060418015018600040164015800200cc004800b0132006400e80148033030c08f87c50132012c00080190d260024005805d007a0602019c0c30002002400580191522026408284950efa06040198933000a0402019c6ad08ce3f4c7e79515104e06d43ea8135001d005606180010032005401980af02823aba032c09d027500060008037013a019404a814280cb008c01b809f01720264061809f001201e400781e103ce149c05f8c8f1c9222143b54027a24a08e403940018002009c010c09d010a14bc004803b01320944032810725ba00842c9406580ca003a000c0c3047244940008073807614bc838803680df04bc072406b810a038a034c04b0249019e004855e809f013c8c54059810a01ca010c0090041014604f8d2e809302148ba404780a22e42021c403008d00fe061810b027a14bc042803b0ae615bc78f82610682321c2e78074807b064402c843524c1009e06180008027030c00580e10322377c1618e4480230124098400588ce0012007c043004e003c0fa876903ea00f401380c30022003c009803f05e60232009c0131cb9010e013800902a900f68a9800e804f002406780c3001e004472e8081015a02a40368305226e004e75581f91c5d0046007801121ae047a008c081001e010c04284a0801f003c0048011004e00f40098ee8807b003c008804f001218943aa803d019a325c099403d81f60502013c0a1003604e4005401b80fe3972008c00f00221d5406c8d5700121d5407d80c11f26346c01380090035009e03b8658802300446c580271bea02d46bd40278022362c014800f0076002401340119da6004401e80f51d7500f60078df5005200246fa803b004f04dc035401181ea00240ae80110037002c82880268023003c00486591a4a01dc06c400f8022034c059800f003600f47da80eb1b1500f606280bb1b05006e06980b3001e046c6c3400f801e0354033803b1be9003e083800e8023006c00880691f7600f46c380e9012e3e9a034c01b00d2) (q (ReplayFast.packedGroup 1 0x27c004801d0015000604180050002001c0018011001e11e402d800d1a6a027c053400f800a000c008801a800b000400381f503da027c0458011000a) (ReplayFast.packedGroup 0 0x400480610016009c00080610292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36840 : (runProg 6 (evenMask 217) (s36840,get4 s36840 0) p36840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h88 h96 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u96 (R u93 Z1530 93) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3067 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z579,Z4233,Z579,Z579⟩,⟨Z1410,Z5327,Z1410,Z1410⟩,⟨Z2217,(R (R Z7080 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z147,Z3462,Z147,Z147⟩,⟨Z895,Z4735,Z895,Z895⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2324 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z289,Z3715,Z289,Z289⟩,⟨(R u88 Z1033 88),Z4907,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1851,Z6506,Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z7494,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4001,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u88 Z1250 88) u120 120),Z5090,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R u103 Z2010 103),(R Z6855 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2744,(R Z7726 u64 64),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z611,Z4295,Z611,Z611⟩,⟨Z1441,Z5385,Z1441,Z1441⟩,⟨Z2240,(R (R Z7192 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z175,Z3512,Z175,Z175⟩,⟨Z934,Z4762,Z934,Z934⟩,⟨(R Z1760 u106 106),(R (R Z6110 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2382,(R (R Z7438 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z308,Z3762,Z308,Z308⟩,⟨Z1114,Z4938,Z1114,Z1114⟩,⟨Z1867,Z6658,Z1867,Z1867⟩,⟨(R u113 Z2553 113),Z7524,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,⟨Z1323,Z5129,Z1323,Z1323⟩,⟨(R u56 Z2042 56),(R (R Z6938 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7768 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z692 u16 16),Z4384,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),Z5468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7243,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨Z194,Z3577,Z194,Z194⟩,⟨Z986,Z4793,Z986,Z986⟩,⟨Z1815,(R (R Z6294 u16 16) u80 80),Z1815,Z1815⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨(R Z1146 u94 94),Z4969,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1937,(R Z6778 u64 64),Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z7553,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,⟨Z1353,Z5208,Z1353,Z1353⟩,⟨Z2069,Z6956,Z2069,Z2069⟩,⟨(R u113 Z2934 113),(R Z7841 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z767,Z4495,Z767,Z767⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5553,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2298 45),Z7309,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨(R u88 Z1016 88),Z4829,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1833,(R (R Z6342 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2494 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z383,Z3973,Z383,Z383⟩,⟨(R u88 Z1183 88),Z5058,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1962,(R Z6805 u64 64),Z1962,Z1962⟩,⟨Z2670,Z7618,Z2670,Z2670⟩⟩,⟨⟨Z554,Z4172,Z554,Z554⟩,⟨Z1382,Z5241,Z1382,Z1382⟩,⟨(R u42 Z2157 42),Z7016,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3074 60) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z588 u16 16),Z4254,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1415,Z5335,Z1415,Z1415⟩,⟨Z2221,Z7086,Z2221,Z2221⟩⟩,⟨⟨Z158,Z3467,Z158,Z158⟩,⟨Z904,Z4741,Z904,Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨Z293,Z3722,Z293,Z293⟩,⟨Z1042,Z4915,Z1042,Z1042⟩,⟨Z1855,Z6518,Z1855,Z1855⟩,⟨(R u49 Z2524 49),Z7498,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z465,Z4012,Z465,Z465⟩,⟨(R u93 Z1286 93),Z5102,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2016 103),Z6869,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2768 126),Z7735,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z615,Z4332,Z615,Z615⟩,⟨Z1447,Z5422,Z1447,Z1447⟩,⟨(R u42 Z2244 42),(R (R Z7197 u16 16) u80 80),(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z182,Z3531,Z182,Z182⟩,⟨Z959,Z4770,Z959,Z959⟩,⟨Z1765,(R (R Z6174 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7442 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R Z323 u39 39),Z3767,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1119 u24 24),Z4943,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,(R (R Z6716 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z7533,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z506,Z4083,Z506,Z506⟩,⟨Z1330,Z5152,Z1330,Z1330⟩,⟨(R u56 Z2047 56),(R (R Z6942 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2852 56),(R Z7786 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z696,Z4401,Z696,Z696⟩,⟨(R u93 Z1490 93),Z5509,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2262 60),(R Z7282 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3594,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z992,Z4801,Z992,Z992⟩,⟨Z1821,(R (R Z6309 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2466,(R (R Z7462 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z347,Z3861,Z347,Z347⟩,⟨Z1167,Z4979,Z1167,Z1167⟩,⟨Z1945,(R (R Z6783 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z7559,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,Z4140,Z536,Z536⟩,⟨(R Z1358 u94 94),Z5213,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6988,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u60 (R u42 Z2960 42) 60),(R Z7852 u64 64),(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z774 u80 80),Z4567,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5592,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2303 45),Z7316,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z267,Z3656,Z267,Z267⟩,⟨(R u88 Z1020 88),Z4840,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1837,Z6358,Z1837,Z1837⟩,⟨(R u113 Z2507 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z392,Z3979,Z392,Z392⟩,⟨Z1190,Z5063,Z1190,Z1190⟩,⟨Z1968,(R Z6817 u64 64),Z1968,Z1968⟩,⟨(R Z2678 u124 124),Z7703,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z559,Z4198,Z559,Z559⟩,⟨Z1391,Z5252,Z1391,Z1391⟩,⟨(R u42 Z2161 42),(R Z7033 u64 64),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u60 Z3078 60) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z594,Z4266,Z594,Z594⟩,⟨(R u60 Z1422 60),Z5347,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2225,(R Z7127 u64 64),Z2225,Z2225⟩⟩,⟨⟨Z162,Z3495,Z162,Z162⟩,⟨Z920,Z4751,Z920,Z920⟩,⟨Z1725,Z6006,Z1725,Z1725⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z7416 u16 16) u80 80),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨Z297,Z3738,Z297,Z297⟩,⟨(R u93 Z1076 93),Z4923,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6546,Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z7513,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u42 Z472 42),Z4028,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1304,Z5109,Z1304,Z1304⟩,⟨(R u103 Z2024 103),(R Z6883 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 Z2780 126),Z7744,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4351,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 Z1456 96),Z5437,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2249,Z7202,Z2249,Z2249⟩⟩,⟨⟨Z186,Z3538,Z186,Z186⟩,⟨Z970,Z4775,Z970,Z970⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7446 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3823,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1125 88),Z4953,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1905 109),(R Z6747 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z7537,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z510 u106 106),Z4100,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1336,Z5193,Z1336,Z1336⟩,⟨(R Z2052 u39 39),Z6946,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7803,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3361,Z88,Z88⟩,⟨(R (R Z721 u80 80) u94 94),Z4424,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2286,(R (R Z7297 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z999,Z4813,Z999,Z999⟩,⟨Z1825,(R (R Z6318 u16 16) u80 80),Z1825,Z1825⟩,⟨Z2478,(R (R Z7466 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z360,Z3875,Z360,Z360⟩,⟨(R Z1172 u24 24),Z4996,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1949,(R (R Z6787 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z7582,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,Z4149,Z543,Z543⟩,⟨Z1363,Z5223,Z1363,Z1363⟩,⟨(R u109 Z2122 109),Z6995,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4599,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5619,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2313 109),(R Z7382 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z277,Z3674,Z277,Z277⟩,⟨Z1024,Z4862,Z1024,Z1024⟩,⟨Z1843,Z6378,Z1843,Z1843⟩,⟨(R u113 Z2511 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3986,Z406,Z406⟩,⟨(R u88 Z1228 88),Z5073,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1973,Z6837,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7708,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z563,Z4208,Z563,Z563⟩,⟨Z1400,Z5272,Z1400,Z1400⟩,⟨Z2197,(R Z7067 u64 64),Z2197,Z2197⟩,(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 (R Z3205 u125 125) 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z601,Z4280,Z601,Z601⟩,⟨(R u60 Z1429 60),Z5373,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2236,(R Z7187 u64 64),Z2236,Z2236⟩⟩,⟨⟨Z166,Z3503,Z166,Z166⟩,⟨Z930,Z4755,Z930,Z930⟩,⟨Z1750,(R (R Z6041 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u109 Z2359 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z302,Z3758,Z302,Z302⟩,⟨(R u93 Z1088 93),Z4928,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1863,Z6606,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z7519,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u42 Z478 42),Z4032,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1315,Z5118,Z1315,Z1315⟩,⟨(R u103 Z2028 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7755,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4373,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z5448,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7209,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨Z190,Z3566,Z190,Z190⟩,⟨Z982,Z4786,Z982,Z982⟩,⟨Z1800,(R (R Z6233 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3830,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1133 88),Z4960,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1917 109),Z6761,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),Z7548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,⟨Z1343,Z5198,Z1343,Z1343⟩,⟨(R u103 Z2061 103),Z6952,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2916 u61 61),(R Z7811 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z746 u16 16),Z4475,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5527,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7301 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z255,Z3641,Z255,Z255⟩,⟨Z1009,Z4820,Z1009,Z1009⟩,⟨Z1829,(R (R Z6330 u16 16) u80 80),Z1829,Z1829⟩,⟨(R Z2485 u80 80),(R (R Z7470 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3883,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1178 88),Z5023,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1954,Z6793,Z1954,Z1954⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7596 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,⟨Z1370,Z5230,Z1370,Z1370⟩,⟨(R u42 Z2151 42),Z7009,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4675,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5666,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u109 Z2318 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z284,Z3707,Z284,Z284⟩,⟨(R u88 Z1028 88),Z4889,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1847,Z6422,Z1847,Z1847⟩,⟨(R u113 Z2515 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u88 Z1235 88) 96),Z5078,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R u103 Z2004 103),Z6842,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2720 113),Z7719,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z568,Z4219,Z568,Z568⟩,⟨Z1406,Z5314,Z1406,Z1406⟩,⟨Z2210,(R (R Z7073 u16 16) u80 80),Z2210,Z2210⟩,(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3068 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z580,Z4234,Z580,Z580⟩,⟨Z1411,Z5330,Z1411,Z1411⟩,⟨Z2218,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2218,Z2218⟩⟩,⟨⟨Z148,Z3463,Z148,Z148⟩,⟨Z896,Z4736,Z896,Z896⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z290,Z3716,Z290,Z290⟩,⟨(R u88 Z1034 88),Z4908,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1852,Z6510,Z1852,Z1852⟩,⟨(R u113 Z2521 113),Z7495,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,Z5092,Z1254,Z1254⟩,⟨(R u103 Z2011 103),(R Z6862 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2747 56),(R Z7729 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z612 u80 80),Z4296,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5403,Z1442,Z1442⟩,⟨Z2241,(R (R Z7194 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z176,Z3527,Z176,Z176⟩,⟨Z936,Z4763,Z936,Z936⟩,⟨Z1761,Z6114,Z1761,Z1761⟩,⟨(R u45 Z2383 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z314,Z3763,Z314,Z314⟩,⟨(R Z1116 u24 24),Z4939,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,Z6666,Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z7525,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨(R u56 Z2044 56),(R (R Z6939 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2841 56),(R Z7775 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z693 u16 16),Z4388,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1478 29),Z5475,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u60 Z2259 60),Z7265,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3581,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z988,Z4794,Z988,Z988⟩,⟨Z1818,(R (R Z6298 u16 16) u80 80),Z1818,Z1818⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7459 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z3858,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1148,Z4970,Z1148,Z1148⟩,⟨Z1938,(R (R Z6779 u16 16) u80 80),Z1938,Z1938⟩,⟨(R u113 Z2603 113),Z7554,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,⟨(R Z1354 u94 94),Z5209,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2071,Z6957,Z2071,Z2071⟩,⟨(R u113 Z2939 113),(R Z7842 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3399,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z771 u80 80),Z4496,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z5554,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2299 45),Z7311,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨Z1017,Z4832,Z1017,Z1017⟩,⟨Z1834,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1834,Z1834⟩,⟨(R u49 Z2497 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3974,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1184 88),Z5059,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1963,Z6807,Z1963,Z1963⟩,⟨(R (R Z2675 u120 120) u124 124),Z7621,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z555,Z4190,Z555,Z555⟩,⟨Z1383,Z5242,Z1383,Z1383⟩,⟨(R u42 Z2158 42),Z7022,(R u42 Z2158 42),(R u42 Z2158 42)⟩,Z3041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u60 Z3075 60) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z590 u16 16),Z4256,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z5340,Z1416,Z1416⟩,⟨Z2222,Z7088,Z2222,Z2222⟩⟩,⟨⟨Z159,Z3488,Z159,Z159⟩,⟨Z906,Z4742,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5978,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2331 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z294,Z3733,Z294,Z294⟩,⟨(R u29 Z1044 29),Z4916,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z6534,Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z7499,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u42 Z466 42),Z4014,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u93 Z1287 93),Z5103,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2019 103),(R Z6873 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u126 Z2769 126),Z7738,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R Z3237 u61 61) 63),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z616 u80 80),Z4336,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1450 96),Z5425,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z7199 u16 16) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨Z183,Z3533,Z183,Z183⟩,⟨Z960,Z4771,Z960,Z960⟩,⟨(R Z1786 u39 39),Z6178,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u45 Z2395 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z326 u39 39),Z3773,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1121 u24 24),Z4946,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1880 45),Z6723,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2558 113),Z7534,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4084,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1332,Z5159,Z1332,Z1332⟩,⟨Z2048,(R (R Z6943 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7795 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z715,Z4402,Z715,Z715⟩,⟨(R u93 Z1491 93),Z5511,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,(R Z7286 u64 64),Z2273,Z2273⟩⟩,⟨⟨(R u65 Z226 65),Z3595,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z993,Z4803,Z993,Z993⟩,⟨Z1822,(R (R Z6310 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2467,(R (R Z7463 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨(R Z1169 u24 24),Z4981,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,(R (R Z6784 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u113 Z2613 113),(R Z7563 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z539,Z4142,Z539,Z539⟩,⟨(R Z1359 u94 94),Z5216,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 (R u42 Z2089 42) 45),Z6992,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,(R u60 Z2961 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3424,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z776,Z4568,Z776,Z776⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5593,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 Z2305 45),Z7318,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z269,Z3668,Z269,Z269⟩,⟨(R u88 Z1021 88),Z4843,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1838,Z6362,Z1838,Z1838⟩,⟨(R u113 Z2508 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3980,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1192,Z5064,Z1192,Z1192⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7704 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z560,Z4200,Z560,Z560⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u42 Z2162 42),(R (R Z7053 u16 16) u80 80),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3195 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z595,Z4268,Z595,Z595⟩,⟨(R u60 Z1423 60),Z5353,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2230,(R Z7157 u64 64),Z2230,Z2230⟩⟩,⟨⟨Z163,Z3498,Z163,Z163⟩,⟨Z923,Z4752,Z923,Z923⟩,⟨(R u42 Z1727 42),Z6018,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u45 Z2338 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z298,Z3739,Z298,Z298⟩,⟨(R u93 Z1077 93),Z4924,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6558,Z1860,Z1860⟩,⟨(R u49 Z2530 49),Z7515,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u42 Z475 42),Z4029,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1307,Z5110,Z1307,Z1307⟩,⟨(R u103 Z2025 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2783 u120 120),(R Z7747 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4352,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1463 u124 124),Z5438,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2250 60),Z7204,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z187,Z3540,Z187,Z187⟩,⟨Z971,Z4778,Z971,Z971⟩,⟨(R Z1791 u39 39),Z6210,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 Z2412 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z331,Z3826,Z331,Z331⟩,⟨Z1127,Z4954,Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R (R Z6749 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),(R Z7538 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z511 u106 106),Z4103,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1337,Z5194,Z1337,Z1337⟩,⟨(R u103 Z2057 103),Z6948,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7804,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z722 u94 94),Z4432,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5522,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7298 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z244,Z3632,Z244,Z244⟩,⟨Z1003,Z4814,Z1003,Z1003⟩,⟨Z1826,(R (R Z6321 u16 16) u80 80),Z1826,Z1826⟩,⟨Z2482,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨(R Z1173 u24 24),Z4997,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1950,(R (R Z6788 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7583,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,⟨Z1365,Z5225,Z1365,Z1365⟩,⟨(R Z2133 u106 106),Z7001,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2314 109),(R Z7387 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3675,Z281,Z281⟩,⟨Z1025,Z4863,Z1025,Z1025⟩,⟨Z1844,(R Z6398 u64 64),Z1844,Z1844⟩,⟨(R u113 Z2512 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5074,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z1974,(R Z6838 u64 64),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z7710,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,Z4213,Z564,Z564⟩,⟨Z1401,Z5279,Z1401,Z1401⟩,⟨Z2198,(R (R Z7068 u16 16) u80 80),Z2198,Z2198⟩,(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z605,Z4290,Z605,Z605⟩,⟨(R u60 Z1433 60),Z5376,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2237,(R (R Z7188 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z167,Z3505,Z167,Z167⟩,⟨Z931,Z4756,Z931,Z931⟩,⟨Z1751,(R (R Z6042 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7435 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z303,Z3759,Z303,Z303⟩,⟨Z1091,Z4931,Z1091,Z1091⟩,⟨Z1864,(R Z6626 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z7520,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,⟨Z1318,Z5121,Z1318,Z1318⟩,⟨(R u103 Z2029 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7758 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4374,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u42 Z2255 42),Z7216,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z191,Z3570,Z191,Z191⟩,⟨Z983,Z4787,Z983,Z983⟩,⟨(R u103 Z1808 103),(R (R Z6234 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2435,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z340,Z3831,Z340,Z340⟩,⟨(R u88 Z1134 88),Z4961,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1924,(R Z6763 u64 64),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z7549,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,⟨Z1347,Z5199,Z1347,Z1347⟩,⟨(R u103 Z2063 103),Z6953,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2921 113),(R Z7822 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z747 u16 16),Z4476,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5542,Z1553,Z1553⟩,⟨(R Z2293 u124 124),(R (R Z7305 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z258,Z3642,Z258,Z258⟩,⟨(R Z1011 u24 24),Z4821,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1830,(R (R Z6334 u16 16) u80 80),Z1830,Z1830⟩,⟨(R Z2486 u80 80),(R (R Z7471 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3884,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1179 88),Z5024,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1956,Z6795,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7604 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,⟨Z1374,Z5235,Z1374,Z1374⟩,⟨(R u42 Z2152 42),Z7010,(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨⟨Z139,Z3456,Z139,Z139⟩,⟨(R u113 (R u65 Z876 65) 113),Z4676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5667,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u109 Z2319 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z286,Z3708,Z286,Z286⟩,⟨Z1030,Z4904,Z1030,Z1030⟩,⟨Z1848,Z6426,Z1848,Z1848⟩,⟨(R u113 Z2516 113),Z7490,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3994,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5082,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u103 Z2007 103),(R Z6847 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2731 u125 125),Z7720,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z569,Z4220,Z569,Z569⟩,⟨Z1407,Z5315,Z1407,Z1407⟩,⟨Z2211,(R (R Z7074 u16 16) u80 80),Z2211,Z2211⟩,(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3072 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z581,Z4235,Z581,Z581⟩,⟨Z1412,Z5331,Z1412,Z1412⟩,⟨Z2219,Z7082,Z2219,Z2219⟩⟩,⟨⟨Z152,Z3464,Z152,Z152⟩,⟨Z900,Z4737,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5802,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7408 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z291,Z3718,Z291,Z291⟩,⟨Z1035,Z4911,Z1035,Z1035⟩,⟨Z1853,Z6513,Z1853,Z1853⟩,⟨Z2522,Z7496,Z2522,Z2522⟩⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,⟨(R u29 Z1255 29),Z5096,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2012 103),Z6863,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 Z2750 56),(R Z7731 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z613 u80 80),Z4316,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1444 96),Z5418,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,(R (R Z7195 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z177,Z3528,Z177,Z177⟩,⟨Z941,Z4768,Z941,Z941⟩,⟨(R Z1762 u106 106),Z6126,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7440 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z317,Z3764,Z317,Z317⟩,⟨(R Z1117 u24 24),Z4940,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1869,(R Z6670 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z7530 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z499,Z4069,Z499,Z499⟩,⟨Z1328,Z5133,Z1328,Z1328⟩,⟨Z2045,(R (R Z6940 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u56 Z2843 56),Z7776,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z694 u16 16),Z4397,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5476,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2260,(R Z7271 u64 64),Z2260,Z2260⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z989,Z4799,Z989,Z989⟩,⟨Z1819,(R (R Z6305 u16 16) u80 80),Z1819,Z1819⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3859,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1161,Z4973,Z1161,Z1161⟩,⟨Z1940,(R (R Z6780 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z7555,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z4134,Z531,Z531⟩,⟨(R Z1355 u94 94),Z5210,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2082 u120 120),(R Z6958 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2946,(R Z7847 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3401,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z772 u80 80),Z4555,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5572,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2301 45),Z7313,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z264,Z3653,Z264,Z264⟩,⟨Z1018,Z4833,Z1018,Z1018⟩,⟨Z1835,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1835,Z1835⟩,⟨(R u49 Z2505 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3975,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1186,Z5060,Z1186,Z1186⟩,⟨Z1966,Z6812,Z1966,Z1966⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7622 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z557,Z4192,Z557,Z557⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨(R u42 Z2159 42),(R Z7026 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3076 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z591 u16 16),Z4258,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1417 60),Z5342,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2223,Z7089,Z2223,Z2223⟩⟩,⟨⟨Z160,Z3489,Z160,Z160⟩,⟨Z907,Z4745,Z907,Z907⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u45 Z2333 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z295,Z3735,Z295,Z295⟩,⟨(R u29 Z1050 29),Z4921,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1857,Z6538,Z1857,Z1857⟩,⟨(R u49 Z2526 49),(R Z7500 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u42 Z469 42),Z4015,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u93 Z1292 93),Z5105,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2021 103),(R Z6880 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 Z2777 126),(R Z7740 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R u96 Z3306 96) 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z617 u80 80),Z4348,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 Z1451 96),Z5426,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u42 Z2246 42),(R (R Z7200 u16 16) u80 80),(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z184,Z3534,Z184,Z184⟩,⟨Z962,Z4772,Z962,Z962⟩,⟨(R Z1787 u39 39),Z6182,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7444 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z328,Z3774,Z328,Z328⟩,⟨(R u88 Z1122 88),Z4947,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1894 u39 39),Z6732,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2576 49),Z7535,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z508 u106 106),Z4087,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1333,Z5160,Z1333,Z1333⟩,⟨(R u56 Z2049 56),(R (R Z6944 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7800,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z4403,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u93 Z1493 93),Z5512,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,(R (R Z7293 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z997,Z4807,Z997,Z997⟩,⟨Z1823,(R (R Z6313 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2472,(R (R Z7464 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R Z1170 u24 24),Z4985,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,(R (R Z6785 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z7564,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6993,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5608,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2306 45),Z7345,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z270,Z3671,Z270,Z270⟩,⟨(R u88 Z1022 88),Z4844,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1839,Z6366,Z1839,Z1839⟩,⟨(R u113 Z2509 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3982,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨Z1971,Z6833,Z1971,Z1971⟩,⟨(R (R Z2680 u120 120) u124 124),Z7706,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z561,Z4203,Z561,Z561⟩,⟨Z1395,Z5268,Z1395,Z1395⟩,⟨Z2189,Z7057,Z2189,Z2189⟩,(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3196 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z599,Z4274,Z599,Z599⟩,⟨Z1427,Z5357,Z1427,Z1427⟩,⟨Z2231,(R (R Z7173 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z164,Z3500,Z164,Z164⟩,⟨Z926,Z4753,Z926,Z926⟩,⟨(R u42 Z1729 42),Z6022,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u109 Z2357 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z299,Z3741,Z299,Z299⟩,⟨(R u93 Z1082 93),Z4925,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z6570,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z7516,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z476,Z4030,Z476,Z476⟩,⟨Z1309,Z5115,Z1309,Z1309⟩,⟨(R u103 Z2026 103),Z6903,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2787,Z7748,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4369,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1468 29),Z5444,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2252 60),Z7205,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z188,Z3563,Z188,Z188⟩,⟨Z979,Z4779,Z979,Z979⟩,⟨(R u103 Z1796 103),Z6226,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3827,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1128,Z4956,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6756,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2586 49),Z7546,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨Z1341,Z5195,Z1341,Z1341⟩,⟨(R u103 Z2058 103),Z6949,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2893,(R Z7807 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z724,Z4451,Z724,Z724⟩,⟨(R u29 Z1505 29),Z5523,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2290 u106 106),(R (R Z7299 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z247,Z3633,Z247,Z247⟩,⟨Z1004,Z4816,Z1004,Z1004⟩,⟨Z1827,(R (R Z6322 u16 16) u80 80),Z1827,Z1827⟩,⟨(R Z2483 u80 80),(R (R Z7468 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3881,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1175 88),Z5012,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1951,(R (R Z6791 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2628,Z7586,Z2628,Z2628⟩⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,⟨Z1368,Z5226,Z1368,Z1368⟩,⟨(R u42 Z2145 42),Z7002,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4603,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5638,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u109 Z2315 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z282,Z3677,Z282,Z282⟩,⟨(R u88 Z1026 88),Z4870,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1845,Z6406,Z1845,Z1845⟩,⟨(R u113 Z2513 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3990,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u88 Z1230 88),Z5075,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1975,Z6839,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7713,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z4215,Z565,Z565⟩,⟨Z1403,Z5280,Z1403,Z1403⟩,⟨Z2199,(R (R Z7069 u16 16) u80 80),Z2199,Z2199⟩,(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z606,Z4292,Z606,Z606⟩,⟨(R Z1434 u32 32),Z5377,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2238,(R (R Z7189 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z172,Z3506,Z172,Z172⟩,⟨Z932,Z4758,Z932,Z932⟩,⟨Z1757,Z6057,Z1757,Z1757⟩,⟨(R u109 Z2364 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z305,Z3760,Z305,Z305⟩,⟨Z1095,Z4932,Z1095,Z1095⟩,⟨Z1865,Z6630,Z1865,Z1865⟩,⟨(R u113 Z2551 113),(R Z7521 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨Z2030,(R (R Z6935 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u103 Z2829 103),(R Z7765 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4376,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z5464,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7238,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z192,Z3572,Z192,Z192⟩,⟨Z984,Z4789,Z984,Z984⟩,⟨(R u103 Z1809 103),Z6238,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2456 u64 64),(R (R Z7453 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z3832,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1137 88),Z4966,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1931,(R (R Z6764 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z7550,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z4125,Z518,Z518⟩,⟨Z1348,Z5202,Z1348,Z1348⟩,⟨(R u103 Z2065 103),Z6954,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2927 113),(R Z7831 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z748 u16 16),Z4478,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5545,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z259,Z3644,Z259,Z259⟩,⟨(R Z1014 u24 24),Z4826,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1831,(R (R Z6338 u16 16) u80 80),Z1831,Z1831⟩,⟨(R Z2487 u80 80),(R (R Z7472 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z380,Z3885,Z380,Z380⟩,⟨(R u88 Z1180 88),Z5042,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1957,Z6800,Z1957,Z1957⟩,⟨(R u56 Z2647 56),Z7612,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z550,Z4168,Z550,Z550⟩,⟨Z1380,Z5237,Z1380,Z1380⟩,⟨(R u42 Z2154 42),Z7012,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨⟨Z141,Z3458,Z141,Z141⟩,⟨Z883,Z4733,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2321 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,⟨Z1031,Z4905,Z1031,Z1031⟩,⟨Z1849,(R Z6446 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z7491,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5083,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u103 Z2008 103),Z6849,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2734,Z7721,Z2734,Z2734⟩⟩,⟨⟨Z573,Z4231,Z573,Z573⟩,⟨Z1408,Z5321,Z1408,Z1408⟩,⟨Z2212,(R (R Z7075 u16 16) u80 80),Z2212,Z2212⟩,(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 Z3073 60) u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z585,Z4236,Z585,Z585⟩,⟨Z1413,Z5334,Z1413,Z1413⟩,⟨Z2220,Z7084,Z2220,Z2220⟩⟩,⟨⟨Z154,Z3465,Z154,Z154⟩,⟨Z901,Z4738,Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2329,(R (R Z7409 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z292,Z3719,Z292,Z292⟩,⟨Z1039,Z4912,Z1039,Z1039⟩,⟨Z1854,Z6517,Z1854,Z1854⟩,⟨(R u49 Z2523 49),Z7497,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,⟨(R u93 Z1281 93),Z5097,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),(R Z6868 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2759 u62 62),Z7734,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨Z35,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z35,Z35⟩,⟨(R Z614 u80 80),Z4324,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 Z1445 96),Z5419,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u42 Z2243 42),(R (R Z7196 u16 16) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z178,Z3530,Z178,Z178⟩,⟨Z957,Z4769,Z957,Z957⟩,⟨(R Z1763 u106 106),Z6146,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u45 Z2386 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3765,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1118 u24 24),Z4942,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1870,(R Z6710 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z7532,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z502,Z4076,Z502,Z502⟩,⟨Z1329,Z5148,Z1329,Z1329⟩,⟨(R u56 Z2046 56),(R (R Z6941 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2846 56),(R Z7781 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z695 u16 16),Z4400,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2261 60),(R Z7277 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z218,Z3591,Z218,Z218⟩,⟨Z991,Z4800,Z991,Z991⟩,⟨Z1820,(R (R Z6306 u16 16) u80 80),Z1820,Z1820⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7461 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z3860,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1165,Z4974,Z1165,Z1165⟩,⟨Z1943,(R (R Z6782 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R Z7556 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z533,Z4136,Z533,Z533⟩,⟨(R Z1356 u94 94),Z5212,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2083,Z6986,Z2083,Z2083⟩,⟨(R u60 Z2950 60),(R Z7851 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3408,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z773 u80 80),Z4556,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5589,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2302 45),Z7314,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z265,Z3654,Z265,Z265⟩,⟨Z1019,Z4839,Z1019,Z1019⟩,⟨Z1836,Z6350,Z1836,Z1836⟩,⟨(R u113 Z2506 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3976,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1187,Z5061,Z1187,Z1187⟩,⟨Z1967,Z6813,Z1967,Z1967⟩,⟨(R Z2677 u120 120),(R Z7696 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z558,Z4196,Z558,Z558⟩,⟨Z1389,Z5249,Z1389,Z1389⟩,⟨(R u42 Z2160 42),(R Z7030 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 Z3077 60) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z593,Z4260,Z593,Z593⟩,⟨Z1421,Z5346,Z1421,Z1421⟩,⟨Z2224,(R Z7094 u64 64),Z2224,Z2224⟩⟩,⟨⟨Z161,Z3491,Z161,Z161⟩,⟨Z908,Z4746,Z908,Z908⟩,⟨(R u42 Z1723 42),Z6002,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z7415 u16 16) u80 80),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨Z296,Z3737,Z296,Z296⟩,⟨(R u93 Z1070 93),Z4922,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6542,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z7512,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z471,Z4016,Z471,Z471⟩,⟨(R u93 Z1293 93),Z5106,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2022 103),(R Z6882 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2778 126),Z7742,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4350,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,Z5433,Z1453,Z1453⟩,⟨(R u60 Z2248 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z185,Z3536,Z185,Z185⟩,⟨Z967,Z4774,Z967,Z967⟩,⟨(R Z1788 u39 39),Z6190,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2409 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z329,Z3813,Z329,Z329⟩,⟨(R u88 Z1124 88),Z4952,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2577 49),Z7536,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z509 u106 106),Z4088,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1335,Z5178,Z1335,Z1335⟩,⟨(R u56 Z2050 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7802 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z4404,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u93 Z1494 93),Z5515,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2277,(R (R Z7296 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z998,Z4808,Z998,Z998⟩,⟨Z1824,(R (R Z6314 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2475,(R (R Z7465 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨(R Z1171 u24 24),Z4986,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1948,(R (R Z6786 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u113 Z2615 113),(R Z7566 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z542,Z4144,Z542,Z542⟩,⟨Z1362,Z5222,Z1362,Z1362⟩,⟨(R u109 Z2121 109),Z6994,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7376 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z275,Z3672,Z275,Z275⟩,⟨Z1023,Z4859,Z1023,Z1023⟩,⟨Z1840,Z6374,Z1840,Z1840⟩,⟨(R u113 Z2510 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3984,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨Z1972,Z6834,Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z7707,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z562,Z4207,Z562,Z562⟩,⟨Z1396,Z5271,Z1396,Z1396⟩,⟨Z2191,Z7062,Z2191,Z2191⟩,(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3198 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z600,Z4276,Z600,Z600⟩,⟨(R u60 Z1428 60),Z5358,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2235,Z7180,Z2235,Z2235⟩⟩,⟨⟨Z165,Z3501,Z165,Z165⟩,⟨Z927,Z4754,Z927,Z927⟩,⟨Z1735,(R Z6026 u64 64),Z1735,Z1735⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u93 Z1083 93),Z4927,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z6578,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z7517,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u42 Z477 42),Z4031,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1310,Z5117,Z1310,Z1310⟩,⟨(R u103 Z2027 103),Z6906,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7753 u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4372,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z5445,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u42 Z2253 42),Z7208,(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z189,Z3564,Z189,Z189⟩,⟨Z980,Z4785,Z980,Z980⟩,⟨(R u103 Z1798 103),(R Z6230 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2421 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3829,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1131,Z4957,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6758,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2587 49),Z7547,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z513,Z4122,Z513,Z513⟩,⟨Z1342,Z5196,Z1342,Z1342⟩,⟨(R u103 Z2060 103),Z6950,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u49 Z2895 49),Z7809,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z742,Z4452,Z742,Z742⟩,⟨(R u29 Z1506 29),Z5526,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7300 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z250,Z3635,Z250,Z250⟩,⟨Z1005,Z4817,Z1005,Z1005⟩,⟨Z1828,(R (R Z6326 u16 16) u80 80),Z1828,Z1828⟩,⟨(R Z2484 u80 80),(R (R Z7469 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3882,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1177 88),Z5016,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1953,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1953,Z1953⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7587 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨(R u42 Z2150 42),Z7003,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5663,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u109 Z2317 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z283,Z3689,Z283,Z283⟩,⟨(R u88 Z1027 88),Z4871,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1846,Z6410,Z1846,Z1846⟩,⟨(R u113 Z2514 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z429,Z3991,Z429,Z429⟩,⟨(R u96 (R u88 Z1232 88) 96),Z5076,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨Z1976,Z6841,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z7718,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z4216,Z567,Z567⟩,⟨Z1404,Z5298,Z1404,Z1404⟩,⟨Z2209,(R (R Z7071 u16 16) u80 80),Z2209,Z2209⟩,(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z607,Z4293,Z607,Z607⟩,⟨(R u96 Z1440 96),Z5384,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,(R (R Z7191 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z174,Z3508,Z174,Z174⟩,⟨Z933,Z4759,Z933,Z933⟩,⟨(R Z1759 u106 106),Z6078,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7437 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z306,Z3761,Z306,Z306⟩,⟨Z1102,Z4937,Z1102,Z1102⟩,⟨Z1866,Z6642,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z7522,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,⟨Z1322,Z5128,Z1322,Z1322⟩,⟨Z2041,(R (R Z6936 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u103 Z2832 103),(R Z7767 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z671,Z4381,Z671,Z671⟩,⟨(R u29 Z1475 29),Z5467,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u42 Z2257 42),Z7240,(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z193,Z3575,Z193,Z193⟩,⟨Z985,Z4790,Z985,Z985⟩,⟨(R u103 Z1810 103),Z6270,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2457 u16 16),(R (R Z7454 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z342 103),Z3841,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1140,Z4967,Z1140,Z1140⟩,⟨Z1936,Z6771,Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z7552,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,⟨Z1349,Z5203,Z1349,Z1349⟩,⟨Z2067,Z6955,Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R Z7832 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z750,Z4492,Z750,Z750⟩,⟨(R u29 Z1565 29),Z5546,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2297 45),Z7307,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z261,Z3645,Z261,Z261⟩,⟨(R Z1015 u24 24),Z4828,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1832,(R (R Z6341 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u49 Z2490 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3886,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1181 88),Z5057,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1961,Z6801,Z1961,Z1961⟩,⟨(R u60 Z2648 60),Z7616,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z551,Z4171,Z551,Z551⟩,⟨Z1381,Z5238,Z1381,Z1381⟩,⟨(R u42 Z2156 42),(R Z7015 u64 64),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨Z146,Z3460,Z146,Z146⟩,⟨Z894,Z4734,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2322 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,⟨(R u88 Z1032 88),Z4906,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1850,Z6494,Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z7492,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1244 88) 96),Z5088,(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u103 Z2009 103),Z6850,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2738 56),(R Z7722 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z574,Z4232,Z574,Z574⟩,⟨Z1409,Z5322,Z1409,Z1409⟩,⟨Z2215,(R (R Z7076 u16 16) u80 80),Z2215,Z2215⟩,(R u60 Z3066 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36840 ok36840)
