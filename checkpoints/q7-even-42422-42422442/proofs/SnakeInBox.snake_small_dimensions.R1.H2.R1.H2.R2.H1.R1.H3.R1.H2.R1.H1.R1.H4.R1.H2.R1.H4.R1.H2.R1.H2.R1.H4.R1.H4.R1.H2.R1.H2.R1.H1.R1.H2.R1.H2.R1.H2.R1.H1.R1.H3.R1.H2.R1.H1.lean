import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37068 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 13154844740) (lf 57349)) (node (lf 1269907) (lf 878307491996762156) (lf 1269907) (lf 1269907)) (node (lf 1548469) (lf 774706002963824670) (lf 1548469) (lf 1548469)) (node (lf 1810635) (lf 96767426281486) (lf 1810635) (lf 1810635))) (node (node (lf 40134926016521) (lf 3440955) (lf 1044931881714122790) (lf 40134926016521)) (node (lf 22542605918217) (lf 109956397858851) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834057990151) (lf 1008905279020367912) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 1044942876092203076) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794823) (lf 3195245) (lf 1044949476047650886) (lf 43432789794823)) (node (lf 131403384971431) (lf 7527046280379342618640) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153036) (lf 8265105209906579554348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15772246187) (lf 8560181037701221892104) (lf 15772246187) (lf 15772246187))) (node (node (lf 810731505810817156) (lf 864774695835664408) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503578646) (lf 83568118530072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103366625961301253300994070) (lf 8265006136212335362102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 135249863294996) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3391773) (lf 17181474884) (lf 1335443)) (node (lf 122606218043535) (lf 900815587817930787) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 810734799580200990) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 1441915) (lf 15101305037) (lf 15101305037))) (node (node (lf 900803497552822404) (lf 3211591) (lf 1107993272284790852) (lf 900803497552822404)) (node (lf 15772016811) (lf 5637783619) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 112155823800360) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 140751984877656) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 3277175) (lf 1153051262549065832) (lf 783713206178758790)) (node (lf 864788446912544912) (lf 7379508356586416799760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854107422429315212) (lf 7527136368864564609070) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 91268860657676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 1008913529116033048) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 7527055291976643887128) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 900825484228100160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248919773) (lf 12349259798) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 135254426697816) (lf 13221568645)) (node (lf 55528357437477) (lf 1008913530995081268) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194305118384) (lf 8265006123018195828766) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 16509788278) (lf 1843297) (lf 1843297))) (node (node (lf 5167489035) (lf 3457359) (lf 140753327489132) (lf 5167489035)) (node (lf 103915728511141) (lf 5829855753602429288464) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502125705) (lf 7379508371979579588652) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 13959757832) (lf 7986798663) (lf 7986798663))) (node (node (lf 792713258540826760) (lf 89619861667856) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 864770298930003984) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 1008901980485746734) (lf 123159329734856) (lf 123159329734856)) (node (lf 24696963176) (lf 972891878117277708) (lf 24696963176) (lf 24696963176))) (node (node (lf 118208171532423) (lf 918841536971112478) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 7527136356769936703512) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 963880277192065096) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753998954686) (lf 11812503588) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 828753601907441700) (lf 2617434119)) (node (lf 30239724216359) (lf 918841539252813888) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 810742494416699432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 114360350629926) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 774698310208405636) (lf 3391835) (lf 8707755023276515573828) (lf 774698310208405636)) (node (lf 61027123585063) (lf 7526983229984559317008) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769480) (lf 864785692092792876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860261) (lf 882802293115224072) (lf 860261) (lf 860261))) (node (node (lf 1677893651) (lf 107212048023568) (lf 1677893651) (lf 1677893651)) (node (lf 134702591025301) (lf 6346391613663047041048) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 8265042163909842763828) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 1044931880103510030) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261056275853246472) (lf 107215269134376) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1564827) (lf 8265105198911463276568) (lf 1564827) (lf 1564827)) (node (lf 123159866687640) (lf 747682759421771784) (lf 123159866687640) (lf 123159866687640)) (node (lf 3449251) (lf 127554489745446) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 15570763880) (lf 1106053)) (node (lf 156136825323532) (lf 918841537910636588) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592303) (lf 6715398556030482104350) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 140749837746214) (lf 79791760605864921497911300)) (node (lf 1333122667058085924) (lf 109964249694280) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 127008023060679) (lf 1008906378532012072) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 140750642700356) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 3285391) (lf 8707836089169320017990) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 8264916043329066860560) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 7527082325669036064814) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 1071971069651173384) (lf 7315742765) (lf 7315742765))) (node (node (lf 30238247673875) (lf 918841536568459288) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 6715389545532692463640) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 8265042165009354391606) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913369) (lf 1044931880506163220) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 134153707094086) (lf 1409359877)) (node (lf 999903581552459918) (lf 1008901984982138926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028284) (lf 7084369466302363254814) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338135) (lf 13154345028) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3342663) (lf 140750777352262) (lf 1006739467)) (node (lf 59926403915789) (lf 123151745400867) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 123151745400872) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 140753058881640) (lf 16443613413) (lf 16443613413))) (node (node (lf 149534722342920) (lf 3449251) (lf 149534722342920) (lf 149534722342920)) (node (lf 3691421747) (lf 7896017190651223769104) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556239) (lf 8265006131814288850990) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449927759) (lf 118756651761676) (lf 7449927759) (lf 7449927759))) (node (node (lf 87421443301523) (lf 878296495940796446) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 8264925054926368129048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 918839882737614912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753864851644) (lf 127553416003606) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 134155988795496) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 878307492667850806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231119024) (lf 8265042151815214858270) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 193520556818524) (lf 101166076878884) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42334217707533) (lf 3391829) (lf 1044953873154637912) (lf 42334217707533)) (node (lf 130304812916909) (lf 7084234350616960499728) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 7896017206044386557996) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248239752) (lf 783715955024183312) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11363464594523139899412) (lf 8265042144118633463824) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123159329702032) (lf 7527091336166825705524) (lf 123159329702032) (lf 123159329702032)) (node (lf 111830139851395719213236274) (lf 91268994875406) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7895918115861830975622) (lf 86867056287774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 8265006119719660945432) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 112155823816780) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105537) (lf 118758262374436) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 1107982276363206692) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 107215269249088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 918828887084204072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 140748629696550) (lf 843843) (lf 843843))) (node (node (lf 918828891447050372) (lf 3375457) (lf 1044949475913433156) (lf 918828891447050372)) (node (lf 11142328842320922066958) (lf 8264852992934283558928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7181279307) (lf 900814489111822380) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 1107982274484158472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3556974613) (lf 1008895936393117712) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759972) (lf 7084261376612771282968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 8265060178308352278580) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 972891878251495438) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007063) (lf 123151745089571) (lf 119309428007063) (lf 119309428007063)) (node (lf 855787295240175770) (lf 864777994169024542) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778333) (lf 114359612276744) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 17181229094) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 16510287990) (lf 1597573)) (node (lf 1302559) (lf 1008900885470511148) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 783713201815928862) (lf 4228243487) (lf 4228243487)) (node (lf 999920077649821850) (lf 1044920335634071572) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 84122371432583) (lf 3522881) (lf 118759605272664) (lf 84122371432583)) (node (lf 3154485291) (lf 112161125417036) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 105558753935400) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 1044943973456347206) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3482023) (lf 1044953874765250648) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 7379481334988652527632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 8264952088618760306734) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 8707836055084459556872) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238247673863) (lf 89620398899224) (lf 30238247673863) (lf 30238247673863)) (node (lf 101717107859607) (lf 774702704026288152) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 8265060179407863906358) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716105818216) (lf 140749837598740) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 15570960488) (lf 2483134469)) (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 21475369022) (lf 819741999237611550) (lf 21475369022) (lf 21475369022)) (node (lf 6376054815) (lf 14496784472) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3539273) (lf 1044953872617767000) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 117653516222531) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101532535098123534344) (lf 6641611587432091074604) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443547813) (lf 81372987424776) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 7717969971) (lf 7527091316375616405520) (lf 7717969971) (lf 7717969971)) (node (lf 12322920480632667160590) (lf 8265042160611307880494) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040943791) (lf 135249326424076) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 864777994168983582) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 810731501045317656) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 963875879145553984) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249001711) (lf 7305649325995941199894) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1105927) (lf 3391789) (lf 135255768875116) (lf 1105927)) (node (lf 125905692565637) (lf 1008906383028650038) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 8265060166213724373022) (lf 581699) (lf 581699)) (node (lf 141302345490649) (lf 1044925283906158628) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 1099005864776204392) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 7895891089861657165840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668971721) (lf 7527091331768779194412) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 828752500516749320) (lf 16040911047) (lf 16040911047))) (node (node (lf 10109185075051545919507) (lf 878301992559493136) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 101716973740197) (lf 8265060158517142978576) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718215763) (lf 7379562419573154644020) (lf 7718215763) (lf 7718215763)) (node (lf 16577880275) (lf 108861181181966) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 1008895937332641822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007659) (lf 918817892505059352) (lf 1007659) (lf 1007659)) (node (lf 5973286937) (lf 1008918473160163404) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 140749837729828) (lf 11208351879)) (node (lf 100617059360903) (lf 963875879145439267) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840311429) (lf 864786790262095912) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925349) (lf 13960151195) (lf 1925349) (lf 1925349))) (node (node (lf 43431850270727) (lf 3490145) (lf 8560262135479863541828) (lf 43431850270727)) (node (lf 97318524510351) (lf 79170072018960) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 918828887621337132) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638233288) (lf 7305793433487435923464) (lf 15638233288) (lf 15638233288))) (node (node (lf 5704687637) (lf 878288798956634136) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 7895918115857467949080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 963869282075836468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896951) (lf 792716007721582612) (lf 7986896951) (lf 7986896951))) (node (node (lf 119309428007049) (lf 810742501865848876) (lf 119309428007049) (lf 119309428007049)) (node (lf 532541) (lf 963857187447570462) (lf 532541) (lf 532541)) (node (lf 778323) (lf 1098963530357309448) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 1704112) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 118760409858116) (lf 1597575)) (node (lf 1288081174635470870) (lf 864786790262095907) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581247) (lf 6715425577628246376478) (lf 1581247) (lf 1581247)) (node (lf 794717) (lf 11007123492) (lf 794717) (lf 794717))) (node (node (lf 110511187435657) (lf 3260741) (lf 972885283463430212) (lf 110511187435657)) (node (lf 11745468587) (lf 1008918473160097827) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 109956397858856) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 127557308735592) (lf 7315693605) (lf 7315693605))) (node (node (lf 711647915559436422) (lf 3277173) (lf 140753059315816) (lf 711647915559436422)) (node (lf 106114751766673) (lf 7895990169053459496976) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 819750795330633774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 6051171644292049518604) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830836371475) (lf 963877532842246168) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418983) (lf 6641611576436974796824) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1008906378532257846) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007731) (lf 1153049057888632852) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 16510484598) (lf 4630814725)) (node (lf 1466531) (lf 98966985932852) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 7527136360068471586846) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321375) (lf 15973179502) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 140751985311832) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 123158389325908) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013063) (lf 7527055302971760164908) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274567) (lf 11812274184) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316510998665) (lf 734170311808974864) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308936883) (lf 8264961079325340647440) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 95663149400110) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317522370664) (lf 1107982274752593932) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 100615985488019) (lf 900806791725080606) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 7527091320773662916632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288983) (lf 8265105220901695832128) (lf 6510288983) (lf 6510288983)) (node (lf 17248936127) (lf 972878684648833046) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 135256305746036) (lf 4764803079)) (node (lf 1026915284114751620) (lf 900827140743299136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 963857187447930910) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 140748495478820) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743109) (lf 3490135) (lf 1108019661100728436) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 6641539514444890226704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 8264961094718503436332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 828753600028393480) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 918823943845543952) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 963849490866536464) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 7896071253637961613364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346057) (lf 95668450738216) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 963853888912998424) (lf 1548459) (lf 1548459)) (node (lf 119311441666201) (lf 1008923970718318670) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 9076770951952484466724) (lf 13356032135)) (node (lf 1035927981531652258) (lf 1008911880586788928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026930679425286276) (lf 864790088797028392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 891820486613844036) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3260771) (lf 8707908145663846449220) (lf 25840603750411)) (node (lf 131403519221927) (lf 6420241635954756255760) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 963864884029276204) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8707745983091911983112) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 783715955561054232) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258007) (lf 810731499300388888) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 7527136373262611120182) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 7969822186296669536392) (lf 878301994438541356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 7084324430306089467934) (lf 12953559221) (lf 12953559221)) (node (lf 1007699) (lf 1044920335097200652) (lf 1007699) (lf 1007699)) (node (lf 3244303) (lf 15973351534) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548871) (lf 3522833) (lf 13289062470) (lf 548871)) (node (lf 1269899) (lf 900814494413422636) (lf 1269899) (lf 1269899)) (node (lf 1548461) (lf 7895981169550786134046) (lf 1548461) (lf 1548461)) (node (lf 1810587) (lf 1044920335231418382) (lf 1810587) (lf 1810587))) (node (node (lf 40134926082057) (lf 3473723) (lf 140749300875302) (lf 40134926082057)) (node (lf 57727112241189) (lf 109962102161480) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 864791188308672552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 1044942873944719428) (lf 1925315) (lf 1925315))) (node (node (lf 43433863536647) (lf 3244397) (lf 1062963874557165638) (lf 43433863536647)) (node (lf 131403384971407) (lf 774698305979777040) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 6715425586424339398702) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071986469458493610) (lf 1153030365385375752) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 98966046916740) (lf 878307490654584856) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437512780695877238806) (lf 1008889885857480728) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 7527172402059630149686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805189939383) (lf 792723704303091732) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597587) (lf 3440925) (lf 13960265798) (lf 1597587)) (node (lf 855771350710796430) (lf 95668451000366) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 810734799982854174) (lf 1564847) (lf 1564847)) (node (lf 1843421) (lf 1507483) (lf 1843421) (lf 1843421))) (node (node (lf 900803498022609030) (lf 3227975) (lf 140750643134532) (lf 900803498022609030)) (node (lf 8633859947400709554314) (lf 13086916686) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1008918473160097832) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 3309943) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 7527082309176361648144) (lf 105564995960976) (lf 105564995960976)) (node (lf 8707854109071898083468) (lf 864786791201767470) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 11812306956) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984199) (lf 89620801191966) (lf 47832446984199) (lf 47832446984199)) (node (lf 7010591510958326464662) (lf 783709903281045528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 7896107289032050409536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248919741) (lf 108861718052886) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 17181638744) (lf 10000375941)) (node (lf 55528894308389) (lf 864791188308672547) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545776) (lf 7527172388865490616350) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348696) (lf 2097307) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1140957189) (lf 3490127) (lf 140753461706862) (lf 1140957189)) (node (lf 97318390243469) (lf 6346364587667236257808) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 7527082324569524437036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 118756383326216) (lf 7986798631) (lf 7986798631))) (node (node (lf 936828446616682632) (lf 774708755769425936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 7896071233846752313360) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229187940496) (lf 8265105211006091182126) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 24696946792) (lf 140751448145932) (lf 24696946792) (lf 24696946792))) (node (node (lf 118209782210711) (lf 89620801503262) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 864774696573861912) (lf 499763) (lf 499763)) (node (lf 6510288981) (lf 1008916274136858696) (lf 6510288981) (lf 6510288981)) (node (lf 140753462083774) (lf 12349374500) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 4764917767) (lf 3522863) (lf 7969741127546529169444) (lf 4764917767)) (node (lf 56628540153895) (lf 105558351282211) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042086981) (lf 819749693805658152) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909264) (lf 972868789379727398) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 918813498284261508) (lf 3473755) (lf 9002902928456405270596) (lf 918813498284261508)) (node (lf 61026049777679) (lf 711647911196475408) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 7896071249239915102252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860233) (lf 114361021562888) (lf 860233) (lf 860233))) (node (node (lf 3556941843) (lf 107212048072720) (lf 3556941843) (lf 3556941843)) (node (lf 103915996881045) (lf 6420178589958019465240) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 918833285265195060) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 140749300678670) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462613) (lf 109955995164712) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 774706000279437342) (lf 1466539) (lf 1466539)) (node (lf 119311374549144) (lf 101165472743432) (lf 119311374549144) (lf 119311374549144)) (node (lf 3482023) (lf 130853024677926) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 15839199340) (lf 1138821)) (node (lf 156136825651220) (lf 94568939372588) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592287) (lf 7084333437505344225310) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 140751448358950) (lf 79791760605869319544422404)) (node (lf 1333122667058085896) (lf 963880277192015939) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 118210990497927) (lf 900825483422728232) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 114362497851462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387275) (lf 3375473) (lf 1153040265150922822) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 6641611572038928285712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 810743595673223214) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 1107999866670202888) (lf 7315693645) (lf 7315693645))) (node (node (lf 17044108140551) (lf 89620398850072) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107957911) (lf 7084324427007554584600) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 918834384776822838) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815065) (lf 882806691967041556) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 135253218738246) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 1008901980485607470) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 7379517371482252951582) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338127) (lf 13288824902) (lf 6510338127) (lf 6510338127))) (node (node (lf 2885804043) (lf 3375433) (lf 118761215885400) (lf 2885804043)) (node (lf 11068316684945203691532) (lf 123156241842254) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745161) (lf 117653516222504) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 140753461272686) (lf 15906676933) (lf 15906676933))) (node (node (lf 149534722326536) (lf 3506553) (lf 149534722326536) (lf 149534722326536)) (node (lf 3557187603) (lf 8264952072126085890064) (lf 3557187603) (lf 3557187603)) (node (lf 61028197523471) (lf 7527172397661583638574) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927727) (lf 127552744914956) (lf 7449927727) (lf 7449927727))) (node (node (lf 118207768879251) (lf 783715955963707422) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 6715425574329711493144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 7896125303430559924288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753864720572) (lf 134150485868566) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 13221666949) (lf 3375401) (lf 135255500439656) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 900819985864613942) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620096901296) (lf 918821190637289502) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 193520556818520) (lf 882795697320525860) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 3020005381) (lf 3424597) (lf 1098997068683182168) (lf 3020005381)) (node (lf 130304007577741) (lf 7526956208386795044880) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906181) (lf 8264952087519248678956) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 135249057988616) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764785700) (lf 918813494055895056) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1008921229187940496) (lf 819754093462863924) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896691) (lf 11812323342) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900690) (lf 107212987596830) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 900803493995544600) (lf 516139) (lf 516139)) (node (lf 5973385241) (lf 963882476215320652) (lf 5973385241) (lf 5973385241)) (node (lf 17248821441) (lf 127554355527716) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 140749300858916) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 105564055699520) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840344261) (lf 94563637493800) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 108863463579718) (lf 942147) (lf 942147))) (node (node (lf 918828891648401540) (lf 3408225) (lf 1062963874422947908) (lf 918828891648401540)) (node (lf 11142328850567594852366) (lf 810727101253877776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7181295691) (lf 7896107278036934131756) (lf 7181295691) (lf 7181295691)) (node (lf 15638249700) (lf 114361558433800) (lf 15638249700) (lf 15638249700))) (node (node (lf 5704458261) (lf 1008885487811190800) (lf 5704458261) (lf 5704458261)) (node (lf 9002857885867424759956) (lf 7526983234382605828120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 98961684283444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615604) (lf 140751448162318) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094446217) (lf 123156241842216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 900806791724859422) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 114358337101832) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 1507504) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 2097336) (lf 1138823)) (node (lf 34636696838159) (lf 1008900880973979692) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575607) (lf 783713202218582046) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 10403102742) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3547567) (lf 127555698294888) (lf 110511187370119)) (node (lf 7181017131) (lf 112163272900684) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 963875879145439272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 1098987168984891462) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3506545) (lf 1062968273274765400) (lf 96217938911371)) (node (lf 106114751783085) (lf 7527055287578597376016) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 7084369475098456277038) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 1153040260990173192) (lf 15906726093) (lf 15906726093))) (node (node (lf 47830433718279) (lf 83568521404440) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802102669479) (lf 774702704428941336) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 100061195911222) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818200) (lf 140751448211476) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 15839395948) (lf 4630618117)) (node (lf 1351843) (lf 864790088998453300) (lf 1351843) (lf 1351843)) (node (lf 21475369020) (lf 7896026205547059920926) (lf 21475369020) (lf 21475369020)) (node (lf 6375989279) (lf 14496522328) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476787339) (lf 3375437) (lf 1062968271127281752) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 117660831105108) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 6715398563727063498796) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 82472499068936) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031301390908245950482) (lf 819734302253563920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879339945998) (lf 918829987132964910) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 17181016076) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834823) (lf 864780749256523806) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 7896017195049270280216) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401685) (lf 1008911876090347584) (lf 5973401685) (lf 5973401685)) (node (lf 17249001695) (lf 7969732112650693017622) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 17181802604) (lf 1006706695)) (node (lf 125906229436549) (lf 1008906378532118582) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 86867056377886) (lf 614467) (lf 614467)) (node (lf 141302345490641) (lf 1062939680268189732) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95117487743115) (lf 3408215) (lf 1108013064030961768) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 8264825971336519286800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 819749695416352812) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 79170474983440) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718232147) (lf 7527136372163099492404) (lf 7718232147) (lf 7718232147)) (node (lf 16577880243) (lf 13959806990) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 1008893184392585246) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025017898) (lf 7896125281440327368728) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 103971162662587912732344344) (lf 8265105227498765598796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195139) (lf 17181212708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 7969885242734605287460) (lf 13355835527)) (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649893058) (lf 900815587817930792) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 127555698122856) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3514795) (lf 8707836088069808390212) (lf 25840603766799)) (node (lf 131403519221931) (lf 79170474672144) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 7896125292435443646508) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 936856483759947784) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801122309) (lf 89620398538776) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 8264852997332330070040) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1008905279020630068) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 91269397528596) (lf 7986798647) (lf 7986798647))) (node (node (lf 828746454143238280) (lf 878300894926897196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 1008893184392364062) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 140747891343368) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 14496956504) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 127556503011396) (lf 1204363)) (node (lf 1288081174635470862) (lf 864786796906020910) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292335) (lf 7084360459103108497438) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 11141341222) (lf 6241820749) (lf 6241820749))) (node (node (lf 684626317392527492) (lf 3293509) (lf 1044942877501489220) (lf 684626317392527492)) (node (lf 11611234443) (lf 1008918473160097859) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 109956800512040) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1044953871208480856) (lf 7852564549) (lf 7852564549))) (node (node (lf 783705509597364358) (lf 3309941) (lf 140753461969006) (lf 783705509597364358)) (node (lf 864788446912544912) (lf 8264925050528321617936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8117504253868195217548) (lf 7896026214343152943150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 81373255860236) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832446984211) (lf 1008889885857439768) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418967) (lf 6715398552731947221016) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 8265105215404137693238) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007723) (lf 8781713109969049321492) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 2097360) (lf 9463472261)) (node (lf 1351717) (lf 1008905279020367907) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 864777995108745246) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827031) (lf 15972917358) (lf 1827031) (lf 1827031))) (node (node (lf 1155085) (lf 3539277) (lf 1062977067220303976) (lf 1155085)) (node (lf 95119232770189) (lf 1008923975214694486) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 783720898799976492) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 12349145096) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 878285499884830736) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388627) (lf 7379562399781945344016) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 963865983540903982) (lf 114912724066449) (lf 114912724066449)) (node (lf 202317522370664) (lf 140749300662284) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118208171532435) (lf 900827138461597726) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857240) (lf 819738700702728216) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348761) (lf 918844280381472840) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577847487) (lf 140751448227862) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 17181868148) (lf 1543626759)) (node (lf 1026919682161262724) (lf 918839882200645667) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 1008893184392724510) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 140748495216676) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787525) (lf 3539287) (lf 936857587298123844) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 6715326490739862650896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7969930299079227113608) (lf 7379562415175108132908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 7969741112153366380552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 918813493921603600) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1008885487811330064) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158341) (lf 8265006135112823734324) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679253) (lf 135249460641806) (lf 7852679253) (lf 7852679253))) (node (node (lf 48929945329673) (lf 107214061027368) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 1008889885857792024) (lf 1548443) (lf 1548443)) (node (lf 123709622395033) (lf 1008923970718318676) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293443) (lf 108862791794726) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3522871) (lf 1153049058962374692) (lf 1122313)) (node (lf 1035923583015338118) (lf 1008911876090257472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 900818886352863272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 114362363895876) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3309923) (lf 1153049061109858372) (lf 43432789794827)) (node (lf 105015240155279) (lf 6641602564839673528336) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285601153092) (lf 1008900880974069804) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 1153029265873731592) (lf 15906726059) (lf 15906726059))) (node (node (lf 810731505810817156) (lf 810737553325326360) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633159703) (lf 864774695634141208) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 864791189248278582) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 13959856148) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850667656) (lf 864785690750451747) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 7379472335485979164702) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844770111562) (lf 10403037198) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3375377) (lf 16376004724) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548883) (lf 3391763) (lf 1704120) (lf 548883)) (node (lf 4093812749) (lf 900814488306475052) (lf 4093812749) (lf 4093812749)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 1071941932995690510) (lf 1827027) (lf 1827027))) (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 1044936279760633894) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 109964249645128) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 900819985864507432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1098986069473263684) (lf 1925283) (lf 1925283))) (node (node (lf 43433863667727) (lf 3342701) (lf 140751448621126) (lf 43433863667727)) (node (lf 131403384938639) (lf 774698306382430224) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601103884) (lf 7084360467899201519662) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941613) (lf 972891877848842248) (lf 1941613) (lf 1941613))) (node (node (lf 98966248267908) (lf 900803493190197272) (lf 98966248267908) (lf 98966248267908)) (node (lf 11437512784544503480342) (lf 6420241640352802766872) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511405016791359471638) (lf 900819986267308086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1112522164304265398) (lf 8781388850795878055956) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 118760544075846) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 107214061289518) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564831) (lf 7896017198347805163550) (lf 1564831) (lf 1564831)) (node (lf 1810637) (lf 1507451) (lf 1810637) (lf 1810637))) (node (node (lf 900803498022609028) (lf 3260743) (lf 972886382975057990) (lf 900803498022609028)) (node (lf 1417261) (lf 117653516173379) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 5637783592) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1071984262918291560) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3408249) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995944592) (lf 810727102998806544) (lf 105564995944592) (lf 105564995944592)) (node (lf 61028197556295) (lf 864786791604420654) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 12349177868) (lf 7449960527) (lf 7449960527))) (node (node (lf 84023517438318590189256710) (lf 774708756708950046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 783709903683698712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 8265042170506912530496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443613373) (lf 13959872534) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 129757942218856) (lf 11074117765)) (node (lf 55528894341157) (lf 864791194952532022) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 900806792127774750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 2097275) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 3020038157) (lf 3539279) (lf 140753998577782) (lf 3020038157)) (node (lf 130304007577765) (lf 6420151563962208682000) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013061) (lf 810742496161595436) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248256140) (lf 774698305241579536) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64324987412517) (lf 8265006115321614434320) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912656949392) (lf 7084369478396991160372) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986913395) (lf 1153040261258608652) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 86866653634590) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 864774696976515096) (lf 499755) (lf 499755)) (node (lf 53332287332377) (lf 1008916274136907848) (lf 53332287332377) (lf 53332287332377)) (node (lf 135255903944894) (lf 107763145932836) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 1153012775078117412) (lf 4765048839)) (node (lf 30239724199943) (lf 105564055650368) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412128261) (lf 864785690750451752) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214430691536) (lf 1044926383417786406) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 1153030369411907652) (lf 7527046280383705464964)) (node (lf 11142112669538808283150) (lf 711647911599128592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 8265006130714777223212) (lf 1663051) (lf 1663051)) (node (lf 860201) (lf 972874285662797832) (lf 860201) (lf 860201))) (node (node (lf 5704425491) (lf 963859940119330832) (lf 5704425491) (lf 5704425491)) (node (lf 134702322458773) (lf 6641539518842936737816) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 918833285667848244) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 882806691564388366) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094462601) (lf 13086867496) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 810734797835272222) (lf 1466523) (lf 1466523)) (node (lf 1008925627905540248) (lf 882790748243132424) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 134151559610406) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 15973417070) (lf 1204357)) (node (lf 156136825651212) (lf 107213927120940) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309039) (lf 7379481342685233922078) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 96767426330644) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3473729) (lf 8560262118987189125158) (lf 79791760605869320014209030)) (node (lf 1333122667058069512) (lf 963880284506996808) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1035945575462789314) (lf 918839882200645672) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 972886379418288198) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365063) (lf 3408241) (lf 8707908146763358076998) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 6715398548333900709904) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 810743596075876398) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 140751448113160) (lf 7315693613) (lf 7315693613))) (node (node (lf 30238650343447) (lf 83568118751256) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 7379472332187444281368) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 918834385179476022) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597337) (lf 114361558532116) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 17181491270) (lf 4630585349)) (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 7527091324072197799966) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338079) (lf 13288562758) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3424585) (lf 135253890302070) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 123151745400899) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101532535098123534404) (lf 123151745450024) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906676901) (lf 76974940848136) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724190736521) (lf 3539321) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 7084369458605781860368) (lf 7717953587) (lf 7717953587)) (node (lf 12322920488879339946054) (lf 900815588220796974) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 129751768203276) (lf 7449731119) (lf 7449731119))) (node (node (lf 87421443301511) (lf 810734798842003486) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 7084360455804573614104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8265060184905422045248) (lf 1777753) (lf 1777753)) (node (lf 140753327849660) (lf 135249997512726) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 17181769832) (lf 13221798021)) (node (lf 99517413499013) (lf 100060793167926) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 918821191039942686) (lf 1597507) (lf 1597507)) (node (lf 193520556802136) (lf 891802896575283236) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 5167489029) (lf 3490133) (lf 1108004267937939544) (lf 5167489029)) (node (lf 130304812884133) (lf 684626313432203280) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 7084369473998944649260) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 17180983304) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 878300893047848976) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950764785684) (lf 918813494458548240) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728595) (lf 819754093865517108) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 12349194254) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 963877533244899358) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007679) (lf 8265042148516679974936) (lf 1007679) (lf 1007679)) (node (lf 6510288969) (lf 1008918473160114252) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 130852890460196) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 1044936279626416164) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 105558753960000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 1008900880973791272) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 118759068229720) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3440993) (lf 1098992671441977412) (lf 1171471)) (node (lf 11142328850567594819598) (lf 864770297587630096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772262603) (lf 8265042159511796252716) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1044936277747367944) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3556941829) (lf 1008913528579162128) (lf 3556941829) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 711652309242986520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 963869282075787316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1153052356020912142) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 123151745310760) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575925) (lf 918821190502776862) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 972862740790706184) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 13154779204) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 108864805060676) (lf 1204359)) (node (lf 1288063580368977934) (lf 1008913530458210348) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 738675561106538518) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3178821) (lf 135252279689334) (lf 84122371432581)) (node (lf 3154468875) (lf 112155823800355) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 1008911876090232872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 140750776918086) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3391859) (lf 140751985573976) (lf 96217938911367)) (node (lf 97318524526737) (lf 783705505234534416) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 7379517380278345973806) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 8707908112678497615880) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447000599) (lf 107212584943640) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 7895981166252251250712) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 963870381587415094) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105719896) (lf 8560262109091584475156) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 15973613678) (lf 2483200005)) (node (lf 1368227) (lf 900818886352986164) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 8264961087021922041886) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321431) (lf 15570526312) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3391821) (lf 1071975470382039128) (lf 13624270987)) (node (lf 97318390292645) (lf 123151745450019) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125765) (lf 7084333445201925619756) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 90169080578056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 819734302656217104) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879339913230) (lf 7896125293534955274286) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131407344877742) (lf 828752500785184780) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879239) (lf 864777994370547742) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 8264952076524132401176) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 963875879145603136) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249001663) (lf 9076536757075279380502) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 135255903092846) (lf 1543577607)) (node (lf 810742502000967812) (lf 1008913531129298998) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 963857187447881758) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 1071946881670430756) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112709673787531) (lf 3424599) (lf 140753059119208) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 711647908646338576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 819749695819005996) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 1153011673687425032) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 963849490866487312) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 864790089736650804) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 118756785979406) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 1008913529518686238) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 8265060162915189489688) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 117653516222542) (lf 123709622509769) (lf 123709622509769)) (node (lf 3219847) (lf 11812519974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 9076689887159191650340) (lf 11208417415)) (node (lf 127005338427527) (lf 963877535526600768) (lf 127005338427527) (lf 127005338427527)) (node (lf 918844288368394372) (lf 95663149137960) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876163) (lf 17181376667) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3539297) (lf 8781623064364780814404) (lf 43432789811215)) (node (lf 105015240155303) (lf 963849490866176016) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710789) (lf 8265060173910305767468) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176133265261412394) (lf 7969876220142187741192) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 83418980840614172431630340) (lf 774708756306296856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 774702701744554008) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 8265105214304626065460) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 11812372500) (lf 7986667575) (lf 7986667575))) (node (node (lf 972861642219094152) (lf 819749701120606252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499765) (lf 6641602572536254922782) (lf 499765) (lf 499765)) (node (lf 1007711) (lf 10403020812) (lf 1007711) (lf 1007711)) (node (lf 3178765) (lf 15570698344) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 130855037943876) (lf 1335435)) (node (lf 10551960982613777367054) (lf 864786790463569966) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292319) (lf 7379508364282998194206) (lf 12819292319) (lf 12819292319)) (node (lf 761941) (lf 11141079078) (lf 761941) (lf 761941))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 1062957276011003972) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 963880277192015912) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1062968267570511960) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908618) (lf 3162487) (lf 8707908156658962727000) (lf 783713206245908618)) (node (lf 105564995961004) (lf 6715425569931664982032) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707800064226900869260) (lf 8264961095818015064110) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 828743704692031500) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650327047) (lf 1008895936929988632) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015642742935) (lf 7084333434206809341976) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 7527172407557188288576) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248985325) (lf 91269531746326) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 127557845188696) (lf 10000343173)) (node (lf 29140078370853) (lf 1008905283517022260) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728433) (lf 864777995511398430) (lf 141300197728433) (lf 141300197728433)) (node (lf 14967038111) (lf 16375832692) (lf 14967038111) (lf 14967038111))) (node (node (lf 1140957195) (lf 3359055) (lf 1071984266475061352) (lf 1140957195)) (node (lf 130303739125925) (lf 1008923970718318659) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 8264925065921484406828) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751))) (node (node (lf 114910844559501) (lf 734173610343907344) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308953267) (lf 7527136352371890192400) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 1008901980485697582) (lf 123709085556881) (lf 123709085556881)) (node (lf 202317522370664) (lf 1153029266142167052) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118209782145171) (lf 918823944785068062) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897432) (lf 8264961083723387158552) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973401673) (lf 918844280784126024) (lf 5973401673) (lf 5973401673)) (node (lf 140753999085790) (lf 1153040261929697302) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 2617368583) (lf 3440943) (lf 17181884534) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 918839888039215168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 8265105202209998159902) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 882796796832153638) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552868493) (lf 3277145) (lf 7969885260326791331908) (lf 112711552868493)) (node (lf 1433647) (lf 7084261372214724771856) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 7527136367765052981292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1153012773199069192) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 8265105194513416765456) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 7527172400960118521908) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679221) (lf 17181032462) (lf 7852679221) (lf 7852679221))) (node (node (lf 1261056275853262868) (lf 98966985670696) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564851) (lf 963853888913047576) (lf 1564851) (lf 1564851)) (node (lf 123159866687688) (lf 10402988040) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326211) (lf 13960003622) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 101166882275366) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 1008913531800387648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 918833285130780712) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 972885282054144068) (lf 1892547) (lf 1892547))) (node (node (lf 43433863536651) (lf 3342691) (lf 1153055658179723332) (lf 43433863536651)) (node (lf 131403519221903) (lf 6715389541134645952528) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052438445024641036) (lf 963864884029325356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943819) (lf 936857583271591944) (lf 16040943819) (lf 16040943819))) (node (node (lf 83572884127876) (lf 810731500307120152) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437260579116744491030) (lf 900803493189976088) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426780905495) (lf 864791189650931766) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 118757188632596) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878684850651272) (lf 864785697394393132) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581245) (lf 7527046288075924013086) (lf 1581245) (lf 1581245)) (node (lf 1827037) (lf 9530466318) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 16510222454) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 14497022040) (lf 77978150488493595035746308)) (node (lf 156134677839884) (lf 918828887084392492) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592311) (lf 6641611579735509680158) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 10403086356) (lf 1827019) (lf 1827019))) (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 1071957877524906022) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 109956800512067) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821735768159698950) (lf 100061195714600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 1107993268728021060) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723237347941498886) (lf 3244399) (lf 8560262136579375169606) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 7895981161854204739600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 7379508373079091216430) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 1044949471886901256) (lf 7315742797) (lf 7315742797))) (node (node (lf 1237015) (lf 900827138058944536) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 6641602569237720039448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 900819986669961270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913385) (lf 828753600833699860) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 872488965) (lf 3490077) (lf 127556637229126) (lf 872488965)) (node (lf 999903581552459926) (lf 1008901980485435427) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 8264952079822667284510) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 13154607172) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3293511) (lf 1107994371796418630) (lf 1138699)) (node (lf 24741897609229) (lf 117660831105102) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 117653516173352) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1108013062084804712) (lf 15638241445) (lf 15638241445))) (node (node (lf 149534722342924) (lf 3424633) (lf 149534722342924) (lf 149534722342924)) (node (lf 1466419) (lf 810727103401459728) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 7896071250339426730030) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 13959790604) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517546404981246148614) (lf 774706001822973982) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 7895990173451506008088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 918839882334961728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753864851676) (lf 118757322850326) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 130857453863016) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 864791188510081078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151792) (lf 900806792530427934) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457348696) (lf 747687708499165220) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5167521805) (lf 3375445) (lf 127557308973160) (lf 5167521805)) (node (lf 103915728511117) (lf 6641512492847125954576) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 810742496564248620) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 130851011411976) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256136) (lf 878296495001272336) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 900799095949033488) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734800) (lf 7379517383576880857140) (lf 123159329734800) (lf 123159329734800)) (node (lf 7852679219) (lf 82472901722126) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 107212987547678) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1007677) (lf 7896071238244798824472) (lf 1007677) (lf 1007677)) (node (lf 5973385289) (lf 8265105225299742343240) (lf 5973385289) (lf 5973385289)) (node (lf 2105569) (lf 13959987236) (lf 2105569) (lf 2105569)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 1044931881579905060) (lf 9597689991)) (node (lf 56628540203047) (lf 105558351306816) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 900814488306286632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1044926381270302758) (lf 876647) (lf 876647))) (node (node (lf 918828891648401546) (lf 3318163) (lf 972891881875374148) (lf 918828891648401546)) (node (lf 11142328850567594852390) (lf 7895918111459421437968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5302231115) (lf 900814488709169196) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 1044931879700856840) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677893637) (lf 963877532305375248) (lf 1677893637) (lf 1677893637)) (node (lf 6936804533563976614036) (lf 6715326495137909162008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 7896125296833490157620) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 1098979473678565390) (lf 16443662517) (lf 16443662517))) (node (node (lf 119307280507017) (lf 10939433000) (lf 119307280507017) (lf 119307280507017)) (node (lf 1400987) (lf 819741997224230942) (lf 1400987) (lf 1400987)) (node (lf 123159866572952) (lf 891797947497889800) (lf 123159866572952) (lf 123159866572952)) (node (lf 3547567) (lf 135251071254566) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 16376070260) (lf 1335429)) (node (lf 1279072875734794252) (lf 1008900880973791267) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 7527055295275178770462) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 101165472841748) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 1153049059096592422) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 1008916280780783688) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 105558351282216) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3457393) (lf 1153049061244076102) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 7084333429808762830864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 7896017207143898185774) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 8560262102494514708488) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836387863) (lf 107212584894488) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 7527046284777389129752) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 7896125297933001785398) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825560) (lf 1062950677062189076) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 14497218648) (lf 1409392645)) (node (lf 319523) (lf 864790088797028387) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 819741998834958366) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054863) (lf 1704091) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476770955) (lf 3457353) (lf 17181573296) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 123158389325902) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12101460469257547055112) (lf 1008923970718318632) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443547845) (lf 78074452492296) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015053) (lf 3187075) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691405331) (lf 7379517363785671557136) (lf 3691405331) (lf 3691405331)) (node (lf 12322848423038629232654) (lf 7896107279136445759534) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13503516619794991923246) (lf 130851279847436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985504407) (lf 878301993499017246) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 7527082313574408159256) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 105558754050112) (lf 53332287348821) (lf 53332287348821)) (node (lf 134156258083004) (lf 17181098006) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 130857722298476) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 963877534855512118) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 7896125284738862252062) (lf 565315) (lf 565315)) (node (lf 123710025179345) (lf 972867689868099620) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5167751181) (lf 3539285) (lf 1071984267011932264) (lf 5167751181)) (node (lf 130303739076749) (lf 684626313834856464) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 7379517379178834346028) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 792723703497785352) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950764670996) (lf 7896125277042280857616) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 107761669537806) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551489900678) (lf 1008893184392323102) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417835) (lf 918817892102406168) (lf 417835) (lf 417835)) (node (lf 6510288921) (lf 963882476215369804) (lf 6510288921) (lf 6510288921)) (node (lf 3162371) (lf 134151425392676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 1098979475154960420) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 107215269298240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 810743593928343592) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 135251742384246) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204107) (lf 3473761) (lf 140751448604740) (lf 17043571204107)) (node (lf 97318524510375) (lf 900799095143464976) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 918828887218683948) (lf 13758980235) (lf 13758980235)) (node (lf 15638249672) (lf 140749837500424) (lf 15638249672) (lf 15638249672))) (node (node (lf 5704425477) (lf 734173610880778264) (lf 5704425477) (lf 5704425477)) (node (lf 9002857884217955877012) (lf 711652309645639704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 1008905279020580916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896983) (lf 82473304375316) (lf 7986896983) (lf 7986896983))) (node (node (lf 119309428007061) (lf 123158389325864) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575917) (lf 86867056066590) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 1044920334828765192) (lf 1007709) (lf 1007709)) (node (lf 3260681) (lf 13288996934) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 13960249412) (lf 1335431)) (node (lf 1288081172555022350) (lf 810743601377476654) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575583) (lf 8264925058224903012382) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 1044920335768289302) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3195205) (lf 891820490170613828) (lf 110511187370117)) (node (lf 7181033515) (lf 112163272949836) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 918844280247222312) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 118761215451224) (lf 7315693637) (lf 7315693637))) (node (node (lf 6420178585566483398790) (lf 3506547) (lf 1062977069367787624) (lf 6420178585566483398790)) (node (lf 106114751783057) (lf 783705505637187600) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886822541) (lf 819750794927980590) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1153049057083326472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327059) (lf 963853888912908312) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 8264916047727113371672) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1008906378532208694) (lf 135804250415255) (lf 135804250415255)) (node (lf 206715971502168) (lf 1153040261795479572) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 16376266868) (lf 4630683653)) (node (lf 1400995) (lf 98966985883700) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 7379562407478526738462) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843423) (lf 15838961772) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3457357) (lf 1108004267401068632) (lf 13624500363)) (node (lf 97318390292621) (lf 123151745450051) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 7379481350381815316524) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559503) (lf 123158389325859) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 7896026197850478526480) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 8265060175009817395246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976937) (lf 1044931879969292300) (lf 7449976937) (lf 7449976937))) (node (node (lf 118209782161559) (lf 878307491057238046) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532897460) (lf 7084369463003828371480) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348809) (lf 1008911876090396736) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248936159) (lf 114361558548502) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 2617319431) (lf 3522861) (lf 17181818990) (lf 2617319431)) (node (lf 1026919682631049378) (lf 900825483422752832) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 1008893184392675358) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 1071946879522947108) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112711552835723) (lf 3473751) (lf 140753327554668) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 6346391609265000529936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906121) (lf 7896026213243641315372) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 792724803009429512) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 900827137522073616) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 1008885487811280912) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 864790090139303988) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 127552879132686) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48929945346069) (lf 94568939094056) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 83568521494552) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 123151745450062) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 12349390886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 8560262117887677497380) (lf 13355901063)) (node (lf 819750800901554310) (lf 1008911876090232867) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 1008901980485435432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 891820488761327684) (lf 1876131) (lf 1876131))) (node (node (lf 43433863553039) (lf 3162467) (lf 1153040265016705092) (lf 43433863553039)) (node (lf 97318524477583) (lf 1008885487810969616) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 94563637772332) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 878296495538143256) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 783709901133512728) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 7379562420672666271798) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 12349243412) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 972878684850667668) (lf 819749694678155308) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499757) (lf 6715389548831227346974) (lf 499757) (lf 499757)) (node (lf 680011) (lf 96767426265100) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 15839133804) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 135253084520516) (lf 1597579)) (node (lf 105014031999119) (lf 878307492130979886) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564855) (lf 7527082316872943042590) (lf 1564855) (lf 1564855)) (node (lf 761933) (lf 1441947) (lf 761933) (lf 761933))) (node (node (lf 900799099506311300) (lf 3162439) (lf 1071964475265761348) (lf 900799099506311300)) (node (lf 11745452171) (lf 5637783587) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 1008916274136809512) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1098997064589541464) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206245908614) (lf 3252619) (lf 1153049062452035672) (lf 783713206245908614)) (node (lf 97318457409680) (lf 7084360451406527102992) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898132620) (lf 7379562416274619760686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 90169349013516) (lf 15906480301) (lf 15906480301))) (node (node (lf 47830836371463) (lf 1008889885857701912) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505322663) (lf 7379481339386699038744) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 900825483825446976) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985309) (lf 11812388886) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 129756868477016) (lf 11074084997)) (node (lf 24741763391493) (lf 1008905279020490804) (lf 24741763391493) (lf 24741763391493)) (node (lf 141300197695665) (lf 7896071241543333707806) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 16510050422) (lf 1826975) (lf 1826975))) (node (node (lf 3020005387) (lf 3440975) (lf 140753059053672) (lf 3020005387)) (node (lf 130303739125901) (lf 1008923977362178134) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 7084360466799689891884) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559497) (lf 711647910458277904) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929043885775664726162) (lf 864770298527350800) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 963865983540953134) (lf 123709085524113) (lf 123709085524113)) (node (lf 24696963180) (lf 1153030365653811212) (lf 24696963180) (lf 24696963180))) (node (node (lf 100615985488007) (lf 918821190502998046) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881048) (lf 7379562404179991855128) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973401625) (lf 8265060189303468556360) (lf 5973401625) (lf 5973401625)) (node (lf 140753999085758) (lf 91270471270436) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 792724804888477732) (lf 4764852231)) (node (lf 1368103) (lf 918839882200670272) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 783720896249823272) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 891803996086911014) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835717) (lf 3359067) (lf 8560181070686570725444) (lf 112711552835717)) (node (lf 25841409253391) (lf 7379409277394614468624) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 864785691690139692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860263) (lf 101166882029576) (lf 860263) (lf 860263))) (node (node (lf 1220629) (lf 79170072240144) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 711652306692849688) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 900818886755680308) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852564565) (lf 882802293517877262) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261056275853262856) (lf 105564055535656) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1564843) (lf 1008889885857841176) (lf 1564843) (lf 1564843)) (node (lf 1008925627905540248) (lf 738675560167014408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 114361021808678) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 918844280247222339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 98961684070440) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 972885279906660420) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750407) (lf 3359083) (lf 972891882009591878) (lf 25840603750407)) (node (lf 96218744414351) (lf 7084324422609508073488) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124496039062568972) (lf 1008900880974118956) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 7969885227341442498568) (lf 16040943787) (lf 16040943787))) (node (node (lf 98966248267922) (lf 819738699561877528) (lf 98966248267922) (lf 98966248267922)) (node (lf 11437512784544503578662) (lf 918817891967893528) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 7896071254737473241142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 127553281785876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 864785690951942188) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 774706002561171486) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 738675560569667598) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 2097328) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p37068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c3f8526d83ce01a405043ab8daa01b424943a987520f741d547f9923e1fe2935c00d0012071a934c0090391123622c848ca4cf2424407526589ae028a1b8c07309210db61b883d706d946ae03c91aaa4c706c431e85a4a4c3164c246525f8bfa073e20f87c08397073c00a81caa4bb3aec80482871f85496e205862d23e949668038f7703ae3e8292bc15302f5495632f84d30cc1494e1ea87c70f85494629c86210a45214e488885290af224c42b524f85220baa12ec6b304b9493605680e084530f6c1ea86390451492e31b865ca493106c1d1524782a60722123c22d00620aa41235245815a045a921c0ad01c949063a5876aa2f707fc8bd86108a0b1054282466582360a6c05682d88cc719942fe866290ef24a443b523f8c72197291ec0ad01c548ee0568118a47308dc14d8024a46f105422050d9802e1a2a241c4510905433686c878d219948d60f583bea467114403284849233242448c5231866a0fa2864c789219148be30e8568a45b012c0be522b846a1b4c345522990861faa913c15b0b1a156241cc0891072489649887ec913f227c49787eaa4470a6439a48cb9252232a910c457099a010423c521f89961ba290ec6c70dd5486e0038837125e1f3a90cc62b0c85485e204842c924f0fc421647e18fc2249a90ac6e50f2d484e2278466a42324bc44f520f9f823fd41418fd4a41b08b4123520b8d8e1ba2904c35307d1481e71f8e310f1638d23fbc7f71075481615c83e88e9b1d34308520382a605f2900c4e70c2e13f28ffc1b10c7a08aa075c63f084a1f0a073c0e7001603aa8abc41d22ad47d68fa8646a3fb18ec3c087c0a3f7103c0c68218a3f31044082821aa3ef19248fac42f23e723c4479888e844f07fc11351f1883218dc3e587c10d9e0ff431187ad0dee06128f7c63723dd141614c8313061913fe27f85ed0a0947be3e591ed88321f0a8f5c58323d32354417444b8c4a1eb20c2c7ab0f5a1d2c354868a82ff05fc0068184889308cc01f86b106be096a052c44b07aa1122051c0a50012028a8f3c0690145475e02584748fab1fb43e9c0070faa1f4a8e5c6fd09e1125603b8494902f24a440b449588b2167c36a84949fb7108c3e24f9d8d4a11ca08fc05500ae01640298051023e3d447d18fef1fb60bdc11a9003072209da7a3c695048d047e091805500ae014c02884592396384c7a38f9d1f3e0bdc36c811f092a46d431e841d044d472e02b805123963f7436c91e52009472e091805700a601448eb91cb0db247948f491e71e9947a636c91e505ee3d328f2c23523c9210622c8840a3af11647ea86d923ad479e8da86d908b2047c0e18494a3cb0e4413e51e3883e1efa8f0c4bb0ddd477e11a86cd04f5477619e83e8a3b70cd41d251d9854a0c828e5c051091e472c7ef448f88b2123a8e5c05123963f8422c91db092a1b548ec51db80a2472c7f0859f23b31e2c7f351d7a396471c24a8ff50972167c7f9878b1ff9475622b8233009a00928e9c29905a14746359804d08ed226e473889aa39f24c441c51cd8e961e12247c5950972123a8e5c4bb0d96471a420c5950972124a3efc04906ca060217ac7df108102e610180b885df0bd417783e891bb242446e51c988b2123a8e3c4590921470622c91c08fcf20d432487e711e946ee316863319f520ae8dd882aa38b14bc8e1c7e3106109fe13f86d30dae1f128e0c6d9092146fe36b827ca37b18ac30c852f0c9222f645e91bb926a23a28dcc459092946de22c86d9092946d611a86d904fd46ce31085390a351fde48f87f6a363213c8d7c9351179202648488089207247c48148718fce21c28d6c931112d46ae36c827c91a324d446848c1904223aa3f1c7e311812146499885091b323cc46c48d58fc223528d4c89b11ce20fa8d3c6250a41469643589291045468e0ff8203023146862848610a33f0a6418446f18d921ba2377c6ef0cde1bc28cec3e904760c9c1a5519b8e7e243e3f1890ea3330ed489d5197875a46561f18310a32708dc11c83e8a3230a6416b518f818a049a8c6c4030e3e1eba8c5c6e50e814626033809f001604628c3c40722b1461607687e30ffe049a8c1c889104324cc410518181da200644781270fcb1f94400517f8eda1c8c3e2517d822a08a28bdc15b044d45e64448869926621a28bbc45b08ba18428bac329069945ce2d9854f0ad945c63ba85b30c5e45be2a78582a2db037c12682d8a2d70d448b15169866a458a8b3c0f5228d459607a8633228d458e14c83ff07d145862f4913c8fd31fa44688582a2bf0ffc19182d6a2bb10242038d1490b31dd421588870fd22164439915b85d60f3c1c0515986520e028abc1ff035e089a8aac6a30dd1454e3578478a2a320dc421c92f1085453e082872d1eb123de1918f4a823b0474009811e91231f9c44848638fce218a3e8c7d111ee19b242fc91110bd453649a8858a297054c012514983fe08a28a3c40b228b10bc8a1c21b2283221c89fc935105520ce4798832a27b17b4299513b87f2110289cc3ff05a544de1e582b0a26b1024899c3f1085e0314447820d104f1f944135131818a0834897c127225b208449987fca25718ac32444338d0219e40ff8227036206bc3c2443188660f0421851298c320fc410551278c5a102c10c464d8e5a1d02325c64d0bd2192a892c4070861448e38183e70c21) (ReplayFast.packedGroup 6 0x9ec12d916904b14c86359825aa63f0104264809ea63b0b0c12c531b829602a401792e0a63301a40f2809aa5c3114497092c8a62f01b4261809ea57301b495c531589e61512989c80910794c4602084cf013d4c3e289854aa61b0bf408d530b85fa4a62951c6bb050a09b28f8c7ed0fd6473c4218249241a09b413783f306860a4420687d910ea0e02291c057050a4b2a28ec51d0c02148a7d9c8431f664a0c00d91f09f671b140328843254609b2488c30512211fe63fc85771f654b2603192c89f6320a410646fb8df63ec2984c41308854c1e323886511d54c1619a8366a6071b5c13d530185421a2a7d8c0af05453d1e7a38fb0a5ff1b1c94852fd8d424872578c6e515e14bee16e82a5063d4be620f83e8a5ef45a41de52f5887e0c92976c6230f4d4b5e1c581cca55b1b448dc5277884a49be31f9148a3e30dcc0e651978d3611a23ebc1950909041e3eb8106a2fb01043528476a0f3181c3304fb580d602827d9c57d20f11fe67d985751f691f5e3fc87d6a26349dc24242258c7e0892864c6070cb941d603589149e8f15dc2bc9074926b01b48e4493389de02e2497c41b232d24a635c848292431a8437449178c72452248ac2f912231b4c13d49098db2124a47fc1d7255923f68bb92d691f70fdc8984467889e119a13fc23504fd1d2e22b874a91f3114493748f38f0e4322478c22d1e8d239e8f891ee849708b41254249845a0922134c22f04d11216228848484db08bc136426b845e09aa472c42122f9121e228848691271294976487b912621ea41ac893106920a64498828903b224c40e48039126200a466c8f311e1230e47988cc917323cc461488591e622e240dc8f310351f7644287dc8fe722143f947db91ce1f6a453c8e7114d20464738810916f244445b48af922222ba426c91110991ffe48887fe915b24a4456486b925221aa470c93311c1219649988648fb324cc3ec41519266054245ac93311691bd649a86f490ff24d443f4873926a21ca471c90912411f3e49787ce8e93245c3a448e1922a1d2237ac8ff0de919b647e866c91bf23ec336488391f219b22fdc8e50bf5220647185fa90ff237c2fd486591c217ea1e9c88107a5201644183d28fb321fc1e9433390ca0cca0a8c80502a1001e3ec80068faf1f5c00347cf8f9e001a3edc7db000d1f763ee8006a57b1b44246405f80be4af2932c1f124c94a0e0329282a4fb128493e437188b20dc212ec23304b9091e34c8246a44f117491352538c6e494a8ffc1ff23fd472e22d91caa3f318cc8fc51d788ae475a247c077091d3e7622b8f9c908301dc420415d84020572151c237054509ee11a827a84f308d413c44f188b613c212dc23304b5095e119825684b308cc12c4277846a09da23ac45708e911ee22b847a89271164249433f84720cfa2acc45d0ab109561198254844b07fc112422b83fe08aa111c1ff044511de22b847688e7115c23943a180ea0e8248fc6d5123d479603a91e4a53b08dc94e51df80e2477a8fec41f23f946d603c91b4a3a3115c8e8518d8c4a4632979c3e307be0e92978c3051fb5479e09991e685b706a4012418182a6060216ac2d507b20b6a93ac4a524e94bbe099927aa5db00dc93a52eb80da4ba636891c68757130422c859307554a8635592a0a2d3106c8b452e782b20732424c88510914b96277851e87130e241f4446780660324233526d8082133493652e38d9e1bdc34551bf8016046a1d0c235074246fa970c7d311414b7e11a83930dae09e213ec23504fa09ec1c482eea52b08d494a52618daa498296ec56925b723ac464c933119149d6227869324e94b668c18428a593114496452d78e9a18440ad8558a5ab01e48db4469889e11a2137c22f04dd4a7637d929ca5a710041f452d187220ef2967c6cf25214b360928088a35708d48d552cb8052076c04552c98aee12128d5c39123554a5636b9294a58f225c04549318296075c0d3459d83d64b1a2ccc59d0b31247e22c80770b3e124a248c45900da1242480c7ed12622402483c91f120d07b60f692c7807a0282962c4970ddd21f649a887d07a5203e40789090fdd487e352921ea5870bcc1f452c18cf21baa94bc6c9252d4afe26b86eea57b1af42958482a5771a0439a52b988b21b2c2618490a56f08d48d552b5807a026a959c6a3243911e622b8478a5631bac957c6710e694a5e94b8784a55b00dc2b0814b08d2069c44a880b925e202a950c457008e4a82955c43b06494aa63a983e8a54f052c0d351df85ee477a952c67d0cfe0092951c2dd02354a8628b84768b331664308529f8c761f0a94ec2f1057202cc151527d80b249f21cfc399073e0fa248ec92f12394a6e26586eea53302b4097811aa52f19cc375408f8d421baa046c42307d100060468001011d4a561c9827ca527113c0168468a5231bdc39a528f8d921baa946c6a125094a2e410882ca44b0a841f44897a44a225a944c02d0b514a1e35192858d9a1baa941c22f0d8a09ba8f2c6cd23c94a0611a827ca4ff109431f87c0a4fb11443608575090949ee0f880a2a4f310948a9c63f044d0b1e004801922a50ade16382b707d149de8d688a083030d840c045918b22163430845a9889e1a6c2af84688b4f169c30285a8a38301e48e0474b8e961abc34552758ac211a2939c6af244149c622b9152a4df1b042be84848fe3)) (q (ReplayFast.packedGroup 6 0x15dc9c954c58d56010426494c4a9bb52f471354db8d0619d429d8720a9b3135437749218d9a2482a6bc60907c24a543e254d5898a11caa69c6c90f894b0635087f7a5821c82068c7f701a139de008868a9bcf125c9748de5095612a42518e769bcb379c24d8de49cf737a42548e7a810b1fb40424e7d8242050273bce7d298239daa68c4c50a2211caa67c059090948ae37b922aa99b08040be533d8d56531247cd33d11f1532e33c8720a993093416854c78d561314a62c51108ed4a96100820325494d463509350a97752ec12354c38d6252caa60c4b925d152fe02a81d5010952f6715849b1c6952ee41f87f1000152e632d8540a8f718b4a3d52a78ae60dcc02a81d5254d52de205842ca96b063c10b53778db201e49bb54b386be095aa58c0cf041952be30b80cf041a4eaca5054ad880e0df4a55c42d295321dc44554a78dfa1842a52c6192789528e0dd81c10049528630b9428a93f1d9c3b4868aa93b1dc43ad8792a93701f40955499883a18f40e18226a92f19ec337876aa92b1864a3c5493883a06bc11154918a5e235e3f188d6a91f18f40d88226a91b1864a3c88c10c8d522e31594898c3251e4a43c8c10c91521607a821b290720ac32554818c96049ca3fc80311e951f630586070b4951ee10d82b39056191a157c2b3078a0abaa3cc3f7018a0832a3bc5490a3951d68748f07093a4402a39c3bf074d51c62a785b50ad951be444842aa8db0fbca15430f8c761f02185c30f07be0c2aa35c54f10fd51463c09450a8d31db43e0546788461f0aa32c3ef0855518e31186370f8e1982a30c6350bae1972a21c6232885517e31a865ea8bb1b5c13c53fd87fa10643e4844682bb155c0ae53e38f960ff431187ab27fa4f8c1fe87cd2731516e1fe87aca8b30fe41da8444a8af01c413b545585221c3c06782b0a8a70a4413082e6a8a306dc1d3544f8dca42faa12d4250f2d513620c944b8f921112a24c7c90f55511e1f9823d069d110620a8317088151163568258a75f1044396863309ce04149d7486385d6218c299542d882a50b2a21c7cd0f5951063a88558a87f21f442782aca87b20cc175543b80ea09daa1cc6ad04ad20ce4198860a86f14042f98642a86b1db43ca543386520d2aa18d14d05d550be30a85c30c854f061fe87c9278150b618b9198a8570a44158542989ce1402a13c54f0b66160aa12c8711259508e0c38582a84309c4924541f8fb6237aa0ec0950291506e29e93a4a19f0dcc130908527ea433aa0cc8cd12554fc631184030c6e1f1c20f87ad0f821f0c38a93f0a82f14f4310865ca8270364a09541585320c54211830ca827034c01254118fc614caa07c6ab08f150363ba9186a8170d34a04c871119d501e31193fca80b188c3d5540389ce13eaa00c6e50f294ffe3e387aaa7fb18dc9fdc7c70cbd4fe6207863103421dd410e838127ef21dc41753f58da609e29f9c7c70f594fc636781849187230c49553ef8f8e198a9f6c28121014fae4678871069d4fa641488cea7cf224449653e58d5a096a9f1c5d723de106431b87c10d9e47329f0c6e50e854f7e4878740a7bb0fec18993bea7b71d8c3c953d984c20dfa9ebc6350bae197a9eac4e70a654326864851ea7a701c401253d18ec61b9486853cf919a190a9e6c0dd05ad4f2e31c9156900b0ca4130880510be0b9a9e4c3fd27814ece21093b2a78f16e432551c58c66068423f91c504394ebe9d78532a78b05a410553c38f96111a9e0c317277f105422353bd88fe161a9ddc19507014ee69d584fca76f0fcc30d80cf276b05c410753b38222245a9d8c11106194ebe8e1821ca75b1b3413c486390c623129d5c8b710494ea636a8490a74f1ac412b53a589e218429d1c821102944ee20983af227509560248254a743061c3b683a6a73f14fc377539d8d4e095a9cdc07723914e6620983b308894e5e09393958ffe20c29c9c05709421b14045889f09094e465668ac5020a2b029c7c03f04b1452e037914aa71b1b1413652d38ed60cd496940018116047c000538b90b60baa9c4c2eb10be20129c3c6370f814e1603992e88b534b1c2d4527580524b2c44b9274a32f159c8cb538390c617ea488c07112214aee33d92baa64f00a42539326a703011412c537f8d66013412c530f898a4c3a9b2c6b326c94d7e024935ea6fb18f48a4537b8e9e0cfa9bcc6a724394dde359804d26454dd6469857ea6e7011c23a53718d66013423d536f856a4db637f82a2a6d700b404553698d0219c43b552cd804e014c966436580920d9499c536786be096a9b2c04d08f14d8e283850f0b1f163c2c48610a6c30bdc94c5271809649c29afc6a726bb0d7412d535b8d3e484a9a6c6cb269948a635f8027024a48a29acc4ed0e054d5e19a83a6a6274c4c0ba53558d7e09b2914c2e3011248a41365353827a0c929a8c4d10dd94d3e26886eea69b12ec1b8534b826e046a13ed34904fa19bc12d825906a20ad417783e9071e09da9a4c2c106b609529a3c6d904f54d1615a83e8a6870b0415a835107d20bec21a8322a67f014c99f5341876a0c9299fc05f267b227c04347f58fea034299dc65b0a914ce6358825aa66f0cd420d83a6a66b19bc12c533387fe4642998c0dd0a394cbe0d5815ca65b01a40f280a0a6571a9c12c5329913a0bd412453278ac211a2992c69f241a46a42345323a502) (q (ReplayFast.packedGroup 6 0x521607a821aa8a32244217544d883a0fa298ec045263951160d086310431510e39182e6a7a70f8c16c53c586aa0b629cac2d505b20a64191538d910a21529b0c32706d5471620791c49d4f3a64753438589360e12726c0351c994d6e3159484a67b0fdca574e7b806252ea6f3cde71cf549d62529274a45301749145329882e398a730c6291cc1380e34e8e02a64b0164a7d531b883e5142986c63129694b8e01494bea5af0fd49e24001804e0002291c4ab0a454b2e09b930ca54b00e4992479b82b24b5a37ac79b0de90cce11883328e931e643a448e18f322382951c3f71d014a2603893609bef04f46fb527d80724d6a930c065271947ae1fe944ca3ab129c9445197806e465a8dbc45924c1433620b8916a19743343c3878b219523960ff88e482ab0d640aa4e2b8d5e38aa8d4c3fd288545f6267917c921301e4484425d809a097286cc41923da4b8c3e04ea78c7e03ac93f91570d9e1e1274cc417291d3a3e30b86489d03187ca584e758c320fd42e78647118252920e7c637039d39ce30e947888d3187c2344e718c5239b630c86469cd747ac10c4e6984364e540944e658c62063c10c4e638632111a730c5af22dd397e273861b0bf539660d7841d07453956184830d015a4f4a47bc419084a30dc2118d1f023a2cec07988f69ca31c7c2254469818e08321c2c02d0d261ae41c2808b0fda1fac8d6921108d216cca6743858d7200b434985cb0b7e44c42344383870a0f241c14e4f8c5e153ca4885809c9b158c1a3817482ab05549bd4e4b80ae4a8a715c04b08f5385601c869f08d138466fa81251bf5380e1a382489c031aaca684dff854a23c26fcc06f024137b634f8dec9be71a7c01c8df2950708041018a83150a00926f6c0391bd937ce8cb8347265137c601c869f2419276e100820313b2276c0124def803243626f6d213235248326f4c17102d62b1a6f1c693242537863c085aa8fef12cc99e44c38da21cd2074c0e91c3d0b3e02282ce81d338dc07486a1251e18241f08df281d338dc07484c30fee378435682c52966378c6f48def1bda1e346f84de99c6a0a1470d4de39c6e37843fb8e5d001239326f0c4c31bba130c6ef8de31c0200240388dff1bd2048c0928de11bf137a607487f70986377c6f48e151bc63a6c70080791d1e12840388dff1ca200ac0ec933f1c2e3952700c0e90fee130c6ef8de91c2a378c728802b1d36076402a86090c1a4a5475385a51c02380c3f58087092e12844848e8e9c07484493e91b71d1d38062618ddf1bc6048c7008dff024a37e474c8df7859614540734de98402182430681ff00ea0e841c891ab0b4207426f1c2871c311fde26187f71c22378a3fbc6ad1cba0b14024825707b60f941b5879d1ce903a67018e71098618241f080e91bd21fdc7154df3a5fa1f126f4c3db0c061ab416294b325ea1eaa6f0c2031bed03a630483e101d21fde35092fd0d9b4a3c3e240e981d20b2c3fb80091cba380c2618de11bbd03a63fb80091cba380c26180e91bd23f1c1438e9881d303a43fb80091cba380c261860f07ce0f8430186a125fa1bbc37584cb0d9a146c0978311063a10fc6f98e59050239a2074c7f70012397470184c3040603a46f092c11bbd378603881428fef380c2618201040637847278e5d058a01148ea8e4b0fee050ca768e611bb9393e6f08e030986080c0ff8e4f0dde1bac2658679254a392c3908315059604840a14e4f8986377c726c91529ad378626186a10d5a38aa6efcde11bbe37ba725c60f0c06036c28d4e478f020eb2715ce2b1bb9380e7018e4b1c8e1ab4162934f1c6a0a1470d8e23252a52cc71f87871c79391e7238e4a9c07392c0048e5d1c8d37fe70182871bfd385e36982f92521385670b82871c29392e2618ddc9c8f4d3c715ce19050e38d2708ce73050e39226f0cde11cca0a047284de1850a0a1c7234ddf9bc20a0c6ef4e0d9d1e12747404e01840607fc17b81169bef0b2c07042cf8d5a0b3c12c44c39c46130c0f88df71c024a5494692069c0337dc2618e010dde025c952808e9bef130c049806b1bee380670f8e0b09ae38626fbc6a125fa1bc41f086090f89130e70f84d71bee08040ff8e1300d207240e38395072238642618e0a89af00fc72e44c38dde182430684c309ae16826fbcdf71c3e00f40208e2f027e028c26984bd0c1218340c385a31c5638047184e0b9c360a0c71a4df79bee38ba704c6cf0e6937de6fb813f1c3d380670392cb1c4d37dea6281870c121834051809b092e134c26a84bd00a2019c03585a3299a382c70486ad1cba09641678df71d02384474792cb1d3537de11786bb1c0237dc7368e6b26363832704c60d0c12061c2d18e091c9639349658e4f05063a6a726ce8f05063932725ce4b05063a02704ce110506382272ec2c52889382e3068609030e168c7318e5f1cba382c965c5770ac2075c5ee4897912e4b2a9b3c6b126cd280e0628a02a9ab1abca6a54fda2a24832a7dc49d090553e602180e090731a7c01c8839241953de17e811ca9db0bdca7654f585020222a79c075072209daa78c5db0bae1232a77c009024153b610181ff29d701c40904e619d320a1473054e987e2186492d54e7a3f253968a0842ca68f01e49a354e390a6223272ace55050e3a8aa70c3e10c121f0aa6fc16b1a7113de27b887e9bcb37946f7539383b2) (ReplayFast.packedGroup 6 0x49be937927f2bc218fc0378226abc303ac36795e0abd31bac90e86c90f7d579e3718740abcb1564308435586aa0fa2af1c873103d57869488664abbf048c19155dd8e461f0aaedc069039957661ff8446a16b4fd4a2e87bea16742d485887372165553e211954eabaf01f465455d58842458a8b7c5b522dd46d6a2e91b504ee01d42d34ed59daa0a0c78b55d3aa0232a2ae8c2e5079e0df2ae7c33702a60d9a8adc63f01d649fc11391490e461db40c380ed22b557363c087c4aa47048ca9155c1a5b2081aadec61d041556ce3078702a7a70ffc9e98366ab1315247a9554f8e661cc4aa755758e0a0ac2a71d50101ea4e5aa36d4e328d90b6e16d85f5043554d60748df5290b031c651414d829a0ec4a429535076256f2ab7c3251fd50bfe20d81ff035e39641f482ff044954d67119168a90b52140a65507a5b211a2a42c3b12b81508e3b69422a627107c41ec3b1066a06bc72c83a70dae55ba13ad177030905360a68275024620f41928431111220841f884692626039c67a80c51e454c4e2188889104256241f8888b0fc222344878851110e44fc98995412aea39cc6eb950118b54c4ead98423080207fc31f919322ee57341f4828f0542100498987af06de1c1411d82ad27c231b2989c759293e1ccc7ed876d0f221b94a9a483d884610c4446890f11122084443913f03a60fc423493132a82521414c82a508020d048c6871f06be0d841a982d922c602ec71b8e191c0e083434c80350bd218741258d9918b620f410c8809032e05d2989c469053210040ff916306a60d448c695070e0a1ebc16c8613262509d613a95bdab7a3faaae6c40108460f8c19c95cb2a921cc4345949f0e321ebaae5c4230e660c24ae2c6d7299956f60918324ab67057c10582070c3a031467f427587fe053413a8e512b17048c7b2c547200909d6211959707fe388c8b1919307e210c4444882108d2222c3f0888d109a221c89f829904ea328c54e95290dca1874106820b0176057cac58f652909562e1ff95c49ecf1e7416c4f65847609341ab9371051a55840928f670ace3d9213ac42305320ffc8c6871f0eb20d5c1ac949105b202ec06b80df041a18746568ab90dca527c01287970e6609d42d695b306214c4e05d820c829b0534a978927111220849898cbd1ce63502989c12306424c4aac4c6252b794c4ea97892711122084a9a931319b239cc6cc553598da39cc65653ad86423faa13fc4250c7e09fa0a6c1232b820c8c21888891042221ca9781d307e211a40a68ca32b12562c989c6e52a6a4eb47fa414d9c420ffc1528341231a1c7c1af836105a60b547fb8fc11eea0a3c05d8699006a21f4106824b029a187498955c9818e44baae3c2970e4e0baaae2c2d90f3a0db2ae1c0f3228d570609183231fd556fe89f9500ab7b0fc4a9484691ce633d2addd371200156e61f88468ab6f1c8cadac76d299956ce033806f03e956c60f48226ab5f102ca8055ad8dc61d0aad5c29f07d156a60da848b0b4d569e23084feab4b22342145575980a46ecaba55a3847255421bac29d07d10b6e89f914d06ea21f20d6c1ad05b55686033809eab3f1094076926eab3b04747a5559ba2820862ac6c873229a0984ac655998822086aacbc201066e458aab0c1152ac1565607a8db2ab2703cc20894b2aadf39640d7956f04f556464298824ab1f03b4112558da7b20f3c172558b88d23642ac4c4691a6d561e126923cab0b45240569516ab0701d413d55818c7e455aabfd1490166545aa42cc511b9a18cca42557d8c6647eaabdc8b7285155e63ac8792aaef102ca728e64a90b3144a428dccaaeb3014a428cfaaae710242058c169ec70c847b1557189de545aab7c071044909fe13f807124dd55b660b872d18ad4abe33792aeaad706540ee556987d20a7439a556787c60f641f39300aacb2f840d08b72aac70f8c1ec8368aac3044c012555f844e45ec0e6555d977a366c0c78c34aab733ec07a8c04aab30ce43ab555786d20dacaaac04904b1554e5088a150d15554619b80249e9b108c39887331fd60bf48a48e232a9e2abc4ea80f51e994f7e9ef888caa9f0ffc8b1919306721a2aaa6c42324dd50f68fc841128790dd617283750429552e3ac836ea97f1dfca5f5549861254ec186554789da13bc1515545853e0c42aa1c4230efe1dec9804fdda0623f1c1418fdca603464c98083e8aa83102c2038c34aa7f0114995553d81da49bca8d552f881254baa42c40b290954ee0389280aa73460c21855379e9632546948d8128ae54d61308fd4aa6703d47a95531851e0b62a97c4071a3954b600f811aaa570ce41f4552988d23742a93c6730cde1e12a92d3d306dd548e08e951b1eb9548663b8ca923f22fcaa8fc3e923260a7434554ed87fe53b2a8dd51b1a7a03d460b551d88d2328aa8dc0f301ee315aa8cd4e523f5545e113914900de046a9a2c3ff06a24d12a8ac04708f5544e00d81cca2a3454412455118a8e40eaa87c5150a8d54360338224aa1736b42a380c71fe20b2c793550980d609daa83d3e1194545ae14c83ff1c3e45ac168550586423ffaa81c0b30545540607a94ff8c66086aa7dc24d05a953b616994d786a20fa2a68c723299b18fc21287c4a98b1ccc34554bf8ef61a2aa5dc7230e8152d614e9358a96718c410d54b181da4522a57c0f3031a0852a48c73126b1)))) (q (q (ReplayFast.packedGroup 6 0x507e200941f0f5d58a690195feac4f1004008949f29f30dac0248368a70353e49c052c3882a17f430192c323d9589600f801101c145868b08126ac4349dc2109621088d588e09180e72be657b2b10c2fd01d5587e2a49004ac3b57fc01f8366abbb57742e885cb1b8957765ef85c7179939a601883b52bba39a2b0dd2451b65586633d86eaabaf575c5ed56178d4e1a8c1b64e69980a33648dd8e6919f558563198e6981ea39a2b09c195031a3172b08c6810cf21e128b0c7fb11f646bc8b0560f90f624b2b06c6d70f09582e11b82350611580e31d87c4abff0d9ca858258a48b03d49cb86c8a0bf1e1c1bf5049837e06e40124eb785461bee03a83068d93103ca8042a3861a0c1c3699280815f1004018924502463adc1d7831b1c3e0ec419a841f07d202bc79195f30c4a1b243d787132a060a8c7a5800b0026049404d8eb88d9300c492281231d6e0ebc18d8401066a387c20f83e9015e3c8caf9954707621d641af93ed1f821b241f88409085222244648fff0f3a3fdc8d382a908be2e5c2b88cfe815f00c492281231d6e0ebc18d8401066a387c20f83e90762039caef86fb015e189475c87af05460384aee904906be1da49f68679001244d4375827b0c3a483c6564eb7a48a3adc82f83bc9d6f100401881230f92106418f84469d6b3b1475b82831d6957ee004811aabeb039caf98f22a09341245d455f3818a031c67a536d81664db2af6cf23087e3ccaaefd5ed0076004c07055dd972e01f46365557977a01f4644505f8062048c0a6831b20bd54f62e58ddaa8db51b4a3253a38c4a112c38994ae8d9332f45d48c771a8201f40b58e7327461b22a9bc1872b1d54d64109478a7771dd49dd544384be510aa99c82f2a53205c0ee4151865e05429c0d50b27020d9aa85c3670d620daa401c8030255513619a944ca9a70a4475654858e5a33eaa0fc3690d5a555a9d6d54707d14c3eac882b084cb099c132941ea51f01bc0e3528d8c7a08aa2fbc62f235e234429985f70b0549168f5812300624eb2833d245001249322b8c61d02d6172c2b8504980fa31da7a6c78529993c8631e81c304553ab6396943c9cd71c142254e39882244fc8a6821b05d6189caee4e1baa36049a48ec7750a9e16cc0d085829207201c0ba47d58faa022a41dcebb1fae0a1480446c9975235042e581e08d8f18fc8bb46678d8e534a2b1c0f7024d10d63ba83598a9e09ae3188e6a806310d40918359006209ac382871f058a0b2c191953522d20ef4091814d192a36b437280c71e3e3c9c795854b09aa4a3475682811e4109ae0188359086a0ffc15283411e9a0b742b183bd06e645a43018e370f5e0d843b4835f1c0e386434c8035049620dc41d884312061b2421888891042247427987110cce1bcc71c82f9243a386c705826a8d93419c5e4456380623d3414c8359086a0ffc091814d076252148c687af0bfa180c3098db70846458c9a2833905b2158c62095b1291e151c81785b31b71158e6d68c950dca3604091950b2bfa158c36482fd1b66151ca9946c98dde048c7ed928f0d921a943c285470bb240bc81b855f202d158e82490310ace158c80d930f2079542e20795f4a90b3254372829907fe1da41af835305b202ec21191632bfe1824366512da25a04aa7a6d5df00613b5e30e95f2923b0fc4b06861d2a5100c60188f4d06b210d470f92f68063542c38f871b086a387c7a6835907fe0a941a081232a6e3fec1de8335083e0fa476b82bf1f820dbc791869d0062092c41b891d2bf654f4a4255fb86e64d1c96f8391250a3fbc7fe8f9f1fea1ae42be87450eed54f67e08fd5241e0a049478eb9075a00f498c5537aa161e747ff53eda7da2f22a85cf4d07fe542ca9b918d0f5e184c218888910425832a9bd50b06b20ffc1af82d305aa0f7c05d8431111a1ffca9e8126aa173d341ac8435024632545e4807d1d724fb48c68dad018e36dc791816b2bda00ecb018f74a7db0d847ba906782d636da7a6c435024605347a6871f2a153d3621a814d06b20ec47a6905f9a5257eca9b4ecf9d9e419c9f68ee69d9f3b3c142828720bd562e3c885630f293d3614c8423086d0d66b058e2307fe0a941a0958b09e639448c6871f0ed2402c211916306ae0d647e18f770d3200d4125883b12061c44379900d0f6e3d32b06c3f12a52082c234816b17a939a62078e68ac173facaefc4352bbd582630e83f12be705ac10555eb85063f5a033c06700d60c1aa10c5471fe106ce0d99420abb30f8c1ab82d2a95f49fc075863f0d9e09d221ac43522b71f249ee443787fe53b4169860306be1eba21ac7c92bb231dc8f583af191210341da8b8307fe39446568ca30c3610dc21a816b018e082440f913f229a21cca57915b17e557668f583af2bb210d421f90b523d6576421a95eaabb31f2421bc4372bb13b5e1ff83512be53b3e76782831dad581e0b59470886f47ac21b8ffeac0b105c2225603802a05f2b00c3ff0ed21c6c3d455ff9e5638d415b55fd818e0822afac81f227e57d2afdc0f71b6557e61308fe8abef03d409455f5aa0236ca77ec49b1df9543619a83a280d301a4a8655f3857a0fa2af8c07d1bb957be113806f22913fe67ea8f4b05c63fe2af6c03b01351b3690e86cc9dbb098483e4ed59daa3b72af5c43f1c8610fc7f493452bc33f4c1418281209a3b3437784d52075) (ReplayFast.packedGroup 6 0x57bc0ff957f233a1992a8dc01b002a046a482c849120921ae3b0803107f621ac14c83130f9239446408ca919460fd430f80c708d2209445b94290e0a590a435c76107f600c43e48e5110d6320465183f50c3e031c1069521103d21ae3b080312c9a184c6568c8127ee05c41fa882310d6232cb288c890652546ab28c63f0f9247f48ab8caf17061d8ca38564d87f610640ff91930f92516ca57c715295d55ae2df956aa2f30fd40b4917925ad1d563aa8557067d5916201871f09964632b21c4cb0f5159067bb926b24ad58fe19e83a4a95b0ca4a5656238a9240eaaf9c01b01c5541e1f895069cd30ca473455d390424fdaae6d2d925ad1e0e0b887828ec31d84636559da7163ffa3b0c76107ee3254ace8bf32aeb102c2179575110d56763b08c95018a4602acac18f03b920064008430ab231c3cabdd57b104955d689f95d2a30310c48c09276a48b00c461392451add5216aca8c40a74703d4986538b81d60bf493b51618e0a45823b0c7c90ec145863ac87ae8ec31d845f980c507ee45841e58ca901ea23ec09386130ffa516c4289574a2c31d845f980c529c632a28a3c61f2851419e382945a8ec31d8483380c507ee328ca8e861f0e1e209445b94291951419e1fe81ff082a1f968c993a28ec31d84ac88c05197a03cc0188ccb07ea1f943e48ce52376451a3f2c761197a564460280f31c72048c3f283212b3938e60188ccb07ea57cc67a912f08d11f96a4283fd08961c14b1d919b10611d86ac887610fca34a460b840b1a7a540470dd13f1c351f963b095910fc9386e44394648fcb048c19087e4909f107cae647e5824638841488031018a3c8c8338f4b01e6309c62095732c7e2224a324761818a0fdc1fe959100621d846138d1101e60a443e484191c725904427942a8ec34584ac880c507ee0ff43e487610796590c15888550fca386a3b0cc17018a4e2a3aec75d0ec219b2ab6c1712a371d8c1a6538ba9c634f28b0d5912a3603143e4938b082255b48b08c56a717546c1489645271620b4391956d23da189c10d5591ac4632f4ac88ce5081259340e989272ca2221c4468cfb018e030c8a687ff121e03dc39681292b8e047c3a0873f0dc61b84388890101155946b118cbd2b2233942048927111a33ec3ff8562ac9f4fdc67f564d99ca10240188ccb172e249c4438889235e208496b85ed0bd233ec07b964b8e5a14cab24c54f0ad54e2e14896452715591e2d993daac4700c46408c772b2249dc076962305220314b2287fd024d591606288212c7e17bca3c562388123252790c41d1e4156461fe87c903fe105c8c993a32c465912740d42b2b223a02b22c41707fa512a1e9c86b07a5590e382870f089634dab20c7050e1e112c6b4563f87ee208442887d9040e58f61a182aaac7747e467d5637881e21cc89f837d042a097c0768306aa5354a4411563585fa0c829b6c30326d958ce2d681dcac4f03ac93f84331c11206e40d886eac43058c0b687dcaa4344fca90561b86760fa2afac29923220b4c02295eb8d4e096aaabc03f04b50bb616c823b06950ba617683cb05d152aea559186a88b08ec16a53f787ea18740b8820aa7db101c2165381881e511299cd45d27ea1f12990c8210415435614390d4a49b01349905179904621ac1a44ffb834218c41c093f7043139a6214917906951e0e8d2834c89970b5c16980452671053600e800f01c502beaf59008806302bc734841b066a10040188123029a0ebc1928e1f07d20a7c92686251ffe4e047fd87af0e324fb426587831ff9132e3c487871fe63fd437786eb0cce4d3c26586070a354fb607082cf00860dba9c0c41b066a100470f83e9053e464c1d883af0ece1da43ce835f27da3fdc7e083f108622224410963305523c8cb1280e12a864c04a62800904e60c2ca66923aa49b048c734814d00620ebc19295f48f071ecc8bb9542829b048c018956f029a048c01880af080239a419a841b249a44ec22293810c4a507c3ce87830402183c290937f245a0d9a3c1c3350c4a100420d924d232648941f482ef05e20e94a869629001a0024b13878303924524303851f0a4211b42a45381880202bc734841b024600c419a924d2c4105360918031015e10047348335083649348f580310299493692680e104064e02926c04500860d9a734c031249a39a4b1a961b2aae0fc42188889104258dab1cc5911fe558de01880c52c6558d692680311cd20536091814d2aae58b61928f22ac4300c409195f32bbd39a67348401015e1f24b10524d815e39a4210840103fe464c018812301ce589431296352c5a18fc93b88e5044e4934006804500860734ab796390f5e0dbc38c871306721a2ca629636ac73108420081ff23261d9c3b48353298a4c04b1bc77d299958b6b1a962d1cd158d6091803101ce02bc7348421080207fc8c987c9274558ce5cb8ed719fd586e1de8f24abbf151c7935557818a3392734d61b1cd200c409183bd2add39a68f595572bda47ac0628e68aaaf00c4b0d91eb0246577c05d95571d7210fc766561b806256ac0a68ce518823604062961aab570ed48f55381ab564e02b18c3ef0559531639894c4ac5f0fbc158562d829a00c46c08ce5015e10846db863f0c3a39cc40f88d11b6623ec07691ff045636e40c39170abaf1dd4a135557aaae575c9228b7300fa2fcab15c00902f9)) (q (ReplayFast.packedGroup 6 0x203e0bb880e9dc73b8c140907ead6f12d42ee566d81e659b2b5ac40b1cc9491e03a9246ad67102c493559981e65662b58c4b50bc95abe03b8492ad5b004c00480e0a10b421432454878c5a521a97cc8eb0c91145e28b92f89e1f59fc23a4ef5a20e3bd277fc3f123ed3bd677a8eff1e1d5aae1fb820aad5310043d754f98eb253e2b53c64b2d4b47cc21856a389f23c9ab50c15702f9561e1ff82d32b0e0b5a91bc3f9246d5a7e05983e8ad3b3ae47fa82851fa95a6e25490e6a89b07fca26569987e20832883d69921e212748834eff89363bfab4cc4a309524372b4bc6170c2a36a2997c6170c2a34ca407c557265d069640781a4ad2b474423991d70d5e0db2b3fc04d2cfd5a4e2dc85c318b157661ff95d8ad231004a4f87aead1f189428c568d82fa57fab45c18720ed5a2656b92a315c15a1e31687e7042d5a169518bf881b7036c0125683866a107c1d1532f866e4cba159c62d0566085aa8ad2df2a2a0ef2057c0af1f85247ea668425123e089aa8fc3ff2a3d5a0641092a2ac7f43fc88884a31e09545620f87c4a9af1aac23952f98d5654528a1c41f0ef658fa846c179009d41862e79060a10b20ac10c50778c5a0acc10c506d8816450a831d4bf0f8941862dc85c317b93bb61ad94d69db70cd497c4ed9999a52345964ed19db63b4414182871db13b46768828520c13b6e836908505023bb2769d0771da60a0c1438eda9da73b4c1429062a0ef41dc7878281211959fe1ff80470096549276fd07d1dbe0a14849567d8b72170c6da567b836217642d15551a32655441f4567980da051ab3bc5c30b9a2d1ab3ac5cf0b862dbab39c62d081659c6324882b043559be203837eac27173cb09566d882251eab34c5cd0b8636829ecc40d27b1599e2dc8af4acaf170c62656138b862f12afdc5cf0f2957b62dc85cd19395786314857eaa27004ca8955658d0e19f43c2555da5164e021bec41106f9556e31881a10439550e9519523a30651923f2c4250fc93a06067870f1d01398e20c8e62a90b3f0c9ce90089cc70fec7314f83847a3e0a833c60320ce03a2835c23d20d54e2e2e581dd10262054439882107020f0c76b52c38ec6595a947c5bf031e54cc732437da27e21cc43e821505be0df21ccd2df27ea1ef2177c39905dd4916922955c9bdf594c6f7868aa4df0e6c1f44f1f9e3e4a3a922d6132ac90e6e1cd966c9e6b101ca55427584ea3ffa78ccf231d7204947a5403b807648f2724c00b2bf50e360f2822685db002c004811884eb048c78c901305da0c8c9c58031076e108c13a82991c860e343df905d0e461ccc17c82fd0e623fa47ae9485086222344878f351fa60b041f48e4920b61e1c3a04f3585061d021c6c393071a3fa41f482c12bc13c6613a8f19056a0c4c1fd92451e6a10640188e4307d21d4c19f800d04b619bc33887851c124a7a922c2751e320ad4809831307f6106472183e9071a3cd693f95229e3f006c00a81169e3309d478c83132a453c6618983fb0832048c9374def9bde007c08b4e7782d635ca724c2330e9e4d9c3588e7684eb09d4b3447e583fe1f9213ac41907fa09d42234df788320ff4af486a30d421ea213ac2750062599c6fb8ccb180a336467d86c9105a38e6410964e9bef0ff401882ed2cc2599c13a8e39047a37dc0628f1e9bef0ff401896610246039c2258df71f8d38e60188d4f018a491213ac41907fa111c176803102460c7c13a8e491c722852724c41907fa39248f187c124be0bcc304945b0f560fa4354874f0ed539261fe838d2586516c3d587050d5203a4aa14e398246589406295ec84eb048c176831f00620ff4b309667083209d48f187c124be1ccc17c873105fa1824a2d87ab074a464c354874f2aa653144ea962514822abc062823d01ea3c6213ad66707fa1dfc13a8a151422556c71c862508961c4c0c242758efe048c18f80312cce10641fe966f0f861cc413a8a41147a309c7248d6e84eb1064b3787c30e621dfc1fe82ed047a00c4b308123018a09d2724c18501ea184c47d42759c923cd48c980e70c4a09d2b37c5fd28b60ff43d586a9083218248c980312cce59bc5208c271ade52fc07a871311f6187c6b4566f88320bb42fe945b07fa1eac35495e90062598411e86e520d9599e20c83fd0246599c223566d82b221dab35cd73176a16d46ba566982460c947ff48778ea60cfa42ec32905221034175885d10ee0e027fdc40f1ff5599e9c5831ea76b0fd430e93b4ac6f0634b1b5665876e404ab31c0c7225a11a2b30d3a728721ea2b2fc23d1f8155d63ac834aaae30fb41a6551d830e461a9c4c76d0f2546761939388a303181cab84e5185220fcc3ec434590a21f641a282ac90d732249c08cae85db21ac64a82ed17e60fc4aba476188063942176c86b192a00c4640919d0ec207fc1f88423053210c4201888907d2208443483272a3a460438f918d01761d64176565daa724b5aa54c329080e4fb4a54837eaa43100c1f4519d90d600c46408c77192a0fd4204919d085e5484443519d90d6325463b8409006232041fa8761024610bc444882110d25474201919cacb74fdc6a0565787ea595ab2cc6331b9954c611d9530acaf1e0c9fb565581e637eab29c01d002e045ab28c72b0dbe1d028cec63f084a467493b564d8eea16cc3c954af884a07fc8c994af0f59467638f918d0eb2) (q (ReplayFast.packedGroup 6 0x111c53e83f102e62224410820b0c3a2ae2223c96d13aa111c4d08a150cea19f40b989ef0dd61b947c44a158cea19f40118019002205ec0f589ef04b609ec3758ece87a70f4c1a4496d93aa10fc21d8447145a268452083f502e61a0c33e867512d927563e486750cfa1a0c05283fd088e28b44d08a4107ea05cc4b6c023002209d4557873512da1cb418c89ef04b6285411e82911cae3e14402817b27322952052c7c90149111e3e4841513aa0ff422349d5862e09d44b649a193de008c0088e5f2b5605f454e83af14aa268451682610cfa006494081731ee526860118019062e10544d0811104464df40e649a1803229544d08173004627540e3818d1ee12a761fc81730cfa006454e8a5525023e1c130844114592a760b98e0f08ae3e2c1fc867500221a1c19a84132e424b4c1b395ff05760af4b968f1d1f1e13e454e4e5f86825bea712d3e70f2d05ce0b99718957f0ebc9844a8f8c7616aa49bc735299923e633e86870f0a1bb6212948e8acb10041b5444d8eb24e220b9d7252e4e29f4b9481730dda23e454785d9157e2ae42a7812303a624dc22c844d08ae400471290031d7600dc2b28059010e1fb43f591ad24220fc40b287d32dee40244948de30c5e397c0608fb091f31bb422c84572e611bb633e867501322a3c4f786ed0dce40220b9d72503e219f433a845908ae27bc0b99735151d05ce33e8173148200641d8928114aa27bcb9281f100221a1c22b85d9157e1e1455c87751fce3b2c80f82810ace3f449b3905882e75c940f881e92e52048c0e9867508b20064008868706825cdc24b8ab90ed61d8c0b98ec920523eac4f7825b11f23f3c82c8281252a3f92b9bc1f10cfa19d422c8457151e27bcb9ac6ed0dce406c8139733893a3b12b98cebb200212748014ffb86521dd47fd572f8f9209d2b93d5ab2e4e2902b96c45b08ae1c7c06e91a6ae5719f433a972388b2115cb915725ae1a2a3c33e867508b2115cb929729adf65c9e0b88ab8ae4b0264b91c6eb09bd43be8c1820a9e8743bc27c8f42ae430cd41d7836aadff116481696ff09364132b8fd0f502d6033c4bb571da5465c6e460864aae332ae40b589a0a1eb2a5c0b58988a1e33b341408fe89d3b4f548d7881e841f5c64a038a7d0c4a29845378a6909ce18aca1788e911d623b441087e121e2083c90a89e0841f184c2ad887f078e3a8410787a11d3943c6537940714fa189453085fd2e3229a4315942f08ba1164b8d8a750b4223ac45a84e70c2619f433a845709f643dc3d890f50e6e1bac878571b8c4a2984a038a7d2e3229a42738a6f0c26115c314854f2e3650bc3d0879f11d223ac410887f078e3a7474f8e7f041f13e42b3820eae37184ca038a7d2e32189453086290c8623a4537854f1d4221fc2738a68ae33501c53e97178b8629bab8ac11b24ed5c4e311845b08ba5c4ab7ac0c71e65141608c8504a347188cb7a4e11a34638446ee571383fe5c4a549ca9301ea27024abc5390a7a255a9bec41726f95c36b869717093e5c5422b96ff20355c5eb8a845908ae4052b8ad70d0932129422c96ff204d5c4e31c8610ae231084a47570f94c21184537570d88b2409424b867d0cea1bb422b903d09364062b85c18d032a2732883d107094212ac25390deae1318ec3084ef78932127c77b4f01894a3c02842c62d081e4212b83c67d0d0e06c47a65131a262378ab82c42122915c0e07a89baae0305ac7be56ff892e19f433a86e89dfb12a477e56fd8aba21fa1c7c38f1c5e5bf481d50fd88b211744e38aa70b9e43f29dcc0c7277159ee396918aa1fb59ec4c750eda1da196c87e56fd8cae19448bb48cb9046232c2b556f988ae1164b7c56fb92da00c452056f989b25bde33e86750dd52ace2dc8ab2adeb18dc8bb438f8cb6390c1c756f38c562a121c7c64f0caa45da1c4c38f0711532e33794ca98ff31fc0b58b788b3b01ac2ce47d7908648443eb826eabb70794aed48f980aa23e2b78c6390cbd00ce34b80329f475bc481745758aea3e8c2bc902a8aeb15dc2ba8faca437052c90d56f1a062127c81156ef955627440828a28993f1b943718c9eadd70b74725403380665baa9aec04926b95bb609f80a2a5271a4c2549292a58f4b1c94956eb89f2484a9b5c4a926d55ba62ca939aadcf19542c742578d4e0b1412b4fbf9d6a0a1c1428fbeadcb102c1f6832908520df444356e382d654a476b56e182d254a410356df885e0f1417556dd881618b48fb54d3820a534a831c41b20c555a631c8417044d1a7601a869d04950f961ff91632ad10e8e1f283e1074553d601594f4aa7f0b0ca9f52338ae61b163629232adb73f0c7eb82811d755b6601c824aadaf4ecc39a562b802a58aab6ac3fd0f515b4e2e7864aa8e3185431494712da34b6c32256cf831a103c83b53c387fa4f0ab66c73f2d97243c47756c9885a24ae8f9864a91b3236449546cb8d961232b63c6e32d8b1bbc81853598e264d62b61d6a5278d5b061f6842cad7f1f248fe56bd8c5216e43234ead820a3ab2b05c3f504152476318891cabfb187cafe438580b20e12aadc40f2ab5524615094909c0700d4701532987f64ca2a52c3f5294947c601a91f0900b10344024fb380de3eca72ad60b1ca9433e16e90cea5c3018c97048ff889e23fa83fc3f120fd5abe2ca96aead770fdc10656b9a546333283fd2d90419) (ReplayFast.packedGroup 6 0xb0c28281ff299a258c00c952c92c707241fd82c30cfa006414c8967073e4a02282c1c90586006400f850512c527ce3b687c90f7d27be2098e0c938f0ebc8ed49778b9e1c824b3c4150626467a4b1c1c9138e1f249be854713dd251e7f3905505c63d6a47cc18d21091a0e1d791ea8393271c0b988f912ce25dc30c8a0d11d620840e4894707ee3b5c4b141c9938e05cc47c896712ee186450688eb104252941fe82c300460064a3c89f3150a18243e4863f0c762a743df8683039225341d7833505de492254bc15f04152a1616189f892ef25dc49d948b131d28364e381730c92192c2d68a8493f31f248f64967938e05cc54188f91d9228344fc88f9138e05cc7648023002205f44b385e7130e1f2481449f995060b0ca6d83fd0f9227e43d64a0d941a2a2429d8a97151a2a8a71bc3f71dad259e2d6970d12cd38361d793569bdf3b541408287211d37968788fd2957f1e6c1f44ab3aa6a23aa4b0c5c3156523e68f587c907662a72343c2c3299a18fc47c46838cfa1a0c34386751bde0b0c22c9057205a25847ae4aa78b72523254ec2c308321f0c54e87bf88321efa541c7c92075116e22d84570a36379428e4a258b9e191a4fcc5fd23d927be00f801902360b0c22c9105223625847b549cd9e1a0a0484549c7858647ba4b0c52b138e2894079896093773b8c7e349a9a0fa0a0c8494967951217144c3495d82223c824abd70f14b125361fc8abe8e435c6ca5246579df63834781451982225c12161c5190e420b0c31191a307b61eb2161c6570a321c844e682c312ce16b40b9894d14023e244d4494d8c9623ac4108457129a255c3128aa720425bfc4dd494d88b6115c4e083f70c32253410647b78816519232bc9cd0586259c2d6971302e61b1c31286c70c2618fc4ae45198e42273416189670b5a1edc28c86130cae05cc3128a8312bb192c47588f5104222444e089f9292a4a8c894895d13de43d24fcca0d07e244a410693ed2e3e455c4fc4a8382e6192c47588f5104222444e089572d6626a24abc64b11d620849518956938328049518a608a331b1c8bb8e370a321f1c0b989c114021c3c53049c192ae3e2438789a892af3e244e045198d8e116c22b8aa70a32196c0b9920713762962390c96705861a0c33a8de50e421b1c4ab81730e0a16b46f6495792ce19f422c80190022115c00f91a328c6387c9a892cb0a7253746fd8a832e06255a706c49b1e2d26ee7c489ba9bcb1a0c33a8a098c4a1c824e6c9cd0f921a0c33e93c90e69273616186830cea116c22b9625141218dc8d491a327c61c848d989cc94131c8c4b385ad02e6379c3e4896705861c141fe844b02e658942d684570c9623ac4108de51412151c7a14de5a92a4a8c4ae49cd80320044b1289cd013a37947088956954f004422d8457003e1464290853b01c12a4e33e867508b2115c04c8aa685870b0c5498ff0954f1bac26e42c385861a0c33e8aa695270b0c341867d15262a9e18a873495270b0c5498e1f0d0619f439a842302e6259c2d68403154e1c146f6c7231bcd2a9e14c867d0cea006400882d705a604c4991830695270e3c4b3495188b6115c234820d14c2253605d91a68587259c1c784030d0619f439a82c3003e00440718951129a115c0b9854721fa2a9c8c882fd1c1a3d4c93b8a92954f1e8481d49518532108c33a801107f60c4c1688aa722d6096a4a6c95507e20b0c4ae861f12c21a0c33e87350532108c2018ded0c06188c1f4817312c644ac47588f5104222449fb93ed129a0cd44a84ded92ce37b487ec6410a8e38bc87e903aa6fb1f243b04ded871e05ca161c4f3054a259c22d84570c4a1c7c3b0968f0a421f1c3db854922ee125c2688e271c6a1b9470f8ded0586386299ec0c71e4d383680b96a32065379eb66864a9bcb125c33e867508b2006422b862522ee1ba46f38e0d1bc94c260b595fca40f19f433a845908ae1ba4a6e4e8187ee3a02814c16b1f2d3f962e1864a954f0ff43e48442951b1c3c99e49cd88b6115cb1286250a35259e33e86752052259c37492072612501c0b9970d0c761edc54685b92085259e8148fe50a761a0c33e873526fa0bf493b940702e65064984863b0f6e410c7ae85b912ce2a9c07a89cca83319f433a86eb240d4df6b9590291fca135490393090f6e3ffa984c62522ed481e72187b1240d43f63db9176a0533f9481494070a8e1504b95813f1fe540a6a03867d1fca150433a97231f9f501c2a3817308b2008c00c845d1f9e04d44cc92770c7616842d18781038d3f9633e8675205e5be4374903120761e2c3d89038950b501c0b9970d0c4e18ac316862921fa2a127e7c547013215027d5c11124ed3e3e2a384dc949f186453e49afae16293c0c789ae9f17260cb3989709f1318647c3c3f12db93dce2a3911486b326dc53a8a6f081e06841ac4f7189463bca78ec5f711d2190a764c4970bce5c3272fd68111d5395e0678f329bc318ec22c845d036e378247cd15711f11b1e0ff86c6932b173c2e189949c1f46bc55cc7230a652abe30c88fa953b18ecab24a7d8c8a2304a524a55875e1112520c16903b928b641596d2942b50643cb49998b9e16e44cc49ef8d0619f431f842524ee455c11381110e6a5c1a4eac61d0ec645ca4d0d3f703c34fa42b640838b92020c0f0496d820a50f2223c7050a4105ce2238a7d0862))))) (q (q (q (ReplayFast.packedGroup 6 0x4aac8c948ff82460dcc7f58061846a3f541198fc1046a483c007801705023ae498c9265013e026c98b93111f3e3fcc24b81eb1fde3fb403085771eea1a7c47f527b824608d40078017046602bcb6d809f09aa40127dbc4271f6e048c0078017013649ea7dbc235046601ec03e96db07623eda93dc3251d71478e06289d69f6f03144ba4f8d94d2478a775ca8924ed29667db8f8d03aa3baa186c30d14b20c1a934c03116913bc677b8ef081c7004c00480e2a487105c31c95ef2ad243340ff83fd23521f349e18445253a2afa21ac5b3086948e6a728218a4570cd41d8836aa40f1024aa14e9d9d3a11a28f7c62f23b311fc29a51b385424d628d1c18f0b7641da111c4210222088a8bbd14123f1452e2309020a28751fc094511b8b76191a889cfcf0f8100460848010a20b18a478d50fd8efa1de434550f58b7639c22b6c5af0a9e191496d856c86b30a641ac49e58532279418a8359860e46441ac82d0a1e3172cb7150d98c761ef2847c40b211754cc10c41e183c2082a831c7c708021eaa824d13f23f140a631b86230f823f3c3e1500f87e24b6476b49a18c3a05c44d042cd80560a0402b94fd04dd0af615e82cd07d102b6056804300214036a9c94789f9f1b3c3d686f703093e2e1df8fea9e8705a4a9c820692af07544ab4f418a3a09747e34f1b8c2a191a771c54f0c521602764c6210a7a1982752c6d305f20e2413c41318262490a28bcedb0f0911ee023851708f63a4635787ae8df31be405884f0802300448a54e558022418a706c0112a3d378600896909b8f0044ad14c7f80225542549c011209106b600881ac951f0044a624a8980225582542c0112a9d29d6008930094df0044ab34a69802252fa530c0111ca92966008922a9493004486c4a1f8022528a500c011293d27860089412939700449f849c1802248e2473c01111cd061600881848d1700443454025802200924dbd1c70cf213c20d2c05503aa052c0d28956932b102442f95a4930f04d4ad04897912e4c9a4b8c1e9098a53542f1850f0a0e164204ec14501392586020847484ef4c0c1d3827692af00ac02a808a92ab22449f64951862a027a36cc05729e91b1e14180570056392ca7a88f105ba048c8ec4687827249ea33ec6d92d5d19d61f88619290e083222ec16b0411116e1f183d906cd116611e82ae81b7004406a80da88af3e8475d81d51eed0e3e0b48c7e86b30044356922a85870034934421d9b8e16cc6e241738022450ca624019a2263d0427c90e68023006447a88910021006600c838f0c9605ca008c4310021083e30c81c68393102c31681c787e247d200cc38f02e600640e385c31395071e1c7817312c216b41c781730022117422c863b0b46061c893913f11d218b430c864880470ec499b401f9122449200cc687004500460e486c7038e05cc10e820f0c7618fc53a85b900220d6452440118d8e071c0b981c9003e008c107863b14ea16e431f89b70c1229a404c82c30cfa19d400c8011083e39c4474913f23f2287c22b83150532467c201838926462784375925c88af1b1c0e381730392083c31d8a75003e16e473888eb1042186450089c12d7614ec05d845a841f072436381c702e6007c0118a690c560b0c22b853b0c32083c6f0841f22ae29d43e289b70b72190c47488eb227e20848fc89c1143e0c5414c919f0806387c1cf420f83921b1c011821d0586292410785ad0bb25594a668358841f072436381c702e6083c8bb97171c61115e363801f1526008a10ec1c914d2072410e86e513c108760e486c7038e05cc00f80230eda254453a82c3299a26dc316809908b2115c53786190a9e50bc474913f2dee137429d8a6109ce21fc1e68ea51d2215f4295821c92a31b1c011845908ba18ec2ec85a0838f071c011493b8222524a363c1c914b21b1c31d86e30cfa19d43748457240e406c8bb862512ad1b1e0e48a592e1a0e3c2ee41c78bb6501a00fc1c9071e05ccb8b81c912aa0e3c0b9864b11d62084a4a8a010046186434389b7003e1c7c4a883c126b629a200fc1c912aa0e3c008801f01c6298406395de8047261c01183f1132a18640e38a8512763e24325897111d61b1c4108625041611a487a4a858046260eb5296d2804726543208023002205f40e481c7003e260c537895502d6381c7be85e10c7645dc31280e314c2031c78d49e585320c5418649af88424ec24ccc63d0a31263e31b87bc838f071c4c3c173071f0e3ca0341c78c823b240e481c714b25bcc4c385cf0c320fc432388eb10423b5c54441c7838e263c29d813f09a63f3c7f9498f8cfa19d437582c308b240d481190311fe204cc7a9852b0dca27920e3caa3150a125c0e3901302e6072416184590046004422b87b32002400c7118ebb201a01648bb86bd0f3e05f48078f770ace465c537889524225b0c24241c795462a140e381730586107c3e2863b133226262f09006838f0b0c0118019131253340e34989954605cc5428e0d0a760b0ca668989131e26bc7d0498f88b21174547498983920b0c22c8989131e185c7c590030a564032706ca8520092a8e29f9462953b107c3e14a8588b2115c33e86750dd6137426f853f03920ef420f82c3150a1f1431d85e0950b07241de87810bc114160768ff883931f240e48e630a092836ad8960492cf18fc4fc496380fa04a2282c50524ee) (ReplayFast.packedGroup 6 0x276e1f694ac923f18fc48f49c3880652ba35ac6ef0d6926f631d8fdb236643f24b4c63b21fa1f024b2c63b07fa10644a9c7c9222627e2008d153002249da431c4090bd217b42998863118a0f14a28494f81ea14ca4a5d04911d125263e390289287100c38f93cc8a0b08dc11c84031c3e14141f4493d8c6648e249cc49709464ba481647b59d8e0a044ef46758a7e176c91f4505884a3ffc9558235002e007421187b902423d2c28289d886ef187c83f42df88160536a729380822f01840c18953022e05344c884030802252c16f87c712d21864b2e84311272223c37688cd2d7a259216fd27701d658d47ff414d80c20fc411b8239046624f4205842f11120b7c0a68fd31e66391472183e9080610044a1894b054e0aa482983450f4a416a16fc061127a1f1c7c48968822f01840c1895307e208d42028423084a107c4a49653129e10bc44382df0f8e045a16fc4051fd239147ae82df05c621f482b83770f7641720c1c3fd08321f247219192822f1ee408b8fb681370ca4ab8406193b608dc04d8183084208e40ff83e9080601841f587b50c323d2433a95390419269644484308ceb186406289f51416101c31591f68307060c3da861907e2269433a820d104223ac89589c2934b060c3da8237046602ec06380c51f1226944de41838f6a276c11b8233136618b4a4489fd0806060c05d80c714ba0b620c1c9db0f6a18b4a4489fd0806186432488ed0fc223ac41082390466083410483f502be28c41b7875914d6170c90a89de81371ed44ed809b0306286c4d987e78c3210e631687e72601060e04d87b5287a10243da809b0306276c091943d0872186411b82332a0e2a4489989bd017626964d2840312b110e60919653046e08e431680f32b8637ec7a58f5d07d60fa421c8320948b1d84a8247b58306276c53c8431110e44fc52289d108161ed2522c18313b629e4218888d0ffe264493b840301da463c508409b8246026a4edc9db148a048c007801d01c20ff420a91930cfe19dc11a82331c3237d48f186eb1c15291620a831324f5276e20c87c907fa464c0918a452ca6003c00b906713b659544d1506d87de570a7f0c0f7155d3d264fe948b14c927d606289f49c23186489a4dfd87ea11a2501c361077125ee31b87c292a35724adc48ff8dc64c420c1c18307fa25420c1c8ff0c6e1f1c7f094070cfe003c010868912a2100c03087850bae060c4bd89ab87723dda4a8c8ff0f8e188c33b86890ed61eaa47fc6370f8e3f84a039463024626ac311867f001e08dc34484010f5a531c9a888ff07c2145c2ea858b2342151247fc637002e048c342867f001e08dc11c83e911fe1f0c7088e271bea1cd4a609255297a25445014a4583fe41b24d5c1230f8e05324acc71f05b110e604787b90872045a3dad5011555045e20283d5046a005c00e84230f6a107c08b89ab148a256453c8a2914a225a44a380f3006237f47a48a3d06f65b924acc62d272e2562522c23704661c7c52282d8a72f18b411b82331f12286c9809397227e02ec47482d91d1e297638f8a5c9357005c00e8117046a26ac4d989d1128e10c4446888f121e2334325878b0c9a270a4acc95312b2506eb528e8ea72f4c040799396948b02ec00b801d022e08d45488a1b12a626cc53c8a45128e03cc30c908506f63d22548c3f1085e221c444913f104208342f4861913a228a4acc8968811f19fc21c83d50cee08d411b8233011e0b6409c87c7084a53143758eb4811f1094a0d83150f7210e4202808f28c62a4450d89b3229e2992548c3f1085e221c447913f119a521c54889d11386536e30c912a952347e4555862d0e3e3a3c548408f884a10e409f87c7011e53164ef94bf93463e244f554a383ca07c42d2549f87e2187c1055487945250f67c489aaa8370c5400b801d084a0482047c67f046a08cc0478eb4a83310fc7f445b78b6e39c2a09c6e526214fc62a789a09f7f14f47df4f2d8c72089a4bac9f11e5a25d479153e78b7e1dd43c9499183fe264221ac1a108694f8e31693b18c3247da9acc18d21e13d1e2df8f46a59708d411b842125954c8e0628206a633171478d4a398f264f9c2184991884a464a4bdca3912f6264251cc16b02d228e298bc0c51e854c4621693e70f294c063169598a4cb106411b823907fa4992965c111060d4aae33f8677046a08cc375920ea4f708dc11c83fb24cb387c1f4506d882e41b2864c5c52e0141b61fe919292f705c44bd4fe18d0a19fc3e0906d0f793efe31090c89d6b3efc75a8fe105023f2a847c0f5024d41ce3ac834ca0db108c39a4fd58d0a0074327941a9e8f18c40c7908e829b003c00e80e10ec205323fcc7f91e8e41ca7dbc321046a3fe44a44f9f87ea573218dc3211e45026e00b801d2e290186030809b0246003c00e80e11e49018604d812306e63edc6fa831b00c23e7c192431b81363edc6fa831b024619fc33b86890472276420d8a7507fa58b27dbc123001e0074070431b8136048c007801d05ba03846fa8f231f3e0c6a04dc09b23c53966836843093e33fdc4bac2a91f8123fe70f919281370314091800f002e23fc72c89a524f627c404d897500fa37747cf89fd1f6e0efa7cfc4130876464a4f8c3b1076627c44fe840b07da10a4443913f2a02282a72cc123046a003c00b823904663e7cb6d8e5901353e7e20e81ff0246)) (q (ReplayFast.packedGroup 6 0x124e9628086858f08b476580a71f02075480891e51f5908b6a6c9038814f40e405382c709a212ec1169040858f41240538573121208b61638574814f40449af8fd12072029c76584d50b39029e026901f007247947d6805500a2226444e88dd0fe64d3c943904120b2129c0ec855f010e174c09186411ffa417497a918d0a8d0146026901f269e4a1c82091d520b10136026822d014e3b2c2648050858f479480840a7809a029c116d04b0d4a012c81c84c708f1029e0268051045a40e40288497009a1314289851120823cc482880a71fa20a1c73d81d303b2091c7d6422d9c5641643c6822c848f012c901422da072131482040a7809a1acc9ae901080f324547fe405180a24d947e84051a02201e476580a71fce0144251911280a3029c7f3823500a201349389059009608b412391d708f2503c64d866f0ce2179c31087631bc231ea123c04d24e2038482c40a7809a49c482c80a7045b07bc07040a7809a49c482c80a701c31e3482040a7814e01e4765804d009638fc8eb84790cde0384251902b20724d8c24940e1809a012ca07905123ae01e476580570d76014471f8b7d207248b428985070a1e055c79885df048e40ac41b87d702a63eb2053c04d002a48b203cc04d03d6148c7fe4051809a40440288fd1050e0a0c765859d1fcd0146359935c809b40447fe905b2096013435c86b7205501360538ffd20b6412c7c08e3f01c23f9c1168ecb00a200a47e8804d0d664d249bb827d263a0964815807100ea3cc415a84a31eb63eb4752812503aa419a028c0a71cba3ff40708fe7014e08b47658079122a415482d904b050e014479892a10d3901e682d904b050e3e04053807900ea40ac7d684a312ae40e43f684c5239e0b1c814422d808213340f88fb480a33ff40708fe7014e3e04028905924e63b2c1168f490db108b682d904b1f0208b44069039239e24c2028cffd01c23f9c053905b20963e04701883710160144452822d892e128c81591ab256e24249538fac80a33e04701883f0fe208b40708fe71ffa014476586d992ae000482e8fad03a610fc96840e1a0b6412c7c0822f01c23f4414187f700a23b2c02b89e3001600240238f3112e241647018837107e210c3f8826d0db24b3416e812302363d6a4b8c9e3008e3cc411780e11fa2416c82582830fee014476580a71f0238fc7a48957207225c47d64f498fda473c123915320a1278e11780e11fa2416c82582830fee014476580a713c6416435784791cbb131481c49e3a0b6412c1418f81014e380c41f87f10db2048c81c84c526764172028cf81006a029c7fe8041099a49cc97781f124da028434389e320b23d6c7d680511e62380c054921a8fef03847e880a71ffa1fdc452c8a51d951fde24b905b20960a0c12f80a71ffa015c251902b20721fdc0058009008e53047988931106e210c13682dd2696251a498c0a7048e380482847f78fee414449882a91e62144c9b949318fee414482d904b05063e0401a88f1106e210c13682dd12621cdc82a49318da21cd43388478914b125c34ac1f10a475bb481c40e19ffa013435982591c7e096c9a28e5d20a2416c825905d0e6e1ee482a40a7a0b6412c8209011114a416c8258ffd01c240ac80886b72082029c7658f810052390434a828712623f9c02b852323e21fb43f58187239e210c0fa824904de0d041b983b9087e4172498d05b2096029c765828701c240ac8088f812082076c25591ab03ea3d245be46b78d761adc7f3905500f22452070d01120b6412c7c09041014e3b2c7fe80e1114b3f440269367231d038602c86b908fa076c25580291c821a54143808b0fda1fac82e91cf242210fc12494cf25920d042ba91f11fce0e441db40a7a0823ff482d904b1f0201048c98fd10d2a48d48f1902b0d72404482e927b087e228445288a9239e499c42492eb014e3eb40f292d1077a3f9c1b982832505029e01a822d0296018c2bb893125c20dcc05383bd076e02641a0824b054a02fc0708f30a5d7410482d904b0f1a416435792c7808211e293dd05b20961ae402092c91f5a1324996523fa3823f9a8f1cffd008212dc8f1523580823ff482d904b092e127c81591e3a07201b409f809ea327416c8c9904aa343046c10f969ea32741048088449231f1e3482c51538f3a417236ec6dd20b913262649038a22747048155067a67e415282dd039098e1bba82bc0571c7e021c8088123268541269a79040a053380c82c4fb7a0722a4482a4f49896640e236ec79d20b11a7639b905089b31b7421f8f491eb641d482a901f2082125c81584d900be04fc45092f5235a473c15288930d3a3e041a092349e9304cc17b83229be34a946f88fe70b6620dc90886c49e6b01bc0398574957303b455c4f0f8d461a843d34ef7805a4b1a2efc6110b1e193c2ef45a9805a129c2d44ee3801a00240e64e69a94a230487a49e58c5618a4653427188360a641838271080627944f082012c352796201841b0532387c8ee89e49c330fb4a544a5d87da2972705c40d2b1937ee2d78ee2886b103c21a445d8c3a11724eac17113a937d60ff95d494df128477b49c78826271a34ec69f2db10d1e1a3869c8df30f7c537450d8a1a1be238bc71729692a4625e92ea868b0fcc1a24265845e0992535d5ef2abd29762038e6894631024a364a0ba9ae3c3a4fac3ed1e69) (q (ReplayFast.packedGroup 6 0x108c4bd411988425482083cc9517d2421464140e58c4a1eba03cd3f528ba1ef2038c24d1b8d017e1ce839707d101460a5805b0f9d013602d80a9020d00e680880512096013480f803909523b2c81c84a52082125c0f896ed1ff900e681c8ffd009a407c03c8ecb005a01c471f80e52056016401c808b0112074c091905d202210fc97a83bf25ee0c8a01cc0512096039481586b9009a01e401c84df1ffa407c765802d1c821fb43f591ad24224a4c6f180a7299e13cc30d84e70a9e18bc440905d121e196c2a38137027a3d6c798805f00661cfa072c03909724104026901f00f23b2c016807100a2412c0728845108e46b43f892930b96404408c808a81cb00e425c904100a2412c03880791d961e3482c8ffd01ca3d6c09b8073024a04c4798800103a607640ed90111f5a3e041b091ab1fce392c16e811b0016495a098cffd00f23b2c028904b25124a64b758fe6824b3ff4026901f00a2412c3f691ad20ba1e7482880330e6e3cc4985905481cb00e425c904100a2412c038804d203e01e4765802d0f1a416402992751f0203946f181250fda473c82e90110f3a4144019870f1e6223c402193671fa1049603c8ecb00e20144825804d203e014c93a8f81259a4dac79881d303b2010c80881811f59039603c8ecb00e20144825804d203e014c93a8f810f1a41647fe889d0fe60bd4966936b1e62076402190111f5a41749b391ab087e3f443638fe6814f1ae499240799ffa40e4038803900a2412c026901f09a604fc25e904120561e34808905920ba10fc22483251fa20a9426c8df080e30144372904a807340e401c8ecb00e20144825804d203e00b48d68de309e6417405390410f1a41643ce9051006601e47fe40a780723b2c03880512096013480f802d235a378c27994b920b901e62a2813d1e6101c601c8ecb00a2412c71f884511423ff40538285050e40447f38fd1238240ac038905500f20394009800927ea4d249b7838880e338fc02f8f5b20720bdc09b8071237e09f2053cffd108a1fb401c8ecb009a407c028904b0d26029c82083850f1a40ac82c901120ba1adc21f811926d6225c0e981d91f023eb41b091ab07723f9c1b9826e8233015c02a8fe723563eb2053c7ed009a407c01c8ecb005a417405381d30116015c02a80591fce3eb433e902a81cb014482582dd05f2392c7f340a78fda013480f80391d9600b4028904b0dbe039481590390cb617942ca8fad00aa029c04440e5914200e476594cf0ae6179432d903880733ff4808811900723f9c028904b202216747c08ffd20ea4154072902b0d72013480f8893112a4844964805f1f5a3d6c0f291e681cb00e491f40e18676057201cc051209600e47e8803f2022112482c80e5205601b405081f101c10396026901f00723f44028904b1ffa135c82880e51e6200cc44a9211007e40449968fad0d764b2408cc6952081039601c8fd100a2412c808844920b23ff434380e08073014482580392056039482887371f6d0396028904b050600e4815806d0dba013480f805120961e346f9904103da3e0201cc0651ffa013480f803900a2412c141807b1c8240e409f8aef01ca24a43628119108a498416e831f058e37fa08cc62f00721a4c8d691cf1bc6385447884e70c36153c23388030bf5039601c8283114222a48e7884911e24bec930405180a208b47654051809a407c02884a7099101460288fe7009a407c26480e502323e0409293791fa1049602b869f0502225a08cc0e5099240440288fe726be3f44959811925fa414208cc281009a407c34f8057005a41642af91d50b524a9444e81d303b20aa417a8fad1e6209240a98043068205ea072c4c9202201447f38057009a407c07290511ffa0464092935f0cee1a8c7e890590502157c8ea85a9254a22540ec82a910863eb479880ad0925049682a80e520a21bcc026901f0d2e01447f386bf0992404402b802d045e113c720811926be3f44140812520b2157c8ea85a9254a225444e81d910861f4417a826d04de1d1c12482e11ca221d48ac4125a0220464b0c83610ed504660288fe70992013480f80e520a21a5c7c09327112a484402b889705023f44a9f8f31005a076c44e87f3010e04947ad9039269a40ac3628f35024604c4af5800b299a0462098d53f1e6201447f38057009a407c01684c903b6021c0928f5b024615848089057064a03141da8b9281cb132480880511fce015c026901f005a03941408fd11ffa4d7c1678257058a3e04798835f0ac2076c82c9197113a1fcc04380c502464d045c940e5899240440288fe700ae013480f80e51fa24d7c7c088970d3641641af82571ff903960288fe720aa1afc264901100ae013480f802d1c7e1a7c7fe88971f0240e40728f3124523d6c9a6929d026e40ac9c98fad03c604c4152920d106e4844263413180de0c7c19282dd05f610ec13683e9108e1e6c453923281cb0b2c0219353027a145418f8131082a551407244c9a0824d3c81c44c78d8a15cc7d944bb80de468478f44939fce41544a39354858f20fc44d931524f9029e091854880a3404481c84931fa20b1c1168ecb014e3e048f28051269e4a1c7d68899208241640a588091c99124e7fe8493045a3b2c8ef953f1eb604947984493a0720b1c1168ecb009a407c0538f81006e3ff48ef8f5b00a6124c3f691ad00a1) (ReplayFast.packedGroup 6 0x518c3e3848f20591a5e46484ff0dba1a5c4c285d715162a1c21a89d5149628d420085a88dbb13fc2578a7f0c6e1b6631093fa8d2b113c22886948d8f207cb0446bf83424e048f485808d6f168c36a83708d3f1db42bf469d89924dd234dc47329ae1abc3d346978b5a13fc3448a86895f12bca0385ad0d361a243e386970c662a8234dc4af280e1a6c3198631131a175c552469b8f8e1a5e25783f10c3e102c22a84531c8a2194a3746958dc612b22fdc7c728c603ac93f86cf0a8a17ecb6b467d910a244a2fdc0eb0dfa1a04212927924fe18e40ff8623280e529c8bd85970ab112be1f8861f089e114c25783d5080a188c3e387ad0bf610ba257d4070b5a18dc30f84ff089e114422987c7058e19f43e184030d2a22c445d84fd019e269c50284af095a57bc49c469587e2224441492a327da27da33ed40702ba19f44d38693aa724a8a33ec637083e1f1c3e187c10d9e1144a318227108240b22fdc8890e0a17ea1f0c3e107b60b1a2afc4030a63108c16344ff9546157ca3185390cfa257c4ad844f08a2114c31187c7138603ac4a28723019e1c3c27f88b3235e567c298467d8c4619f42af94630a72113c22886770f8e270c50380e7018a3cfc2598f3c8abf518c29c855f127e26fc33b867c8d171d8c4d04689889e115430e816b11965822343c33507624c6a33ec67d27de048422784550b5a17542ed8a7314da260430e816b0ad6233c40e88292ad63b5c52383eb0b511a169f48ed68cff1f341fe8623082e55a431c84450cbe07a42ea92428cfb14e42af8637089e114422986230f8e048452f8a67136a109407589c30e4627fc30f870f09f622cc8d794b10a6119de22784532b72187c9dc400f862a003a2afc55f280d17ee45a84fa8acb18c4b5a85bf105e23542b245d38c42492a2cec09903e915d63c085a68abf16b42ea85db0aea265c4c9843512fe18c422a84510b3a15fc469861d0abd16763b687c7039d15d62d6844f08aa174c464859d0c3a15d22efc4051cc916762ea85d3119216742d686310aca236c41a96b5024229b22cecab10c3a16722e9c5d50b5a234c2e985e90aca187455845d38baa174c31986311549174e46985ad0aca2ac42ce88cf10520484b048a728b53107c163459d8b5a113c22a857582d615aa2b2c45508a2063c2c0455f88aa188c464844f0ad21d643b1906312f9148e1fc92308623108c1eb83d9075a1ec4188451581ee1024315886323ee44ac1e2943111d1144e11b822a8a23173c5e1450f8a1e43ec24e910e8a1f12a425190e48a0b0cd42b244d981ea085c26bc82b278d135696b95e322b11326229845510c9131e1f681692b81124e02195f302f9119e31184490f5a1e9c1ea84010d5e49049c344498a22535a1cec90f109a1ffc372807d29364f84154828c85f710641fe862505f50e5ea66841f2c060b0a1c2d2691ac10d0e1ee919484e3108c18a919e801f003c13842fb801e254a17bc00f12c90bd6007896885c3003c4de4011801e0042056c00f01590b7e0078f8c859f003c87e42cb801e3f3a163c00f12910a0e0078eea81b7003c06d4173801e05ca13ec00f1ca909b60078de084af003c54941ad801e06b211cc00f151d08de0078a88846b003c5344233801e29220f6c00f143d06160078a008307003c4f0415d801e272a099c00f0e95048600788e6822f003c0c24025801e1a2a010c025001f008400792aa811f14ec0a440618a7a518a010c02100c22502010c18313be008400792cb13b210241f8850513ae0a44a328fff1c42221c444887d1042023c30c87c713d5023e119800f0a0a3f047ff89d70472083410589f102be0d0c3d1879d06de2772010c00f004249944ef402193460fc401087c704ae27aa010c00f1ffd00760999276802f10043b5400f8306003c53281170d0a19fc11a8233002e26cc93b8fab02661cd450d872d1f9a1ed47f14017804208440078a650d0a19fc00b801d0e6a286c090914e8043003c53281170cfe19dc18a842313be27f4372802114f21f1c375815c80430fdc08b8235046e08cc30c912b11d623bc410890f041a1d0c3a082a90e463f1c09b8310801f003c0f68021011e0fc44c1896f04af1864b6e422d8e5a0414431967282f747ec8a09124811f045c342867f046e005c11c801d133a2aac4e8817b0e6a048451496ef0e5a534c7028f6d011e28420bdcaab0c66102c08b86850cfe19dc11a868904720c54211955307de55dc91c8abb030e06347238a50804319fc33b87c70dd605744b989a30816403c4f3400f83da045c342867f1322008400796d724a500864c884010042262c51b86192cb900864c8840107d618ac11680210c3247dcb2e8409142d00864bc84092761003e4c8840103da003c010817b084a08dc11c81ff2a420fac08b86850cfe19dc344899d1556554c51e8f4302d210c444788cd1f562644342867f04661cd412b80eb0e5a1e8c7cd82a91f0908b67d5811683db07b411681170cfe19dc11a8233297e1bac136813f1d6909b633f8677046a08cc3758fdc84af28a4a6d8a22845b045c01086890f8e188ca3194071c86175c2ac8fd483db045c342867f0d1249e47d586ed035e1cd47a6408f811e54820f1c3ed05bd060650487aa82bb08d41198fd3209a0a0c7f441539bde3b54832828520f504c61ff8eda824b22d4486873e8237)))) (q (q (ReplayFast.packedGroup 6 0x167c51f8401066a0ec433b881f118e082c34ec56902be1d6491546778c621154228913f11a208649d0857e8b3f1154345450382362adc0928abd0b661a244cf83f10c3a113c22a8451155a18bc281881f118e4fdc1058569147e057c3ac84012456294c3ba927900721a7424a8e2c8b0b1dd422a84510b7e06542c24571867a08e22b7c6e5047a0a2229bc3fd2891140e317845508a2114c8d788d10b02061c112857f01da1db4119d4d10a6d05361f8814c82ab107c3bd87c4824b046c31d81550ae21f2453d83f1024a53347ed89d31456485c443913f1149049608d81250eb2140c3b482328a07049428187590dee046c2b887c914f60fc40aa8239004a28ac3688aad0812485c4438889227e23248fc89d3156e046c22784550c3a403c2b4899f0b5a06c42d345038eb2046c3b38233956e28fc30e856f119e20a49fb412582360554092859f0aaa21ec3ab8a3f067a08cc5294125823621044e987bb0ae21ee439187c914f622c4515812501ca1e3454d84070cee294c4ae896a824b046c22784530e0a1c6c38c8a131536187c06781250a0522c6204878c8b3f046c42089d30ae21ee43e48a7b047228ac204859e90831eec08d85710f9229ec1f88155081652dc4438889227e208455b861d27ee41fc51f80bb10f6210450995431536039438c82391161210608d803112d62104458c8a5145521ee2aa955890830c548c88e1f0e362a123ddc723023615c43e48a7b08a2114c2018a130f76274c3db8887235e2ab4319852c8f77046c55b811b0ae21f2453d8401147e0f5c3dc81550c3a232cb2e8a53133e06dc790891107591e3608d859e8def046c2b887c914f62ab43988a2b07e2485c443913f23f2274c20487b90b3f2adc807948f133d15c608d81550c761f0420c8a7b24fe274c2118a2b155a0e1e31981051cb1055608d878114a6055451f823391962ada0aac11b0466055455b4233823610043bc877d0c760fc41fb8a7b14260bdc20c87c90c0658041198e0d0f52576413a831912d5055630e811b080205542cf85970f02294c3be83870ae20b3c0c2878d0f5203943e48a9b14f6101c83f93ed2a8602ec4448a1310422a5c45f457182aa061c08d878114a618ec2b889f914f6101c37b89d30362403c4cf46f7880e046c4204571919e23140aa811b089e114422987230f621bdc3d48aad0eb215c4296899f0c6623521c3c11b080205540c3878114a61db4448887b1162236c3dd82cb0e621bfc3018a2b07d21034193838704c227b246dc11b0f02294c31d89f9224a29ea46ac1b113a522c643d88291122046c20081550b3e165c0c3878114a61df43b682cf030a1e343d480e50f621f2454d8a7b080e485cadc838328ca28ac4b5825f04e2284a3c6c44f08a21aac35090e321ba1e3486f415582361e04529877d089e114c55b861d11621ec40aa82cf119628fc2009601030a0b2c50987a90c4a0fdc3828a9b019e140c7d888ba919718741fa83290ec605c4a05856e82ab1ec408d8ab70c3a294c0aa8a3f09fb0ca49614155823609d44b5873114561bfc37b87bb089e114c20082cb0f52112c3018a9b07d205544658a1307ee033c38784fd271a50aa465c35706a6046c16c95d9027204f452c81f3133d22c608d8ab70c3a1e04529863b13f229ec1f88407116218043128a9b224a41fcaa188890176284c41093f7041628fc0af88bf053a1c5438148bf88061df416781850e36093ca9248b1823618ec4fc8a7b156e1e04529877d0eda22c4167840702364494444882127ee28fc13687190e3622fa458c40702364494444882127ee28fc20088b10eb21ebc38a8713117f284caa18a9a9163046c44587e10f221b944f648ad8812541a2b7c44f08aa05c42b748ab82d245d2453c63d03da08aa452d1f91559226e30982f691330fb49f644c3859e0bd486c842309850b2e3d882ca908f173c4234011884a004244bc62b1389224e2e189c89103170c53648758b7221d2405c629101521d62e18ab0908f170c4c94843889e115430a856a908324f455648358c56299a406c45508a618b4983480b8c562a92401c63b05f51fde32588ad11d91fce93b87f1821a042401046bf88aa114435f47d791d650ba3e8c3b323d51ed60d692788f4718a430a879b88aa114c32385b111d20f1c43f474b889e11542298e89260d1a7e3ac918c8b63115422991f5079a4c1a27fc63f05f512be0c39278891f09841c1411b8242123c533848f0f4626d43e3879b095e29cc27f8a570b621a7c0828a1d0846046c9c387230eda1d2a34fc4af091e29cc3d189b50c621f1c3cd84ff14ae16c422a845108a614bc8e288bf148e235434f81ce8f47123c3cd84af14e613fc52b85b108a2114c93c9277030e03b47278a668f3704842478a6c8e97115422884530c5e14b446b857e8d3b1154228869c8e8f0c6489d44af824212ba34ac7cd0cc112be24784af14cd112622494d50f4d12be2478695136a501c27f8a57084a1a5c93c859724fe1b8c2574695891e501c2d685d7130213fc52b86350c6611442298695115644fc8d791fb0a5a291c391884e8dbb0ff438981168db3188c3e6865e891f10c424786e3089e114444688af095a16b4a0344af8c6e113c228865b21b612bc8804697a4ee4e1448f44af8cce487a247c9a509fe12bc53f8697137218e436c845124f2) (q (ReplayFast.packedGroup 6 0x1db43c594bb299924c6370870b0e8524a631580f712471cb49ea491f91ea0fb44aa4915873e1d4cb064909a91636c2473c70f0e7d237e37187d491bb0fd410648db808207f2071c0e32475235660180f519f1233e3a095b70f21232e4489216910711b428e433f91060cfa45fc21f01ce224c79d46d58c5a1b52458c7db10852296895882b0d91225e3158db0873310fc1cc94188fef1fdc60a80f718a91a9eb6d86a71075224e06380c519e51a9e35386cc910719ec34089369103540467c484191c6210243ac6332a3101463e788368007000c028404d800601323eac0030fa91d76001875c908f000cb10426580060992003c003000d1f7600187dc8f9f000c3e748438006237a336c0030cd9210600188828fb7000c3ed47d380061f4a41ac40b08123052408c6331d39203661f91f91b6101fe03f812a901711843dd47f781e603d469d47bba0421ee632d90188f4712546d845158e5a14523cdc40911d223d48a688912dbd1e36acb916903991d2e3158bd88a2f54ac28b46f7910e44fca808dd88dab18ac62a4689a0c217847f94677945a4c0233ac42503fe0ff44b387c91d4e4db4954927e8b631b94a129446892b18cc110445388060b1a110c72d020a47e48e193d4843f114c57382210bd212545a184250b62087c56882c708025974594466b8bea21f4a98834a892b08842298ae70b3e1252334c5e1208516c6110849596ba18ac5aa422188a62b9c24a8b5d0b3e2d0c212821f058e2b442008b29044259722cfc639082e0ff43e69243141a1b6225fc159097d16161df83a8892b186424a87c916862d542b2d6a52255140e20491f6897f01d40e6449588a62b9c0ff84950ec22d3c21280eb24fe2d6474788eb10424fdc5949601150a12d63678e0907ca0cd4b084495960e125422a8b4e892b114c573927f01d612545a18625096a10242038b19166e1cc411a8f0f15ea0c94a2744b5892a2d0c58383f7276112562298ae709fe1254583445388a6140c5a184b50f8e2d7430c8676896b140c5a183f1081612d420185650a622c6421784bf110d159625a87612a21140e25a87c90a0612d40908b5d26fa2d3c74784bf11d1140e9ee8b188993093c1b444bfa27e47e45aa44b5896a2d0c2058b0728ca222441084bf16323e245ae853108022ca49fb8b58897f2c1ca698b54896b2c1c0908b5d0c5a186422a8b4f0c4a2d5489588ed0fc21f241fe87ab0eb204845ae8b590b86485457a44b3823a3d7224acb4f01ce395a22ace5f1d1d114e3198b5488a31b8c326421f82422d0c110863f22ae2cdc93b821f24f1088630e8b58843f088410f845116aa449444788cd2256114c5ae444f90e64534203844e88a303b408884511a764494443914d08aa1db4a66872305d2098465344559c16329a228c221043e1144229d4070f8e56c4809445182225a948959125110e45340768d430e5a0ba41308cae889f0984ae841258c46518c33a853d0bf500163e3927e8007114c2288125000a16e42278aa5000603b48de4003a4ee000a227c125000a000c212858482371b5424a4005824a00141f8811b0c5613242d8859f1499046e2b28005800a049441a81250c32115422993070a06049430c845508a64c1c32388e911a2001408d8a57089e11442598e8d1cf2131474544b3800a046c52b844f096a39fc2598e96896b0014092844f08aa114425a84bf1d061e1caf08e870b2629ca281c503000a113c2288e9f1d263a1425a811b14ad140e00281250c32113c22a87590a06191c47588c90ad229b42b28503800a04943158a670a0604943158aa08b6352640014503824a18ac281898d09921bb4001459f8c9647cc9f6456587e2049430c85b08993202c09240038992000c2b244c98006049430c84c9112e191a264c003000a5a944da40058006001420c84c90f9219a44e4859f28b226b2334c003099215964498124899300140928e9910ea001493c91eb0f9207a4821411b824a113c22886e30fee12b2002c6f7024a046c31580051319046e3e486f7024a186408d845508a2114c983874b1d423a5425a85e6800b0494315864b11d6232455085650249000e0928619099219a400183c707e20012334c4c9024a18641e6840b000b001440640038992000c00293e30249001609287c91101000e34481250c32046c2278451101a41dc7198e291c5a164c25a85e70ae639042288e2d000a000c0e98669034e0dec8e08e1c8cd31144716866b0cd22044491877706e60dec95b8e1c8993049431686191c8a132497c46f7908e049235fc4030ec211cca6b86af0f511a26092862d0c3221d434486f70d7e1e6c53946bf824a186440683c70c5a191c47588210416057c46486bf0f1a1e6c536478d824a186422784550f46167c2b48a4714661d64200922a8def0494316861910ea20343e4812510ea186408d84510e963a54b5b8ea08d13049430c8689101a046c22784511c6638a4b588e2c8d1304942e785b9132d19de1f8840b23ed1616a4788468acb05ac4214495a372125403982248a0704942e28688824b046c55b8125157a16cc08d850314f61f2420c8ab70c3a049455e844f08aa167c51f803112d651644cf816b0ad6231c46788d11052161471b8a5314260c644a6450382362adc30e8125157a113c22a83f10a06274c20585b30aca10d44cf8a53083e) (ReplayFast.packedGroup 6 0x281c38f8a050a39281e62693f7183d2806320840314021c7c4c988eb10425a6405d9477140b4d949ca4a01932623ac41095b9189a170462149ff893640b24fec0f31a4527de6d093f71aa127c62a4902e93db525c8aa46b7836218f435b926293d719042a486ed13d526962c989a493d752644cf4119853204624f3c3bf2025278e2cb927893c305fc4e294991355277e6fe960b02e236a24eed0232062126c251901700823b024eccb41164e26d457249d7a7ee2c7a4e9cb41224a2cd24e5c9cb13a3274424d973293a3409c2548ebe9397405480d84a31d79272630c893387e2140a06bc93301ae00824e2cde9159e05a459349bda27e26f24dfc62d0c562b8a4decb0f23f22cfa4dcc29d05ad023614c808c936b102cb6049b38c564f524d6c62d2ce1269e2d389a5a99a4e1411249a38f8a54843699222933f0ee4802499d950a29824cbc6fd016a13c24c9d12b0c9218b42e18c529323253c316864911d244fc98085c31a49263670487c2931711bc02749858c5a312a4c0c91112dd25fe56e9085165925f62e18b4092f7179c82149798b862b924b9c5c30b9e2b3a4b8c3e3278925be19a83ac926724cc010496b86ae54824b4d4751dfa3dc486d4965938202e2289c4210a25195e325947f0255143e28786569267270449947578aaa1d5a00dc01b0aae4e920d5c1b50355257e2e18dae92bb0fb48fb495b8b9e170c5eb4957867654824aac5c31b9106ee31e84212292089c0dd8236929f170c61e48e78bb256a246ac76306524854b0793d8835706ac01048bf93820fa2440c92918751fde3fd807f27ba220432087fb0ec2151c3fb48818ff649fc07586cf00fe105c0ff83fd1102560475393fd239a1d4c90296d491031fec32084050bc21d843fd86411ee51fee3e4807e8fef087c3fb811d1ed51016830953d17c108a63e3876082b339cc9618821079251ba03fc21f00fe101411481590f8e1d8431b888128ce1c8c2188887111244fc8d788210ff639cca3c8dd518b217b42f4894e8ff7300c20587fa9103087c08e87f71ec51bde31986f68ff722046014681aa725822202c15904521f1c3f284010c4603ac93f959d0d9e382494886810ce21dac3d3422b8b8e1d8c3cb407f8452056410f86370f8e1d8467180c51b6201fc61f94e30c6603d4847840511f61fec3e185ed1c1d01fe3e387e50802356403f8bc7279635fc27e8db480ff1f1c3f284011ab210943b08ce307ee031431b8169040e209441187ff102e049c03f80ed1b4608ac29c81872c664fba3d1c3c9258508a63d1821f02b208a46e583f110222f4c2fd9165189d17ee3e386232de2176c2fd481187e210c444488211dae373a114c1590f8e18dc3d1821f102214c4a3384030e4656e44a8882501da243c11488e711a920d607a8e58902320443d188352a0e087a408c1590c46270c19088be8f47056410f8dab0f46255461f8db101ea18dc3e3853128ce0fac391881092ab1e8c10f8dab12aa056225fc4bf060d255630f80c70c461f1c29889c307d6338c6d8959108d11e8e69389551b561e8c61f49559a4e36ac0ac86230f8e270c7408ce292a74184334494d8b8633f244fc0e711263cca0acc159113e087a484c85107da1024148963d1ca1227e6dc80311aea10c4444882127ee376a2aec70d048a0aba0acc21f0aba056430c96a52256403467c41598aba227c0ac86191f1224242b28c5492130a64201821f084607fc1f489090e3e4634a9c874f8e9e186414c969901760b6435883570ed5242630c96a52256372ca838951080e03b4a498d948abb087c2ae890919c5252638785008abb227c0ac84030c3229c410f81d31b6244ac47488eb11de44fc4108869116a1ffc2ae8dab0e3e46344a48c3f01ea5404364908f2bee5a1c1e080bd0186047c105814b034d252614c842303fe0fa44a480bb01ae037c09381ad2b1d2526193875905320b6411d83571ab20fd41a5455d8c56186406384692bfa480427383c710fe15746da49478d620b6244fc89f043e18644a385651a75251e1f884090a2a10bc44788cd0c9625162e18dd49283047c3ea493f8dca4f848b08790913f1864693821f02b2074c6d8862b01ee1cb489588e911de45348d787ff121e0ba429a8127025259443a0828500ae128c242889f000123860b287dd0cda1d6c2a8877111c11bde1f79166834f069c933800682b3087c0ac86f717c236e40188d751a0223961f993168def1bdc47286f7043e056493b80ed13062abc5ca475187de185c064870f127e3a3c2f985011176224442b8750927f0fbc47588f510a222443a8c2b10796519237bc159043e338c5e396d311de0e7464942b181921c3c15845e58e5a493a0adc75102b615620acc21f02b217946dc8c5d2d66102c37b45e582b21794472c9831f122dc22f2c159187e18b430c821f178e24fc32488e911d644fc41091fb294a35fc6ac91690b9e38bc71885e509a657c46494159927e0a6410f81ff08425484193815917c236e40188d7507da3d0c0b48431018e22246e98869072f41cc8c64159927e07fc14c84212a4218fc93b927911ca05643c68237039a0e6c1cb82fd0d1124fe49f821f17c236e46a180311aea10241f696c102d23d0ca8388890176374c434871f231a1d641919445069d24fe1918688927b1c6c38a8024927341842f090b8926f))) (q (ReplayFast.packedGroup 6 0x118437790e88a9718f40d88512892718ec25d829905ba06ec28e83ff0ae619043eb85470a96125c717808d124e40cc4aa8edb0b5a176432588eb11de20843ff899113e2124c5428fdb206a164c2cb82cf0de6408c7d2870300c61af4242860111465aa448383570e5e0b6405d908e89270ffc1278769272a0ef4249836c9323108c31d829924ee089cac3859705fa3f6a4aac61913221a1c817971112be25544a788eb01ea26b441083c1081e11a46bc4991ac2640ba2a5c6410a9218ec25d851d132638bc49390330a962a147ed90350de21ad639b90308a97093c3b486b4897706ec2a58b0f09761bb456e84110c322d042e1947b0b1b041459f44bb8b1a06ec2a58b0f0c32147438f918d09762cfc56e894b929644aa2c6c1bb0a962b242e786410a3a5b4c2c688e9137a2b722a5c9fd0dda14742a5918d0ed219ac4c8880f0bb256a408e8a4893231bb40dd8641023a26fcac4454b8c8227f437681bb0c3226442a585d913c1152e32089fd0dda06ec2a5811d137e3d4a4fec641037614742b9961313fa13cc38f918d0ed212ec08e89bf0cd63d5401c85e71ea6125c26984b9098a13447578f511e9e3d5c02c86c1005b00b489849fd8376584c320851d0c9623a4475913f104216344f893011a4a34849848b9c93e330f45b49309187116360ff858d13c126fe4df89fd187526fe07a80f7181524de1ff916c924f18ec38a871b150a0b3c7ed41bb926e06ec4df86192d4a19220ddc51d124e06ec12683ff08460a640ff952b24f249dc376893700e2288c2cb94cd04720bf438d82d281af07140de80d6924f249c4f8876093c7278c93f49f193e216b449b86190a3a28fc0ff858c94571904b11492793e216b449b851d1456192c34388f5146e22444934a2b93a6147449b89f10c82151c717858d023a3d4c4c193908b1b18ec212927724f25614af795172a3639242c689c1016a18443d0915e93e3291c51589370a3a1d84376880f231a1da4335811d13e256a4524c0d7049a037c2368097211927c6320967713e1291e51589370c32147438f918d12e612ec51fc9bf147b5a9432344bb8c76526425d9276946f101c2048b0c946b49ac9014a2b945624dc3768a0b1f1225e2515c937144725cc505c64113c3151c81749d38c8254424c9c4730d5e282a335c7b10cd524de4c9851d0fae24dc7c483f10a3a274c47588f510422244adc9129189a05ac9f68b6b0d0e30b24e9c61912a9264e7c4893707e214744c99217085e304c203868118121a1c5b14993926e186444788cd12ab264c32549378c32159449b83f10a3a49dc038949912aa23ac47a8821112256e49f68d8a92ab03b432589552b9211a249bc3f1293224dc47a8665912210bc20384091a2d12ee21281ff07fe49e4af78665097524dea4c83f1126e274c325495983da49e249bc51d12b20ffc446888b121e1f843128fe50c9624dc49f8ca493b3256c325466586ae19924e9c42f080e10242e18d189343170c5e849598c8249dc2a38e492a3648f43768f2702fa031c7bd8dc902d62f3a038c421053207fc1ff9277011a565c08a8113046e01c406f89588faf46343b4876714251e8e312826c8cd71c5c167451d8cd6147458f8b3f168218ac3eb93f68a5f18ac273852e8e9f47cc747451d8cd6268428e874f11d623d4410889127ee27623a7c66b29b61e8a28ec51d0cd61e8c31589a10c7a27842ec81b129b623a447588f5235e208444893f713a649dc076874e934319ac3d1862b0c322c9c1f889a115b2102c50849a18cd62c9c28e87a30c5618f44f085d9036250bc47488f5235e22448928b1d24ee03b4315874e8f472d4c5928721a7ee208444487a32d8119ae515866b0a3a268451a8a230b5a176432588eb10421c849fb8bc4944718ac30c912b11d223ac89f91af10424fdc50080f50d925a1c5118d7c946b36bc61d89dfa7ee18b43ebc8210fad2686515866b0a3a18f44d0862b0c320fd489588e911d646bc410886927ee52944ef820d178a02ec2ec81b10806463438f875924ee03b43a78d7d06520d2c11d9394934336bc30a93f7104223ac4af86470ec617c44d04a23830e288a515c66b1456355a519c5d90e9d28ae3358d550c3218ac32488e911d6208445a8a1b1aa646343ac85c311da28a63f0921518f1288e31d874e943718643158469018e139cafe83c72dfa4802335c66b143618647c48a1f8aca28765048c52943718647c48a178aca3082509c23905c128462e191f48cd719ac506c6190ac927ae2e196a68e9f1e0442789eb0b4d19ae3a794990cd6364c504d3f70b865c6a335c40307e2186420384fd06524494a83907f110e22244478dc9017621a4466871f231a19243ac866a8e9f18f40ff84031ad6170c32588eb11ea208444895b9224a358c6a5871f231a213ca4b93690e6a1d3c0464a07880e3e7a4f5c72308fa14d228ec51d0c3227ac58f8b3f140b18ac32488eb10424fdc5a049eb8a3a18644f5862d0816192447a88912d821864316840b164217340e349eb8a3a18644f58a05137e1924475882127ee2b92502c9eb0a3a59dc32588eb11ea208444893f72932274a4f5c51d16422b642e6864b11ea224489294991639147632089eb0a921474b34864b11d62084b6389f6940330f49fb8c1a8a3b18647c486410a92100c500864b11d62084adc96990176) (q (ReplayFast.packedGroup 6 0x1b060418373133a2aec2b9862d0f02138401c87230e621ccc55887a9030a21ec012868d0c5a2ac447a889111d6208495196b3156223b43f088ef121e23a48d789fb19be31942e784e70dca14b439c87970d821c1c42047a991ea224447588210c2e5acc3d4499d9576185c0418af5133a249c5868e8f0c56292c6108a07185d2c3647588f51042224452b83f125ae4fb460c4b0792ee2f924cec6170c5a249c5838a24924f108c18a95971c3e108c18a8299124e4ccc89c80d9049e2672583c62d11d244fc8fd88f511225acc4bb8d44886f108c14c83b9086e387c4934af581062b9e20d8315053213843998403001e043c70f808d23ba0cec5454ad1921e4f8255ec70f27c12aee9e08082956f1c8c4d94a7b882a18ec3e489f90f821ccc3b6877914f52ac630b8a24955b0ebc53c4aab863e4ff2442d6cb0c850eee20c863b07fa1f248f589f91cc61f04967936d07764824b6a485587ee033c387888510aa50aa552c40d28a5221630b88cd110a50da550c3bb23d52686a3c882111d626843254a9b8c822a0e2a38a8293fb2d2c6778ab32da525264fe8e37169917ce2f98948952f173c2e18b928b4f23a439185a690ff18ac747872d11d2169e8d789b28b4346bc89f84e70a5a11f42d085a70a9a061c43f83cd04311c0638084f095271b4cac14a8f81ce3c9a545c183127a0b5c16a829d138209440124a898c5a1152543c1852ab121063a288408e031c041f44a7f8c563a3a1a9c5cf0b9a170c5e5430f8f92398a041c0830c761f2420c87c10ef20bdc30191ed0d9e0ff418792910ce21bfcb6a876b07d20d4c8f54a7b8f9224f4abc96d4934b170c5d246dd8c4a1b720a6c40f029915b6314856c87230e448da48ab8b2a26921b1c3f511550d561b1835492e30ffc4b845238b5e4412209c4130a451fde0dd87f694f30c4c91b456d8c2a15b2539c40b247129b62dd9470871f074c1c74a4d8812102c60749fd83762c022e2c5c52d9d213e1f785cf23e9118e23284631161020e52689fd1742213c0418a6988160fc428849fd909e020c526822d13f9293642780830c2e3e1a041c84f010629344c18b6a94cf18ac6084a6593062d8a52fc8f51122288a52cc62b16d929364278083283618ac4c18b6c94930a6c14e84f0945b44945b34a0b978247ec6bc48099012001a427c083141634846918c0b0c5a185c32488e9235e18ec5ce913f23f6344c427872309ce14b42e7878111da1f84477890f0ae61c8c50c80390d8231c437287970e721d143858707108321043bb4a0b8106282c5248da7187228b48fc4a498c76020c526884f0c2e292c524864894af4b5c60d4a4991de243c474913f0e4629448fc8a490e8129360418a4b141629346d38c391af206348fc81050e5a421441885ed282129360418a4b0c2e1924474913f1416293452586170c9223a489f91fb187629563968a5391de243c528c7410dca2fa2526cc2923f235ea525c62b0c5a30ea505cbc117862da4499c61712951ea695192d7197d14462e796c887cb4a8c5c240838a22020c4fe851101060f943d4898317451ea64c18665a40e2e421f2c51101061ea45d183f112ee5b4c68588f507ca19923d4c40907e210bc44788cd13b11446288862b010627244c18ba086af49fc3bc877d01d610940ff840313fe24f43d4830f0dfe4da41ba835705b11446041862b0c2e192447a889111d246bc2888983126644945cd49ff81b2034c4ac45118c7a213c79087231415020e04189ff2da623ac4108511148f337471b8da88a2327fc04189771aa6369c1f28da91a4235e420696d311d620840b58ed7078a14421f2c4250c7a07fc0e1884f0f020cd41f286d312dd1446b6988ed102e23a48a685cf1a421cb40ee8191830e089407682ea83133f8467040838a22348c315861713fe173c32288eb10424a8c65a8a7d1a0a100431e81ff084a291c4ff85731a4a344c691862b0c2e173c32288eb104223b440b88e9235e139c50c816b08ba077406680c1030e06440c482250fa603b445093d5237a1ca4242808318e128fe20087690f5114464ff8a3f0a225b4c47788ed121e1f8452487410e4650d4a664a498dca323a523c1c30f02513419a896f053a268a51fc6170c56192439688e9235e567c9ea49ff973a2f0c39689fe94470fbc90b4a0b81da26ca4ffcbc30c562f04273861724ee03b429987e311de584c32149fd93062f3a4f8d6170dd5228e31d884f0f02228a35ec6bd2e112786802843f1fe126f62098a54937318ec8fe807887234d1c96f83910b4d22fe372878e90ef21dc45f499182d22c2a4aac2d105a602c43d08610837706ec3b0895492ff11b426e444388260ecc22148f188320bd2028c05111e125560dd89d2861f382418749078f421c549d248a3860a0ea22bac1b70ae921c62ff85fd0b451d5694887548faf1c7c8c6836505a9138631d884e89b7138426d86a5243906ee3e481ba8eab26e439a40e1837a0382397c60d0d791c0e07980f716d91bce16b86ad05a11af63aa83e88a3b12ac2528ef2897721c447a449393fe41320ddc1bb0ec2274c0ddc1bb09262d0430c84bb053214741ff86410b861f5c32588ed0fc2151c35e86f315ba282c71785d91db62b24596818d12fd1bce3eb863b053207fc93b89272b0e0bf45768fdb0dca50d235ec7d7167a2d0459d89930dc6) (ReplayFast.packedGroup 6 0x29ec31f8425294a2ab65278c78951b52946a2480d810620342dd8641061e2a32406c30f043d146630b80830a320cd44068aad1bea2a6c03f8add21ea468c47583c110423b5c5a04a9ba2d2296618a8e1e901b2964041880d0c2e16ec314864711d6232441088e9083e2a6c31f84f7149e324254dc6170b7618a432388eb1192208447484f7187a07046924a8f87fe513414d841f066a07fc1ba824f049a08d412b94cd13020892406c41f1a4e173c325880d0c7e29f65278c92901b173c32588e9227e203252cc6830a33146430b808314b2264431485bb0c8e23ac4108a9b0c2e16ec314864711d62084474913f001e03b4088930d14ad213e410884f1b6129668ad85198c2e020c28c8a590c5216ec32388eb104229f45478a9ba5ae2c7a547c5bb0c822a363e4817f138a17847cb4a7d8a3216ec30b86290c8e23a447588f91192208453e8d5709ef153c76b845d02d613da53ec6170c5216ec53e4a59843e23e44c8c9771ab123e63e493288a33185c28c8a7b14b218a42dd864711da205c475882111f24b5c56c48f98382264447c4a7b8c5216ec32388ed102e23ac4108a57038223e40b48d0494b329642dd83190f922c1c37290b9215e4d3c85f4a598c2e18a42dd864711da205c47c81c114b216ec30b81c10c52191c8d183cd11d6208427393070a9e4b5c6864a5982d2342a28cc5190daa2ac228cc8e911d644fc4108519294a309228cc62d0c2e173c28c91f925ae35b2527c8ed0fc223bc48786e5231645fcafd4a47853e2bd2512d2a3104223ac5584a0b87c60f641b549fd87da08f4b1883cf069126869518afe933345a46144985832a252227bc56b078e13da44fc21f0ff61fdc44f48f98b765652471cad111dd1bee61f88f91afd18f637d878c8a33293c687422382223adc111400791c6001a0e0c4112345020e28c81c1010606ec5c78acb29162f3a041c6190382146431e8bc101060fc4b6e8b6b02223c845dc8407151a47da44dc62b13091d46203840b185907064c1863d038206ec28c8b3d19ba522c6d346c1918244aa21bd2d71aa5070604185190c7a10dc08881c113061084946818719ba173c1fb96e31b51070604184370842044494681c11e420a6418a82a2886f020c28c863d133210dc3608c39185a0fc43a846c18c7a146431686c10c32226a360c8e911ea44fc4488a0b0f6e296221bc0830a3218f4211899905320c542018927086e388c1f483270d82186444d88e911d658dc41092d71a9126665738999130630e24ccc619113623ac47a882111225acc523489b8c5a289231ec5190c7a2aec0dd8b8f1596226c4d0494980fa077a31ec0830a3218f44cc81bb113625244fe94990c5644ac47788ed109a205c3f0948919a231a42e786e500fa57ec145837b03bd25264cc96d311d620844a4463d9536020c18b8519151e312cb6985cf0c5623a447588ed0c7a44fc41087e1227629ec52c8e3718992a3e28c80830c5a226c32488e911d623b489f88210fc247ecb5f85cf14f6334471b8d8c951b18ac5e74a5997fa47ec668491fa5ae307a478cab30c951b064bb8c1e8c7b39d460f45198d822a3436085190c82151c0dd863d159a032454746c18a3219042a381bb0c7a2b0c073933c8c7b190404186c10a3206ec48f85470c7a108407392771e4e089ca4c80ed019e173c325902f11d223d42cb91af11223f6c55b88f0940f259c17e93fc923f190436085190a8e06ec073891f01da3c9c06785a7818e173c5818aff0c96169c4b3491fa4ee1b02478d12519a51466360863d0a32020a427c8eb14fd1d4620385108d831b0442788f116d2247c0dd8ac10ea22d8248fc6c1109e23c45b486170106247c5b083ef0e1e296432491f711de101c4878b670e7e1c8c270491f96d2249c5738b6d16ca2d9c315891f1d1d23c642786c111e206ec5868ac091e3213c3608a0716c22a345b6484f8d8223c40dd862d0c2e19244278a9b11e31b04478862d0c2e192447788f5121e2244592843117161c3c9f08b7a964b185c360862d0c9223d444888f10106249c57396b3176e2eb427e8bc4963318ec7ed941504e21df4a9d48f1810618ec3168617140e192447787c92d7e27e448787230e6223c458c8a3f0e0a1ce4372845516e92c6622a8b89170e13f45c94a0781061f243d449b382da058c026484f91d620849518f8917151b06360884f13662c640dd8b2501921c3c3a896d311d622d45034b2593062fe258cc9b30d8206ec58649b3909e1b040dd96d311d62084b44484f8d8206ec30b862d109e1924474913f235e47ec58c89b30c2e18b432488f5112223bc48788eb116a03243db870f29421cfc39184e11af526ce4d98983199926ce27087231366260c66f4b198d8206ec4278b0d8f92039cb7a49b381ea26ca427c62d0c2e1924474913f23f623d444888ef121e1b040dd8641161a213c8fe878109c200e4391854716321c3c39c90330f0e1e7481b4b1988622bfa427c62d165a102c4274b0d8c5a185c32488e9227e47ec22a81bb2d7e2bf257ac41b2461213e57e884f1659281ea508c3a933b1f3c3f548418216043c01047a9884618eca3387c10ef21ccc14c83150806249c49e96428d832aec4ce86c10f5218b4558862d11d223ac47a913f104222448fd96b32d711b064ce8abb0d821ea6b6988eb11ea208444884312d09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ee3328bc909f63eac5d48bdb08121cb41f8842f111a243c8c58b8289f719945b98bd509f61a423f7c2350f8913ee3328bd51792102caa18b970806266c14c8423062a2f6c3f78497113a2ed41bb80bb23220b4470f8705057a0c9c27d489d9792249c54d8be1029a2ef227dc63309ce0fc430f840b06ee5acc05d80c1110e2224168913f104221a445a823b0436527c27d834b0202211c44e91968fdf199418a85411fe1199609087ef13ce19945e08b9d1d022e2a332c9e70cca2e845c784091446221c8a68bcf29a61cb45b5924f084a03b448b466593ce1a4c5c2840907e222b42178ac3111a243c332864d0dc62a8c5c64b37830e22348c282249653187cb4c49e78f8e14c420089e6960f1c1c33644cbabb2132a351c4030e361a8c3d74abfa1d244442538f0686e3471c1b89678944b0efc57a83bc92af0a6420d89568ac33dd42b08ff2930b3bd48838ef0923f1b448e0830a92331b9471247ef8fd2100c29883230806188c3e387ad058a1eaca3194071c021c54354815d0a7e04fc9a783bd0bc6497426189cb16f91fa63e38ffe8dbf18bc4914691975212545ed44858dbe1b8c242463d9f562dca2f9cabf25ad077e4c284370be6020c31e85c50562077c93c863f084a57bc0e6927700fe16ec31481ff21ea23d44489125167a523466e878d2a35077e4c2891f024610dc1a081de8b0f17ac3f441df832a16ec31490f511d223b443988d1102e1f843ba93e7284e55ac2c395fb0b060e0c0ef816700b20a1434884a30aa602243b289190fdd261648f85c50be60ac46bc96a521e9247e2e285f30562020c594463d960e17163e482b1010618642e28acb24fe1db431e891f0c5216ec51e819511d223b4468881722de2d344c28ca0923f020c3e485c51596087c3fb8a248c7b0ac404187c90b8a2b2c2f98d8f166218a42dd948d0c7a33422e2c7c90c3217cc15880830c82072c59b85c50b76247c2f08fbc8b8b17146274b378c32363c6c68c2d147a05ac8d188eb07824c82594cd8f1b56173c2038b29041d2c96203820e949f09ac2f596ce923f06540c78c2c9023107c3e29443075917ce1588083123e10dc30c88110c5243d42f98a3f0c7e107c5278c8c902328fc4088daa947f1004a2687c912ce0ebc93f86ff0efe08d40c28a3f0d5a558a21bc2b101062c9430c8b37147a23ac47a8821112210c421b4b379ace39d4594c62b1b952c9615880830c821f242e785e102fe3e5c586c16902d6359248fc91f0d062c1e1588083160e43d447a8891086243d447588210c3230e48d183c11dae36a2583cdab14d2313a48fc6190562020c5838a3d11d6208448f92d723460f0476b8d64960f313c3168e751acd2b9e9458e3684d7103c3ba826a959b2b3440f4ad1853e00822e2c5c51b9d2b36468916e95974ca43344abf82d254a255dd2a319b52ade6bd847f1aed2a0e1dc8fa094f3095c2894a3d8c52446a44fc3ef2db917ce2e78a3c8b4f17cc22a44f7884a12fc11242b1930613dc091889f05621904073927701da151c79380c90b4d271e70487350da6271a52bc63f084a55fa512c123010619043fd889301ce41844ccc5e11e89227e27b81230fee16ec3208547010619042f0902e9103545c322c29b0262544a31ec7c90fee16ec041863c8a331e3493c42b189ee048c30b884f0c5216ec32288eb104214644409685110213dc09185190c2e213c2dd86290c8a23ac42888e9227e468c9d183cb07820ac466f48818c8213dc09185190c2e213c2dd86290c8a23ac41088e910e6227c44084030246151c717808d064e295c234899907824eea440c4f70a32227c30b8123109e16ec314864511d246bc4408c0a913f185c27b8123109e16ec314864511d620848d183c108d1213e041889e8a3319040918a8289ef14640418a7909ee213c30b86290b76191c47588212546185c31485bb0c8e18fc2128a4f18c9213e671884f254513de53c85190c2e020c51286290b76191c47488eb1042232495184f719c1289661f8ce30c5a2892558d2a3160929f61fc81cb05860cd41d7962894f31f2404189538c82254a406d6611bc91bee04186698c7e1094af7927924ee07fc1fe896723d64db455f463d8c8219a228cc519101a29e430b80830c7a01fc59685bb2d9e2b740ff84250c7e49e4af795130f1a545a22dc2b508b518f637d863f084a0ffc30b80830b9e18f418a827f077a29f4314864711d223b455b8873102e1f840ca8ab118e210349f38acb03b92ac60ef807b0d4d18f637d842503fe020c5588299022218f41124ab18106173c37d863f084a0ffc13f8ab10c2e18a432388ed0fc2205c4748873077a2adc0ca8abb18e21034ab593e715974eec0af875926c12aee0ef81dd00f6057c4f84ab7949e320a558c63f084a29f653e96d2951b4734a6646fb8106072c37d83bd151a30a40c78fa0951b065453dc3bd1f4129e620c83ff01060c3c53d81ff151a0a641898a792b9653b4a95893c951b020c1878a7b03fe10643e48967096a49fa4f8cedf0cce27c253dc21f03962a340c78a7a951b2b6c0ca8a7b8f923eba4c8c4d10a81203628c8083101a264237dc6170df5264630b8ab1132229ec31485bb0532108c18a864711d6208454696cf14ae07fc088822515670c1c03a92e72a412ac603f8e69163d29ee4c886170c5216ec32388eb1042) (ReplayFast.packedGroup 6 0x36cc4868d8108061d4c64a8a8b062a464405d80d914c2356c19487831b6d2986201829905a646442119597049e29843998731150a180c1364a8b9a521cb4130895512170ba48a6890b23151d4e6d9890d1b021c1438d8c950dca03a43a983b7151634a414c83150846565c542916b01b22982545c72d04c21cf4485914d05d22556076810524ee31023a9c705192a03a46c086e50e36100c5458299062a3eac211808d18821d4c6dc863b0f52249c397890700164f944aa4753864e108c18a82990eea4fe40769415061a4bf43a990d2951732543728db31a521cb413090cf25fe4a148434a5987ea55b23c1c3f5276a1d8c3c1490dab02090c62088cb9a5236cc3968633020a1e469ea91af1216462c64a467da76a4fa44ea44c9866a100c3bf8235030a1322226cce50e1e2e4c30f8db3285222d448693e119290ddead6867d2b4d088e49d842104450d1e048802084e318fc212962681830ddc06082431f560c54201834704e2317449383b7089a2fca138cc5709ce0fc41218c352a82108c3c88c270856221c138832714b2458a3c8cc5709ce0fc41218c35065209c444393ec868f108c12183150532100c20583470c761ea4493872f0c3e41fc05d91911c3e0b44483800b27c9113637290932bea4bf458c4347848633e2138d1af10e62ae2121c423062a0a64201800f021e387c4ab91dd151609cc39982708183100c27d83f1068e54bc22682431a3a34440608c170c7e1bb493b9279084a57bc6a18109030e06b46c58775049a31dc21586e5110e222c43987e107021e44193954a8183347469e8a272a5e0fc430f82a50c66449483f8a731112223444580cd0182065c0ce8d411042213448787e10fb6527c41f8ca48dbf31ecac5424387e21b7c24a8b291b2e090c31d80792bf232a2226d52f07e2113468e88cb182e1bb493c8d43030e1dd4a5548cb8422312a226c341089a0fc436fd217111a243c36f86ed11951b7e1f89217111a243c44391af119649dc93c80ed030e1b7c372844f0c9a365a36fcca90dbe32ba465cc572cf62fca226c4951652090cb32434789f656044658347182e3444343844c868f0fc45498495068e1a1c6b748cb868230bc1f888cb1527315c90b872d111a243c8c58bf291970fc424a92171112574c6eb48b38bba07da242c1711ac50f4620f91db26ae2a4c3e2437789f6363c1e88aa31f563014319840b141e0fc430f84fb116633645e891251a02221c444888d11160ddc5398821121e1f8406680c1032e0674a4f87d30fba228467f848518da1db4462c6e52b1522ce6028c6918b2332c1d88b8c87a3364c376927701da0fc41e88cbd1a0218bc49188cb11890f461f8861f0dda139c067870f285222cc45d8857285658bc6a183d116aa35026c9caa30b4230126c7c69319f502163e980849b1705dc0bc802085b744fc16d4d638ec6026a6b0c6ef1fe9352e0c380ed0b4a1ec4a0a4ab9862a0a64211862f0eea59bc12f827115720c1a67ccb290c66139c18a82990816100c1f883772d6629cc05d88871112222c70f86f3227e46bc41087e1043603b4a0a8723150a14b45c7814d0afa15dc6a793db1b31329663b86e51262562c1258c7b86f60a22625c341185d090e31d840b080634f46cb9125110e2224446888b06ee0a5c410884d121e1f8405d80cd0182527c0af82431ade375c65486e504c2462cac582890e461db411d87c507ba0f7c7b3836e84872aa41218ca8965337640a68d96889b107c2018347092a350c24a8a270c66102c1f884fb06ee5acc53980cd01822224446888b030e067c0cc87cf0fba208448787e1100e527c0af8b291a2205d41d89357245616cc2264b29944e312c63b434788160fc469e8aa91bb218c4217888711122234445913f1042213448787e104360864594949f01f203340018837054a32a4372918b17220b8c1a38288977330145518c56960f33ec6ec8bb91b2d1c2e2d08e81154634f22d0ccfb092a32f2242d1af0c7615cc2738fdb0e4614b42d084850b5a562c39c949d0ee61c2c5834c698d0e33fc60c8cca971b102c1f8837714e6061c99b876d171931663498d0119f6102c50791bb07e20ddcb598a73019a0304446888b033e066448787e10fba31b4625c6e517221d04392c7290e4a1d72121c899111a2134372826104860a225e5c02b179530be60b8d411a2230669fb91832d652f569fb8cac97a330140a68cd89797065c0ce87d30f9e1fb441b808704961c2cad648b186da1e749e9424382c6276c70c8243033a1bd63b88773116113a60ce899d25c50a5e27487270e0e0a5c37a4bb9aaba4a8a5c9c0cf19c91baea5b842d0812305a351c6670d461baa345c54f0b661a2a5c8c7970af21e42404c80902e92e3e6ed93f71ae92e360678ce5180a340467f8c6d07e216cc20594128a1f1bbc28747038e062e8c07a8b62971327549f493b68d2b188c34a4b7d819e2e425aec2d516b309340104b558c5e51aa5a7d27701da493a3c2c7c30f824aec3678e090f0a162ca534b4388020b1a332d2d927ed13ee27d866516865cbc5694b4389f619945ea8bdb15460c3c5cb4aa38c3e1c3c067957b2545279e21a8be0915b1dd44fa44b58f0220421abc42501d649fc0ff9601150a0d5c25a489d862a4642348c5b32c9113ee3328bd509f62b4c0188bb5179210c444488211bf9)) (q (ReplayFast.packedGroup 6 0x1874410820b02ca05bc8a6913f0f661dec07f87dd068a08642fa837d066215bc3728aa504c21c9c3958289048219b21a2c61d1042082c0b7914d0ef615bc3728aa504c2562c393872b05120de412088e0854f21a4410820b040e0d241a685ef05520a9c1a2400780460fc400386871571001e2059465110e453427087230422001c9278c2e800f102ca3288891042221c8a684e10e461e041b9863b0ae608442138ab9036e30bc14882e701f203fc408822f064e21f42fa85ef0f320c74539820b041a39bc0a580cb0d86001c3bb437b820a1cb4aad8833249d0b6e3b382cb0472476c8d982730309008e1f8802306f60b6a2b8ce1b04310e4e205952286f70f5c200840b084e03043128429110e2224446888b227e2084426890f0fc208641c9861d0416083443586e527c2562c38282a90f5e0a243ac837b1722366a16dc40b0852221c444913f10420ea49fb8392847f1bbc80441ef85220b6a011c1ef084e03041f8823f0802102c3128429110e2234445913f121e1f842b883d70432061c2bc922b00461da4165457997c215e45c14571910e44fc2058ab9076209dc0c383d7043109de19a8401083e57fca86800904ed08fe1eb840b07e210a411f959a87af18c4497423f8816109c06087f907e210a4443913f13d203b444587e1111a243c4268889104218940c3805b0ae20f5c6ba8a3b1ade32040cc80fb27c21b943828b910eb21e9c188825f051208fc15487cf2d76081c403861d02e90f5e5c780ed07ae061c21380c1083e18943c486e5047a2e44144875904be0c441d68c890f4d1e263458cac8ae3102c21380c107e210a4443913f13d203b444587e1111a243c31285710f1127a6a59821b125f18cc6ec457188160fc4214888b0fc2223442688891042109c06087f90ae22e3a165c625059646cc11a4571830e107c34589e9195a1b9411e8b9105121d6412f80e5125e0eb438c857093d3189464487af0eb22e443728cac8ff32e4c20583f10852222441093f70dad1ece07d80f91a791dee51394d3155115be63b94d3195107be20583f103de51940af88891042082c30e839284ab09547e143a99a9e4e046ba43939b3205346ed434b9ac64e0462c41ef881651943bd83f102be0ea420088891042221c89f840b18f6086c10c80ed04aa1ecc0c3888d121e21341eb812313d207bc0f5834b1aea320410386e527c202ec1c982a902861fe48f08fca8697061c07683d7083e0e4c1d6803904be15bc1a5439387260c446f29043195e16cc65649e982be0fc4924825f194a4fdc2b78cac8f67109c5da8b83047a0efc7e1477b875210042058ab9172651942058d630c62221c89f821911161f842138cf90eda591c36bcd4129a6375a1d4c40b28ca109c060815f08160fc44438889227e208463d8219030e0ea436b820b0c3a2f7a36bc41f0c4a05dc1d8950d26ae1b5c3bd82cb191215643d6826d0f6613b489143a987e2109c060888911161f84443913f0816057c4108c7b04360864446890f0c4a048c4fe825507521e266ba8c810af31b949f0916117210ea6434882102be2f5401c83a903de07ac1a5823d1f921e24a23434b80b632bc4f48ca9033215e407d820706963b0a1d4c039030e3f0c1d4823d0afa32ba5eac8691042189464487af0eb20d3c11e8bd493fb21a40af8625176a27f43d78759288e2e0a6b1cd4329a6376267cc039030e15f42bc83a903de0c747f943a9a0064b541d44ca5ab7a35ca644c7130e3208d263dc5e9041531a661a956b18b9316668e94d31b2d312e6288d910852221c89f965923f52e4e68894d31add2e3638c87a295732f6ca698ba893fb21a4428870513fa2e0a542c5b52dc505ee349842709e603040bd8cd9080e2a120bdc17b084e13cc0608693180a0fc455c8cbd02223c841128d011653061c2df96e319fd2ae62048a85a01e33fa0bdc42709e6030455c8a85237605ec66c4a8588162a14a324875881635bc43a8d4e9633084468e86651b2d2ae6205842709e6030455c84e10e462c6463696b30dca4f7a58cc4e10e461c3ca32919b11192ae655c8d0107e255da55cc40b0e1e5194443888d227e243c73293e1195d2a4e1088d430cca3762545c2cb0f812a16443913f111a243c55e8995995255f4644491d9b3655f46ec490d884e13cc42c80c08b0b0be42c248598c3e3e7a375c91d23d2556a332d1770dd50f761ee830d87c60ce4186459783e6165c0fe42ef910e44fcb1d40c1818236b427d82ef18a219941f882231a6e1024376927724f256046e980ed030e37346c886df8e5a2162332ccf507de3eac93b95811a6e03b46e6952f05221cb44ca82ea85df03046d682ef0dbe36440a68dd30cca249c6b484fd1ba1199636f8d9107e24fb4443913f0cca34da36fc3f10816090c69b86df085d211e2b392148dbf221c89f8665a3f23732177c0c109f6211c67a82ef1b2236b41f7840b28ca221c444888d111644fc410884d121e1f8436f42ef9b5a0fbc2058dcd0c6629cc0c386651ad210041d893372d063fac71182ee908f030469b8cf50ea7534c6e646df99461b946e6863304324f846e8861d041a082c15486de84c72234426888910d20fbc11e8329051229741a48263108e1d72332c44d1ba10d2e0658084865b211c336875d065a0d2a111c3150532088a226c3f10cc9030627d80c1089a) (q (ReplayFast.packedGroup 6 0x4b5c40f913f23f63364b5f8d01031e16fc2f9423189f6001c12a823102f61f2420c82a707ee0b6c6e68d910c66103c8fd872510590b6e30f8aa3160e365c31d840f031a51a426a423184620952153cbb918a109566b48aa31add08c6003817b2d7e08c46e9868b1ba108c638792a3019e2a8c4128ca910a611620c9c70b05b505ee6d68aa31b6503f64658dac800f03f47d58007032603f40bd8cf507e233645e893ed1a02222413688212c9e332a0c9c0fd000e0fc40c981111e42340449d8b97165208920c9c007180a03f40bd8cf507e2064c665824904da2e5cabb8d008327001c602840b07e210b471c888881fb001c65e840907e203f45cb842911122084b048cfe81fb064c07e800719b232f420483f10dda49dc93c8d0119f603b40c386de81fb001c1f88c0501fa32f20c9c00703262e5c3408cfe832732f420483f12b023014177842e81fb199467d400784aa3eac07e800707e254bc8078429110e45346cc8d411bae1cb45528cac81fb09547d580fc82cf1894b5487a30ed21ccc13e40fd84aa18fc0bd80070d860fc407e81550802189431f81ff1db6551c30892790386040e0dc855881fb03f420486811a8103f621480fd1e4203b41be40fd8852222c40b888d121e221c468914d11120dcc0c98a3b1a2235d46b782910b7e18bc39685e501fa0b9c0768103044a061c0ee816702c21f4c3ed8845046216042fc855306661f62118c72d23164a0a0c9c42911122084445881710d2221c8d7914d06e605a426382a7017e032c1e7823106562e3c7cf85e90bda05a40c982338b7e29020c9c187032608943e987dd01da21141728d3d0b7e19343b6857d04650b9692795c705ca1cac3ae944704dd0956003817b068a18f412a472582d20ca4153425583a6109c1f882550e4a09b4393d245039629ea392d54118950956aa081d3084e0fc41dc8429110e44fc3928c2704aa2fca392c1d3084e0ee44ca887504ab05a411e82551eed18f61a2800702f618f2390c23d17e518f631e86c30af209b420594650816221c444913f10423994b048dda8d871a046e8463d8c7a15e2326c431110e46bc51c87250a6518f61f8840b085218f44448781104258246b9840b0852221c89f88890836074c21381691f3e0a9c2f483270432061ca39463d87e2102c2148887111244fc4108e65171d0d1600383450af31a0462d43458d021b5a188cb93184d0b6e62887531a6d098e04c853b0285092631283b103df0cd4a0f840108461da416d408593aa502452c405d883e453446882e704be5a0ca1191da80ab01540424007800e109c06083f100ba3eac0f79541186a092413686c318b909267d58c35184e13f462d41ef800e109c060805d1f5607bc1368c270e42316a0f7c00700ba0fc431e8fab18ba07bc62d85b318b6187420084311112222c41087e10416057c91587590c9a1e5a0f7c05d000e3eac62e8c270d16316a02ec00707e2098c0f786ed139e305c204829106220d043438c3518ae316c9f6872d0c3a41fc44380bf229a09242f2805d05cd0c46003826307e207bc37683452a5e001c1f8831083df266c5d48b73081251944438889229a07bc1a08bdb0e5a1794076810301fa3c845de8bdf04931024a328887229a0a441738267154a2234487888910a2208430e907f0416032c0b287cf106e0924384870d04ca0de619888e0849358c439d86e1049107be41081ee84c7001c21380c107e20de413185792a5e1c9c93b927901da061ca328887229a2344a9787771a8634f468e91711a811dde14885e505ca365c3abc26119511c9ea978c5d186a1b0e3ba8c5b0b664c44326c6e517e517d62de88fe8af3189420083f10762560460b8c5d18b60a4430e854f0b66288c444882110a22324105820d02be02ec91593050eb208ec2b4963108be1c14290860f2a8e3b6a0aad2bb02a90de600383f1068a54bc2148887229a0de4a97927724f203b40c385791a2217946b74579aa5e15e42f28d43115a34722bccdd9115a365a1bec8891042221c8a682410bca596c6884379aa5e0c461888428868b098c0039581182e288c188c8891042309c9fb8c5a85c314ec32686e31891098e1f8800716e62ea42048429110e45345ed872d169d008e41096bb040e17bc48440078046109c060800704c609b613687130e32284c167876710f509b631296a929221e8c3b4873305c1098e1f8826d0ae6102c2148887111244fc410824129fe102c21488891042090407d8101111a243c1888d731b322ad465686e527c21c241314311881610a4443913f0c66086407d810111161f84446890f111220849fb861d06f228ec105816f068a3202136c62509c21e04398873306220cd40c2826d0eae1c645094311881651944448821110e44fc188821b0c660902188c40b23fa51944448821110e44fc3c0857303de06dc1208633020203ec10c9465111a243c426888910d220841b983791ae632b411e80ed08461b949f082890e0a097c1d68311064e55d40724379a7ee187451d907f0416032c0d3c165034d09066b793f71bad07be5da93f717bd001e1f8800708160904a328887227e086c3198d9703de34f2120c6d70c3a102ca3288891042082c0b7888b0fc22234487884d110e1ecc3bd8b19048234f4319810114e631dc1a2c6e527c2562c384870d0ee60de447042418dae) (ReplayFast.packedGroup 6 0x36e48c68759192a1b946db89d50b66232449287968183001c18780c0835706ac1a7834907e20904003927724f206a43f880950dda100c38f80dd113a54bc8c6875905c209340bc804f08da10ac64f888b0fc21e5c10e85bd0b8e376a170d2790352001c21286ed08061c7c06e889d231a07fc9bd8375292e1cd4546424187e2001c3b0863f231a1d64201871f01ba22743128bdb17522ef490b8889111a222c434890f0fc211445e6853b2662147c357846d0c1613bc2768bdf2c9a12145f08bb50cd607b42d584890f4506ae1a78349000e100c06e871f113a1d848c687590c4a0fc41208b73186a315c60b9217111a222c48787e108a20b8462493310a3e1abc23684ef18b6593462e85d90cd606aca3e4241800e100c06e871f113a0d341f880070806037438f889d09e655041528123048234f45138d1d0c6644945398887111244fc410821b01f6350430e9699041605bc00187f484830fc400387610806037438f889d231a1d64120876916320534b598665152622344458dd705ca32a4407866b109a1f8437292150512171c11d8dc305b214ec47389c108da4cc2120c3f1000e100c06e871f113a5acc3328889104209021a7c34f0692001cac0824317520fc490b80072b02090c5d484090c4a1c7c06e863f02aa2f6c8c6841d03fe221c446914d121e11445e6853b2662147c357846d09de13b43b592d304ae08d419a828f10210d3e003834f06924634003824306960d345b9434b89c21a1c1a5434f8692001c121918d0eb21c7c1f8834f18ba305c62b8409085e222444688c9121e0b84998845f18b616cc2a7922e869f001c121918d0eb20d8c6a18d41069e31da1b1c007231a1d641c38dd91bae32a41a7c5b3123210c21a6c40b07e22f6ca738ba88697525c9b487348693109c0604345923e471a199d08328ba43120cac5c71b49064e0ca8192865f05fc0b48f768657103c1bd43118ed25aa2177c5bd2779099e0b8876327d6275212ac3f728a90856024803d1da232520bdc3f70e1e033c49191b12855001e003817b042a3394118821502f6001c67281ff1f5619a493b9499077508560bd82550462095410a826702f50b963ab8d3c84cf07fc7d58669147e0eec93b4255800e08540bd825507ee074c060840103fe1bb431f84251f56560493b87e51b6636e46948d8101da1cb43ba8291081a00e421987b12a0638ec8ce83e884ab001c5e4817b07ee49e40c390f11b6d08560bd821504ce08c633a9276842b0854550817b042a52643344215800e356c1df82551929064e0b485bf2ad61dd431785f30b0e204a0bdc193000e33940bd95ab0326001c67293c10326332c0bd800719ca301410a862523d60ecc66c8ffb05ee340210ac193180a168467a4193842a064c0bd80072b56310210ac19302f608c4a16800703a60304124826d042a3602118c19302f656ac11841e18c3a0cd4982836902be1d640f042a79f9a482c7e5419382f6001c0c98c41184e0b9460b8317054e2fca172cc2717e61b9411e8255076630d41948261081a0a24425914d10e62a941bf872313e5064e0c993c104cd0a9e37282a72cbd099e0038d5b192a099c6db42a7a73a3fd2133c76302e24fdc8d2944684ab08f43729484832708c41fe87c908320c440c9856f2cc2112c372823d1f961c64af44231800e0b94694417b800e08c40bd8ce5180a2e5c3e4841919fe05ac12a8cd9081e063421a8d010c761f043b6938a84ab2e5c60283af2d7e17846808a7d0b7e063c7dc417b84aa05ec1338b7318b638dc0b58823102e31a431d82fb054d099e0bd825504ce0bbc31d82fb07ee0cac5518d9726b2375a195cd9126b23742177c25502f6099c3e493c906962b9c36b42db8b7e1012133c4fb177a2f7c31282f713cd08566dc84351b6d05462e5861b031a103c84581dd04ce17c440988150ee21dcc89f8297119208542b580f901fe054423142678b96186c0c6840f211607742f88813102a207489f8873052e2324496821507020e0c2b5949d01f203fc197826708c509561188401066a05ec1d796bf014a29f418b968313de4c0c00a80092d1905ee1188007179231040bd8db329a634a41368db9031e16fc1fb833282f7001c0bd4231800e08c412a8ce51996189417b8d010d1633fa12ac2310c4a001c12a82db1ab6309c5da8d4f05ee14dc6ba83a90eb220bc3f093e685b7189416d82f70a6e1d641778b73186a05a41b1881b18d10bbe31285370eb20bdc195834905de0d121a4c91d1b3620b44348362868b365c7fd8dd886572f847fd8bbc85b72f246208d81031a05a41dc9641150509561188625000e09546ad8c27176a0bdc1fb8d75031e35ccb3596e284ab08c4312800707e609541fe87c90a6e1d64b3082db16e62fcc0b4823d069e21bc4138e3718b50b6e31285370eb21f24a2d870505ee0b6c0b4832b062e05fc7c18caf05de32a2195c16907e6358c2b7823d069e219c436913f10a639941e582ac85b71f2455c82db170509561f98bc918820b946948db305de36e412a832b030e0cceb718db6865713843c085851f150bbe319816907e6063c2df928f0be607741e485eb1026205440c913f11a22084434890f261a160c2c0820706920d3429582a90f0e1cf2172d4d31b650b6e18b906a84ab172c6db4231800e13ec1188ce519ea301466591bb0c3e)))) (q (q (ReplayFast.packedGroup 6 0x8fe2dc820e842b186410a822191ea224410ec3f1242d085689589d8840b109431f81f7910249e2021c6191dfd00f6021803d028103f60ff842501d649fc93b80fd24f106fe194840d07a506f67e394391e8105460608f04825f003400481d0820704dc93b40fda6da49ba060c51d157d02a67be8f6f03b23ac2008cc050e42309a005c00b29dd001e003801126fa001c05480110806037438f889d231a030407e82d502a22a3c1af812e81fb02a431f8425000e00440ff871f0c4a03748c680c103a649e4351815124ee042409b9331048e035c1de8257038611b42f08193193e444206bd3d308b625aa054c0070022037438f918d02a202a400c82d526ce3faa054c0c103a6001c00880dd0e3e100c44e80a9077a040c07e8fd70a760346a2b9509028502a606081d3000e004406e871f02a246343b487670682100c44e84f3054a048c19a841f037a0d841af82d907ce0a7414d8e0d046a03444b786d329d6138405440d1800e004406e871f08060b6414d889d231a13cc06081d3054a048c6fc80a909c2035c95980d108da327c2f395dd2079034606e9331027e013a054c1d30bc2064c7e4903f1e523df47aa80350d3202a4068824a837b100c44e81bd08b6388c09841bd883e100c1b282d9053a13241e8935725e618ec92341518182074c1df81f7018103f664f823e8023001c20180fd02a207fc0088299062a26bc0888421023254ac1ac83072b2e03640c186d300ea24f428984cb0bfa5aa2008c151000e23e4008401981b253ea008c011043a03f2008c0c103a6054400c8011077a04be13f907d020708140de8261192a1a0465640118032054431f842503fe03f40038403066a51345478375053600441b7879d0ed20b5411a80d91346095c4b74011800e03f40a88a8f0032040c16a80d90021040e003840301fa0544a26829b0c7e07fc93c949902aa040c483401982a204bc00c827f0182074c1de92790c7e109400381ff01fa08140de840d04421e7c35181bf056a25aa0dfc1d31162480c10a803d037d04be09792768443054493c842503fe03f40038221049a0ad4a9083370fe508860a8863f084a03040e9800701fa100cae7836906da05f401e80d912e21e843518215037f3b448078cac8033054493c863f084a001c0ff80fd0182074c2018335289a2a3c0dc81c3037e0dd415b82b9138217840c9822106de0da4b3f803d25a20e54a6692770e6a04dc33380191da6328a110c79f149223f210ec00706ae0542102cd291a8254bc80741bd9b0254bc110415182a20c3c003415181fa06f40a880c103a6001c493872682a303040e981bd077a404c06081bd02a2310462d9541201d054606081d3037a0ef47f580fd000e08148058151043a090409e900484833c9445884f92b7505460e9815f146a05447d09541031a08868078d98840b06f407e80c103a6001c3ce82c5040a08841b6415194ee36b46948d8102a236da110ca351f4108160de80c1031a0b920dec0fd000e2a6c3a380fd066a03040038403083e06f4b0091fd038a54841ba823524be1eb415c82bc838b180c3048a8b29c106f606081bd048231020dec0c101fa107c003822106920f9c14d829d066a081415e863b0f02268c4b781c5037a060c5ae42bd83a617840c98ff2840b001c524829b07ce03040e980fd08060afc15e87a10f3a08141b797092d42002401e8e7c8693001c70f81308483090460b4221818208842bc8c40844303041a6828f04421a046948ead1b6508866a08ead1bad08160e98221069217841eb8193031e05ac7948db7040a29ca1a6c00701fa107c06081310c06182471186a31c6a327c0988609083e180c3518e350402100c1a6878100721e1c71e879d06be0b6409e813908f6060c24584dc843b36b4526821c869b074c2f081931c610d261108f47251e104469442e59a3a0b9461a42e180723df43c58f7e85b73b8c92b419383a60b6a07ec007061e03f41708dad0c3e356c1a48d810652001c18a82990182100c2118db325ae45e40c9881f047636e4b1b82d113fe3102170c0fd069203041a6840705c2403c6b942e181fa108c003831505320b840888225060e061c12f89da85c30ca420380fd08460304003831505325b041709637110d0d360038315053203040e984031a9e364430f8859079255048bc81ff0222046411d84f713fe0b421a4c243000d0cbe524861085cb364424a8d9681fb03f406081d3077207da170c85918a103f607e82e11a5236b46d98c410e5a52644aa8db90c5e1e42170c0c10d8603041708d110c3e5972170c0c105c2102448640fd81fa0304205832f05ca216468842e585ca102c42c432f842237346b48d3707da1992172c4951add08866ec83d71a8608846e942418482316a170cd731a220906204900e843b403c6e841f783a605fc1978e771eed06ae0fb81f301321772060c0c10356001c8c6862501ba1c7c201889d0ec21f245e48db31a521cb410e8d811b6e325430e82610dca090462081ff084a18fc13f86ed24f225543518db911fa0ba4733862f0a9e13949c1424184c21cb4082890a843b001c3b087c908061c7c06e889d1a5218946d9872d231a560420f8c41043a0ec43b38769192a1b9412092d3051e25b2120c41f0c121a8c1e887b11d45087600384030e3e037444e87610f9246341a58d5b000e) (q (ReplayFast.packedGroup 6 0x60c3fb85bb21ea49e447488ef11da061c4878817129259448d7914d003200040c19279030e49dc0768a2f0fee18a40dd863f084a3554a8b872d2a26107423185351bce1d0417483730ede13ac3479283109219b20c1c63f000200640c18ac7163e0bec0ef41838002060c0ef80010c7e006417d81dd997e522c6aa4183970e3f845d8401d88fe43fa000c019003a0004ad581828237046c95694cc830749e493b8109035a0254212863f2bde362c0d4818701da4c4c13f948f03ba0ffc0c1824d085622c4ad881b9044d077693c9277021206b404a84250c7e061c076931304fe523c0ff81dd046a56c40dc8eed044f59f47698619044e323a11ad313084a523c93b80ed04fe49e408481ad0c7e57bc6c58095030e07f42d68619063a0f944f882278c56324c1a48c8283bb49dc31f84252a064db421994cc80030074ad58000804f190c477890f2cf500060138019000200720bdc3ff07620dea000c6ed00fe18a49898001165a2d043ba942f11d223442578e60800318642dc86291ce223a446881dd0b7239c4477890f0ffe23a48d78629054a074c0949481018e05ec3968de708da462c3a091d909d61b8400081f792021c420bdcd7b02f6323a0eec0ed01ee08946bd8daf030e575a0bdc7751c15009e00e8027084a0c7c8cc4027803a0064376931300fe074cb3e817b0c3218a40138aff165a2cfc20687750c8623a48a688d10bca54dca1340278c3218a40ee8fe1243203dc1d4872d13f63334a4088e9004e1dd405e91af089e47640cd8e0b12810776a448cde83132cfc47d8cde82f72d040c48dae803b00640e6817b11f200720dcc63f084a4a5c22894cc83231b940fb401d82f6064493b80ed003a0da45e18bc70b721cb41d7891301af462c5bd401d82f6064493c863f084a07fc32085cf03be4634312871f01ba1da447e86cd0bc213b412380d7066a2a3c11a82d51346007413240d782f606440ef80dd048e035a0c8c63f01060bec0f6417b837219a40dc819106d249e40c39277021203b431f842503fe2f0c5c58bc70c3216e40bd872d1782190c20081dd11d23b6c2fb936d2b6906e60c8863f01060bec1b2927701da2f0c5c58bb70c56103439685e510c2584c1d741918322077c93b810924f218fc21281ff080218940ee833502aa06e49d695e483bb189420095ef03fe3b8c535954718fd06460c884ff010506461b28083084a584c30c8401044e18ac0c8864711820772113ccdf044e36ba132ced3219232420f6c1ed0105035e32085e12c2610940ef918d0e3e07fc1de80d7212107766668e371af90646315864711da205c475882111d24534206826519c21cb40b58ed703ba0f140c84265881a18ac32388ed0fc223ac41088e9229a0a441fb96bb0416032c05f81610e5a379c17387050e1a1c2407282650eb21dc43c941f78eea123cb078794839b073431f842503fe2aac0dd81f688db118c45e921888c703dc299445b8d8238da22cc9c70dfe104a228c6672561113e47488eb11a22084730841d292a33da20ec0f70bed073600c863f084a07fc93b92792bde295ca8b951b083a02d419084011db6073404186252c2658e2215c42503fe03ac93f8e090d9e0a7428b441d837619121f2cc8f1dba35ea1ebd32b2db50f4e66685c329190eee2d7948c875f233445c913d0c850ea607b91432431089e1fb8e372dc620840c388eb044e189c98c43838e5a379a15bc16b14d90856b8d94948033006410a86190aca342a10ac019056e1bb4204810d04290ade00c810d07e210242888bb0842b08fc6b6410d8c56272200cc2b7042a006430c810d0dda5a94b5e8d3514fe34ea086c08303be0ebc5d38ba11ce223ac47688f510421f8444883e5225244941ff815f17360cd4547836f0eb248545bb401987524c4c3208625084a18fc376927724f209fc08481a9035a02541c1871f00320934351810d02063ad434b85dd1f4631ca1c1c3a9262609fc93b810924f206b404a863f084a57bc0d480db0dda109c1c183ba87530ea41d783bbad4a0eea1d7c5cf0b722e9a1d4c36507a6170c1d48821225258241d78b9b0c562c921e9c98317490eee30c86471ce218ac69d43afa9be2e8a1d4c619111223ac90c91251a2d085610a927724f2061c07695810dda102430c83f1085a221c44788cd2d7a44ac6ca844f194d0e0e18e81490a761bbcb4e95ec86ff1024107437d8c3210c444788cd2256256a1bdca8f260907b68c682470ed210043f2863f084a0d9433583bd03da5332123c71f01ba1f5c93c8103048e4cc20f6c0dd0e3e463420081ff27a6035c12689430eaa0a6c36881ec821b14ec08687f101b6220a1b4c6290e950d962128f2109c21e040e18980869b221439f41ed914e07b42d585570fe10ade15b834d06ca0d646584365856e0d345858363a916342a1a6c2b7069a0d8c1f88619084a2c5431591f7107a28da1b1c2b7069a260c562434d856e0d341acd6c30fed0d361a7834c86af5b0c03f434f8c3240321a6c9eb19750cde93b80ed155d0ade15b82bf066d0d2639687751e390cde2048337041e18ac12b8b02866f18642e1927716a603b4396879b22550b962dc807e856f0adc15fc2410fed0af632085e120c24452102c1ff040908fe314823e856f186415b85c30443088432542b78a2a44d467b425794be192a120c6290812) (ReplayFast.packedGroup 6 0x3e2460341ed80562c2c0f68cb10fee09c46828619048e23bc487802b0f9231bc9f086e50e0a1d04a2d87230bfa27e2138c02b161607b465887f70b720004603840b05cd07b60158362839b1f44681408f8132023a015c1832b5600aa0d3cd8b03f903261fb96bb017e082c01781a6805700ac06485b90b8634fa064c00100560734316833f01910786316820e8193060c0f684010c5a000469386191ce223a447588ef11da44fc468882110a2232448787e12702344c19a83b1083e34942a780c903c2348463886e504e2089c074873906ea13249ab81871a460acc2958dfa84e3349c692854f0d3a09c2113c82109f213d410683c710c90786312918d0e3e03743ac8c710ad21b9422f878f0a421db430383d08193060c6898d2507621864200862d196a03241fb96bb0416078405d815f047648ac3ac856908be1894316827707960f341568227260d09de0af9077030e09da0f6c1831f1207b2125c1a104d507b603f84010c5a2c3c9e388e911d644fc41093811a260cd41d881ed1a420324afe80c70646057c70f83671db60aec79141ed80fe34942a78615161e4f1c47588c9291a32d48c68759064631c42b685690dca057c2b08ff1269e3fd20e6cc0b2d863052015c183000200ac15840c99a42115465a402b86f2060c0f6862d265e191c47a88910862348c0c181ed265e1a1c689840f20ee51ec3168d2103a600ac31d80fb1a4a191c477890f115e032437184610e8214ac25640c98c8e23bc487893109ce061c22a88ed0fc2213447588b5104223a48d781831a3e176406483c7260e15342d285a30eda11f43c987950a5a156c39b94028193016c50c812303a6082c0b780030fd620dc638808704961b94146402b8c5a4cbc32388f5112206ec0e6840f28f641dc02d819711ea224489288ef121e1ffc47588b510a228646928b0f196a348406480ef0e1e569c157812b27c200ac3ea41ed83da0de62e182b79f1234920f6c6870c5a0adc0f68d23067f102c10741ed8c9623d444884311a26103c316864b11d244fc10d80fb043223b43f088ef121e23ac6928d130c32065c19f8cb5231a1d640f6433f9432016c41083f72d76082c06580030fb61fac15e8d1f066f1b8cad687410e121c34394837910850af609181d3092e02642ec853b010e3c1215bc68703760adcb538d22856f192c47488f5227e22440e686c9161e1edc57c42b19816304c2e186871812101c15b41918b760af20c1c191066e343c0c88b990002301c1588d030b9e10dc0c186250f9214dca2d87050d521c4c6f682de866f06445cc84371006060a173d35b1a150af617393a2856f299c10741cd839a344a0c8c00103060adc5b1862d0322020c5d082bd174d06460c8800103060fe419f8b9b0f924df4b5f844b14fa0cda19fc61900022d8c316864711d244fc9c08803174d0ade2e282b70b9e19041fc86250f924df417b844b14fa17847de818f031a346c19bcc8913dd0ade312853705ee1d6460a82b718250b9e4159218857b3a3c474913f27021a0c5cd42b1831e173c52742658a522d520c1c00104ca020c0c181df174e2e84314941a84cb09948c681910eb20ac415e94e916c50af6534868118250ac60c88d2518e2292c78d86e5142909c66058d251a4e18b430a8f1b25b61a42132c1910c9623ac47a882111220994b598a6484cb2e741388cb4839b1edc65941918b9e2692016d67512e603d44ad401989e604742a48f4b092e134c25c84d1098a3ae47f78ff51fda014c35c802c800306440e680190002099411a8d0484cb099420b9199063208c2132c6ed1a4e16e49898d130eea18a493c81870c32190c47488d11cc234920e6c001003206440e68d051d32343c30c824711da1f842dc8c6f2b02340c126c7752801091e2dc92191a150736ad58b0f048e34840638617039a1fdc31485b91cda23a447588731042083410483c10786057c0bd8d130eea52040768225030e0e020e6c1cd1969091e27f8619039a32d40dd87f7231a59f4b5e875911da1f840f6d21518e1073619b8b0e8323000400c8191039a2e641328001003206440e684ff1a0907360e6824d0305073627f8625173a173c32084250c7e073465a81ed1a4a178463886a3048e05ac3728f94839b07345ce42719c6e34920e6c6191a46116c6924191800207345cc819104cb0ac4684419189fe0642102c547057906460008019161e34145ce85cf032201fc314948d040a32d20c8cb9d161e5b4c47588210376525465a4183973a0ac46904001803200040c18191046b1f241384191a4f2061c93b80ed2b021bb46ac8d451aaa18a42dc87750e5a186478e41838306064411a824d81061f24565423589fe0642113c4e5088d064631f8425000200645d686191aaa2ab489541838002060c11381bb046a087c575958124f22c740c385b9032108d61138183000200643fb823507f6560493c81a9084a18fcaf7927703fe295c72483e910ee0cfa11ac2a503a635540fbc6190c521924477890f0b721ffc47491af01ee1cb449185630752462c3a0873f0a664764061811f01161a3c27581f6844f060c0008019044e08c458f42278306000400c8231066e32fa0c1c0010032060c1138ac7046a2c7a113c183000200643fb8227175a2ec430c86290c9223a48d7892926fa2eba113c183044e08d69be81de844f))) (q (ReplayFast.packedGroup 6 0x10040c2820506ce0db419c876904725334192841c840b00b431f84212b6210041028259866a0bfa102c043005a100493b81150226362c31f84212b6216b41828325040a1d643b487670c9608e447694cd0fc24e22102c42103fe282c1b58c7f04a6104a0c2c40124ee04540898d8b0c7e1084ad8836504da17640f780e711565a540278253060a0c943778413030a1df439986da83df203c2a541ed95622d320e5c6150a46153c96e416793422cf209ccc65224a318a085c5c319c1010e118802d805a0d041738167153600b41a082e702ce0c5414c8943010604b41b4810b027204b417880428217020c09c812d03d9010e30c96bd11d223d489f889106f628b4085804282cf00b40dd834105ce059c8b486410bc241847184167805a04e432081bb0bc241841de9006827300b41a0915b05cd04b6016834105ce077c09687f70b7606ec320813922d21784718412d8846565c1ff8315025a387c046412d87fe0a6418a80dd01720f9416b86f3025a008209cc02d06820b9c211959703be0ffc14c82f10c824df438f826d126e173c0e585e102fa38c4512925881ab2dac22a8b60805b0354016861908a218a409c8431111e2334b5e413983be2e2c0ef8bc116f63a3c38788e28217102c2078bb681ab00b4085834105ce0c5c3e480d482171f2401680830c8224e206ac0830c82081201ac3f7261e5aea016c02d06a600d4016864112f500b601a802d0a7640ea05cc29f021613bc06a80b8825b043c18640378c521b5201ac035006e418201ac641005a0bc41a082e7006e1784718844708020bd4165803500af0cd420d8401244a2bd4139830114ea09f43028a86806b07bc20082f5059638c419a841b244a18941b982dd068225bc7ef82c304b2480c7e48f7d06de00d43ce876702ce40fc11c86070d32015c761932d0a76147c09c812d0615015e02b828122a209a2223c0370f920ef4320898886ab108c3d88779088d0bd63378671171900de1a0826d05cd00b627982f106820b9c211846d08c6254c515929f0c76125ca7b82f305f21cc43e08f5d1fd20bd4346846b204200dc0169042806f15cc7218593205a1b1445091ad24fa484c7e980371dda0d547c8446d88c61f24192446386820b9c320826d0d11116e99088ea88b33bd44c2910714de3c02228c1df01060abc123844f8d262e52223c6f92a9110de761903d09524062219c42103fe044c08a830318fd10ae5be8bce85472b44151441d884207fc1f1891508250f1e5bf92a316e90d8e1fb861904150bc617883412b3a0b9a178d27706820b9c1b182f1022219042a38115078e15cc21081ff13c2146419242f185e218fc20083c70ae607fc1a082e724ee10741de8a2505420c0c0b3871904f9107693c81150226100421081ff0f1a07bc771841c83df18940f7441d9b8e58a2209c3e3067208e418442f1a4f20f1c2b9834105ce10840ff836324ee044c08a82f107f231fc2098ee286c70d8c1e34185884207fc912818506d50fee1f184be878f0d041738fab0c821fdc1e38083043e1fec0738893080a2662182c3052b8a54ea0d2cf931f7627340d28f0c878f13fc1e343e5862a0a641ff94c887a301dc08d43c7878e0d047d582e6878f01fc1a082e704da020a1e2c70327210de626b938085cf0cc42b982e706f10f0e1fc89bc875310641fc86250f920714a2d845919121efa1bdcb6927022eda1bcc00103060cc41bc82410c322da44a58bc286f30de419881830002077c8c6875906f6070630c81c086f7186451e88eb11ea232444884312c0e30f21bcc331063a0d8e2b986410d110d1e24a8bd886630064ad5801905620b9e3e48952828f051c0a2809101b50af62e68ce885630064ad582b0857702541a342b18032200c04142af83be2f4a145d1f91b5d095e2e18b0483c3170c60040278eb615443b883310e9100660c180270032095c116894503c2095e30c894b1b61091e0ef8bc68033009c7c4801884132a7c40441e18822078200cc183004e006412386191296257c12b8182819b03340b7820885132aec6ce425781061864316864711de243c426841128f603e483b894b03a6048c6d38a6308aa1a1c6bd8c8f0dca09841448bcb0515091e30c82471296257a123c2211b5e088430c8a630c5a191c47687e111de243c45788eb10421044a3d80f920ee016c1238bc30d0e35ec12b816f00061fac53181970fba22a409182bd2ca2367c24386e3096212b442384e884af082c1fb8cdf231a1d6490a8c8e848f18ec30c862d0c8e23ac41088e9229a104483b81871dae5b3c1e28d7b066a12d2110d48323f1009e0008183004e08842e18215821a314a013c0010306253c30c8a4b1876009c5f441ed97a6506c5e340198002060c00c807f0d0e07b4208862d03761f9c30c89ad048e16320f6c1bb03da08544f58e11180108565fc894f0429091e32491f711ea0fbc448912515f907b656e897904ae2b5a00cc07f03760c840f68619003107b6427864100fe06ec0f64019909e190421c8ff112e600647f941ed864259d47f980191fe1060e0f68247061e060a13bc5b923e9091e01582471a0909c61f88619039b102c3168a10830700ac1238d0519621864000802b180e060c13896bd11d244fc9c081cc84e300ac686802b1a1e0004603862d285e23ac41092a310063422123c0010056) (q (ReplayFast.packedGroup 6 0x1a4c136965680c75a9c01bc043000600dc006894e806f000c30c8043005a003461e971d187209b461f80372d7a523447488eb10425aec61d80cb017e01341248c28809b234456e854f1362074c3ba95e10b06018c23f819b186e1f4c29d80990fda021c7858deb1e1a1ec45aa85251e110036016942d0019000e7c480030c5a00b4006942d009a59f422a826d1b51013630c862d005a191c4758821254636a413682491b6a046c6be40038c5a5224316942f0b8600340b3861911d62084b55816502be5aec05f80cb254623b43f088ef115e23a4468802d285a108c316840100060f34207804d0a9e4c1c0648139030e0acc0838da681930f34316802d285a103c026854f260e074c1248a431af6041c159819f01921f4c24b80990a761fb40438ec0809b36ac1248d7e800723a489f862d0432061c10d861911d62084b55815f2d7602fc06592a311da1f84477890f115e00b4a1684230802013421a81390006032209ccd79076248ac9ab87590eda22fc64640038132125c02d942d03a6092429d8a431af6000c3f58c83010e1b946f582650e8103260c3815f285a100432085dd019235e419a83b12c3a07e2064d42d049235dc55b86e3095a159c5c8404d91d244fc31682190436016c076861911d62084b5581652d76032c05d92a305ba074c6d58a71009a032409c82631b45059e30c88eb10425aac0b2815f2d76032c95188e9227e00b4006942d0c5a0b74343826d1af2296c20782190436061c0268139051217642ce413991d62084b5d80cb2d56059405f819d0fb623bc4878336820f084c2938580801b041c021800d12f218b412b85b90b86087c22a826d1699003601695ab001904bead5802c801b041c30c802d001a100409780430272069c0b3862d0c8e23d444888eb10424a8c0c2912504da2cf20c2cb2d04e22cd20b3caff04e22c1209cc107005a0034200812f00862b5c56e8adb0272101c03f954304da2b82083c02d001a1004097810702ce170c0c281af8c5a52220c2c07b02f2585467b4167820e003403d804303c203148969494820f041c0b3802d076a19041368f64820f041c316948d020e00b40068401025e192c30c88f5112210c40c2410782ce003403d80430cae09b4083416782ce18b4a468167005a0034200812f0086069c1da841500f606bc3fd8444835f39c447488ef227e1ffc9c095f719a5069e09c807e825f0cd41d8812e82cf003403d861902ce031432b41678086300c5f196bd11da23d43f0889108622fe40b3824d17ed06962e182bc82f3170c66a4167805a059c00641778006240a0b3c3b507f20cd4097c0752c39041e06380c517f90036016800d076a05e40b3897d025e00b400683b5076205e40b38107081e186408a895e82cf00b400683b502ee05e430c812f0c5a191c4758821034a09b40b341a5805a00341da817702f2186409783b10c5a3b64207947b01da069413680e6834b0c9478c41799f1204be016800d076a010c30c8179025e24ac2188a4a830b33344528cde82f3253c0f0900d12f105de016800d076a010c03f85b9005a0ed403f83b1027318a409781390c32191c474913f270235f41e98b2c827318a419f412f8c32191c47a889108622fe4a468adc8237103c0d0824b0bd641da08ac0f51359041e2e18d7c80df170c5f7404f9dde4354838400d809e010c016842303f607f40bb8179080247ac192807500de003431d81b50d4e0a8c1d092f080df0c94021864100de09b4a10406f830e0744b56806f1e32599c0834075866a06cc0348d8a801b0744006807507ad013e01680430236100432091eb064a013c08a961f0c8204bc2689004825f497441d955526fe4adc17a8f8e822b108c0f98115025e18ec0da8fdb0d4e1ccc940412f884604bc00695ff2c2e4a142094115884607cc2cb83a1025e549c20995fe809f47ac016811b0b5a192c47588f51042224402781f302be0452027c02d0b5a192c474913f23d6046c0218641030e041c2ec826d0b2a1bbc2a4804f2d2a25a2083c64b11d2234489f864100fe279409c86151cc2041c3ba912717cd046e0168335036610040348d8b0a0a1d9c8f5811a82732bcca468c6a82370cd401681b300d2362ca85841b064a387c57a8a7504e61dfc979411586c604e2034c203148d003692e883b00ea0744940800d2669013e5f591271915010e7d5802d009e01a431f8421071a010c93b81131b16100412c8401022601a421083052c3a0c946e38413007e1da41b6404fa4ee010c0168185034e0c9421081ff0c82044c08a8d8b023606c413681ef01ce151c02794cd134e498c3998731060615540128eed1315013e0f7826d036204540898d8b035e0c1410887790efa08140278fc7034a1adc23994d70bfe0c420d2c77d0ae6125c23783550349046e08a802d0226362c0c281af0086069c1828325080210840ff864100fe046c3148253299a0c0c2198eed07d2104c17a80e70a8e013c26d89bb0d4a57b4b1f826884a700b40218185022a046c0898d8b035e0c94200876d2a4e4a5c20e807f064a190412985490b7242aa134d5ed15de5234633425380fe137c9bf836f0eb24f1c47687e10b721e4a102c42103fe0d6c1a8825314e9069e93b8113022a069a0d7c335035e0ec40d9822503fa044c6c54185805a49dc08a81131b1618fc21095b10086) (ReplayFast.packedGroup 6 0x23ac4108a00834304dc6b0411b810e046c07686192ce5067ea178cc6832f102c316861912b9056600181dc810f021c00181590c32065c65f8cdf225623ac41093f719c1065e02d8a4b032e1864001948b140a2c7a0acc0871f12186402d81590c3228348068ae2832f522459f4179983e29fc61041678202067c159415980b65a940cb412f929636ba085c18312963552043c12f00b6021c0858c3d19c22a246d4410b8c32000c0858825104222dc47581590c5a19220accbf91872033c2d3410b82ce05e2043c12f0c32021c08580031aae36bc89588eb10422374b3480bb02b1042e2e1808681b718644fb86c11b3d021e097861900b6000c06d862d0c8e23ac41080871aae237405d8159025e000c30c805b01b618b432388eb1042042c0d089f6810f04bc30c800300b6036c316864711d62084085812303a64fdc65f8a2f06c65aec0b2816f017e35540d38497013214ec7b48f050202267404341a78c5a191c475882127ee35440d0c6e3033b1bbc81e412f9f12046e08d805b025e186450f4197a2562ffa097c0030b86308a08dc05b025e016c30c96a5023504be30c812e828f060c0868c20825f000c50b410b821604bc30c85ad00b6000c0a3862d0c8e0616475882102ce33840bcd3f7197d059e95183631b5205c46a9414797f25c7461c412f821618642d6805b0006036c316864711d223ac89f8821025e4fdc0a3828b1a49051e2d6810b0c32000c02d80db0c5a191c4758821025e4fdc46e80bb028e056629d80fa828f108c2d686190c5a191c47687e111de243c47588210c8227dc2ee86e30c7604e63a0917f0f2904be2d6862d0c8e23ac4108003197e5aec05d88ef121e04bc63c81bd05524f82097cd550b5a18b432388eb10425aec05f83631aae23bc48786410a7617746a886e302de059451786ef1eae1d0408087230fb6138419b8d4481b7186460d80db104223ac52586428237191c3158a1c821716b4b5340fb99c2324411e81bc81b74fdc61e40b9a79e21e202dc0b90236016c1188ce080b7016c05c811b025e036c0858e9901f5036e02d80b90236036c097c2311681046e05c805b023618641a7856519ed046e30c856516a5036e3148aa68173016c05c89eb1412036a083c3f102b102e602d8107021618a429188eb10424fdc11880b8821708c403f410780b6109c03f96a50a4503eea458dae81b7000c74c80cd83ba2c7a05cc00300fe2c7c1dd8cbe80b708c47d580b90dda016c064cdd51a7e04346da405b8c3202e493b9279030e03b47d580010dda5604064805b1a4903263148fab00020fd430c95810a06032468c40b984623eac00093f710422224ac086ed11d6148c05c8615225636c2064c40723ed02e644c8d1b1446335a042c0cf06521e0a02ed3e115d5016e02d8629112d016eb3e805d00b636bc1a48d7c80bb35fc6d8840d0e5a0ebc43085e519c5016eb6889d480af0ca4042401f803e50ba010c0b9028e043c06d941d0041013638788e30c85007eb65874280070d0400183310ae6000402b96931ce223d444888eb10a22084474801f0c3200ac016840100b60a441fb92a32d765aac51180bb019602fc0af812f187a30e40268c29066a0ec420f8505260a1d6411d81cb055a117c382805c809b048c314804d187501768d3860f2759016e1a08003066218a4000802b005a56ac1bf8bf880af0d0400183310b7210041a0802d00b60ec402b861900060cc473888eb10425aac0af9305047614143ac83350056104483b81872d76032c47687e110a223a40cc947b01fe03e408283f7052218a40e9841f074e1db4104854f055a0174052c7370f1d016e1a08003066216e402b8341000600ac208801f0c320cc42b9802d0c8251ec7389077020a23ac47a81870342208444896ab1446057c6bd83b50355015e1a0802d00060cc42b980370056104430c947b020a56ac2b980370c52083c66f404391a218a42a7857f0c32033414b87d30fba228449896510cda120c3ad84610395009e2dc966c803f0d0400183310c5215cc000802b003e009cb498e7111d623d44108891008652345118add07525a22013c34100060cc431485730056104402b802700b6018e172820e80b70a4430c967d2cda3ab459f4027803e000c013802c80af0d04001802b0822007c30c83310c5215cc01680372cda009c1078afe804f0ec418f80a4803f10041a08003066218a42b980010056009cb498e7111d62084021801f291a2b74b4487c908961c141c18ae280870d040018331000200ac01681d315ae07dc5ff40278c3218a4208802706f216e4a46947b020a2cca013c4110ae600dcb36907703422bf200fc6290c3216e4b5e948d11ea007c56d400d83fa07cc2d6968a8007009c021800303c20034b538bf8804f009c3168003005a00dc343826d001a05e408585c3224a1d3c67840378b722532013c62d0c32009c20581c6804f18b430c864711da1f844758003080200b4211800d19c2009c67184350a9e333419a8249076201d49158cdd2a161d6463281cb0dca089c3c780e90eda015c1d24027800633844fd862d0c32191c47687e111de243c475882111d244fc466802d0d0e18ec1368ccd19ba103c01380cd043641dc02d819718ca1b9490a87950ebe1db43b98fdb19be1c8c07d87390fb61c1c42140038086000c01b80632d26))))) (q (q (q (ReplayFast.packedGroup 6 0x252c6af405b87e218642dc925a805700640108619024600ac02d810d9296367a02dc197003100ae1fa862d0c32288468f840b136a22244478a7320fe451441088cd2c1644ac4d94019801a0c3c010800d005600740c18c1d186e102411f801880570d0401081ab0056347c61b927700b603b46cf887f1b3900ae1fa861922ba038401586ed1a5e04346e041abab0230dc015cc0d021a3112010c00d00420c549fe8021001a06c4006802105320c5432082431286150437186ef076e431a010c00d061e00841a08019035600ac2e68619001a19040e483791296104483b818729d21b8c6bd83ff083e0cd41d893570bba1dfc264867106ea1ba474d41c9801a0d0400e85b711ea224410e8c3b14aa16da01bc72d14a1008630c80370392042c30c8a09025e18642e6862d0c8e23ac4108020839318642e681c8806f003401b81d11836282461e41d18b9a5a9a01bc64124ee49e437686972b0204240d680370a8206e44ee41b1862a108c0d8959714c2210438d83dd1c3e458a05cc7750b7202e48c34075876201d20e5c083048d071e31782ee838b020c15741bf8c3a581a060c5ad018106f61f69216836b281c93b41b181b20f920d5c5730561069e1ed81c4834b074c2e241a18402255a08cc1ff0231067e0c18d1083130a94006412d83a604b20c2c34105cd05ce1a0833080570d04015414f83a6077a08dc3e31229006e100801a810f1314224406f8c52136202ec7c708cd016e006871f01ba100c44e8037a31a4da421294970dda560431f8735239a1f1200ec2230001003600e805d001a01bc582805b180218b40018cc70c320fd432488eb11da20843f0846919e2189417b8537006e1d6490a8c6a80df00741fe800d00ba000c04385ad034a00dc04c87c923d64f241c8806e810f003402e8003003a0ff420c87c923d64e649e4904303e242d4037c80d18d5017602e89df001a0174037862d00062bec04388e911d623bc41088b5121e00741fe80030f9233146308a1b27c239ac661406f801a282400e80030b860ff420c91eb27fa1f241d98317208642d4b308c6103e2379202ec05b001a078402d800317ea1d8c00e83fd0f924e645f18bf7242a0ca4492886914b1003602e811b00b600340d7806e8237000c02d801d001a0174037862d08aa2d3459383fd0c4a1f2417b85370896087c5a994970d523feca6986dd166a2c5c3df83b308860be40b9406f95ca522c629405d80ba18542e188f080bb003408d89df0c5a00741fe80030b8650bc03788ef0f92243c225870500b9046e006805b000625e456c876302e216c456a406fae3a2c8a006c189001a18b40c2801d00de0ecc31d87c927fa0bec9e48455023501be8f5801c801b06140a783f3001a007402d800307fa06242e68c47013218ecb5f87c905f630c49e496611372595c03783291826054c387823d052210349608e53287d06262e1800c830b053c00685c30b72007400183fd0f9259847e9823d1955053e006801d00b6000c2dc85c3184635c431684551006359202ac62d08b6191a006c01d001a000c02a862d0c7610648f596bf0f924ff417b82fb13f24f243e086130e461db40a781850e1e0d320c2c18502373634650811b1a6506163b187932ba624920a7d71d0306352463e811b84c20e6202ac00d003a016c001863b08325afc3e482fb0f824f243b6814f030a01543b18793023624920c2cc2d17da313446a8c0e829f307c42a8182801b5c74006411b90424eda02ac8551825007e11e86e520de4e74868400d803a003400f87d107e61864316864711d6208410680bf06c6058c0b68a09003a0ff40918003083247ac3e493c9216a59848218fe91fa607c40f4822f047a3b347d784e9190d007e006801d0fa20fcc00e805b0006007c6268c310c4a1f2429b93c918a6525c9b48bef18261cb439a82911d56201200fc3f3003a0ff402d800302e21f249e49661003e30cc5f88c15047a0a4472d81be803f0fcc02b8267047a2f9a006c01d07fa016c001801f0c5a186432388eb10420d8c0af800d076601540a78165029635341358d70801b19042208183082241dc0068187013222ca02ac3f70c3218b432388eb1042083406580bf003a0ff409181d3000610648f587c9279242d482196611fd207c40f4822f1d9a379402a8fae803f307c6128c230c520ff43e4844b17ca1c14372801e81f718a43168c3e81c318a413b40cda26e5192043c003033d00be6ac83791a89007630c811b00b6000c525801d030a192200ec11b003a00bc04380ed0c3206240d3912b135a23ac1e08821041a4fdc5a080c519c100be00180cc803b18940d3811b00b6292c30c808701da000c4d68649078223ac410820d0176007429d80e1005e32fa070c53b27ee03ea017c619010e03b44d683c10236016c525864911d6208410680bf041600bcb43814b017623bc48788e9235e061c20783cd000628bc6aa8d571a8a170c0708d590c7628ca070c6190006059c5aa87db09ca20fc28d851f08be097438281cb1f8e4f84701402183064fdc692401d834e186404380ed135a0f0408d805b1496192447588210416057c10680bb000627dc00e93f70dc6068407d401d81da26b4207810b1a8a043c37181a1003a138407082fd004100766ab85c11aaa19046ac91c90bba00720d3c11b00b6292c30c80030c92) (ReplayFast.packedGroup 6 0x46343ac8a09242a324206dc00d291a2e2a06bc9d71681010e31480f5022a01bc273852f079a15ec432402b80864f04015408f8b9e4f84372870d2bf61e5c3a287648087010c8ad802a8087000c021408d867629e202dc6e50271010e32087c92a221f240158761011e0034550402b87fa1f2401580010306010c00c800f030a0bec3b0844b0c761c1404680d7184a016c66440d78b76070406b408d970e2ec4a698b648087010c04640d787063082046c7c90c8200ac00080d72a21010e0d287c90ec22aaa015c02b034a0bec3138e7480570d043e48419034e0ff4015896709fe49fc00786cf23d64ff493c927701fa0e541cd81bb239a548494e96d48057023400782fb0c761f243b0801900562e545b880db174d00ae0468019001e1f241fe844b0e0a00ac5b18b6d0b720e0a015c00f0c4a14dc3ac804300321864070894b0055038600c8bd6811b186406b80e1011a1fdc006408d8106023410f8439174d038606b86290c321f2432085470c9223a4475913f104237dc9fb911901f203843728bee81f31b9463a40e1a602252c57840d78f921d8400680d681b7534c5ec40d7878a12ca06ac11b068503260638cdc815b3c940568f76817344bc46e408f8832069c1fe862508961c6438985370ed60b7c8ee82f327f902360418b7080e7265c308405ba9a635b2026c7190e260b3a021c5af27e100de0398140805f1c7c998402181ba1c7c201889c801f00640168083029e003c5d98a0917b9003e0078019005a1864010814f2d7a23a489f9381175628245dd400f803200843168083029e003c0e28455172a090c1a38ba6801f006430c8021029e003c0178ba112962f3a007c14f0032003c30c96bd11da1f8447588210f92090c1e385b90dca1e5c3ca87590eda497c29b402f829e006430c96bd11de243c4758821005a008401783c7157a2e145c3849508562372017c0190042003c18c814f005a1f242dc8037005e2de201bc7c9029e00ac24a8b81005f190437290af2172264485f402b94122e92007c019029e003c5e080210c5a08440e58e8f11d244fc1bd802b173a090c5c586170b7201345bd402b8032053c0078bc1004224cc5e1400f805600842058019005a18b4041814f005e2ebc5d986171d1e227c4d688e9170e03b489f800f27022eaa017c0190106053c01796c317a500be30b802107da5b72015c0190042020c0a7802b174e07144998bd88057008400c802d029e00ac0c18baf12662ec2015c021029e00640158ba1045a2f3a015c3ed0042102c30b80e080430064010814f01062dc43148b6b005a2d9474788eb10424fdc5b74021804200bc9fe4021803200b4041814f00422dac5b88b6916ca18a40158b6301aa3a3c47a88911132090c5b3402b8032053c30c808316e200b40158b64804300dc08884210032020c0a780211782072c31484551716003c08c831507f60892010c0190106053c01096c3089e0712010c019062a044421081ff010600841124037829e006400e80190c32053c01b81cb003218a432488ef121e2e745e1872d01ad00de00c86190106053c1b4864911d623d4410889127ee00dc0de8ba6806f00640a78ba500570fb4015402f8632006437d40218532003c559401d830a00045b24019801a007400c831527f90066010800d003a0a6400c86190806108c0d88243006e010c6a2802f081e421431d85d90f521cbc6a589ac8087008430c862d003a003418a8299006e1924477890f11d621a441088e910e6090c211840307ea282446e80bb1c3e0b4444e808d04761c141938d7d081e50cc4d680ed282a0c1c391825f20be1ce201bcf890043003400e831527fa003400e8223004200dc0d88c1a806f0084006801d04460a6418a894303625a940bc40218042003400e82230486292c614832900b630f2010c00d003a088c14c83150c32250c121802111361d444ae4021803a00341118a092d4a29fc629401d801a0c3c0108183003a10443168619001a00dc0b985b906f25af4a3d9077041e23a447588ef11da03fc07c8105030e06645318d7b191e208448787e1083e0ec43729357025e1db4021878f0d3e369a01bc1830c3200dc2e1810b08220fc42178887227e47e46b54037882218b430c947b020a083c6aa401d801a0c3c0108183001a007430c80c90306003400e824102e6051a010c00d061e008401b8a090c323e240974037801a0c3c0108a09056d0086006830f0c32008401b808f0172032661d872d14a644aa05cc021006e023c5048214811f186460585651821016ea1784bb14b100de3768a090191008630c802100b65af447788f5121e22442188c3b006e302a02dc5730682006404c927724f2560413f8109020606b41e881b9076e25fc26e93711da25b0c6418057192100862dc862907ea006404c86190042190c47588f51042224446e80bb0282023c076805b005630ec43f8c3880b710c460540218b7218a41fa80190c32003493b92792b0204240768187035a0364047864311d623244ea8021005636a443f8dae8057102407040218c5218642dc864311d623244ea8d250172346200cc021003200ac316800d062a18640d8864911ea22449fe96b301b500ae00682230c32311489588f51122088c18a8243185644949fe8c36803300341878019004218640158183021a060c30c805b02e6)) (q (ReplayFast.packedGroup 6 0x45de417380022c220b7c0011809059e0008cfa82c3000467a4159800233920a8c00119fd053e0008c80828f000463b4139800231b2097c00117e504b60008c94824b0004651411b80022bda08ac0011bad04460008ca8821b00045ab410b80022b4a084c0011a7904060008d2881ff00045ed40fd8002315a07dc0011add03e60008dc281c700046df40e180022d2206dc0011a61035e0008cec81ab0fdc99140cb877e0e3c7bb40c18c62063c2da908a814b1dd42d9942711b25002041c423270d018600090071d763e840fd81d909f5001e000800680b70004003805b01060494a31853d00c202942058c550182313a052d46511122084aa193f71b9d01866b68aa31acd016e0008007024a020c052806100b6518c29f80cb0dc603344ea88c30455033662680c118a5032e3458c4680b718dc0f196b30d161a4c446888b1b1a243c3f0841f280e16b402d8ca0814b01840528c1f1846033c38794070bb60ddc60e40a588160534349946528c6501c3e38d651a922224446888b0a7e01742d681cf0c3a208448787e11aba40843b696ab2bce56b42b380a481830fbc30f80cf0e1e139c28088bb1122215c06640bf8eea5472041c0830002100c00385310806188c3e387ad0f561c54a4b81172522263a041c001000e188c041940728c61f1c2d685db0a7a021c6638cc11016330a041c001000e0184041808f80020494003408b8002501c00340838002001c311808317fa501ca3187c70bb6021c6008bfb0ec61184371808e8107000400394070bb6022c6798ceb010633f2045c7c70115023e87689ed21f5022e20583ed03c61a2c66a8ce9039e1db42fa4083a8c61f1c02e914a80eb1384548857480df18cc41a406980d2432c86840698eb223cc86590d280cb00040ca8db680c70544060969b157d0046000801080ab000413a4043800256bcacc8d3c80670004b974031800200c2016c00100622ba421a8b388057125c0454027800203d40798d3c80431024a729592803b18bc39680f70bca248c39f82e923161d04ae385352ca21a3c3888065120a09ba00cc00104ea2d12007c0011b6500360d0801c800717847be4001801a000c016800100320d62000c00d0002000c14c83ff0846003c0ff952b1bea00b4acb801d005600640dd80210e3e0bd449b8239046e0354a664021800600b400c87f7278e23a447588ed104222d43f08021004e000c01680190fee16e43ba9401191a323c50d8c90804f2bb42dc824c80432cb46bc8d7b143635f2007c001001a000c2119597005a007401580190fee18a40dd800f231a1d6430c967d0c8e23b43f08021242a2fa2010c6290c3259f432388ef121e1ffc47588c911d244fc9c08b2d148635ec6be8c832bee059c847854f22e605940b7856927c2020405e87cf112a00ca007c00d000600b40158641003200042119597003a1fdc0dd829907fe4f1c47488eb227e46bc2a389d31c5e54840108619001d00867178c3915ba30a43ba80c700723c9c3d880e301a900761ff83b100d201d419a930503662d62007d381165a35e40218d7a801b0034007801901ae2834010400d801e009c00680d7003a0084a458983170d0076006801c804f0d64007402193062ec200ec0d713062b1a007c0d70056003c60d80011f56035c0158b1f003a3554315861902b219243fb918d11da16e43ac8a28803b035c0158b1f0106354c6ac86170c52192447488eb1aaa208445a8a1b1aad003e316802b01ae000400e8019001e2eb40108d55197e5b4c47488eb227e208430c8e372d760d8c06580bf02c2009c0c58101042d009e01580d700322eb4b6988ed0fc223bc4878a2f0fb6246c0478c78803b18b406b802b163e00740138619291232fc3fb81911aa9009e06b802b0c4a2c7c5178bad001a1fdc14c84030e3e4f1c2dc88e911d618644108d55022a059c03783c1079a066402a820d0176030c05e82d90f9e4934403852102ea13945aa401d8056035c58f862d0106354c6ac86171d1e23a447591af00863552000c0d70002009c00c806313060072031c0011306009c00c818501ae060c000822d1761009e000898301ae009c00e800103060afc006402781ae060c00080270c5a000c0068b8720da2b1a013c0d7030600040dd862d081200ac031400181ae060c000802b004e00640c28c1b175a173c1108d54804f035c0c180010056009c0968c1b0cee2c7a013c0e101ae060c000802b004e007456e818903ee30ea013c0e10c32035c0c180270c3200ac06d40e181ae00ac0b987f7001a2eb206dcb0f12962cfa06bc9770056035c00c80fd0862223c466864b00320df206bc0d701f20d0401580db00fe1fdc93b800d01da05fca4c83b91eee2714b538801018a2a5a06dd6c301af00ac30c80d70fee00345c58ac92c2623c206bc02b0c5216e41a093c711d6208406b80db11da1f84070802b068203ea07cc0f9130603e40158a4b1ce903e607c801901fe065c30c856516d903fe07c8019005603f65048bc481f303e407e83ed0c325b0c3fb800d1582073456740fd81fa06ec00686191f1240345b040fd80560d5c07cc341005603e4041807f01f75a5cb5e88eb1042035c5048dfd1b51020e04181bb001903e601580f9037600345c58b69035e2b2207cc341005603ec03f85b90c325af447588ed10421f8406b80db01c3) (q (ReplayFast.packedGroup 6 0x13f40dc404787e256e4105818b02e20712022c3f121de485a017d5e70e821b943ea40198032068400381ef24f2061c017949900fe16fc1fb80c500625b840bc402f8032001c93c9277034207bc062803102f20ee40b480ac8033001c0f782a50032074c376927724f2560403f80ed030e06a40e680c5009e0404141800f07a200bc39196350e661cc43d88775038e425479c90ad214e07a4aed80e7008a011ca878481216e3ba43d19069214216cc0bc823d048a3bda017c0070dda01fc0278101001e18bc93c92772b0253343b6800700fe061c01788d3284e06e2017d4cd000e07bc06283f7035218fc21282a510a2549c017832506120a3c09686cd055608ec4d495db1d9d013e0279581039a103414882dd000e07bc376807f018a0fdc93c818724ee03b431f842503fe0bac42d885104aa50ac0cc87050c4a4604110877510ba05e2027c72d001d00be1d089110f890096003946301a20c6418a8241005e013c0128723027e14f429f86ef00be01844e585d1086e196c8db898e80c3050c64b405f8c6e040c02f951524b9017e31b8103056a0b040828e2300be018420f839f0f89018631b80790cb60182082c3bf29e602bc1ae822e82073ad441d82c5056a0efc1de80af049e56cc12c40dd8cb64132068c10328c5009631b804f062a0094713901d202e4abc09f81370a7a14fc081920b1d7a3d3c80d80dd01a212ac4e590190f724af42c48655294e130a068c14301a103767138287050a3f1480081471fb10096a31831501ba4aec957802f0482048c09f813d026e14f429f81032416041401281550dca325a0aac0dd0a7a14fc0818315255e4aec09f920b02460904017813d026e041401286e50285051e15a82c107124fd20a1c147193212545f54025895227442528ddd257a1b4476196e70dfa0092082d20b1d8a3cac7ab8143094e2744082903c8287482c7628053054a034427c9045058a385c1538eb51071041697496e92c56076a06ec315024640d409f813d026e14f429f81031d8e3cbc7ac80dd09521bbc82340dd80a60a9406884f9209e0b147e6883905020a1c7f18921208d03466958dbb020a310a065c4c11269013ea31853f0a7a474409f802f04820c5418c847308ea264c7ce866f001209ec75a80ca805f090410b86210a7a00bc16280dd0a3e183c15a8319015e090410b853d200900be12082170a7a013c01740af877a04c41df404f811e090410b804f2536094a027c1d70482085c29e80dd062a0c640278637049a02bc0aa841f01a2050c7688ddf077e0cd40988e0d05361dfc6fc83ac81a309040eb82172442094a057c3bd015d013e12082170a7a188406e83150632034412b8663047e3b2428f860905720b241c4824d009e01042668fb484af0c54120821701ba14f406882570e2e075c129865104b3107c3f74257922241d40a142538a7a174a0ebc241042e14f431080dd062a0c6433792af0e3a4b947df93310d6611ac23885e309c209e44ac83bd03ae09365c08b5f16ee0e1c5bd40cb82fe032a0edcfa903aa3dfa0ebd6db015e133437740a98152075c0ea81db1f4d075e76181d71d650906003940704820c5400385d70bb61bbc3118403011e093431b87c700f21afc3d6824b058a143c75a8c9b193a2fac21a8c84849b0574003424ba36e4af44c742479b3a347c6cf93af186d090e1f3832e8483001c09f9462847f180483c405f80be50ea11cc091012a04ec09a89650575039631c869501ca19fc2a242378c6e0f7c14c829d131a4e1a116c6390db1060631190628273518c29e8216811f023c00340e5882e433431c93c3026e1a52047c0e5011e0496a0394630a7e178a072c425276618e40ff949901c903a61f890f081cb188c3e38785280d007e0198237062e0c4c0b9811b01ca007c0928189047a03a421e9070824b039411c40e9847e039618b8313087e10ec02a80e50e0a112c11840e5862e10fc02a811b082a1b9482695e90d42414a00fc3170626105400f843f0876530c02a811b01ca03a4b6a94390d5a3bb4150818081cb1c14120401f862608e41218055087a08b4a1c93a7024a4e7400f819127a2054200fd439274e049438780e5031607143b1801e824b04e438780e50249090e1898239274e50e418b822d048308c41fe80e4845b08e41899439045a435a11fc415289508e620a83f9289508de003803303f9051e639853f028d08c68d481df0e1e05ca117ce071bba0754709422da01610fc7fb422b8b6606f205cc0c70c3e02e2107c20f0859089e08091f9001d088e26792c6844323f4b5441c7838e235c8f742198c6e3b22000c0012ae5085e00084fa842b00041c242138002327a107c0012a8108260008b72840b0004507420380022e5a100c001167107f60008b1a83f7000465e41f98002305a0fbc001175107be0008b4483c700046e641e180022a620efc00116a107760008ab483b300046a741d1800236420e7c0011b1107360008d80839700046e241c980022d6a0e2c0011ba107060008c5a837b00045ef41bb800236620dcc0011b6d06ce0008d40836300046dc41af800231220d6c00118a106ae0008c26834f000462041a580022ba20d0c001179106660008dac832f00046d24195800228ea0c8c0011995062e0008d6883130004595418580022ed20c1c0011ae505e60008d5a82eb) (ReplayFast.packedGroup 6 0x1aac91040e388fe001206bc03301ad036e01880fb0062540407a88310ffe036a070c887227e56bc07d40d7806205e40a380fb01ae10bc443888d227e1ffcad781ab24ee03b406dc963029d035e0188179080e102420581d9033e06ac93b863f01da25440c5808d100203140c840d19f56007a052c033001901c62308004806b1744002402f959a3b5a002c005005e065c3e38da1006a02946a8403581a200140178071032e2d0c211841f084a00d461b84351b46175c5df818d048d0346002802f280e065a052c005005e13f4345803523fa368a038c005005e367c0cb87c70ec2336c31b8da10c3a3b2459d88f7018a2d0c6a893b5104a1ffc0628005005e065c47d908f01da245c61b402f824200ba029c0c7228d00be3e480a4800b01c43e38637000a023c01780531d9234ac62183871b75014e002808f005e014c3498bfb196e0e1c6734053800a00943f48070800b001420483f1085e222441080710f8e035c20194050eb2057401a876100a616b42138a390eea01fc2eb80d1042d035e03887c7005e109ca824053a80e01c2002c02f1622001460696b3110e44fcad78d2c800b00bc588807100a62e7c31b81ff084a4f2ca47927922ba06a4a838d2b0c42460430894410009014e0178b1100a63034212802f00e2188c3e389c3168632dc4728d0680a701c401780d7084e1f1c522402f81c2038c07280c500e2108c06d840b168600bca718d5e805f108c03886370f8e1f0c39180e301c2039406280db08160fbc2639465110e2224446913f10421ffc48795af040e04ac0938a8102da058c02980ef005d0396211807101b6102c0708b4316425194444882127ee2d1a071c0e3084601c406d840b01c214f407280cf0f8e188c5a18d5d1b7a18747cf821727ae016a072c07101c614f4072861f0c3a36f2072c0db01c20e4cb5d40e3a8c601c206dc0e100e218dc06d80e30f8e1a4c7648c4281c7036c56f80e100e2036c2118b43183a041c62340e1884601c406d845316862fec66089b5111220849fb8ce881b701c43e3959c81af2c440728d2a80e3001c0708071018a03e437b88012b3e06ba038c071000e08541f68429111220849fb81ca80e3035c00380e1080e1024205803501b606bc31f927701da01c44a880e2821b162c2f1410b818e031467840a98152085a081c6070cbd0186030818502e206f2030c16900c10396205950681a31024807842701a256e46de4035839e1f1c01a808f1856073c6c286371d92360c24a8d150a62100c5518cce806b00d46bb8121039d02ce31c81ff0c4655a42cf822d23521f3433080790a12039201ac1cf0f8e073c01a8ccf0c461d846c180b3138630aa01acb2f020600d46a381071b0d00d606281cf0c4610043d68d870e0a187489983cb0069040e3e381ce816702cc5518d848167073c6678d85092a157c68a40a580aa001c070402da76a070200fc031001b02cc00f802d001a18ec05281fd08321f043b6820102364ce4130908928320cca00fc0b302060fe400682dd003d040e0528201031213f40e440a5805a00348fe402d843e02940858189020600b40e4410b82f6087a081c0b3001a0f0a059c00d014a06940f780b3043e0fc42059013085a55dc0a688890216080441083b102620622059c1ef07e202940d2840b001a10b44438889111644fc41087e1021a18ec1f891f903fa108c3e0876d0392187410588c50235003605281a50f9207bc20583f10166054c0c487c9014a06940f7840b07e210b444587e1111a243c444882103921874b04907f0416042c0068173020609b4124802d043d0036006811b005a1b94462807f0eda18eca5d8fda82a71f2405281a503de102c1f8842d11122084098d3f7039102ce0fe94e70219007e0fe801f277d02960d98173016606d40ff815305320294098821f031205ee34581c882a7054c0f781fd081206cc0b980b307e210a4444882103920fc430e960927ee082c085818902be05ea0d9c153036a0a94ab740b382a607bc1f89279030e02cc0d9810a816706d40a982010dda087c3ba9279030e49dc21281ef080e07fc0e18887111621cc3f0940d07020624193840107d20724059964d29f21ed20dac153036a0ef410081c3110e1bb410f877524f2061c468810d0c5e509c0e441c383de449410041b5ab02054c0f783f1021649e40c381b3a1e207220a9c1b3021606d43e4927f039205ac0e1962b23d61f241ae9295023637dc95a815283871f2408d8df70dca3e620dac1b3021606240b484ff0f9205fc2a38f92836706d411a41558496143a0a3c3f507e205e2013c02703f203dc07e411391322cdc4fa40b7816e0fa206fc2992c89008e1f68022814b070c4518f2080470314011408d82260a6408c84030e3e463419e808d01be251c3b5407182260a6408c84030e3e023406f82d92322094417e871704b1006600c9581003210840e6800f24f2523c0c381b10c5e04b405281b88033001c0f7801900e2151c0a38031133d051e003801902b201c42a3811924f20e2c802407182b20464193807102f2050e96181b8809f00c4027413d923e124209bc623000d04162038899065241fc44385ef10f9040e06280cf03bd03465a3900f1675032606280c8815b11cca6b8e9080f319542c8406182d6060a02fc19f27ee06ca023c0470c3a0712027c179039a)))) (q (q (ReplayFast.packedGroup 6 0x6c42708723044e20b4418882110d2217c06a82eb02b20f3c1cb4001813a051c000842d110e222489f8821000e003402a81b509c21c8c013950101fe001c00680db25ae17a40214027800e003441081f90356082496b80fd004e218a0dac007001a0004216888d121e221c8d7914d06e61fec0da81f9003a03f20dad577004207da08cc19702ae4432068d4990dda10940ff84ff003e0ee43128feb01a2295c8c0832108061af2068c4ff29321bb493b927901a20ee47f582fd299a0e6c08c83248353408c80b815b2061067637288ce82c322344878887235e453400e413782420292099c0c5100103ae5118023111100ee01d815b032e4292071c0470331036678b81971df5033e0cb8ebc819b1bbc070408f8162023a05dc0bb1d7a3b140ad8ebe8097038402588da817702ec80d8173204d02ee0c081a52029023e28584f0810b010423b866f092102060048478808f016c005809d001a10c44448821008d016e02d868119e1016e02d8b0101022ff40378cee8103085c213805b02c210c44438873084a4f2c376927919a201fc0c3940d01a6330a02dc05b010a085a02dc05b010232e202dc05b0846034a02dc16100b6501a040c081043a221c89f91f919dd02160428889104258246784085ad6602060478bfc80e718fc039407d8bda17a4b254057817630040428ae517de015c61e81c107e202045b7807d0199020602b8c3d017630041f8808515ca070404080cdacc608a4626408197de07040428ae50102176ca0381c0817702145728bef00ae30f40e080bb0102067406640bb854a015c042832501762dbc75c80111fd502ee02b8c3d17de02145728431073a2232042c1c10f8e070431b8ec9189a02140908c3c810b002c600870f010a304c0678a30810b07043e381c10c6e002c60093c11d92033461e405782420702026c00d0f8e015c0568085167a1d8457f804d0fca14c42d48add161e2cb41958b3e809b021459e800d00ae02b402687c70c4618dc1ea840124a61e943e08b1f26d2525c391867d13aa04cc05d88c724a214848d78b3f09ca18bc071852c810b003402b80ad010a10042018b1f17122bfa042c00d00ae02b416385310b5210945878b2d15ba16343754057801a1f1c8fe8b2d0c4618dc02b876115fe0fdc32f93d713c62b249ac8adc80af00343e391fd009a188c31b8b3d0cbe003431185d70baa085c34d807102d640045018f78809b00343e386230c6e1e9c06c87ab163e0f5420187c115fe015c03f91fd009a2cb40428b3c80af003431187c70f56100c57f863707aa1f0406c8b1f0f4e19f402b80cf165a322459e4073a4f203ac93f9277026e01ca02dc5d700b5067629c946282e3031c61c414fa41e317a070c0e1204e40f40ab901a825f405c0cb902e8207410c810819720990386070817b032e4052070d02502b64062008c1f1280e0042032c601020500ee84c817b212d00460f2927903520ec41d980110132051c006803b02f206ac20580e1085100ee0d483b30022026401d806500fe01d634581b880cb0ecc0f881eb0aea1e040dc92b902e20b8201dc011007601941e492c30381019622681c080770264006840b18325b04443913f2b5e0452008c1a9033a5264008812f000e00340f88111231203d403a8f52802306a41d883b3000e00340ce949903e201ec0a7803b231201942188887111a44fc3ff884d051a08ec0da801102561c7c20180bb272906d6ad780fb18320452032c1a7001e03d40328f5480770034a4c85430366069c0cc800f018e03d4793803b1ea506ce2188887111244fc41095b9035a56bc0f1419d83520ecc003807f03e20624109819c835f001c00641a9814a02741db40a5800e0292044c497011100162538004834b12a40024197894a0012040c081000906262de80048303128c002417d894200120bdc49f000905ce24e800482b7126c0024157893200120aac4ab0009053e3738004828b1c1411841378b36056a098c6a5044503660c0809c81a72d0c04e40b587ea0cb2057c9350d96018a056c12100fd01e618e8025064501262e48004802f1eb400b87a6807b1c04308400b800e041c005808b0cb64afc29f801b800a1b8c826400b800e501c005803d000e041c29e8137004a100c32d864f0f5a1eac38a8e1f016a18443a692270ab2055c0f98457042d002e01e8007020e14f409b8025080618d4045865b0bae1eb43d582170e2a387c00d80b500f2115c3ef817d01b2002c16883df1e5900f60038137080602b49ff400b804a0124005803c815b04c40568007020e14f409b802508061c6c35887ad05a6194c12140ad826e001c083853f080614f405680af01a618d40a7949706c205140a9c0050dde11620a7c0050dd2123422c40d3826e001c083853d026202bc121814f0c22197c00381070a7a0094201879d05ae0b4c069835f26d213c20a7c0251c3d05169cd80a983ea02a2098c007026e100c9f98605015e001c09b879d0cbd02d628684f1016a0502057c007020e196c11b80251c3e14f4a6a830f0a7e001405785d702a9046e3718004820f518c003400b804a03648e9800a80c7018c2718004813b001c00f4069807e01b49d48935257218d404e810707fe027c0508145101e08e44e0860b05ae528c3ce8068813b196c2eb809c820f1244337955681f30014249902081cb) (q (ReplayFast.packedGroup 6 0x6400b8ff28033000400c9417002e3fbc04c801700d1006695c8001282e026404a8091002e00c432e8023003100c60008017130e04ec54891c109220d14005803f1ff225d416a814e805700ac84c81a51dc900ae0aa81971dc1002e00594ca804f000429e80171522021484e8737213d007609c8000801f18dc000400da8c60002003c6d10007471c00b806d006d00060d7803302460034001804f00020274003818507da109c091800f000605d49f6888710e6015400e9279017e1fea003c09d084e051c2188889104211a444687ff10a2003c10880070316011c0f0806103c6031406a855d020a049c089816d02c602ac14980f10de9001e091809d084e10c444587e1111a243c3ff888910d220840078425028e000c003807f23fe03b40938129018a030c05e811f004e4fdc0dd81dd02a246343ac809b14ba233c0ce816300a1009e04e8001032a060c06d861d231a082c3ac8165119e067446f4007813a10c444587e1111220840078003000e076404e818301b61a7cb2640078c4a0274218888910424fdc44587e1111a243c3ff888710e6003c0018001037607743ba940d01ae044c0c3819b0346031406180bd044a1f4c00380ed0fda100c094893f0055003e213800e8003010c0018001006600c40e980271355010e019800e800300cc018804303a6048c006800105b649e2021c0a503a6007604e8123001e526406883b91ec9003e007801c801b003c006801d8062051c027820f11122084021806f003903660dc87c71b5e06e4311876101b2270c02b40d99b5206e42018531092a3492069c155000a43ea059c0d91e25023604680df167902360468b2301662b84069842316260e1c5a5408d801a2d3434584fd043e023459840b3801a03a40598b3c81d303a400685fb042e403c5a640e9801a101c59893cb042e1a045a640e3881615c206ec0dd0f8e003206ec0e315fe037410f8b0501d62b0c07491fd15fa063427e8ad701c22bea075c00d0c464f5a071c0dd043e00343e686350db21a542ea934f0035037606e80df15fd037606e8afb001a100407185a915f9038e06e8afb029a2b5c070c42501a5037e090800c81bb1a2c58240a1818e03146774061835a000c0e8401fa152056c85140078322591c0a84003ab02001c00f817f00c25264050800281b7060c7398190819f036c87b80cf1e2502860c9822b0809017e29f8006808b011432d80dc807b017c01e406982fa05ec0ab8eb91fea45f47f6403f892219bc49a813b00da005c01f938f04b60284034880f0bae019411c40dda1d6445c0ad9102808b037408c804502f6438206ed0f3223a056c88440db81b605f400290e481b73c0c0ab8efa819f05cc88540b9931e020c957405b80b6337205bc7c725d902d60d4865b01c1005e00b80070f8e001c31180b528be001a05ac0070baa1bbc08d80dd000e175408d80070baa5b12046c7c723f900be0c7863107ee00bc71b876d103e4e1c89f85de802f005c0e98125000d022e3e38082802f001c3e380070432005c045407d9c62389c002802c804b4e7c0034017842e041c03e80070bb61bbc32a865b027e175c0128017017501f600386550cb6021a03cc6ef035101d603a8f111df2065c78a407580ea43cc0aa90f880eb0694002911c80bf02dc3084045823243e200bc48d0cf619bca658016805b3b140678ec280474dcc4b081488033040c32c812f2061003e0d78019001e06cc007801924ee03b44a88801018a038a00cc019000e003c00684311112208400f802300de00b4021863f011a49da021c1ab27ee015a016c00f000e0034011806f003e10c44448821008605bc0d580c50059010eac080008047001c00784311112208400f801d81f64fdc08a4019800e00040068019231a0d2c03f8759001e0dcc01184090039008e003800f08622224410801f00bd0076218888b0fc222344878887227e564c00e80fd033a044200ec16108610066003800f001a10c4446890f0ffe22244348887235e453400f83730032007420480f700fa04a4022811f0e5a571c3a0873f0d1e493c17482eb040a064435d8295059a02d200ec00f000e003400f801900de10c444687ff111207ec0cf800d001e031401181272b3e07e200cc10902ce03ac07d400f803a003c00c8078801f003c003801f02f200340d381b927ee4b0c40f83c92b7d0076003801f02f2000402181b1036e1e0431d81b927ee4b0c40f83cf064e0f248a688110202006400e4043800e007c03a8178803b00340078179034e03d47a58ff1023a0bb42a3812d0dca3fd4af5965f01be0562000c007001a0274000801d0c7e49dc93c9499003203b40c3807f0862222c40b8043042e02340998202803b001c006809d003a02e4104868100ad02e605c800c81af046c0c4879481735acc443913f2b5e102c07f900f022900760d081a702f200740d8800f01ea18cc2708723017220b441888210fc644f496b40b9801e18cc10d83c9028500762df818f1482204c89f93a3001d000604e81470002001c006805524f252640c387fb003a068454281b8803b001c006805529321fec1b98431110e2234445914d235e243c40b80b903ee102400e80fe8173001c00680550ff649e40c380438466035a013c16901ad000604e81470002068408081a702f205a40038411001a03cc05c928f0332) (ReplayFast.packedGroup 6 0x1160b8800e808302840074013802602b201fc053001d0086010800e807b26fc007403b802601fa01cd08f001d00dea71800e806711a4007402f81ea003a014c0c7001d005e00980e6801f04dc009802f002600a4007808d002e2cd405e80328053004c007808d005200ce34980dc8053004c00b8407001e001c10b808d0052015c30f8f9f01c22c9a014c0130806005c007808d018a2c5c24a8b52802f001c00782170026172c007808d0c36003404280ab1c8a010406b807108ca134c26884b9012a3b34826902d043e1b9402c80890fd6484405384e716aa1b1a007c0ab002e003a00cc11b0dde0064826401781a2022c0068061002e1bbc8db8028801f004c00780eb084e0c840428ffe801f00cc00782fa8067004c017c04d168100b6030800c805302d407c402780260214074840301ce032479940258026047200dc18f0b7e05ac06083c12dc5005e283803701360014086861080231bbc00d40098d0a06fa001c003001200440a281ed104a243c9f08af28023002400180e7021601bc7994009801236a46708aa31b5d0026004810b0006039c1f884311002222444688210ffe11a41068207025633c454a85e9005200441a0801703aa038c0708056802f03b400b80572a9a0c6a00bca7301de052c0bb40118012042c4008431111a1ffc095807b07e22224410820702be08342f785e908d233c40768011161a242410b8d33000a553402b8a73030e02a2004c003011a002458240119aae35943498cc680131a4c5a040078156001600b80050122004402180090096024400340098022010c002809100123b32008c091003900160f38004801341340c0902c800b001404c8091008624d403c80990122004c002804303e203947d28935026204dc03f9033001200e43d886b5206900262be9002800b00440098005001212f40488137005e01fa004c005002600440128023004e00b40f8809b00664884a93931f00d60e8c004403380221bbc49a80f8805f410c81685771f5d00b601280230029009e0418026804b002c002c01100aa02440128005005e1bbc016402f81960152016c055012206a2013c0310022003c02780a500a2536401387bd153a0eaca9392210059009e5488026805b024407c40118132004406d847d10e1009e07c92af24410096011801f801e014200ac00f009d002600a800908f211d433985072bc9007608d90308033010c818401781221bba009c0030019002e0018544800f026406191c90cde0202002c4cd12c1000e02f86ef002e002c00c801f0006010c00380328007017c00f91c108fa00640058069002611cc012801721763cdc84d8003000a420485884f90da204d449a801101e242f409e801d05c60124699401f80be00b200cc00b00be01a400c904c8017017c034801308e6005c01380190016000c00f4027804e017c00b802f000e007a017c05f002e010c003803a804f017c00b8027005e1cdc021909f032e42ca013c05f002e4304021804500ea009c8594033a24200be85f87372185004e338866f001e004c01780b90f860f5401881168027004c02180328027004c01b8033800e00ca009c01700be4abc01f810f00d2004c8e580b9002a108c0078673004a011c019814100ce0f8c1ec83e7007a162c2ac4047a3824af418383e70b3100fe02f86ef25d200b60198043005a03e2019c02d00be0332016c05f00b9001e012805f000d000e012805f0005009602f80250136011c09d809d005a1b2c01980ce805b0094019809b00590096012805f0dde00dc01f802d808e04ec02f80b301a6447c0d290f6804b017c012802d00861bbc023813b00be012e826804b1d9900b609d804700be054c032808f0cf219c403480b100be26dc246807728fa1bc402f813b008e00b2012c02500c61834023813b00be01b402180bb0b1e037a036c0470276017c00b800480c7184403180470276017c377807c80c71844021805f0dde3aa402f811a80970694810404780d2017c9b940418062021a015c0310f59006600c80430019006637780190056535c01780a300c5006601594d70a8a006405f80ae8057535c00586ef005e005c1b88018800b00ac84d90b1000a3b9a017c043015500b6016802f02aa069406a402fa07a001480d401981ee00ba008c099013a00640088031008d0066020809900da024c06640118022006404b804b2572046c804404b812e1bbc00880970132012a00cc09d0132006404f84bd01f5010604e80990032010407dc01120050106020806d096e027a07bc0f721d2055c88040f7805e05ec0cb90da817f00c405f40f3802e0c92013c197004d03c67b081971ebd00be87390ff02b64442000c02f000102de05b80008117022c00040b981720002022c045000102d605a800081d708a400040e9a80a0002032c065000102b6056800081bf092c00040dba7ae0002041c0830001035e3dd800081ab1ee400040d187c20002062c5310001017602e8000818753c400040bfa8c2000205ec15d000102aea038000814b4954000409d8c6a000204dc64f000102662eb8000812b175400040918bb60002042c7c7000101be3e5800080d314f400040618a72000202ac663000101463308000809f197c00040478cba0002021c65b000100fe32c8000806f195400040338ca60002018c6230001008e31080008033))) (q (ReplayFast.packedGroup 3 0x401d400d8062001c00b800300b6005404a800c800f02140038011042d000e0018029007200dc3fe83c10065005e001802f0c663962009c11b209a046c81e80430039002e04a80aa800704dc00380130016005c00c80610082085c00d803b012a3ca42e580028037004c00c8061042e002c00d80028033002c0798ff0802f002c00f801680270064055400d81b2006c01d400b803e001c0118403018a085c1f880ab001a002c04a80130042006c69c40238422100c09b8085018a009401e8f5c803f0214008c0230022018400f4027804e00fc1f888bb01b220a422e4033904200ca013c033275600fa007c027001d) (q (ReplayFast.packedGroup 2 0x2c02b800d0e0a00241f883f7187630e4022802717f100260008057000e00ec76b800910421d644448431001d003604280b700561d641f580088017000c016808501a200c40394007801600d4009800b0ddd00060038001000700d43778012800304dc0428031000e005c001903b002a018404a8da9001a) (ReplayFast.packedGroup 0 0xab000a007c10b81370002000c003803b005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37068 : (runProg 6 (evenMask 217) (s37068,get4 s37068 0) p37068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h40 h56 h60 h64 h80 h84 h103 h106 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37068 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R (R (R Z7434 u16 16) u28 28) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4328,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5215 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2315 109),(R Z6122 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z160,Z3593,(R Z7572 u24 24),Z160⟩,⟨Z992,(R Z4557 u103 103),Z992,Z992⟩,⟨Z1783,(R Z5347 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2515 113),Z6546,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z318,Z3811,(R Z7770 u40 40),Z318⟩,⟨Z1187,Z4804,Z1187,Z1187⟩,⟨(R Z1948 u40 40),Z5494,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2726 113),Z6850,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4079,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1383 u28 28),(R (R Z4944 u84 84) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2211,Z5658,Z2211,Z2211⟩,⟨(R u127 Z3044 127),(R (R Z7200 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z768,Z4381,Z768,Z768⟩,⟨(R u93 Z1593 93),(R Z5239 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3644,(R Z7650 u24 24),(R Z191 u84 84)⟩,⟨(R u93 Z1083 93),(R (R Z4623 u103 103) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,(R (R Z5383 u84 84) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R Z6651 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3855,(R Z7836 u64 64),(R Z352 u103 103)⟩,⟨(R Z1251 u120 120),Z4828,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1975,Z5533,Z1975,Z1975⟩,⟨(R Z2783 u120 120),(R (R Z6933 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z531,Z4104,Z531,Z531⟩,⟨Z1406,Z4970,Z1406,Z1406⟩,⟨Z2236,(R Z5710 u106 106),Z2236,Z2236⟩,⟨(R u126 Z3198 126),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R Z7472 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z896,Z4452,Z896,Z896⟩,⟨(R Z1653 u80 80),Z5263,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,(R (R Z6343 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u14 Z256 14),Z3684,(R (R Z7681 u24 24) u64 64),(R u14 Z256 14)⟩,⟨Z1132,Z4734,Z1132,Z1132⟩,⟨Z1853,Z5433,Z1853,Z1853⟩,⟨(R u49 Z2589 49),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z400 u80 80),(R Z3986 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1307,(R Z4852 u106 106),Z1307,Z1307⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5567 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7009 u40 40),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z556,Z4220,Z556,Z556⟩,⟨(R u29 Z1468 29),Z5003,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,(R Z5762 u103 103),Z2253,Z2253⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,(R Z7490 u28 28),(R u1 Z102 1)⟩,⟨Z941,Z4520,Z941,Z941⟩,⟨Z1723,(R Z5314 u84 84),Z1723,Z1723⟩,⟨(R Z2485 u80 80),(R Z6418 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z294 u78 78),Z3735,Z7736,(R Z294 u78 78)⟩,⟨Z1166,Z4775,Z1166,Z1166⟩,⟨Z1869,(R Z5457 u106 106),Z1869,Z1869⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6819 u24 24),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4020 u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1349,Z4922,Z1349,Z1349⟩,⟨Z2151,Z5612,Z2151,Z2151⟩,⟨(R u60 Z2961 60),(R Z7112 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4272 u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u93 Z1491 93),Z5042,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5978,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3333,(R (R Z7417 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R (R Z7438 u16 16) u28 28) u80 80),(R u65 Z19 65)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4336,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z5223,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z164,Z3615,(R (R Z7587 u28 28) u64 64),Z164⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4564 u106 106),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1799,(R Z5358 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2519 113),(R Z6567 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,Z3823,Z7777,Z328⟩,⟨Z1196,Z4808,Z1196,Z1196⟩,⟨Z1953,Z5512,Z1953,Z1953⟩,⟨(R u56 Z2738 56),(R Z6859 u40 40),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,⟨Z1388,Z4954,Z1388,Z1388⟩,⟨Z2217,Z5667,Z2217,Z2217⟩,⟨(R u60 Z3055 60),(R Z7232 u24 24),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R (R Z7458 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),Z4402,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5247,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2383 45),(R (R Z6311 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R (R Z7659 u24 24) u64 64),(R u1 Z195 1)⟩,⟨Z1114,(R Z4629 u103 103),Z1114,Z1114⟩,⟨Z1834,(R (R Z5392 u84 84) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R Z6670 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3861,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1255 29),Z4832,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1993,Z5537,Z1993,Z1993⟩,⟨(R u56 Z2793 56),(R (R Z6939 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z539,Z4196,Z539,Z539⟩,⟨Z1410,Z4974,Z1410,Z1410⟩,⟨Z2240,(R Z5718 u106 106),Z2240,Z2240⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7301 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R (R Z7476 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z907,Z4472,Z907,Z907⟩,⟨(R Z1657 u80 80),Z5272,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6358 u28 28),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z263,Z3708,(R Z7712 u28 28),Z263⟩,⟨Z1136,Z4740,Z1136,Z1136⟩,⟨Z1857,Z5437,Z1857,Z1857⟩,⟨(R u113 Z2603 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3994,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1328 u28 28),Z4863,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5589,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2916,(R (R Z7069 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z560,(R Z4227 u106 106),Z560,Z560⟩,⟨(R u29 Z1473 29),Z5007,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,(R (R Z5789 u103 103) u106 106),Z2257,Z2257⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7404 u16 16) u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R Z7510 u24 24),(R u65 Z116 65)⟩,⟨Z957,(R Z4524 u103 103),Z957,Z957⟩,⟨Z1736,(R Z5318 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R Z6446 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3758,(R Z7742 u40 40),(R Z298 u78 78)⟩,⟨(R Z1171 u24 24),Z4779,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z1879 45),(R Z5466 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6827 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z471 14),Z4030,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1355,Z4926,Z1355,Z1355⟩,⟨Z2157,Z5620,Z2157,Z2157⟩,⟨(R u126 Z2990 126),(R Z7145 u40 40),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z601,(R Z4293 u84 84),Z601,Z601⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5197 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2297 45),(R Z5998 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3341,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,(R (R (R Z7442 u16 16) u28 28) u80 80),(R u65 Z23 65)⟩,⟨Z724,Z4350,Z724,Z724⟩,⟨(R u29 Z1567 29),(R Z5227 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6210,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z172,Z3619,(R (R Z7636 u24 24) u28 28),Z172⟩,⟨(R u29 Z1044 29),(R Z4590 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),(R (R Z5366 u84 84) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),Z6579,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3830,(R Z7797 u40 40),Z334⟩,⟨Z1200,Z4816,Z1200,Z1200⟩,⟨Z1962,Z5516,Z1962,Z1962⟩,⟨(R Z2759 u62 62),Z6864,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z520,(R Z4094 u106 106),Z520,Z520⟩,⟨Z1394,(R Z4958 u103 103),Z1394,Z1394⟩,⟨Z2222,Z5675,Z2222,Z2222⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7247 u28 28) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5251 u106 106),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2395 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3660,(R Z7667 u24 24),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),(R Z4651 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1843 u40 40),Z5418,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2557 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z383,Z3868,Z383,Z383⟩,⟨(R u29 Z1267 29),Z4840,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2000 u40 40),Z5546,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u127 Z2828 127),(R (R Z6944 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z545,Z4209,Z545,Z545⟩,⟨Z1442,(R Z4983 u103 103),Z1442,Z1442⟩,⟨Z2244,(R Z5726 u103 103),Z2244,Z2244⟩,⟨(R u127 Z3242 127),Z7311,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R (R Z7481 u16 16) u80 80),Z88⟩,⟨Z928,Z4494,Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5280,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2467,Z6378,Z2467,Z2467⟩⟩,⟨⟨Z270,Z3716,(R Z7720 u28 28),Z270⟩,⟨Z1142,Z4745,Z1142,Z1142⟩,⟨Z1861,Z5445,Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R Z6795 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z429 u13 13),Z4004,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1335,Z4871,Z1335,Z1335⟩,⟨(R u45 Z2089 45),Z5598,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2933 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,Z4234,Z564,Z564⟩,⟨(R u29 Z1481 29),(R Z5022 u106 106),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u60 Z2262 60),(R Z5797 u106 106),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3318,(R (R Z7409 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R (R Z7521 u28 28) u64 64),(R u65 Z126 65)⟩,⟨Z979,Z4529,Z979,Z979⟩,⟨Z1757,(R Z5329 u84 84),Z1757,Z1757⟩,⟨(R u113 Z2507 113),(R (R Z6502 u28 28) u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z307,Z3762,Z7748,Z307⟩,⟨Z1177,(R (R Z4791 u84 84) u103 103),Z1177,Z1177⟩,⟨(R Z1920 u103 103),(R Z5474 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6839,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4056,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1359,Z4931,Z1359,Z1359⟩,⟨Z2162,(R Z5632 u106 106),Z2162,Z2162⟩,⟨(R u60 Z3003 60),(R Z7176 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z611,Z4318,Z611,Z611⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5202 u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2302 45),Z6018,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,(R (R Z7446 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4377,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5235,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6294 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z185,Z3637,(R Z7645 u24 24),Z185⟩,⟨(R u93 Z1070 93),Z4601,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R (R Z5374 u84 84) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2529 49),(R Z6606 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3847,(R (R Z7807 u40 40) u64 64),(R Z348 u103 103)⟩,⟨Z1241,Z4820,Z1241,Z1241⟩,⟨Z1971,(R Z5525 u106 106),Z1971,Z1971⟩,⟨(R u126 Z2777 126),Z6887,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z525,Z4100,Z525,Z525⟩,⟨Z1401,Z4966,Z1401,Z1401⟩,⟨Z2229,(R Z5688 u106 106),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7282 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4442 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,Z5259,Z1641,Z1641⟩,⟨(R u109 Z2412 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,Z3677,(R (R Z7672 u24 24) u64 64),Z244⟩,⟨Z1125,(R Z4656 u106 106),Z1125,Z1125⟩,⟨Z1849,Z5422,Z1849,Z1849⟩,⟨(R u49 Z2578 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z391,Z3974,Z391,Z391⟩,⟨(R u93 Z1287 93),Z4844,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,(R (R Z5559 u103 103) u106 106),Z2067,Z2067⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z6980 u24 24),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z550,Z4215,Z550,Z550⟩,⟨(R Z1462 u124 124),Z4993,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2248 60),Z5738,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 Z3246 127),(R Z7346 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R (R Z7486 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z932 u84 84),Z4516,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5292 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,(R Z6398 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z285,Z3722,(R Z7730 u28 28),Z285⟩,⟨Z1146,Z4771,Z1146,Z1146⟩,⟨Z1865,Z5449,Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R Z6807 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4014,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z4883 u106 106),Z1343,Z1343⟩,⟨(R Z2133 u106 106),Z5602,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,(R (R Z7078 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z574,(R Z4258 u84 84),Z574,Z574⟩,⟨(R u93 Z1486 93),(R Z5030 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2277,(R Z5823 u103 103),Z2277,Z2277⟩,⟨Z3323,(R (R Z7413 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,Z7550,(R u65 Z130 65)⟩,⟨(R Z984 u84 84),Z4534,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1762 u106 106),(R Z5341 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2511 113),Z6535,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3771,Z7754,Z314⟩,⟨Z1181,Z4799,Z1181,Z1181⟩,⟨Z1943,(R Z5482 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6843,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,⟨Z1376,(R Z4939 u84 84),Z1376,Z1376⟩,⟨Z2199,Z5654,Z2199,Z2199⟩,⟨(R u127 Z3037 127),(R (R Z7192 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z615,Z4324,Z615,Z615⟩,⟨(R u93 Z1527 93),Z5211,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2307 45),Z6078,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3385,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3399,(R (R (R Z7435 u16 16) u28 28) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4330,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5216,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z161,Z3594,(R (R Z7577 u24 24) u64 64),Z161⟩,⟨Z993,(R Z4558 u103 103),Z993,Z993⟩,⟨Z1788,(R Z5352 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2516 113),Z6547,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z319,Z3813,(R Z7771 u40 40),Z319⟩,⟨Z1190,(R Z4805 u103 103),Z1190,Z1190⟩,⟨Z1949,Z5509,Z1949,Z1949⟩,⟨(R Z2731 u125 125),(R Z6855 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4080,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1384 u28 28),(R Z4947 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2212,Z5663,Z2212,Z2212⟩,⟨Z3045,(R Z7203 u24 24),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),(R Z4390 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5240 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z192 u84 84),Z3645,(R (R Z7651 u24 24) u64 64),(R Z192 u84 84)⟩,⟨Z1091,(R (R Z4624 u103 103) u106 106),Z1091,Z1091⟩,⟨Z1828,(R Z5385 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z3856,Z353,Z353⟩,⟨(R (R Z1252 u84 84) u120 120),Z4829,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1976,(R Z5534 u103 103),Z1976,Z1976⟩,⟨Z2787,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z532,(R Z4190 u84 84),Z532,Z532⟩,⟨Z1407,(R Z4971 u103 103),Z1407,Z1407⟩,⟨Z2237,Z5711,Z2237,Z2237⟩,⟨(R u126 Z3199 126),(R (R Z7298 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z898,Z4469,Z898,Z898⟩,⟨Z1654,Z5268,Z1654,Z1654⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3686,(R (R Z7684 u24 24) u64 64),(R u14 Z258 14)⟩,⟨Z1133,Z4736,Z1133,Z1133⟩,⟨Z1854,Z5434,Z1854,Z1854⟩,⟨(R u49 Z2590 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3990,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1315,Z4853,Z1315,Z1315⟩,⟨(R Z2078 u103 103),Z5572,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z7015 u40 40) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z557,(R Z4222 u103 103),Z557,Z557⟩,⟨(R u29 Z1469 29),(R Z5004 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2254 60),(R Z5763 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,Z7494,(R u1 Z103 1)⟩,⟨Z945,(R Z4521 u103 103),Z945,Z945⟩,⟨Z1729,(R Z5315 u84 84),Z1729,Z1729⟩,⟨(R Z2486 u80 80),Z6422,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z295 u78 78),Z3738,Z7738,(R Z295 u78 78)⟩,⟨Z1167,(R Z4776 u103 103),Z1167,Z1167⟩,⟨Z1870,Z5458,Z1870,Z1870⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6821 u24 24) u40 40),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4024 u106 106),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1350,Z4923,Z1350,Z1350⟩,⟨Z2152,(R Z5617 u103 103),Z2152,Z2152⟩,⟨(R u60 Z2962 60),(R (R Z7117 u24 24) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z594,(R Z4275 u84 84),Z594,Z594⟩,⟨(R u93 Z1493 93),(R Z5193 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5986 u28 28),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3335,(R (R Z7419 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R (R Z7439 u16 16) u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4338 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),Z5224,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3616,(R (R Z7611 u40 40) u64 64),Z165⟩,⟨(R (R Z1014 u24 24) u28 28),Z4567,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1800,(R Z5363 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2521 113),(R Z6571 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z329,Z3826,(R Z7781 u64 64),Z329⟩,⟨Z1197,Z4813,Z1197,Z1197⟩,⟨Z1954,(R Z5513 u103 103),Z1954,Z1954⟩,⟨(R u56 Z2746 56),(R Z6861 u40 40),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z517,(R Z4090 u103 103),Z517,Z517⟩,⟨Z1389,Z4955,Z1389,Z1389⟩,⟨Z2218,(R Z5672 u103 103),Z2218,Z2218⟩,⟨(R u60 Z3060 60),(R Z7238 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R (R Z7459 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z776,Z4403,Z776,Z776⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5248,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2384 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R (R Z7660 u24 24) u40 40),(R u1 Z206 1)⟩,⟨(R Z1116 u24 24),(R Z4630 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1838,(R (R Z5397 u84 84) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2554 113),(R Z6699 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3863,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1260 29),Z4833,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1996,Z5542,Z1996,Z1996⟩,⟨(R u56 Z2794 56),(R (R Z6940 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z542,Z4198,Z542,Z542⟩,⟨Z1411,Z4979,Z1411,Z1411⟩,⟨Z2241,Z5719,Z2241,Z2241⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7304 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3508,(R (R Z7477 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z908,Z4475,Z908,Z908⟩,⟨(R Z1658 u80 80),(R Z5277 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6362,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z3710,(R Z7715 u28 28),(R u14 Z264 14)⟩,⟨Z1137,Z4742,Z1137,Z1137⟩,⟨Z1858,Z5438,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1329 u28 28),(R Z4868 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2082 u120 120),(R Z5590 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2921 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z561,(R Z4228 u106 106),Z561,Z561⟩,⟨(R u29 Z1474 29),(R Z5014 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2258 60),(R Z5790 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u127 Z3300 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R (R Z7511 u24 24) u64 64),(R u65 Z117 65)⟩,⟨Z958,(R Z4526 u106 106),Z958,Z958⟩,⟨Z1750,(R (R Z5320 u84 84) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2502 49),(R Z6458 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3759,(R Z7743 u40 40),(R Z299 u78 78)⟩,⟨(R Z1172 u24 24),(R Z4786 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z1885 45),Z5467,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6831 u28 28) u40 40),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z472 14),Z4031,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1356,Z4928,Z1356,Z1356⟩,⟨Z2158,(R (R Z5625 u103 103) u106 106),Z2158,Z2158⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7151 u40 40) u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z605,(R Z4294 u84 84),Z605,Z605⟩,⟨Z1500,(R Z5198 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R Z5999 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z741,Z4351,Z741,Z741⟩,⟨(R u93 Z1580 93),(R Z5228 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,(R (R Z6234 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z176,Z3620,(R (R Z7637 u24 24) u28 28),Z176⟩,⟨(R u29 Z1051 29),(R Z4592 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,(R Z5367 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6591,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3831,(R Z7798 u40 40),Z340⟩,⟨Z1229,Z4817,Z1229,Z1229⟩,⟨Z1963,Z5521,Z1963,Z1963⟩,⟨(R u126 Z2768 126),(R Z6868 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z521,(R Z4095 u106 106),Z521,Z521⟩,⟨Z1395,(R Z4959 u106 106),Z1395,Z1395⟩,⟨Z2223,(R (R Z5680 u103 103) u106 106),Z2223,Z2223⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7271 u40 40) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4427,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5252,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2397 45),(R (R Z6323 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,(R Z7668 u24 24),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),(R Z4652 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,Z5419,Z1845,Z1845⟩,⟨(R u113 Z2558 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,Z3875,Z385,Z385⟩,⟨Z1278,(R Z4841 u103 103),Z1278,Z1278⟩,⟨(R Z2001 u40 40),(R Z5552 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2831 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z546,Z4210,Z546,Z546⟩,⟨Z1445,Z4985,Z1445,Z1445⟩,⟨(R u60 Z2245 60),(R Z5727 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3243 127),Z7313,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z929,Z4495,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5285 u103 103) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2469,Z6383,Z2469,Z2469⟩⟩,⟨⟨Z276,Z3718,(R Z7721 u28 28),Z276⟩,⟨Z1143,Z4746,Z1143,Z1143⟩,⟨Z1862,(R Z5446 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6799,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4006,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R (R Z4876 u103 103) u106 106),Z1337,Z1337⟩,⟨(R u45 Z2095 45),Z5599,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2934 113),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z4235,Z565,Z565⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5023,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2264,Z5802,Z2264,Z2264⟩,⟨Z3319,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z7532,(R u65 Z127 65)⟩,⟨Z980,Z4531,Z980,Z980⟩,⟨(R Z1759 u106 106),(R Z5330 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2508 113),(R Z6510 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3763,Z7749,Z308⟩,⟨Z1178,(R (R Z4792 u84 84) u106 106),Z1178,Z1178⟩,⟨Z1924,Z5475,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R Z6840 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z479,(R Z4058 u84 84),Z479,Z479⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨Z2189,(R Z5633 u106 106),Z2189,Z2189⟩,⟨(R u60 Z3008 60),(R (R Z7189 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4320,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5203 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R Z6026 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,(R (R (R Z7427 u16 16) u24 24) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R (R Z7447 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4378,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5236,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3639,(R Z7646 u24 24),(R Z188 u84 84)⟩,⟨(R u93 Z1076 93),Z4603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R (R Z5375 u84 84) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6630,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3848,(R (R Z7814 u40 40) u64 64),(R Z349 u103 103)⟩,⟨(R Z1248 u84 84),Z4821,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1972,Z5526,Z1972,Z1972⟩,⟨(R u126 Z2778 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z528,Z4101,Z528,Z528⟩,⟨Z1402,Z4967,Z1402,Z1402⟩,⟨Z2231,Z5693,Z2231,Z2231⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7283,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z883,Z4449,Z883,Z883⟩,⟨Z1643,(R Z5260 u103 103),Z1643,Z1643⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6335 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z247,Z3679,(R Z7673 u24 24),Z247⟩,⟨Z1127,Z4674,Z1127,Z1127⟩,⟨Z1850,(R Z5424 u106 106),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,Z3976,Z392,Z392⟩,⟨(R u93 Z1292 93),Z4849,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2069,(R Z5560 u103 103),Z2069,Z2069⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z6981 u24 24) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z551,Z4216,Z551,Z551⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z4995 u106 106),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2249,(R Z5753 u103 103),Z2249,Z2249⟩,⟨(R u127 Z3255 127),(R (R Z7376 u40 40) u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨(R Z933 u84 84),Z4517,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5293 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,(R Z6399 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z286,Z3724,(R Z7733 u40 40),Z286⟩,⟨Z1147,Z4772,Z1147,Z1147⟩,⟨Z1866,Z5454,Z1866,Z1866⟩,⟨Z2626,Z6811,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z4015,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R Z4884 u106 106),Z1344,Z1344⟩,⟨Z2144,Z5603,Z2144,Z2144⟩,⟨(R u60 Z2949 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z580,(R Z4260 u84 84),Z580,Z580⟩,⟨(R u93 Z1487 93),(R Z5031 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2286,(R Z5838 u106 106),Z2286,Z2286⟩,⟨Z3325,(R (R Z7414 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3579,(R Z7556 u64 64),Z141⟩,⟨(R Z985 u84 84),Z4535,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1763 u106 106),(R Z5342 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2512 113),(R Z6538 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3773,(R Z7758 u64 64),Z315⟩,⟨Z1182,Z4800,Z1182,Z1182⟩,⟨(R Z1945 u40 40),(R Z5483 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2714 113),(R Z6847 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4070,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1380,(R Z4941 u84 84),Z1380,Z1380⟩,⟨Z2204,(R Z5655 u103 103),Z2204,Z2204⟩,⟨(R u127 Z3038 127),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4325,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),Z5212,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3392,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3403,(R (R (R (R Z7436 u16 16) u28 28) u40 40) u80 80),(R u1 Z16 1)⟩,⟨(R u14 Z688 14),Z4331,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6154,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z162,Z3613,(R Z7582 u28 28),Z162⟩,⟨Z999,(R Z4560 u103 103),Z999,Z999⟩,⟨Z1789,(R Z5353 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6559,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z320,Z3817,(R (R Z7775 u40 40) u64 64),Z320⟩,⟨Z1193,(R Z4806 u106 106),Z1193,Z1193⟩,⟨(R Z1950 u40 40),Z5510,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2734,(R Z6856 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4083,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1385 u28 28),Z4952,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2213,(R Z5664 u103 103),Z2213,Z2213⟩,⟨(R Z3049 u124 124),Z7211,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R (R Z7454 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),(R Z4392 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5241,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z6307 u16 16) u28 28) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z193 u84 84),Z3647,(R Z7653 u24 24),(R Z193 u84 84)⟩,⟨Z1095,(R Z4627 u103 103),Z1095,Z1095⟩,⟨Z1832,(R (R (R Z5390 u84 84) u103 103) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6659,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3859,Z354,Z354⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4830 u103 103),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1989,(R Z5535 u106 106),Z1989,Z1989⟩,⟨(R u56 Z2790 56),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z534,Z4194,Z534,Z534⟩,⟨Z1408,(R Z4972 u106 106),Z1408,Z1408⟩,⟨Z2238,Z5712,Z2238,Z2238⟩,⟨(R u126 Z3202 126),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R (R Z7474 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z901,Z4470,Z901,Z901⟩,⟨(R Z1655 u80 80),(R Z5269 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z6347 u16 16) u64 64) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u14 Z261 14),Z3688,(R (R Z7687 u24 24) u64 64),(R u14 Z261 14)⟩,⟨Z1134,Z4737,Z1134,Z1134⟩,⟨Z1855,(R Z5435 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2591 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3991,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1316,Z4854,Z1316,Z1316⟩,⟨(R (R Z2079 u103 103) u120 120),Z5587,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u49 Z2895 49),(R Z7021 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,(R Z4223 u103 103),Z558,Z558⟩,⟨(R u29 Z1470 29),(R Z5005 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2255,(R Z5769 u106 106),Z2255,Z2255⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7401 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R Z7500 u64 64),(R u1 Z104 1)⟩,⟨Z953,(R Z4522 u103 103),Z953,Z953⟩,⟨Z1730,(R Z5316 u84 84),Z1730,Z1730⟩,⟨(R Z2487 u80 80),Z6426,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z296,Z3741,(R Z7740 u64 64),Z296⟩,⟨(R Z1169 u24 24),(R Z4777 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6822 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4026,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1353,Z4924,Z1353,Z1353⟩,⟨Z2154,(R Z5618 u106 106),Z2154,Z2154⟩,⟨(R Z2971 u62 62),(R Z7118 u28 28),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z599,(R (R Z4284 u84 84) u103 103),Z599,Z599⟩,⟨(R u93 Z1494 93),(R Z5195 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u124 124),Z5990,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,(R (R Z7420 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R (R Z7440 u16 16) u28 28) u80 80),(R u65 Z21 65)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4344 u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z5225,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),(R Z6186 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3617,Z7612,Z166⟩,⟨(R (R Z1015 u24 24) u28 28),Z4568,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1812 u103 103),(R Z5364 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,Z6575,Z2522,Z2522⟩⟩,⟨⟨Z331,Z3827,Z7782,Z331⟩,⟨Z1198,Z4814,Z1198,Z1198⟩,⟨Z1960,(R Z5514 u106 106),Z1960,Z1960⟩,⟨(R u56 Z2747 56),(R (R Z6862 u40 40) u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z518,(R Z4091 u103 103),Z518,Z518⟩,⟨Z1390,Z4956,Z1390,Z1390⟩,⟨Z2219,(R Z5673 u106 106),Z2219,Z2219⟩,⟨(R u60 Z3066 60),(R (R Z7240 u28 28) u40 40),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4404,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5249,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2386 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R (R Z7665 u24 24) u40 40),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),(R Z4631 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1839 u40 40),(R (R Z5398 u84 84) u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2555 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z380,Z3864,Z380,Z380⟩,⟨(R u29 Z1261 29),Z4838,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1998 u40 40),(R Z5543 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2797 56),(R (R Z6941 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z543,Z4203,Z543,Z543⟩,⟨Z1412,Z4980,Z1412,Z1412⟩,⟨Z2242,Z5720,Z2242,Z2242⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z926,(R Z4483 u103 103),Z926,Z926⟩,⟨Z1659,(R Z5278 u106 106),Z1659,Z1659⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6366,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z3713,(R Z7716 u28 28),(R u14 Z265 14)⟩,⟨Z1139,(R Z4743 u103 103),Z1139,Z1139⟩,⟨Z1859,Z5443,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4000,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1330 u28 28),(R Z4869 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2083,(R Z5591 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z562,Z4232,Z562,Z562⟩,⟨(R u29 Z1476 29),Z5016,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2259 60),(R Z5791 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u126 Z3306 126),(R (R Z7407 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,(R Z7516 u28 28),(R u65 Z118 65)⟩,⟨Z959,(R Z4527 u106 106),Z959,Z959⟩,⟨Z1751,(R Z5322 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2505 49),(R Z6466 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3760,(R Z7745 u40 40),Z300⟩,⟨(R Z1173 u24 24),(R Z4788 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1905 109),Z5468,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6833 u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z476 14),Z4032,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1357,(R Z4929 u103 103),Z1357,Z1357⟩,⟨Z2159,(R Z5626 u103 103),Z2159,Z2159⟩,⟨Z2999,(R Z7169 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z606,(R Z4295 u84 84),Z606,Z606⟩,⟨(R u29 Z1501 29),(R Z5199 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6002,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R (R Z7444 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4352,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6238,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3632,(R (R Z7641 u24 24) u28 28),Z178⟩,⟨(R u29 Z1056 29),(R Z4593 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),(R Z5368 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),(R Z6599 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3835,(R (R Z7802 u40 40) u64 64),Z343⟩,⟨Z1230,(R Z4818 u103 103),Z1230,Z1230⟩,⟨Z1966,Z5522,Z1966,Z1966⟩,⟨(R u126 Z2769 126),Z6869,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z522,(R Z4096 u106 106),Z522,Z522⟩,⟨Z1396,Z4960,Z1396,Z1396⟩,⟨Z2224,(R Z5681 u103 103),Z2224,Z2224⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7272,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4431,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,Z5253,Z1637,Z1637⟩,⟨(R u109 Z2409 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R Z7669 u24 24),(R u65 Z233 65)⟩,⟨Z1122,(R Z4653 u106 106),Z1122,Z1122⟩,⟨Z1846,Z5420,Z1846,Z1846⟩,⟨Z2574,(R (R Z6779 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨(R u93 Z1281 93),(R Z4842 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2002 u40 40),Z5553,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6948 u28 28),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z547,Z4211,Z547,Z547⟩,⟨Z1451,Z4986,Z1451,Z1451⟩,⟨Z2246,(R Z5732 u106 106),Z2246,Z2246⟩,⟨(R u127 Z3244 127),Z7318,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,(R (R Z7484 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z930 u84 84),Z4496,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,Z6386,Z2472,Z2472⟩⟩,⟨⟨Z277,Z3719,(R (R Z7722 u28 28) u64 64),Z277⟩,⟨Z1144,(R Z4768 u84 84),Z1144,Z1144⟩,⟨Z1863,(R Z5447 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R Z6805 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z4877 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R Z5600 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z567,Z4236,Z567,Z567⟩,⟨(R u93 Z1484 93),Z5024,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,(R (R Z5817 u103 103) u106 106),Z2273,Z2273⟩,⟨Z3320,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,Z7537,(R u65 Z128 65)⟩,⟨Z981,Z4532,Z981,Z981⟩,⟨(R Z1760 u106 106),(R (R Z5333 u84 84) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2509 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3764,Z7750,Z309⟩,⟨Z1179,(R Z4793 u84 84),Z1179,Z1179⟩,⟨Z1930,Z5476,Z1930,Z1930⟩,⟨Z2705,Z6841,Z2705,Z2705⟩⟩,⟨⟨Z483,Z4062,Z483,Z483⟩,⟨Z1374,(R Z4937 u84 84),Z1374,Z1374⟩,⟨Z2197,Z5638,Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4322,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5209,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2304 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3372,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,(R (R Z7449 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z750 u13 13),Z4379,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1591 93),Z5237,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6299 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z189,Z3641,(R Z7647 u24 24),Z189⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5376 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6635,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3850,Z7818,(R Z350 u103 103)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4826,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1973,Z5527,Z1973,Z1973⟩,⟨Z2779,(R Z6906 u28 28),Z2779,Z2779⟩⟩,⟨⟨Z529,Z4102,Z529,Z529⟩,⟨Z1403,Z4968,Z1403,Z1403⟩,⟨Z2232,Z5708,Z2232,Z2232⟩,⟨(R u126 Z3195 126),(R (R Z7294 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R (R Z7468 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z894,Z4450,Z894,Z894⟩,⟨Z1647,(R Z5261 u106 106),Z1647,Z1647⟩,⟨(R u109 Z2421 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3680,(R Z7674 u24 24),(R u14 Z249 14)⟩,⟨Z1128,Z4675,Z1128,Z1128⟩,⟨Z1851,Z5426,Z1851,Z1851⟩,⟨(R u49 Z2587 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z395,Z3982,Z395,Z395⟩,⟨(R u93 Z1293 93),Z4850,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,(R Z5561 u103 103),Z2071,Z2071⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R Z7000 u64 64),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨Z554,Z4218,Z554,Z554⟩,⟨(R (R Z1464 u84 84) u124 124),Z4997,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),(R Z5754 u106 106),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7382 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z934,Z4518,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5298,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),Z6410,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z289,Z3729,Z7734,Z289⟩,⟨Z1148,Z4773,Z1148,Z1148⟩,⟨Z1867,Z5455,Z1867,Z1867⟩,⟨Z2628,(R Z6817 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z455,Z4016,Z455,Z455⟩,⟨Z1347,Z4889,Z1347,Z1347⟩,⟨Z2145,Z5608,Z2145,Z2145⟩,⟨(R u60 Z2950 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4262 u84 84),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u93 Z1489 93),(R Z5036 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5970 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3327,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3589,(R (R Z7567 u24 24) u28 28),Z158⟩,⟨(R Z986 u84 84),Z4536,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R Z5343 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6542,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z316,Z3774,(R Z7767 u64 64),Z316⟩,⟨Z1184,Z4801,Z1184,Z1184⟩,⟨(R Z1946 u40 40),(R Z5488 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6848 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4071,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1381 u28 28),(R Z4942 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2209,(R Z5656 u106 106),Z2209,Z2209⟩,⟨(R u127 Z3042 127),(R (R Z7195 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4326,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5213,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2313 109),(R (R Z6111 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R (R Z7437 u16 16) u28 28) u80 80),(R u1 Z18 1)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4335,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5222,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z163,Z3614,(R Z7584 u28 28),Z163⟩,⟨Z1005,(R Z4563 u106 106),Z1005,Z1005⟩,⟨Z1791,(R (R Z5356 u84 84) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z6563,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z323,Z3821,Z7776,Z323⟩,⟨Z1195,Z4807,Z1195,Z1195⟩,⟨Z1951,Z5511,Z1951,Z1951⟩,⟨(R u56 Z2737 56),(R Z6857 u40 40),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,⟨Z1386,Z4953,Z1386,Z1386⟩,⟨Z2214,(R Z5665 u106 106),Z2214,Z2214⟩,⟨(R u60 Z3054 60),(R Z7216 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R (R Z7455 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z4401,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨Z2382,(R (R Z6310 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z194,Z3649,(R Z7658 u24 24),Z194⟩,⟨Z1101,(R Z4628 u103 103),Z1101,Z1101⟩,⟨Z1833,(R (R Z5391 u84 84) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6666,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3860,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1254,(R Z4831 u106 106),Z1254,Z1254⟩,⟨Z1990,Z5536,Z1990,Z1990⟩,⟨(R u56 Z2791 56),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z536,Z4195,Z536,Z536⟩,⟨Z1409,Z4973,Z1409,Z1409⟩,⟨Z2239,(R Z5717 u103 103),Z2239,Z2239⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7300 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R (R Z7475 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z906,Z4471,Z906,Z906⟩,⟨(R Z1656 u80 80),(R Z5270 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6350,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z3707,(R (R Z7706 u28 28) u40 40),(R u14 Z262 14)⟩,⟨Z1135,Z4738,Z1135,Z1135⟩,⟨Z1856,(R Z5436 u106 106),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3992,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,(R Z4861 u106 106),Z1327,Z1327⟩,⟨(R (R Z2080 u103 103) u120 120),Z5588,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u49 Z2902 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,(R Z4224 u103 103),Z559,Z559⟩,⟨(R u29 Z1472 29),Z5006,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2256 60),Z5774,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R Z7506 u24 24),(R u65 Z115 65)⟩,⟨Z954,(R Z4523 u103 103),Z954,Z954⟩,⟨Z1735,(R Z5317 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2495 49),Z6427,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3756,(R Z7741 u40 40),(R Z297 u78 78)⟩,⟨(R Z1170 u24 24),Z4778,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5465 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2648 60),(R Z6823 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4028,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1354,Z4925,Z1354,Z1354⟩,⟨Z2156,Z5619,Z2156,Z2156⟩,⟨(R u126 Z2979 126),(R Z7125 u28 28),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z600,(R (R Z4286 u84 84) u106 106),Z600,Z600⟩,⟨(R u93 Z1496 93),(R Z5196 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5994,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3339,(R (R Z7421 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R (R Z7441 u16 16) u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4349,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1565 29),Z5226,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),(R Z6190 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z167,Z3618,(R Z7622 u64 64),Z167⟩,⟨Z1042,Z4572,Z1042,Z1042⟩,⟨(R Z1813 u103 103),(R (R Z5365 u84 84) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3829,(R Z7786 u64 64),Z332⟩,⟨Z1199,Z4815,Z1199,Z1199⟩,⟨Z1961,Z5515,Z1961,Z1961⟩,⟨(R u56 Z2750 56),Z6863,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z519,(R Z4092 u103 103),Z519,Z519⟩,⟨Z1391,Z4957,Z1391,Z1391⟩,⟨Z2220,Z5674,Z2220,Z2220⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7243 u28 28),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R (R (R Z7461 u16 16) u40 40) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4425,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5250 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2393 45),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),(R Z4632 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1840 u40 40),(R Z5403 u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2556 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z382,Z3866,Z382,Z382⟩,⟨(R u29 Z1266 29),Z4839,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1999 u40 40),Z5545,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2813 u63 63),(R (R Z6942 u16 16) u80 80),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z544,Z4208,Z544,Z544⟩,⟨Z1440,Z4982,Z1440,Z1440⟩,⟨Z2243,(R (R Z5725 u103 103) u106 106),Z2243,Z2243⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3527,(R (R Z7479 u16 16) u80 80),Z87⟩,⟨Z927,Z4492,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5279,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2466,Z6374,Z2466,Z2466⟩⟩,⟨⟨(R u14 Z267 14),Z3715,(R Z7719 u28 28),(R u14 Z267 14)⟩,⟨Z1140,(R Z4744 u106 106),Z1140,Z1140⟩,⟨Z1860,Z5444,Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R Z6794 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1333 u28 28),Z4870,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z563,Z4233,Z563,Z563⟩,⟨(R u29 Z1477 29),(R Z5021 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2261 60),(R Z5796 u106 106),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3317,(R (R Z7408 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R Z7519 u28 28),(R u65 Z125 65)⟩,⟨Z960,(R Z4528 u106 106),Z960,Z960⟩,⟨Z1754,(R Z5327 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z6487 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z302,Z3761,(R (R Z7747 u40 40) u64 64),Z302⟩,⟨Z1175,(R Z4789 u84 84),Z1175,Z1175⟩,⟨(R u109 Z1906 109),(R Z5473 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6838 u28 28) u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4054,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1358,(R Z4930 u106 106),Z1358,Z1358⟩,⟨Z2161,(R Z5627 u103 103),Z2161,Z2161⟩,⟨(R u60 Z3002 60),(R (R Z7173 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z607,(R Z4296 u84 84),Z607,Z607⟩,⟨(R u29 Z1502 29),(R (R Z5201 u84 84) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z6006,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3355,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R (R (R Z7445 u16 16) u40 40) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4370,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z5230,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),Z6270,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3633,(R Z7643 u24 24),Z182⟩,⟨(R u29 Z1057 29),(R Z4596 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,(R Z5373 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R Z6603 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z347,Z3840,(R Z7803 u40 40),Z347⟩,⟨Z1235,(R Z4819 u106 106),Z1235,Z1235⟩,⟨Z1969,(R Z5524 u103 103),Z1969,Z1969⟩,⟨Z2770,(R Z6873 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z524,Z4099,Z524,Z524⟩,⟨Z1400,Z4961,Z1400,Z1400⟩,⟨Z2225,(R Z5682 u103 103),Z2225,Z2225⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7277 u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4438 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z5258,Z1639,Z1639⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6330 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R Z7671 u24 24),(R u65 Z239 65)⟩,⟨Z1124,(R Z4655 u106 106),Z1124,Z1124⟩,⟨Z1848,Z5421,Z1848,Z1848⟩,⟨(R u49 Z2576 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z389,Z3954,Z389,Z389⟩,⟨(R u93 Z1286 93),Z4843,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2003,Z5554,Z2003,Z2003⟩,⟨(R u56 Z2841 56),(R Z6976 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z548,Z4212,Z548,Z548⟩,⟨(R (R Z1461 u84 84) u124 124),Z4991,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2247,(R Z5733 u106 106),Z2247,Z2247⟩,⟨(R u127 Z3245 127),(R (R Z7345 u28 28) u40 40),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3534,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z931 u84 84),Z4515,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,Z6387,Z2473,Z2473⟩⟩,⟨⟨Z283,Z3721,(R (R Z7726 u28 28) u64 64),Z283⟩,⟨Z1145,Z4769,Z1145,Z1145⟩,⟨Z1864,Z5448,Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z6806 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R Z4878 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R Z5601 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),(R (R Z7076 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z569,(R Z4254 u84 84),Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R Z5029 u103 103) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,(R (R Z5818 u103 103) u106 106),Z2275,Z2275⟩,⟨Z3321,(R (R (R Z7412 u16 16) u28 28) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7546,(R u65 Z129 65)⟩,⟨(R Z983 u84 84),Z4533,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,(R Z5335 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2510 113),Z6534,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z310,Z3765,(R Z7753 u64 64),Z310⟩,⟨Z1180,(R Z4794 u84 84),Z1180,Z1180⟩,⟨Z1931,(R (R Z5481 u103 103) u106 106),Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z6842,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,Z4064,Z488,Z488⟩,⟨Z1375,(R Z4938 u84 84),Z1375,Z1375⟩,⟨Z2198,Z5653,Z2198,Z2198⟩,⟨(R Z3025 u63 63),(R (R (R Z7191 u16 16) u28 28) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z614 u80 80),Z4323,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5210,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2306 45),(R Z6054 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R (R Z7451 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z767,Z4380,Z767,Z767⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5238,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3642,(R Z7648 u24 24),(R Z190 u84 84)⟩,⟨(R u93 Z1082 93),(R (R Z4621 u103 103) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R Z5377 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6643,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3854,(R Z7822 u64 64),(R Z351 u103 103)⟩,⟨(R (R Z1250 u84 84) u120 120),Z4827,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1974,Z5532,Z1974,Z1974⟩,⟨(R u126 Z2780 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z530,Z4103,Z530,Z530⟩,⟨Z1404,Z4969,Z1404,Z1404⟩,⟨Z2235,(R Z5709 u103 103),Z2235,Z2235⟩,⟨(R u126 Z3196 126),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R (R Z7469 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z895,Z4451,Z895,Z895⟩,⟨Z1650,Z5262,Z1650,Z1650⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6342 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u14 Z255 14),Z3683,(R (R Z7677 u24 24) u64 64),(R u14 Z255 14)⟩,⟨Z1131,Z4676,Z1131,Z1131⟩,⟨Z1852,Z5432,Z1852,Z1852⟩,⟨(R u49 Z2588 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z398,Z3983,Z398,Z398⟩,⟨Z1304,(R Z4851 u103 103),Z1304,Z1304⟩,⟨Z2074,(R Z5566 u106 106),Z2074,Z2074⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7008 u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z555,Z4219,Z555,Z555⟩,⟨(R (R Z1465 u84 84) u124 124),Z5002,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),Z5756,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7398 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R Z7489 u24 24),(R u1 Z101 1)⟩,⟨Z936,Z4519,Z936,Z936⟩,⟨Z1712,(R Z5313 u84 84),Z1712,Z1712⟩,⟨(R Z2484 u80 80),Z6414,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z292,Z3733,Z7735,Z292⟩,⟨Z1160,Z4774,Z1160,Z1160⟩,⟨Z1868,(R Z5456 u103 103),Z1868,Z1868⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6818 u24 24) u28 28),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z459,(R Z4019 u103 103),Z459,Z459⟩,⟨Z1348,(R Z4921 u84 84),Z1348,Z1348⟩,⟨Z2150,(R Z5609 u103 103),Z2150,Z2150⟩,⟨(R u60 Z2960 60),(R Z7108 u24 24),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4270 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u93 Z1490 93),(R Z5037 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2290 u106 106),Z5974,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3328,(R (R Z7416 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3591,(R (R Z7570 u24 24) u40 40),Z159⟩,⟨Z988,Z4555,Z988,Z988⟩,⟨Z1770,(R (R Z5345 u84 84) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6543,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z317,Z3801,(R Z7769 u40 40),Z317⟩,⟨Z1186,Z4802,Z1186,Z1186⟩,⟨(R Z1947 u40 40),(R Z5489 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2720 113),Z6849,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4075,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R Z1382 u28 28),(R Z4943 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2210,Z5657,Z2210,Z2210⟩,⟨(R u127 Z3043 127),(R (R Z7196 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4327,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5214 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37068 ok37068)
