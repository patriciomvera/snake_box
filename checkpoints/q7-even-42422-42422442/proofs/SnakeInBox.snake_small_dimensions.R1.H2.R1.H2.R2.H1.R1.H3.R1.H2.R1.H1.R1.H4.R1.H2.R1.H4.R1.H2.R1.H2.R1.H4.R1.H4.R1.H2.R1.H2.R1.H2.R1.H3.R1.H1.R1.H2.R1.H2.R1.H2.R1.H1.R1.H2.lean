import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 10330573028832560971784) (lf 123154966773776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11584834534455200006170) (lf 1130531058946473992) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1558297153620230170) (lf 82473304375316) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 10268778631) (lf 3490145) (lf 10268778631) (lf 10268778631)) (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 13959913552) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 13959299128) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060943) (lf 8265060166213724373022) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663115) (lf 118757658394680) (lf 1663115) (lf 1663115)) (node (lf 130307430383788) (lf 9445777891021384646692) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 86321931657349) (lf 14227767363) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 7822338320538517733428) (lf 16308953267) (lf 16308953267)) (node (lf 12544182333624451366932) (lf 6493992579054663139336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17248887001))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 10478020865789331144716) (lf 7084324427007554584600) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 792718755963994124) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 91269531746326) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825508361) (lf 7084369465202851627036) (lf 3825508361) (lf 3825508361)) (node (lf 15369543813) (lf 792723704772952100) (lf 15369543813) (lf 15369543813)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 864785690951942188) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 98967589650476) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 1071964473856475204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8657936489) (lf 1098969576328593446) (lf 8657936489) (lf 8657936489))) (node (node (lf 1237015) (lf 7895891089861657165840) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 112162400469046) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 9445480638052814864392) (lf 48934106488855) (lf 48934106488855)) (lf 1056833))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 999886538786652302) (lf 7084369463003828371480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 85221681070094) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 91270471270436) (lf 15101321375) (lf 15101321375))) (node (node (lf 86321394720901) (lf 954870333050617872) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 14027382981) (lf 1130512369261789222) (lf 14027382981) (lf 14027382981)) (node (lf 7449927751) (lf 140753058660456) (lf 7449927751) (lf 7449927751))) (node (node (lf 114910844559497) (lf 864790095440904244) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288719377) (lf 117659287601196) (lf 3288719377) (lf 3288719377)) (node (lf 1071978771065127054) (lf 1044953871208480856) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577880243) (lf 1107982273275691056) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 7084261372214724771856) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 123158187999296) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 78074720927756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 123155503644696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 10403102742) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 118758396592166) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171471) (lf 954852741401444376) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 7527082316872943042590) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564335753) (lf 1130517867491098672) (lf 14564335753) (lf 14564335753)) (node (lf 1908965) (lf 792723698129174564) (lf 1908965) (lf 1908965))) (node (node (lf 29139004465171) (lf 963875879145439267) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524526737) (lf 105564793733166) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206673) (lf 5460866824533992112136) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 1062977062656868408) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 95667175669776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 1130493675550572552) (lf 3825655861) (lf 3825655861)) (node (lf 1777879) (lf 6494001588452941152268) (lf 1777879) (lf 1777879)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 7084252369413516525592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 1098963530357309448) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 9932570644) (lf 2056413) (lf 2056413))) (node (node (lf 10268844169) (lf 3285391) (lf 10268844169) (lf 10268844169)) (node (lf 3825524773) (lf 6715398554930970476572) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 15570526312) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 15972810808) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 10671480967) (lf 10671480967)) (node (lf 91277957880799342247591950) (lf 117658348077086) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551710733) (lf 138004547862584) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 792724797640802342) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 7896161325630509187124) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 8560027915313891016712) (lf 134704738771141) (lf 134704738771141)) (lf 140753999036632))) (node (node (node (lf 1089541) (lf 3473723) (lf 1089541) (lf 1089541)) (node (lf 103914386137229) (lf 8264916047727113371672) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 1130512367516958732) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 118757322850326) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957888517) (lf 3408255) (lf 24740957888517) (lf 24740957888517)) (node (lf 7046897713) (lf 8264961085922410414108) (lf 7046897713) (lf 7046897713)) (node (lf 1630279) (lf 1044925283906158628) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 129756331606096) (lf 15906709733) (lf 15906709733))) (node (node (lf 82209907429028706310520840) (lf 11543085091) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7010555477762724118670) (lf 8264961094718503436332) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415751) (lf 1044943975603830854) (lf 14027415751) (lf 14027415751)) (node (lf 7315529777) (lf 8707836071577133973542) (lf 7315529777) (lf 7315529777))) (node (node (lf 47832447000599) (lf 6420169578360718196752) (lf 47832447000599) (lf 47832447000599)) (node (lf 846776247694688404) (lf 8265105215404137693238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103366625961301253300994070) (lf 9445525674049088651272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248813248))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 100065759117336) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 1130533258372415502) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 108862657576996) (lf 1843297) (lf 1843297))) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416781) (lf 7084324430306089467934) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638077639) (lf 1130531060959739942) (lf 15638077639) (lf 15638077639)) (node (lf 16040927463) (lf 140753461313646) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256140) (lf 12080930868) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3288719377) (lf 8264952088618760306734) (lf 3288719377) (lf 3288719377)) (node (lf 53331750395921) (lf 1130534362850115672) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724904574675183108148) (lf 8560226095687728234544) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488019) (lf 6420241635954756255760) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 123158993305676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 90169349013516) (lf 48934106603545) (lf 48934106603545)) (lf 3195149))) (node (node (node (lf 10134610055) (lf 3277145) (lf 10134610055) (lf 10134610055)) (node (lf 810742502000967812) (lf 6715326497336932417564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806492703664705601584) (lf 1130534358420930582) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1153045214564942040) (lf 135251071254566) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 25840603750411) (lf 963877532842246168) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 98966650126366) (lf 130304812884133) (lf 130304812884133)) (node (lf 972891882010476680) (lf 1062946279485440048) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906726059) (lf 882795691481956388) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 12885450816) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961004) (lf 112161863598126) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309199059) (lf 82472499068936) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 9445795923012080205892) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 7527091316375616405520) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655833) (lf 1130500272620437512) (lf 3825655833) (lf 3825655833)) (node (lf 15101272277) (lf 9445777877827245113356) (lf 15101272277) (lf 15101272277)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 118757524668552) (lf 6715326495137909162008) (lf 118757524668552) (lf 118757524668552)) (node (lf 1564827) (lf 1153006725885853704) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 134150351650836) (lf 2056415) (lf 2056415))) (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 3288653833) (lf 7895990175650529263644) (lf 3288653833) (lf 3288653833)) (node (lf 55531042086981) (lf 15973179502) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 114362363281476) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 10940039198) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 7527055302971760164908) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 140754333728824) (lf 59928551661581) (lf 59928551661581)) (node (lf 8657952877) (lf 9002803832771928522790) (lf 8657952877) (lf 8657952877))) (node (node (lf 117110136348821) (lf 15033172035) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987412517) (lf 117659824472116) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 9445471630853560107016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8658018415))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873420) (lf 7527055291976643887128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 1130531059214909452) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 135249997512726) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 7896071240443822080028) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 1071946881670430756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 127557845188696) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 864786790262095907) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715618958) (lf 7896071249239915102252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040681671) (lf 1130534361642156102) (lf 16040681671) (lf 16040681671)) (node (lf 13577380159482921353264) (lf 882802288551723056) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 47832447049751) (lf 7526974222785304559632) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7896125303430559924288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1062924286098341896) (lf 122610110881991) (lf 122610110881991)) (lf 3260675))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 8265006119719660945432) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 1130494775867523092) (lf 516127) (lf 516127)) (node (lf 1585320401457315920) (lf 129753378816036) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552835717) (lf 711652308504789016) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 94568603549726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15637995657) (lf 1130534359494672422) (lf 15637995657) (lf 15637995657)) (node (lf 16577847527) (lf 6494001601647080685604) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 864791188510081078) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 7822239238048180518958) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206733) (lf 1071984265065775208) (lf 15101206733) (lf 15101206733)) (node (lf 16443547861) (lf 9076770958549554233392) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171532423) (lf 7527046280379342618640) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 698134917183275016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054346977304) (lf 107761535320076) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3375377))) (node (node (node (lf 13355901063) (lf 3440987) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 7895918118056491204636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 11812429872) (lf 141300197728433) (lf 141300197728433)) (node (lf 942181) (lf 118759067680816) (lf 942181) (lf 942181))) (node (node (lf 96216999387275) (lf 10201096216) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 100066161770526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874766004360) (lf 1130537658700693552) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7315497005) (lf 1071946878650089508) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122309) (lf 963882483530252364) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995944592) (lf 123156980039726) (lf 105564995944592) (lf 105564995944592)) (node (lf 16309182611) (lf 9127264264) (lf 16309182611) (lf 16309182611)) (node (lf 17249001717) (lf 8707836094666878156880) (lf 17249001717) (lf 17249001717))) (node (node (lf 31337759285257) (lf 7527136352371890192400) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 1130511267736879112) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 96766553096206) (lf 14564368537) (lf 14564368537)) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 1335431) (lf 1335431)) (node (lf 1302683) (lf 8264852997332330070040) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 10403020812) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 9076536755975767752724) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3309943) (lf 13624270987) (lf 13624270987)) (node (lf 7046750217) (lf 7084360458003596869660) (lf 7046750217) (lf 7046750217)) (node (lf 11953940565910645915652) (lf 17181139072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 135253084520516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854089) (lf 878297596391964716) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403519221927) (lf 7084360466799689891884) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 1044942876092203076) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944113) (lf 972868784883171366) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822230220957885309074) (lf 6420151563962208682000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64324987297813) (lf 7896071254737473241142) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 7969741112153366380552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1720445433782452286))) (node (node (node (lf 9463472261) (lf 3506497) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 7822230218754297856024) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 1130534357749841932) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 7305703369191469744150) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 819734301515366416) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772000427) (lf 8265060165114212745244) (lf 15772000427) (lf 15772000427)) (node (lf 1630343) (lf 1130500274633703462) (lf 1630343) (lf 1630343)) (node (lf 16443547813) (lf 140751984918616) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 11677491246) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416622125) (lf 8265060173910305767468) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065159878) (lf 1062963871671484496) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577896691) (lf 1044931877552980016) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 6346391609265000529936) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 8265096213702441074752) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 8560262102494514708488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1044920335634071572) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 140748495257636) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046280383705464964) (lf 819744752580083736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 8264925058224903012382) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143173) (lf 882802294390292528) (lf 15638143173) (lf 15638143173)) (node (lf 16577781927) (lf 8560036937906308562980) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 532529) (lf 7527136368864564609070) (lf 532529) (lf 532529)) (node (lf 15101206673) (lf 1130537662727225452) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 9445795912016963928112) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 7084333429808762830864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107986125593821334) (lf 698140414741495816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 135249326424076) (lf 119311441764505) (lf 119311441764505)) (lf 3522833))) (node (node (node (lf 1677860873) (lf 3375457) (lf 1677860873) (lf 1677860873)) (node (lf 100617059360903) (lf 6641602571436743295004) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 13154607172) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942147) (lf 135251742343216) (lf 942147) (lf 942147))) (node (node (lf 9731956871) (lf 864776894657355804) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488437388) (lf 8265006123018195828766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 138001863180344) (lf 1679563) (lf 1679563)) (node (lf 130307833233580) (lf 8560262117887677497380) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108257235091) (lf 963886874261880899) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 7822284277342989189172) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 129751499767816) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577798361) (lf 8781713142954398154832) (lf 16577798361) (lf 16577798361))) (node (node (lf 10330428896601853558792) (lf 8265060158517142978576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516147) (lf 1130517864806744072) (lf 516147) (lf 516147)) (node (lf 1777817) (lf 6493992582353198022670) (lf 1777817) (lf 1777817)) (lf 3473695))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 84122774184073) (lf 5829873772398985314328) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 1062934733338279944) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 90169885884436) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 7895981168451274506268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 16846028880) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 14496235576) (lf 1876163) (lf 1876163))) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 138003205521464) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 9003074047650059616292) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 14228676692) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 7896125296833490157620) (lf 16308920467) (lf 16308920467)) (node (lf 12544308436063486623764) (lf 738665109437841416) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1153056760913527000))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 1279038238836817932) (lf 7527046284777389129752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548349) (lf 85221546852364) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 96767089967126) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046897701) (lf 7527091322972686172188) (lf 7046897701) (lf 7046897701)) (node (lf 125908377247941) (lf 90170355810340) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 140750776959046) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 918828892922937388) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015105872015) (lf 7084369473998944649260) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 1130534361507938372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 1153012772662345766) (lf 7315726417) (lf 7315726417))) (node (node (lf 17044108140563) (lf 83572547584016) (lf 17044108140563) (lf 17044108140563)) (node (lf 103915996881045) (lf 7896161326730020814902) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 792708304966385672) (lf 65426915254295) (lf 65426915254295)) (lf 8657838145))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552459926) (lf 7822239225953552613400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 1130511268139532302) (lf 4362592287) (lf 4362592287)) (node (lf 1827031) (lf 96768029491236) (lf 1827031) (lf 1827031))) (node (node (lf 95117487743109) (lf 963877532305375248) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564253893) (lf 936839992360697894) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 135255768875116) (lf 7986798663) (lf 7986798663))) (node (node (lf 792713258540826760) (lf 954862087988478004) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 401455) (lf 123156845821996) (lf 401455) (lf 401455)) (node (lf 1071978770662473870) (lf 1130531064315183192) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16309182643) (lf 1153018270220484656) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 7526983229984559317008) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 7896161338824648720460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 81373255860236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 99517413499013) (lf 6346391615862070296604) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 1130500273559961622) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345441489) (lf 127554489745446) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 17043571204107) (lf 954846689523949592) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318390243469) (lf 7822230222052832739358) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077577) (lf 1130522265537675312) (lf 15638077577) (lf 15638077577)) (node (lf 7449960523) (lf 7305703376888051138596) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190509587) (lf 963875879145463872) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783057) (lf 7822338317239982850094) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 76974940848136) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 1071984262045827128) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1253401) (lf 6715425569931664982032) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 747682759421771784) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 9445480640251838119948) (lf 14564384921) (lf 14564384921)) (lf 3326231)))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 1106053) (lf 1106053)) (node (lf 118757524684948) (lf 7895909108658213191704) (lf 118757524684948) (lf 118757524684948)) (node (lf 2056381) (lf 1130537656016338952) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 107762072190996) (lf 1810587) (lf 1810587))) (node (node (lf 684626317392527492) (lf 3375473) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2617548809) (lf 7084333436405832597532) (lf 2617548809) (lf 2617548809)) (node (lf 1663171) (lf 16846225512) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 16509747256) (lf 1892547) (lf 1892547))) (node (node (lf 11745222791) (lf 864777994370547742) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 123155906297886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 130852286480440) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 7305703377987562766374) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 8265096207105371308084) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307415701) (lf 8707601867903835865096) (lf 119311307415701) (lf 119311307415701)) (lf 140753864818904))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 846763051944411276) (lf 94568200896536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 936833944040112140) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 127553416003606) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932933) (lf 3441023) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046832137) (lf 100066027552796) (lf 7046832137) (lf 7046832137)) (node (lf 1468229559387742274) (lf 1062939679260966939) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16443580645) (lf 130855843250256) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750796) (lf 11544059948) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715651750) (lf 100067101294636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1130531063107223622) (lf 16040730823) (lf 16040730823)) (node (lf 8657903697) (lf 8707908129171172032550) (lf 8657903697) (lf 8657903697))) (node (node (lf 30238650327059) (lf 6641530507245635469328) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098981675319574692) (lf 117659958689846) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151126) (lf 882780298319167496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 7527136356769936703512) (lf 319523) (lf 319523)) (node (lf 516151) (lf 1071941932995690510) (lf 516151) (lf 516151)) (node (lf 53332690018385) (lf 114360215797796) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552868493) (lf 9664225296) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 7527046288075924013086) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027382921) (lf 1062940781927301158) (lf 14027382921) (lf 14027382921)) (node (lf 16577798375) (lf 135256305746036) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256136) (lf 12080144436) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362477613) (lf 98967723868206) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 1153059507812696152) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 8707800048277673082928) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532435) (lf 6641602564839673528336) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 91268860657676) (lf 53332287348761) (lf 53332287348761)) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3293529) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682631049378) (lf 7084261378811794538524) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806492703664705568816) (lf 11007123492) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1153045214564942032) (lf 140748629475366) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750407) (lf 1008913529116033048) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739076749) (lf 7084369466302363254814) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476048404616) (lf 1130533260654116912) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040943819) (lf 972867685371543588) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465157) (lf 13087801408) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318457409680) (lf 7896161322331974303790) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 90169080578056) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8560262136579375169606) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 7822239221555506102288) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543157) (lf 85221278416904) (lf 4362543157) (lf 4362543157)) (node (lf 123709622493337) (lf 9445795892225754628108) (lf 123709622493337) (lf 123709622493337)) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 237595) (lf 7084261376612771282968) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 1153059502443986952) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 135249863294996) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 7046832167) (lf 8264925057125391384604) (lf 7046832167) (lf 7046832167)) (node (lf 46734412128261) (lf 16846274670) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 118760409858116) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 10603749406) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221931) (lf 7895990184446622285868) (lf 131403519221931) (lf 131403519221931)) (node (lf 12248998395249496195084) (lf 1130512371275055172) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449976913) (lf 9076590809066900946982) (lf 7449976913) (lf 7449976913))) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 123157382692916) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 6494001586253917896712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1720445434319454302))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 7822203197156533583896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 1062934733606715404) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 140747555733526) (lf 794719) (lf 794719))) (node (node (lf 81000834017446539126980612) (lf 878287698908119056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 105563585773596) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 1153059504323035172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 129756868477016) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 864786796906020910) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959233624260750) (lf 8265006130714777223212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 1153030364848504859) (lf 13624729743) (lf 13624729743)) (node (lf 13577380159482652917808) (lf 891809487940681776) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 84023517438318590189256710) (lf 7822122127965194256400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319459988) (lf 8265060184905422045248) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441649815) (lf 1071931485487300616) (lf 119311441649815) (lf 119311441649815)) (lf 3285391))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 1130500273425743892) (lf 12953575607) (lf 12953575607)) (node (lf 1585337444088922200) (lf 130852890460196) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 112711552966797) (lf 878288798956634136) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 7084333437505344225310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335813) (lf 1130537658029604902) (lf 14564335813) (lf 14564335813)) (node (lf 16040911047) (lf 747687701855387684) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 954863182198366262) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 7896026214343152943150) (lf 4362477613) (lf 4362477613)) (node (lf 14027432081) (lf 1153059508886437992) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 8707908134668730171440) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 7822194185559232315408) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 698136016694919176) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054346960920) (lf 114358605185036) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3408145))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 106115624304816) (lf 1269816) (lf 106115624304816) (lf 106115624304816)) (node (lf 827427) (lf 127555160834096) (lf 827427) (lf 827427))) (node (node (lf 9731956875) (lf 13087473688) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 7527136360068471586846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1130538758212337712) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 1098968476816965668) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840614172431630340) (lf 13691543628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 8264961099116549947444) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 114358336749576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896681) (lf 8707908152260916215888) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945329673) (lf 7822284257551779889168) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 891797947497889800) (lf 516157) (lf 516157)) (node (lf 1843417) (lf 118756785979406) (lf 1843417) (lf 1843417)) (lf 3359007)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 1269907) (lf 86871619387416) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 738675560435449868) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 792714902036152340) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 3342711) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825606693) (lf 7527082315773431414812) (lf 3825606693) (lf 3825606693)) (node (lf 14295867589) (lf 17181925504) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 140750642741316) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 810742494416699427) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458762415) (lf 7527082324569524437036) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 1130531062973005892) (lf 130305886822541) (lf 130305886822541)) (node (lf 8657952849) (lf 1044926379994841126) (lf 8657952849) (lf 8657952849))) (node (node (lf 7822230218758660702340) (lf 6641512492847125954576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 105565330604086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 8560036922513145774088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720439936224313406))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 7896017195049270280216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 1098963530625744908) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 7969786155846221561878) (lf 778271) (lf 778271))) (node (node (lf 95118293049483) (lf 864780748316999696) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 91269867438118) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 129757942218856) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 13087653934) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189365777) (lf 112161729380396) (lf 26941189365777) (lf 26941189365777)) (node (lf 999913480043151502) (lf 1130533262801600592) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 1062946276330897456) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 6420178585559972954128) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 116561118134336) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 8707908112678497615880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 3539277) (lf 4764852231) (lf 4764852231)) (node (lf 3557138469) (lf 116558433779736) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 1130533258775068692) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490649) (lf 96768163708966) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7527046286980976582794) (lf 864780748853870616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 95668115193886) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564237449) (lf 1130511270421233712) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 8707610890496253411364) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (node (lf 401425) (lf 7822284274044454305838) (lf 401425) (lf 401425)) (node (lf 15101206733) (lf 1130537662861443182) (lf 15101206733) (lf 15101206733)) (node (lf 7986896983) (lf 1044949469739221048) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900690) (lf 7527055287578597376016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1107989974220062870) (lf 10402988040) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272279) (lf 140746884644876) (lf 15101272279) (lf 15101272279)) (lf 3178773))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 6715389547731715719196) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922736) (lf 13288128539) (lf 140750441922736) (lf 140750441922736)) (node (lf 106994141370981130044981282) (lf 140749300564016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938927759) (lf 864780749122306076) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 105563719991326) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 138001997414456) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 8707836070477622345764) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626131) (lf 963886881576763476) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 7896071253637961613364) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 135249057988616) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248985321) (lf 9445795929609149972560) (lf 17248985321) (lf 17248985321))) (node (node (lf 10330573011789929414664) (lf 112159850332176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516139) (lf 972862740790706184) (lf 516139) (lf 516139)) (node (lf 778315) (lf 792711603501269006) (lf 778315) (lf 778315)) (lf 3490079))))) (node (node (node (node (node (lf 548871) (lf 3424553) (lf 548871) (lf 548871)) (node (lf 119307280507017) (lf 6420169582758764707864) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 1130533257969762312) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 91269397528596) (lf 1810643) (lf 1810643))) (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 14496235547) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 15570108472) (lf 1876131) (lf 1876131))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 116558836432926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921925) (lf 127553751547960) (lf 44535388921925) (lf 44535388921925)) (node (lf 909419) (lf 9445795905419894161444) (lf 909419) (lf 909419))) (node (node (lf 117108525703317) (lf 1008923970718318627) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 8265060178308352278580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 7231862342004387381256) (lf 119311307530437) (lf 119311307530437)) (lf 140753999134936))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 1279055281468424212) (lf 7822194189957278826520) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362575925) (lf 137998104985612) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 10066788374) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 7046733833) (lf 7822239228152575868956) (lf 7046733833) (lf 7046733833)) (node (lf 117111747289221) (lf 137999715598372) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 118761215164496) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398537) (lf 918841537910636588) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384938639) (lf 7822239236948668891180) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1153059506470518852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726385) (lf 9445669805729839185958) (lf 7315726385) (lf 7315726385))) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 8265096208204882935862) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003799) (lf 8560081958509419560968) (lf 65426781003799) (lf 65426781003799)) (lf 8657838145))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459918) (lf 7896026202248525037592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532543) (lf 1130512367651176462) (lf 532543) (lf 532543)) (node (lf 14967038111) (lf 11006312484) (lf 14967038111) (lf 14967038111))) (node (node (lf 112709673787525) (lf 1008913528579162128) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 6420241643651337650206) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637995717) (lf 1130517866820010022) (lf 15637995717) (lf 15637995717)) (node (lf 7986798631) (lf 140753327095916) (lf 7986798631) (lf 7986798631))) (node (node (lf 936828446616682632) (lf 954862082686738484) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622097) (lf 7084360467899201519662) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712209) (lf 1130533263338471512) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 7969885249331675054128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 7822131135164449013776) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 116561923440716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 666609714423037964) (lf 1777753) (lf 1777753)) (lf 3260681))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 125906229502117) (lf 6420178592157042720796) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 137998776074262) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9445746397716005191888) (lf 129753513033766) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 17043571204103) (lf 954870333587488792) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304007577765) (lf 7896017198347805163550) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143113) (lf 1044931880975925296) (lf 15638143113) (lf 15638143113)) (node (lf 16040960235) (lf 9002803831672416895012) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 12885426211) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 7896125293534955274286) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 78074452492296) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 1153049056546455608) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 98965710602256) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 1130494775062216712) (lf 4362543159) (lf 4362543159)) (node (lf 14564384921) (lf 792710503989641228) (lf 14564384921) (lf 14564384921)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 972861642219094152) (lf 85772107743256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 1107970729612066824) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 118757188632596) (lf 1827027) (lf 1827027))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 7046750245) (lf 7527055294175667142684) (lf 7046750245) (lf 7046750245)) (node (lf 1728707) (lf 15838961772) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 17180917816) (lf 1892515) (lf 1892515))) (node (node (lf 11745353871) (lf 918841536971112478) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 6715398563727063498796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 138005084799032) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 8560081975002093977638) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864371) (lf 116560312827956) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 8781388844198808289288) (lf 134705007206597) (lf 134705007206597)) (lf 2056435))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 990878240020267148) (lf 6715398552731947221016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 972862741059141644) (lf 4094074909) (lf 4094074909)) (node (lf 1008927826794610844) (lf 129752439291926) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 42334217674757) (lf 3473791) (lf 42334217674757) (lf 42334217674757)) (node (lf 7046897673) (lf 7527136358968959959068) (lf 7046897673) (lf 7046897673)) (node (lf 1468220762288046086) (lf 1062939682415673380) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15638241477) (lf 135253889826896) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750792) (lf 11543273516) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781442908838841073806) (lf 7527136367765052981292) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1130533262130511942) (lf 14027382927) (lf 14027382927)) (node (lf 7047094321) (lf 9445777892120896274470) (lf 7047094321) (lf 7047094321))) (node (node (lf 47830836371475) (lf 6715317483540607893520) (lf 47830836371475) (lf 47830836371475)) (node (lf 1098981675319574676) (lf 123157516910646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038389123694614) (lf 972852292208754696) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 1130534357884059662) (lf 4228243487) (lf 4228243487)) (node (lf 70925010280529) (lf 118758262374436) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 95118293049477) (lf 13087408144) (lf 95118293049477) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 7822194193255813709854) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143175) (lf 1130533259983028262) (lf 15638143175) (lf 15638143175)) (node (lf 15638257863) (lf 140753863966836) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248239752) (lf 13087703092) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3288702993) (lf 7084369475098456277038) (lf 3288702993) (lf 3288702993)) (node (lf 6510223377) (lf 1062977065811017832) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 8781587024572645507120) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145171) (lf 6715389541134645952528) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 123159530176596) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332377) (lf 96766418878476) (lf 53332287332377) (lf 53332287332377)) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 1026915284114751620) (lf 7526983236581629083676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806492703664571351088) (lf 11141341222) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1153045214564909264) (lf 11811618864) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9961448974183116652550) (lf 10200834072) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304812884109) (lf 7527091324072197799966) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874094915720) (lf 1071953478740197424) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9224444023324234301610) (lf 1044925280483213348) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509573) (lf 954875276826345507) (lf 46731190509573) (lf 46731190509573)) (node (lf 864788446912544912) (lf 116559910174766) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309215443) (lf 91268592222216) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 9445705852119044259910) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 8264961079325340647440) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542169) (lf 137997836550152) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777877) (lf 81373390077966) (lf 1777877) (lf 1777877)) (lf 3473693)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 253979) (lf 7526983234382605828120) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 698136016963354636) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 140747421515796) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 3825524745) (lf 95667980976156) (lf 3825524745) (lf 3825524745)) (node (lf 11953868503918561476612) (lf 16510050422) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990851) (lf 129755526299716) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015240155303) (lf 8264925065921484406828) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531386380) (lf 936856485035114564) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976881) (lf 9445525690541763067942) (lf 7449976881) (lf 7449976881))) (node (node (lf 6641530511650192507012) (lf 5756068777307456864272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 7527136373262611120182) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 747672308692598792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1720445434319454270))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1130533258238197772) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 6494001593950499291158) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720907) (lf 878288798419763216) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745468587) (lf 7822338307344378200092) (lf 11745468587) (lf 11745468587)) (node (lf 1761479) (lf 792724797103849499) (lf 1761479) (lf 1761479)) (node (lf 15906676901) (lf 134154915053656) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 11677319203) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 14966907023) (lf 1044949473161969744) (lf 14966907023) (lf 14966907023)) (node (lf 13577380158383141290032) (lf 936845484885475376) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 84023517546404981246148614) (lf 8264843985735028801552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 1098953083654176776) (lf 135804116164759) (lf 135804116164759)) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 7896125281440327368728) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 85222083723284) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922192) (lf 134151425392676) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 6346382602072256233604) (lf 783709901133471768) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307602444) (lf 7527055295275178770462) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638077637) (lf 96767425577008) (lf 15638077637) (lf 15638077637)) (node (lf 16040911015) (lf 7231871364596804927524) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 12214255651) (lf 12013707411) (lf 12013707411)) (node (lf 3288702993) (lf 8264961095818015064110) (lf 3288702993) (lf 3288702993)) (node (lf 1843409) (lf 1071986464089030764) (lf 1843409) (lf 1843409)) (node (lf 16443416757) (lf 8781695110963702595632) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145159) (lf 94567664025616) (lf 118209782145159) (lf 118209782145159)) (node (lf 1107989974220161190) (lf 698139315229851656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 118756651761676) (lf 14564384981) (lf 14564384981)) (lf 3457297))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691372583) (lf 86871887822876) (lf 3691372583) (lf 3691372583)) (node (lf 1153027620231151792) (lf 2056248) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942183) (lf 129754184122416) (lf 942183) (lf 942183))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 7822284265248361283614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 1153059505128341552) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 1153011673150717988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321931657363) (lf 13690830915) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 118756383326216) (lf 1744981) (lf 1744981)) (node (lf 17249001705) (lf 8781695128555888640080) (lf 17249001705) (lf 17249001705))) (node (node (lf 48932092846101) (lf 105562780467216) (lf 48932092846101) (lf 48932092846101)) (node (lf 499755) (lf 1130512367248523272) (lf 499755) (lf 499755)) (node (lf 15101272217) (lf 135249460641806) (lf 15101272217) (lf 15101272217)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 1269899) (lf 6420241640352802766872) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 747682759690207244) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1153002877057695764) (lf 1663131) (lf 1663131))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 3288637449) (lf 7822230220953321111580) (lf 3288637449) (lf 3288637449)) (node (lf 13758931077) (lf 747687708499165220) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 114362497499206) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398543) (lf 819749701120606252) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403519221903) (lf 7822230229749414133804) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 1062957274601717828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8657952817) (lf 1062940778772758566) (lf 8657952817) (lf 8657952817))) (node (node (lf 7822230220957683957892) (lf 7084234350616960499728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 7822338321638029361206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 8707610875103090622472) (lf 1761367) (lf 1761367)) (lf 2105473))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 86441664369572064459407374) (lf 8264952076524132401176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 747682759824424974) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9076590800270807924758) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479093899) (lf 864770297789153296) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772016811) (lf 7896161312436369653788) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 137999849816102) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 130857453863016) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697043081) (lf 819754099167117364) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719405) (lf 7896161321232462676012) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074081079438) (lf 1071971070926241872) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662515) (lf 1071953475719856176) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301511) (lf 6641539514444890226704) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258023) (lf 8265105220901695832128) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 9445777875628221857800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 29140078338053) (lf 8265105198911463276568) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 1071941933398343700) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 11140530214) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046286980775231620) (lf 864774695835664408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 6715425577628246376478) (lf 130303739125925) (lf 130303739125925)) (node (lf 15637979273) (lf 1130512369932877872) (lf 15637979273) (lf 15637979273)) (node (lf 1908841) (lf 9002758795676143108132) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 954868679756480547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 7896071250339426730030) (lf 4362477585) (lf 4362477585)) (node (lf 14027432081) (lf 1108016360619688046) (lf 14027432081) (lf 14027432081)) (node (lf 7986896951) (lf 1071971067906097208) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026202252887867526) (lf 7822203192758487072784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 16845438984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 6493992581253686394892) (lf 15101272279) (lf 15101272279)) (lf 3277077))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (node (lf 819750800901554310) (lf 7084324429206577840156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441906352) (lf 13288824902) (lf 140750441906352) (lf 140750441906352)) (node (lf 1892581) (lf 13153894456) (lf 1892581) (lf 1892581))) (node (node (lf 10671497359) (lf 954852741669879836) (lf 10671497359) (lf 10671497359)) (node (lf 26941189316623) (lf 7822338308443889827870) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 114359611818040) (lf 13758980235) (lf 13758980235)) (node (lf 130307833036972) (lf 8707908128071660404772) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117108525670547) (lf 14227767331) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 8265006135112823734324) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 140746616209416) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985305) (lf 8781713156148537688168) (lf 17248985305) (lf 17248985305))) (node (node (lf 10330573028832560988180) (lf 116557896908816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516123) (lf 1130522262853320712) (lf 516123) (lf 516123)) (node (lf 778267) (lf 8560081961807954444302) (lf 778267) (lf 778267)) (lf 3522847))))) (node (node (node (node (node (lf 548883) (lf 3375405) (lf 548883) (lf 548883)) (node (lf 84122707067016) (lf 6641530511643681980440) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548459) (lf 1071941932593037320) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 96766955749396) (lf 1810635) (lf 1810635))) (node (node (lf 10268778629) (lf 3309923) (lf 10268778629) (lf 10268778629)) (node (lf 3288653861) (lf 94568469331996) (lf 3288653861) (lf 3288653861)) (node (lf 1614019) (lf 14496784472) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 15838576696) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 8265105202209998159902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 138004279394360) (lf 44535388921869) (lf 44535388921869)) (node (lf 909359) (lf 9445831934216913190948) (lf 909359) (lf 909359))) (node (node (lf 99516071190661) (lf 14362632278) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 7969732104954111623176) (lf 134704470319301) (lf 134704470319301)) (lf 135256306680024))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279055281468424204) (lf 7895981166252251250712) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362575917) (lf 882790748511567884) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 108861718052886) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825606665) (lf 7896026204447548293148) (lf 3825606665) (lf 3825606665)) (node (lf 8412670172895966150788) (lf 882795697320525860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 127557308317776) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035244958226898321416) (lf 954857684640038947) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131404458745999) (lf 7896026213243641315372) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 1130517868967493702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8657936465) (lf 8560262118987189125158) (lf 8657936465) (lf 8657936465))) (node (node (lf 47830836387863) (lf 6346382602065745772560) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 116560447045686) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 9002803816279254106120) (lf 65426780905495) (lf 65426780905495)) (lf 17248821441))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 8264961083723387158552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 1044920335231418382) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 107763145932836) (lf 1826975) (lf 1826975))) (node (node (lf 95118293082253) (lf 9663963152) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 6641602572536254922782) (lf 59926672416805) (lf 59926672416805)) (node (lf 13356277897) (lf 1130522264866586662) (lf 13356277897) (lf 13356277897)) (node (lf 6912794663) (lf 135255903092846) (lf 6912794663) (lf 6912794663))) (node (node (lf 7674638247921714299016) (lf 963869282075574307) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477615) (lf 7896017207143898185774) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 1071975468972752984) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 9076689893756261417008) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 86871082516496) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 117661435084876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 8559955859918876213260) (lf 53332287348821) (lf 53332287348821)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 6641539521041959993372) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705601592) (lf 1130533258909286422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1013431976714764496) (lf 130853024677926) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603766799) (lf 963853888912908312) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577741) (lf 8264952079822667284510) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766020804) (lf 1130531061630828592) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906726091) (lf 9445525689442251440164) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 12886237248) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 8265060175009817395246) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 81372987424776) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 1153051255569743928) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 7084369458605781860368) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 792718755695558664) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 8707800028486463782924) (lf 15101272277) (lf 15101272277)) (lf 3375389)))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1204357) (lf 1204357)) (node (lf 118757524684936) (lf 6420178589958019465240) (lf 118757524684936) (lf 118757524684936)) (node (lf 1564843) (lf 1130538755527983112) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 129752305074196) (lf 1827019) (lf 1827019))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 3825606695) (lf 7822203199355556839452) (lf 3825606695) (lf 3825606695)) (node (lf 1613893) (lf 16846258284) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 108864805060676) (lf 1990891) (lf 1990891))) (node (node (lf 6420178585566483398790) (lf 954849988058832926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 7084333445201925619756) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 138005219033144) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976937) (lf 8707655927592038826022) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108525670533) (lf 15033720928) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 8265105214304626065460) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 9002749773083725561864) (lf 134704470204565) (lf 134704470204565)) (lf 2056427))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 990895282651873428) (lf 7084333434206809341976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 1044920335097200652) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 130851950936086) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940892388130586632) (lf 7822284264148849655836) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1468229558381068294) (lf 1130533259848810532) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15638241445) (lf 140751448047696) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605734408) (lf 13087637548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959783715651726) (lf 7822284272944942678060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 1071965573368102982) (lf 16040730767) (lf 16040730767)) (node (lf 13577380159482921549872) (lf 9445795906519405789222) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 47830836371463) (lf 7084252365015470014480) (lf 47830836371463) (lf 47830836371463)) (node (lf 1098977826827436180) (lf 7822338327135587500096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748167) (lf 1044909887320424456) (lf 119311441748167) (lf 119311441748167)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 7896071238244798824472) (lf 417827) (lf 417827)) (node (lf 516143) (lf 10403086356) (lf 516143) (lf 516143)) (node (lf 12987084341976450662480) (lf 127554355527716) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 112710479093893) (lf 734172511369134104) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651620) (lf 8264916051025648255006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564253833) (lf 1071947981182058534) (lf 14564253833) (lf 14564253833)) (node (lf 15638257831) (lf 140753998184566) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 864791194952532022) (lf 1204243) (lf 1204243)) (node (lf 401453) (lf 7527091332868290822190) (lf 401453) (lf 401453)) (node (lf 1712333) (lf 1130533264412213352) (lf 1712333) (lf 1712333)) (node (lf 134706483601589) (lf 9445669811227397324848) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488007) (lf 7084324422609508073488) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549287205854937112) (lf 9395699724) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3244303))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682161262724) (lf 7822131141761518780444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744817) (lf 16845684774) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214430691536) (lf 114361021104176) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 87420906365067) (lf 10939990040) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 8264961087021922041886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766020744) (lf 1130534360165761072) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1941613) (lf 1062939679261130788) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 954875284275494988) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995960976) (lf 117659421818926) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430134419) (lf 96766150443016) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 9445795924111591833670) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846103) (lf 100065222246416) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825639449) (lf 882790748243132424) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 90169483231246) (lf 14564368537) (lf 14564368537)) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1204359) (lf 1204359)) (node (lf 1286299) (lf 7895918115857467949080) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 698139315498287116) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 9002749779680795328532) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 3277175) (lf 11476787339) (lf 11476787339)) (node (lf 7046897703) (lf 6715425576528734748700) (lf 7046897703) (lf 7046897703)) (node (lf 11953940561512599404548) (lf 16846340214) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 134153572876356) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898509) (lf 783720904101576748) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524477583) (lf 95669054717996) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 1130517868833275972) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944145) (lf 882796790993584166) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822122132367603810436) (lf 5829855753602429288464) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 7822284278442500816950) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 7231871349203642138632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1720445434319323198))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 95667712540696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 1071941932861472780) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 792716001547780118) (lf 778327) (lf 778327))) (node (node (lf 95117487743115) (lf 774708755769425936) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234443) (lf 7896125283639350624284) (lf 11611234443) (lf 11611234443)) (node (lf 1892551) (lf 792724804284579878) (lf 1892551) (lf 1892551)) (node (lf 16443547845) (lf 135254426697816) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 11678277678) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719405) (lf 7822338316140471222316) (lf 3288719405) (lf 3288719405)) (node (lf 16040648847) (lf 1130531063778312272) (lf 16040648847) (lf 16040648847)) (node (lf 7986913395) (lf 972874282441310256) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301523) (lf 85771570872336) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7896161332227578953792) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1152996279987929096) (lf 135804116066455) (lf 135804116066455)) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 137998641856532) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088873040) (lf 135250937036836) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 7526974222789667537028) (lf 810737553325326360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 7822203200455068467230) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366537) (lf 138000520904752) (lf 14027366537) (lf 14027366537)) (node (lf 16577781959) (lf 7969741127546529169444) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 4362477585) (lf 100067235512366) (lf 4362477585) (lf 4362477585)) (node (lf 1712273) (lf 1130534364192292972) (lf 1712273) (lf 1712273)) (node (lf 1103514964915290292) (lf 8781713125362212110384) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 6715398548333900709904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220161174) (lf 1130484879457419272) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 129751768203276) (lf 14564384981) (lf 14564384981)) (lf 3490065))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 6420241642551826022428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922748) (lf 13153894427) (lf 140750441922748) (lf 140750441922748)) (node (lf 843843) (lf 130853695766576) (lf 843843) (lf 843843))) (node (node (lf 96216999387271) (lf 810737553593761820) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709974640019669132) (lf 7896071241543333707806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328511995280900106) (lf 107762541953080) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307833233612) (lf 8707755005684329529380) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516071190675) (lf 13691805772) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 7527136372163099492404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 127552476479496) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249001689) (lf 9445777915210640457808) (lf 17249001689) (lf 17249001689))) (node (node (lf 48932092846089) (lf 7822338300747308433424) (lf 48932092846089) (lf 48932092846089)) (node (lf 499739) (lf 936833943771676680) (lf 499739) (lf 499739)) (node (lf 15101272217) (lf 140747018862606) (lf 15101272217) (lf 15101272217)) (lf 3440927)))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 1286173) (lf 6715389545532692463640) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 1130494775330652172) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 90170020102166) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (node (lf 7046832165) (lf 98966515908636) (lf 7046832165) (lf 7046832165)) (node (lf 14295801989) (lf 792723697592205339) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 118760544075846) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 864785697394393132) (lf 26939175837705) (lf 26939175837705)) (node (lf 96218744414351) (lf 7896017206044386557996) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 1130533261996294212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449747505) (lf 1071947978161717286) (lf 7449747505) (lf 7449747505))) (node (node (lf 7822230220957885309060) (lf 7526956208386795044880) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 7896125297933001785398) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 9002758780282980319240) (lf 65426915254343) (lf 65426915254343)) (lf 1056865))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 855771350710796430) (lf 98966247473176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 792718756098211854) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 9445795897723312766998) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835723) (lf 918841536031588368) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 116558702215196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 1130511269750145062) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 135255500439656) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559501) (lf 864790088797028387) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362477615) (lf 116559775957036) (lf 4362477615) (lf 4362477615)) (node (lf 1071978771065159822) (lf 1130534362313244752) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 1098975073886732336) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 6715326490739862650896) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258007) (lf 117660629778496) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 9445795890026731372552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144030826654) (lf 1130534358286712852) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345474265) (lf 114360350015526) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7527046286980976582788) (lf 918841536568459288) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739125901) (lf 7084360459103108497438) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638143185) (lf 936845489918836784) (lf 15638143185) (lf 15638143185)) (node (lf 1908967) (lf 9445480653445977653284) (lf 1908967) (lf 1908967))) (node (node (lf 1220629) (lf 954868679756505152) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 8265006131814288850990) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 1153059509691744372) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 1062968266563715128) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900678) (lf 8264925050528321617936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 738675560167014408) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509721) (lf 8707601870102859120652) (lf 123709622509721) (lf 123709622509721)) (lf 3162391))) (node (node (node (lf 9731907719) (lf 3473761) (lf 9731907719) (lf 9731907719)) (node (lf 1035927981531652258) (lf 7527046286976412385308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 16845946950) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 13288128568) (lf 1925349) (lf 1925349))) (node (node (lf 11745239183) (lf 10469269532) (lf 11745239183) (lf 11745239183)) (node (lf 61026184060967) (lf 7896125284738862252062) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925323) (lf 138002668585016) (lf 1925323) (lf 1925323)) (node (lf 1067481769849749676) (lf 8781695104366632828964) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 14228414548) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 6125057697579801018376) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443580633) (lf 9445795942803289505896) (lf 16443580633) (lf 16443580633))) (node (node (lf 10330573028832560988168) (lf 117657408552976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417835) (lf 1044920334828765192) (lf 417835) (lf 417835)) (node (lf 680011) (lf 1152999578522812430) (lf 680011) (lf 680011)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p36669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210244cc2531fc921ae3b683d88b3700ec04545978b2e18142cd48418af200d42e7886710d6228443b8841113212643388762a1bf1d9c34c50dd88660bba86dc76d0b7d436625790d781da1f3c42650d58c5208b2869c6150c1e16e2865c8411142017c86550d1880e0ca23efc0350af2054424c81b5107e227c3ef50cf87761d8a866c4f90a7d0c4618b901e85b71a2c3468026857f1b04257409786220b6c04b82be913720bc44d5047a08e01ea865c84b20a94306860807aa1931f5c3fa50c7857a1082862c5370295411e8238840a18700b42e0428384a60a0a860c7c7105e214482a50bf89021b0c2cf84b0a17b0c6480f50bb9fce212a85cc68f0e19170623f86a50aee12622dfc5bf0c1a170285bc5670b7942d62bc849887b71b0c2d384b087b30f6420683daa16700e40988f4a8f9f22543e750b1801e002c0eb50af801607623f0c8890fc10ece2ac9036875f0ecc20283aea15b085431984510f2e3e7411c50ab8c8612d42dc4fe580e63f92854c1c10c8a16f2853c63f0cd542965bf90a3884a109c59041df83be38240f98e8283bf07c40fb8e0c83b7077c00b81daa14342848518e4f05423a12851c2a5055a3912850cd771ae20a8c6b5509f84a2010c134509d888618d4816509b89f214ea84cd0991c1a3a0c0f38e28a133426470481ef1c0142660fa81e91c49425e0a98194a12b17cc8424fb98c42179c3334701803a02f47dc46fd8e0219fc37e480d91222032849c5410a720264087509185660c2a138c6bb04e1423e372870c848b10242018641048942360818026a11711641e9508982a60762843c67d0cfe1c32842c7a70cd9420e359851b0e0141ee308853a9f5f3ebc1854809a0f62022840c153033541fe0c883aca0fb024c0874f4d8c86187a7a5c09301b13d267a58f4d0e1e3d2283dc8a311513f2e10c8fcb0c3d41ae0be906aa0f3094c142c6d9050911f622a847ca0eb180c83a50778c7e199c83ac6070a7119be24386210c46129a336c66f0c0619b2839c625206d20b64588401107a20b2838c6450b7141be1e3906d9156208644e8820a0d718a423650698e1a3fce22e8ff28463085c118506788aa1c32832c6410ccd418e04980d6a0c3087410b80d6a0bf15a43a2505d9096224e4508892a0b7095415b8026a0b31154239505780321a6282ac6c7095f1204257505386361c32828c48100be12c2827c3790841413612986d50d31412e31f853aa0931b540328280a08f22843e148499092227c3e0485f913a217a39fc6990f1a1cfc30f46a1849200c43508260900309244008260a08b1104232504390f6194a820c42908cd125e23f849689571204255503f913e212281ed03d207e398c1438e4ea07f0a7c1498e40a07b390c739828d1cb540ee305861d0a3d1cee3c6873aa07313e428f50378c7e199a39dc73b0c3d40d615a8097021d037e0a9819681b7036c00680de9f6b116c7da502da05a194a819c6270936147a818c2150892069411c502f8caa40b623487ad9102220c41c42438432090a23ec2b506be0cba0cfc7a1178106660cc800f033d11ee23e840308f51eae00487ad0f5540ae32a90298f32409e7cd8878a04b0d7c7eb502390fa1f9644e87e4a043094c140458d84a61b6c14045878b0e163430f501f84a61b3c140501d812e0c7c087501b8c4e148a80cc7550f0d405e1bc83d490d301240cd47b38f6621a42e7501584a609f2808c4872021404e24382510096009a808c54f094d14663598519094d3136313861e98973134625861e8fff22843ff500f82aa108204dc21d0135403618a830f0841402e4448868a00f094c80350098a5a14ac19747bf8ffa19543df8884a00f0a0c36786db09d93fee00e81e08fe73fec3f950058e060cba801c6d90505400612982849fff05640eb4ffd82a6075a7c7c6251f1d3fee45388789ff3063c0be80269fef05e40c48026845f18a41174ff58c4e164a7f9c647043204341224fe1842e3f827f8c2530db60a127f7c43508f13fb621984769fd7210c3e5c8950f95211e10b88468fbb22243ee4fe98c4a2aea7f3c8a110813f9636d828290c3229c4304fe38fae21ea432c8a31011218e44188648f731ee44314fe18c56211e21a82309003211c43b88009fbf173c7eec8411142219a7c8c62b1f213f6e37286f89fb3222c39848a5856a0caa447c25b1c89222e45288a711151eee3dd888e9faf10cc23943dd87ba10541994fd5819e08c27e9c25504ae10827e8c2b505e93f3e3dd87d502551fa641987d791461fa23dec7bd0fad3f3608382449f97056c121481b9146206a7e4c48b091a187a7e3c5650b553f16068826305ed3f0e1ae84689f830de47dfc2b5086e10827dec4391f77060c2364fb9846208b421c819a9f6f062c1084fb5843206fc1214fb39f2611aa7d8c8b108ca20ee3df883a9f5f3eac3cc4fad8386083a7d5c8ad102b224440a4811914e20427d4c153004d3e9e10c82449f4b159c2ca4fa3855a1cd27d0c8311f3f229c3f94f9d915e1fee44187fa9f37229c4524f99880a0f527cbc43108e53e562348f93914a229c4184f91842e034c7c7c43b04613e363de87ee9f17084c05182271f1304ac3e9c7e911461f4a117c217030a08ba236c217045d11ae23683f308d53e1e109842904493e1610a8635088608e27c1c3e7087e11aa7c0c4ff0a71) (ReplayFast.packedGroup 6 0x454620782f4a29f1aec136514d85c609b28a5c4b10b421ece3d9884ea29300f4134514780ca022a8a2c6430b71450e1ec81ef076e291289fc647048544ee0c18527887218ac23645218a42181c29351358db603fc810512fa07213e43018538a23f0c9436a900085f3054c17c9088910f0c944434def88b60f5a258c05d0961170639b85c10ec621b44224001800237ba86fc45308e93f7640688189fab194c413887a9f9b016c15f830121ad3e2e1bc83a89c931b648104e1f857a1a62475c60d0c2a14fa02cc6130c3a14ea000c0011c9601640328e451c9a139472782a91f9a390a462c6a921d522462fc808a8b1f163c25340018002392425480591c96019444891348003016472484a91c9601942e28fd5091e139c36782832042016c1298e4500023e2c72b9003118a387c04481ef11d53e2e72285c5225e078c0f7913b1f16387a000c0650d9e0a0c1da902105f6193472c80010eea395a000c05b0d8642fc2cf884b109a213c7f387cf10da03b43b180010ce2151c24b48eb8a7a21d438488eb1fb9231629e88750e1223147eec6e121bd3f567ea8e4709ba393a7eace4b00b23f7438b8fd49fd71a1c37b4fd580ca394c4448e429c9339247ea8fdd855239127eace431faa39227e6c8891f99392672484d11c9d3f5602c80651112392c7e6c7171ca53f0622b84789c2f1d542c840599c820164721828f1c89174e351808f00660b240598feb092d092e310903680b301646f7414f8ba63f7424a40599c8244fc8a184e51c9a392c125805920aa213c80591451c2e212c3e48fe7090213442728fcd1faa021409d8dc91f82023c019850d01621eac24a821f029e15d40cb4fcd9f9a21c40318e1f223e15342e881ef1c893f5672591451c2e13442728fd51c3e447c72281ef1341385e2728e171c99386617d836a9c2f4154427900b10963f9c0f18e170406387c2d085cf0ba215dc3268e550ef6396270bd1470ba617442bb85790b3e385c3b98e18a28f19347018e59006a17043bd8e549f83380c7e08dc8a28b13747234fd580c63f528a1d13f09a23922897d0bf0b3e44ba8a0c7d71f0d44fe89f8e409fab3f54045513f9c9e0a5c722513d8c921ea289dce031c8a07d4726513982fe057289bc6a50931448e89180eca26b04747215133886a11b2898c457047d44be427900b0ba144b622d823ea2570dec0ae512984a6009a893c2530daa0a0c013912586fe0572891c7cf0f5d44863078666a0930c64824511f9c9239342d08e1ea23b13f404d43dd88b20f7288dc647048144662868496a21f018c4414fd5801e220a7e6cdef022e372277fc72d0e3e3bfa1d2c3a50b213f0601785790a1a12527c5c1531105229e30686150a75228e22c83d4914302d4013489d8f4e11ea44bc6411f4d225681b863f2219224629e88898632221e36a9020910707640ee845b1103191c7d348778ef611ea43ad0370c7e3f023efc1e90fbd09f6037827c90e710bc7c548718072443a1edc48107b5089610982248477085411d486f8c563f52130c24904c1089e10982268443084c11042238426088a24ac47f092908f610a823c8473085411c4237842a08da13bc24b04ed20f622e8fcc8967120425947fd907a1ff23f8c83d0fe11f6641e87d89053220c414482f910622023dbc82f0f6d1ed643b87b490b3224442c47d591221f5240ec89d1039201644e8804904f228c41347b191461ec242bc8a310ad214e4538852903f229c40f437791120dda436c889112d209644a88248f9322843e4467b910e19ea300c8750c012156438860090a721b4300482990e61802413c86f0c0113de42a84f6904b214c27b4401904e100240cc82908011ec6412840086ef20641bb40098f6200223d7c7af00111ed63da80088f6f1edc00450d5842e435215fc05b057d445e312906484e30944138504984a6412282fc78d20bd415602f9054a04b11548124519890e146280ec06b20393e3e10b8f8e9fd3188c7f4415d843605723a2c78d0e8909fe129827e8457085c115422d842e08b2119c217046509be128826e84d70944135426d84a209b2253c487094d1bb63c786ec870b095c1c24573891a15ca134c25104d1090610c8240848f0864123423f843208fa801c06f2005025e12a8096862301ac1884ff180e63fc288ac415081e0f5213ec25304fa074c0874281804e1a2c14051138ace16e2888c1b7004d443e09d808a85f303bc01342f385e6101c17c510d8c0e14fa885c15f041544263b685bc8d3f00d434f5107832a007406a510581fe0522881c6031f83181c29d482b88b23f023f7c7ef0802220c4154803905e200a880c4f90a45226e3728f808fc7226c3f1500384a60f4480150ff8c2a170a87ec2fb01d943ee32384f90a711c063158700a1f315fc85ac87b10bb228c42e469f88fe1a7c85a50f78fd2118a258c4810961420e1739082a1eb00740ce449988fe126204bc6e9012d0a16037825307a20a12879c6bd095d43c608280268963168425850ef812a187a876c6e70c3d43ae37286f6a1d305440f481b48a6b14d430f50e78c4e1652815c6332055227e3b688988a8313e430f453d8a7a183c2a047cd913e1f32411c8a710461002872c579006a05ca871d0d7057d1f1e3e3807aa1c31aa437286fa8f8f1f1c4178851095b1204256484188fe07d44204fe588fe)) (q (ReplayFast.packedGroup 6 0x32b261ecc3d06020bf46674c3d8c3a184c3058619187a0bfc6254c1d843a086460e4c219806102420d82f50c3a086c208860b043a08646748c2119da328466c82cb0a461494243802704a60cac65b8919060630fc60ec553021d300e204841b05ea187410d860b043a300c6748c21183a328466c85232552149266ccca10596086c10e89250a1e144466f8cd92553121c0138253196e135c68ec28b17cd3076204841b05ea4a9a60acc1d182a306c17e82c71231300e204841b05ea3474954841118060ca460192ab05920d0c48c52a78436087495352a99a3a102420d82f518061874305852f0a464aa4955cc1d050e0a4c60d9165185d4aa610d821d059224946a6850f2026330c1438e4aa54f09b41288683004d4a8e2218466924b086c10e8923124a009a6a6cd4d0a1e142c6134d4d9856144468a4d399a720a1c14e8be29a7332741488bde9a3b102420d82f51806086c10e8ccb1a72009c1288d1c9a73102420d82f51806332c9518d1d850e32b2601c61d0436182c10e8253004e121c3418525254e30cc601826d1959300e2438d1d058a24942868d39053e353414e84e318054a9e305861d090e149495382c7125d4a9e3418487254e0b24492851104da329a953c26d1835246610d821d1232245c01352a5858e306a951c68304d91ece2cf87b3217d4a860578226a53f1acc3588590a53b19143b681d30b7945763c786eb0c3d026631480990126187c20582308327064c8ae529b8396074401352998c66084c4135297869a01e4097529588b619140e98242a527116c0df823ea52319140e08240a51f19140e08242a51b116c0e7823ea51749cc7f18652a51349cc943cfe30ca94a163f98656a507195c09587d98fb22212940c0cf046549fe30a860f0b7949f611d82d58fe6194a168c2d507ea0b4293dcf9b1f3e1144923823b0e0649e60708542a1ff190c87f8542a4ef159c32184b50baa49d685585bb0eb206848565273885e028c11352718c7a1774333423d88a208f2937c427067249ba2ffc553207114162ff85050b010cc632184bf0a850cb6198840f065943560c290d4a47f10e491f526f85660b4a936c1850b2549ae0e2820ea4d318947de5267819208b2932c63d0cd1498e36c827ea4c30274115525f8ade057292ec45506d5496e25f909aa4b3204440352578f4e11da92ac3351139494e2188476a4a301ac80a524f867a0acc37880af05a549361598275060d492e44c853ca4931c1c923c4510c761e62922c5010135490e22a836308e5490604e82cca47f060c115523d8a8e3f6291dc6b504d9489622a9224a1731a2485c52398c4a0eca91bc33d23c141b6836879a847b3e7411e500581c2401291ac823100e0b3a917d22f061548ce0379014a4631ad4135522f8ff6205a916c275060948ae21a9194a45310d423b522781923f82912c3631f2d488e159833d05a548863818798a4171404905521f84f2422a90ec7b50cf5486e2228796a4330fac822521788a611ca90ac6210bd20eca8ebc0ff065116ae8d485aa8bf73f6439885fb23ae22328fac43b018e08ac0ba8181234e181c03e802720b647d409b809aa41b030c90652138f3a47b2908c3eb06b21192907c7070f31483605b8026a41703cc04d520986f20eb2903c3c7240b41b43cb520383161652900c6251f1e11b402080bb02ea009a8ffc8210fed47f636a827ea3ef10ec8fb51fb8ad605728fcc27901ee0ca28fbc625234d47d6063822b23ea0bd28eec62523b91cd61ad8734a3eb0bbc0c091f38d6a09ba8f8c183075946f6219835f237947be2b385ba878b09d41e251ed8ab219b28f5c559214d47a62ef9036a3cf062c1d651e58c4217ac1d951e380d6009a8f0c7071fb11a3e340868ea3bf18943d391dd8bee476e31f8668a3b301c47fe4fd99fb21e628ebc8570a2947563208fb490330dd413a881923a7205418351c18ec20dd48e051b388ba46ca8e8c4510f2e473e7ce823aa39b059411251cb881e0bc28e4c5fb0a29471e0c8846ca38b46a43cd51c3905222ba8e0c82d0f3546fe1b191bd88aa11e28ddc455065d46e63b08796a35746ac28951b7885602bc8dac16f044146c62f491b0a36703ec44b51b18c4219a28d7c0fb065d46b6367827ea35721643f651a990c622ba8d3c0c70461469617782b90ded1a3e34786f6a347114c7cb51a1808e09a28cfc1a10eb20f5a8cec6af04d5466e3128846a33309ac134867d001640828cbc625046146562298476a3271f543fc5191840642227efc1f50af200d47ef8498a31f1abc01e826c9f5301a47d4518d82ae009a0aac1550709447e035911ea3170c2c40a8818a26f15f489b488780d6221a8c4c04304d9461e35c826aa30b11bc21051838c8a3e9a8c0c00b04dd45fe810882b050545f602386b9074e09ba8bbc6bb0096129a2d8c5650c0116be18b91768a5314a42d885af0c3d14d602591588a6714cc29a517b8d4e125a88cc6a7223145e61bc83d6a2ef04e41b5517580de4562424c051057e212403d485590be21528b9c6b904dd45c61bc845907ad45be30185bca2db19f4136516b886e3f428b4c1bb02b9459e01e806522b14596357826c9e9b159c7a651638c1a199a8b0c5790931457e031808aa2bb1d542cb515b8406022a8acc6cf0d5e455e141902104de20ac13651558d7609ba8a9c43308e6) (q (ReplayFast.packedGroup 6 0x306429f4c7980820512639c7ab17b531ae3d58bdb18d61ad462c82e5008e09ac2048417075a1dfc63982ad191131ae26f8c6a98e331c41508295193931c665d828b194531ae63582a51911318668282a5194530461568c10989f0a8c1568bde98232ffc1508ca897ef087410c8317021d296635a82eb04d91eae3d58ce914b2018c10d821918c2094c80186cf20922fdc64a8283192231e435f83b509ca13446658c8718fa07648c8859f03c63f946274a5999d21eac52c8c1118c3337c6364c11999e00ec10d8409042e104430584170c32094c03286cf17ee0a0c1eb87730ef20eac2c8819c94b3104420b8ce918c2337c636825300ca1b3c5fb828307ae1de4268820b14b11eae66f8c6d00ca31c416487ab1821337e639828f0512337a674cc7319120a8c1548cdf98d6333c63847ab85d61eaa66cc1370a75333e01e8c589997184c30c84d109ca16e252cc6130c3206842dd860b0b2631f452c8c869987086c10e86910d26009a653c6870df129666278a5918f13166172923a94b316842bc81e914b130fe30e8613062242f42a14c2b911214fa60ec5ed09dd306618b806b11123062492c21b043a249260dc63b0475306630e86130b1a14e25e9cbdb19120a646364a239f42119a2c6c0730b1920de4198462891f203441b43b18dca104420b86a9209a1d9c1eb42c9859231c41548c7285b7157437b42c999120b2427182da85930b245e983b1091e288c5e88d349447123c63882a919f9123e638872d05922f4c30e860b05b6094c5fb851f07622f444438c711446106c10d8409043a3464286803300b21224013803d00760bbc6548c59058a1a9c2474bd1910e18743098bd094472f4c1d882c90c3a184c4438a23185e2f465e8853a944731c45e983b1110e0b6c129861d0436184c10e8a23007a009c244853a94470a7c60d43b1983a0b6c5e9825318e2086c10e83b11a6a288c2448027007a0a7c72543b185b62f4c129861d0436184c10e83b1007a30fa1d8cc7105b62f4c60e8c190c3a182c1298bf70a3e106c204841105de288c2c6832f1856329c07f83b0994f346414f8ca6987f009c619c4890a71306616087ab183230ac1628efe9857306c14f8c2e983b187416d861309a214e260ccc2b058a392a60bc1c70e393046635829b18e5301e01d820a97ef086c10e8487007e009a5e9cc7118da0a3c639492584a200f401347ab807a4a9a16dc2c918e2306416d892517a61aa430e821b0c1608743d58bf717be404c28f90eb14452fde49282db0c3a184c29c8409083609641778c710592306416d892517a61aa47ed47ab85b631c44928291054e187430985390a76221c65d44959fce1eac0b1849497a72ffc10d821d053a305c65449259832322416d82c9124a2f4635486e50c3a182c262851f0ded249649282db18e22f441538cfc97a32494638871f054e342a492c2db18e22fdc38f8c068e3b1db41eb45c1986631c217fc2a71a090b6e60c8c89183a31c420d840918220bbc6618bd105b613245f98c070d82087410d901317de00cc20d841109be24945fd8bd3187e0cac14183b505fe30343ba871c85ff167c2e08c0922fa2fac4208bd485b7301c10e821b2026106c20886cf0d9a1b2c16d8be30656011c17f8ccb0f021c72665cbd5181a2fcc5f786130c1618645fd85b90b2615e42cf8b6a998731c41538c728f6715e43d94c3d8c3a184c2a14c3b867a273a616c29d054e328a608c2c90a9e1bf238ec71d1821309e2048417233a4a9c02383ac983b0b243728c1d184e1aa437c4c2798323222460c8c30b8e230260ec2c90dca102420d82ef0d6a153c37b4c1998e20aac5ed4c17a02613aa511c61d0c2614e2492c08f022a3f3248cc05b21b12006372904c8ba7155c0a6457d890e122427642db8436087416d42c9859231c2247c48f1446200424b43b1824614344e842c9991a2464204841b05ea187430585d307620b242be803f0a4a02144928c15182e34546a6812313a1305e271829f1a312496164851106b62742059c08f022a02ca2bec9190ba6102420d82f5076215f430e860b182e123c28885251249305e60a8bef09aa0a7c5ff4925923224942e9840908360bd41d8857d059214bc5e98115028627422bec2c90812106c17a861d0c16148c5fb850f024630f21d8c61d0c162f4401f803d0076149460e8c1b053e30bc1d884e31a9a1dfc60b8c270c16186461685930af22cda1d8cc171836309c204860b082e186461d83b10b3215f22e9c5d3183132b62888496987b05344e845d3853a174a511c21714fe182c30c816f02ca2cdc51185ef0b25174e2e98c33854e0a4465d45d3854e249408f821b043a221c6519013188233dc28885d298430a6c5f5457d8afa0e6458e4c15982a012c01f8bde982b2fbc01e8ca6980718d493e49258e2a324248cc40908360bd49538c030812106c17a821b082208746108c15183a24641958253125e009a48ccc1d0436087448c8c33124a355417f8ccb0503094c14049259232249430e821b0c2608742878c3d187e34f429c82ff091244a46614c3d8c3a086c309821d187a094c01384890a8530fe10e8219186f155c0874c3398661c5461b4c1d987e4a946194c159842300c204841b05ea187410d84110c1608742918525090e009c129832b183a30f448c8c3f182a30ca61fc2c50592) (ReplayFast.packedGroup 6 0x29761588420943329740d88a188203040401352a582ee009a936ca471752069c577523b86fa1d1291bc3ab075a011c13646ed89fe1bb2907c37b004d480e3158232a40305ec01351d18656474419751cd88da47341184e1f9fa6387c21051f5888610fc57751f1868a0d4458a51e3808645928e8c06b0505473602080d8a38f08c423680411e9546e63f4846aa34f09d41a08e5aa32704846e6519186fa10828bdc0e7047545862108fd305721a62619c48b1865453e5119030a29b3e842315137808a129a89ac01d03b944b604e812ea253019480a511987fe0c1a87ec36d1cf5438e24d851ca1b30dc473d50838bde165a83fc1910465415e3aa8d3c98b318a462c4d3d8bda34f2823c83b08cd3fe62f7926c9fcb18e411d4fcd8fae1eca7a6c54f20653bfe1b78e7a9bdf116c2104d5d8342082a6aac0432299328621c8ca09aa306c431c82389a9b10dc0c880d30465351e0c585969a8317b40c88d3d8936165a69cc3f108d534d634c876b04f60f52697c41505ed34a61cf82f68ed71d9c3b586989a430de46f74d1d887211b268cc6430a7d345605392969a1712d42df4d05889e48da680cc2123e92f663d08bd88133085c04c4cfd80b6438a380c00d0e01313e3aa8c4e99ef113c9074c278c52309a5efc63117bd33b631d91d099d310e48f84ce5885a473266fc073226933560189118999700d48b04377849e0dda412c483104913de24184f6997710bc9504c4b8c76312a623c44b188d310631f8c408bfb18fc2fe4bd58be22f52521c623148532de01b917a996300d489b4ca980c64642651c43b234d328631491c6993b1abc13743db80ba0f6a644c457112d21be10b886e907b086441e4c7d886a08ba639c647185d163e35b858e98e3012c8a74271809609c2630c4511f3e3e6c6304c6b88ae4a3a630c63b189608e43ac81a10b7931762a3865498b311b411880931ff131560c78232989f0de483f4c4b88a21e5a623c6372371310627c85510a7d30fe213835108c530f631d8f9f1f3608e41dd8796985f11740868246985b1e8c615c6330ca5309e0c887550b29308e21d92009843031c91f4c198c62194a60ac1d3225917f631185510cc90ef67cd87990f2a17f41de882298230f942354c0d8476464c0964c098c72069c11c4bff81fa05125fdc5cb0cad2fde1aa887297e718d43cf8655205621e43818f9f08fa038411d4bef8c8e2fae07e8fa697cf194c5f1d0270f2d2f7e2e38fc697b3111438383471fb12f56301860d0eaa480a5e8c1bf08b60f4a52cc32b065e024c8f14a4389f2154429149ab8a9604aa4cdc06b20f1265631582308f670294113458f8092163a2a0c6270ace1502362c0370d4e1262354c62709f23d3230ec06302a6080c0ee46138a9e426a2e0c0cb0ded105e00d905685ff0bfc4cd816713550bfe0b78169132904e6646813918e6105c17f82ad0556335217fc2ff19c9105e3d5861d0c261aa420b84cd05922f6c2e0807300d61b1437286f70a9e14ea362c417099a0b243d58bdb0b8201ac0398c3c8b5f12e427444cd8086296220bc7ab082e2f9c6108bde882f105c6168ca0882f0a8414e8cd4876334e465b8d1d194104e664685af082e04e463882e518b2210402186fd0a9e40ea09cc61d0c2604e41d886c514861332362c3b117a2105c3b986c518b20b940058c26899b2f441d884cd082e1ecc36243b18d9e222418c801b00de0ec413f47b382721874309860b0c3231640238841001642f46258d471a5e357462e8d211a1601440fb87b297a3184c38181390c3a290c09c861d0c261c0c2a146c599620a8468544178d8a1eac09c841717b201bc85e8c3f0c3a184c521c4c90a7d105e36286cf027218743098417076a2f4220bc6c50d9e1eac09c84cd0c3a184c521841717a3226413f83190a85105e3d58bf717be06845f584cd17f6086c20482170822105c1eb877318120eac1ca8bd1033a01245f7857717192f4636284cd0c3a184c30586190b22131426a908317a214e2521cbeb17f607bc0d084090822182c20b861917aa083452183d70ee630242ca83ad0af60e5c51c4a4383422fec309861911322fcc2dd85a114891b163d584cd17f6104430584170c322f8c3628bd917fe2f540f48beb19120f4c1068289076e31644208c150b2615e45214bff8f562ffa362c7ab0d8a2ffe6448bf7808e3162362c7ab0d8a3224420c04b18b11b163d58bd5099a2fec5f78bf719123164005877317d62f8c10d8411082e08641ea8c0d03c20ee4362859d10812fde3d58409082e32241d682e5233916be2d78c8c82733064035813897a701ac5fb413982722fda2d7c7ab0b5e2f4c6088c6097a72fac6278bfe8b5f1eac5e984cd18b20b940238043001600a40258889185616bc5ed87ab17a631046238051184635046828c2f03ee023c089807b10921f0469487cd21fa1632611c051055a31546118cf71a0207cc34f8113208d30ae5e9800b111231f2266c7ab0812105c63584cd0d6a3164172804704d60eb43bf8bd31832187463584cd18b2002c3098c2a988f342c1568d509883311c1568c40899b31ac3d5861d0c26322460c8c9d17d6313c2668bfe993b31ac3d58c89183218743098c9d099a318264ecc6b0f56322460c861d0c263044266c4cd0a7532266388bdf17c60a245f54c8781fe051263ec6130c3a)))) (q (q (ReplayFast.packedGroup 6 0x1840328328a71b1c2c1418328a71710541d082f0a7130d5c1a08b5ea70f129c8bb804505dd4ca621b826326514e160098025032d4e0e22b8476a7031b54386537fa5a61c329bed1fd1d114bae31d845106f20f549b3875903424baa9bdc70715254de60528222a6ef183c9bac0bb01354dce15382ab05223c6a9b8c75520214dbe846911aa6db15b43b2874d24754dae3ce847aa5d3114431d92e9248d4da62f285bea63f114498f536786f20f4a9b2c64726c14d8e0d48e30a6c3090c0348fa6a6bf10dc0c680cd04554d760459357007608aa9adcf9b188d4d6672d8df1060639da9abc03901154d56846823ea6a74d3c5f682a918014d4630186070a854d3e5f48cd7055a339a9a6c06303ad4d2e66b8cb9052a2fa281ad03520fa0bd29a4c4b51aa7190c29c4d4d8c523532609cd111aa60ab460953478db201ac81053459152311a9a1c06101160034087534187d206947128d71267f42c48af4d6d8c72114462381b125d135ae6b582a1052a39026b5cd6d051235aa6bbd33f052e0a546bb533f9cc60ab46b6533d873e108299dc5e5260d4cce0df933317a14ce60af820ca66f3c8c6d082a11dbd4c163238243260a3e9a99ac2a31c814cce1eb86d9204201ac11f5331886e098c0c683a8a65f09d41f48d94a65300e4177531d8eb21e6a52ed31d178210dc994879d232a4ca43ce931d178211ec52e8b0b175a112498e8bc1066a0d7c5b88dff259f039c8bd8707259e1fe2994d329263a2f048d1931d17822974585835f16e24cb62269320a65701bc444532994ba2c2c98e8bc1204a4ca298fc2b5065222940708703263e306a994cbad08924c845b84a5da63a2f0421b845714ba1e7423b5327801e077252ed31d14ba2f0421b932388ae11ca52ec43704324c745e0845726460de49698993131e0cd41af929516e22f3c22787070c6e4b443b58cf707ae0f5445681cf04e6222440a830719262972991d31d1782115c21b932308e54c960328282a6472eb45e08457066a0d7c6ff9323202a4944037823ea6472dc4383844708ae39741f48a610c8e31ac7d38bcf01c2311c7d5830c9f3b3e7467b53218e0e45ec98fcf9d248d4986930812ea63b11840cf84610b6229841f8931b8f523a3298cc63719ed4c5e0d08fc78b923f1a98ac76d03a60f5a83fc62920fd4bde8fe92f6a62718ec818531180de43fa987c62b22014c3645385baa60f498c7f8901500de16fa97bcff124a214f296bc37925a220ac3c6930ea5ab45ec58552c99c3e0772917c3f114c1387e1bd8153075137fe97b8bac9a171c1c9174ce98eb2312a41ed08d1f4d16c6222898f132637fc10b8439030616c45a1842706a24c1c41e837919d20ea43a9874d04b2342c5b884591a6a1e3c3438e1e9a170acc96b8807059920f65d68dff0b622d0c0c1844507ca30fc4188f9f1f36067c5d68c47179e17949868b0b0c76312c11c87590342342a2d8c3571bfe060c964843924062f2410b8993131e20f41bc8c4f25aa33a45e68b0b0e9a4c3c5b8819f0b614c3e1bc882b08b21e3c69a45b18c760854222917b01ce1fe47cf87fd19da1f5440a88310eb211a423583f5060a09cc14a83d9024e04b40e385070b622f3a41ecdff0f52067c41e4fbb8bca4c3241ecbad042e264c2228fbb182220f44188b0b1f3e3e6c31d85f90472311c62581a1179e1d646854fbb975a0f942228b7125ee3eec585917b01ce1fe47cf881510620c141fa84629f7710e47dd8e5d0c06494480a81bd04814c360e0820a9bff04446ff8b4306a21ea40cf90d8a5af3e7c408917b25ae2c2a985c75503160eba984c7e724e537fe6ff93090f52067c96c53099bfe2b0c2148445175a1ea40cf835d08d220c47cd8c47179e4b6c5858c3d1d1937fe21b8ac30852264c4c7844516e20d146ff837925a24b54585917b1f3e20c40cf8468a60717e41084dff975a2dc41a28ac30852111498187a9158610a441987d7033e37fc1134d2f886e34bc1d44dff975a0f9497b93091bfe044c6db5309975a4bdc1f291291e454c1e04e80a7046618ac5e45305836e4232981c3e508c50af615e86eca60314bc757526f891e49ba97fc4b509d137fe6ff92511e454bf695a87b2a5f7057c11252f988521eca97bc27516e120f621b845d107a326c7e952f580c201a41045047a08e22c2979c4b50a794bc644c85bea5df0714976c4bb0b7d4bae62592e99f3a08e28cfcc4b233e08e2973c6050c2a1492972c5f904194b8e3eb835125bd4b861668259075d4b7e4198468a5bb095c907483d886e117491f8fbb017603343018609107a4b140135005a48e401460d52db838231ca96ccc99193620aa96bc45b17a206fc139830501c208fa96ac21908b606fc1eb876b25a71e3c15c8420a5a310dc1328753075545ee31d917a877b0ef41835111837a4442967c8150619480e0699202a59b06840af92cb80ee081a964c2650ea60eba7e7cfcf0ff14b1e0db91faa11b042484650f1889a08ea085c10b21e14b1610d837b1f7d041e2f1820e8203041c08052c384c6061c1d75281831a4a027f2c0e7089a3f92960c2751cb94afe40687eca57b098c83152bb80de408295cc62d0c3d4ade0bd818d004d4ad63f48468a56706fc63950e38c4e438a958cfa108d14abe1d78c710b2d4ab67d0823aa55701e46bc52a9a536090a953c5e11a15) (q (ReplayFast.packedGroup 6 0xe04187c74b20bd0c361879114855f0c145c98b4304b60d6c15792cd05a10abe228863b06b60c145c9842d100e202c4078f9f1f3620147c687bd047208840d0815f259604bc395871b055e09cc18652cd88a218ec1828b931686096c1ad87110e4e1bc45e492cd0f361d642fc854f0f0a461c72552cd88a218ec1828b93085a22a445688af0fae1f543fd8221025e4b3411c54119f3e16c2a07c03d04dd50367cf8f9b233e1054802430d87b221ac3ac8bcf0c6e1e6a184c30d07f60c22a05c76d038e21ac2c69368a8134f6430a9032a80f1d1c3c254058ea21e2aa01c42d02de0892a00c43f08cd4ffe5c9835b16864b5412d8de5213e3b82802c45120094ff601d81949aa311246a850a98ace42a29fdc6cb0edd4fe63eb8224a2ab012c8aa481d8fd620741cd51ff836218e41e391ff04714fde007801701154b3e5b8844f06b62dc46ff92cf16154e4600f801101ad3a169c88e84a7eb12342438590a7e7010c02083a8a5c34b8441853f1884e0b3a993d3c7264e03629f7c4b50a850b4e21382d2a7db1b9c2a153e98016065a9f1c3ad008e0eaa9e3c015001603629a0c02100260352940c44b187b30f43f34c3f8c76114411c4c1b88a230f22d8c45118350c161828ff30b61166631385250c2a166252ec43927d51c762fc84f08b630c149a0845906f24a045e085b114c22c2c2218a5d16861c7441883f1187d1c7631d8bc108863e7c60482390e3a2f3a9a0d281178216c45308b0b088629745a18351084e2eb41f393e908c54bae9e7803d07514a06218830508aa4d0423b879d23460de4585811125d6467c13c87e7278e4a049f1821726ba4fb29f1ca5d168649cc56153c7860a4d04218845508ee0de45858a5d16864f1c9f58ac2a6830c1422a843108e611dc19a93410f3a4f8a9a0cbad16160444530928126814f8e5d68b0b1ada2f3c3218a5d168617949f78ac303063ef489d82110c0a2f2403b8c610fa24f8a9f7cbad161635b45e785e50c86112410a8a5d16860c1421792730fce3e7c7cd8c6118360efc923861501c2208c38182b127314fb65ee900c8e3b068438e53eb8306462491f53e99f424c4a9ccd39906654f9e37e8ec4a7cb0a5c6d053e38a96029c09753e1857602f488e53df8eb212d49b453dd896a4c36321930c960f06a40d28b06a7b71c0c070832ca497492c19653d989363fd29ebc6b10df1099e0c68267075d411e8238798a7ab0aec92253d384aa094c195472f8f761cba9e8d1ff0785473e92384510c76473a9e7c3a90d7209b29e6c6b50df14f2e3b0879aa79337ec3cc474d86f21d4c3a68d34a18f1e3c86353c786f21e741828455233e4c229e2c7090e161a629e1c5670baa4f06313849b0b214ef67cd93bd277f1c0c92353bd889208547cf8f9b18360efc070882305620cba9ddc1cf0392009a9dcc10d18e64ede9c6806f06514ed604e9244877f112c31d8c4b077e08e28c8c78d23214ec60208043075d4e369c6832ea50301e4530526fa4de205a900c62b08724a028f8c56f0c3d20f63238fc91079205e21384688bf7029c37885fa8e031fdc0fec7e503f914566508439042e18ac89d886f0e024802182cb71060a47c43ce93b10f52115c21c8473066a1454159864704863e9c0708103131e264c22787070616205c40a87bd115a4ed498c8bc9179e21bc94d5201a40234729dac0a713554c5622d931483231d543148190a3131ae48c483a8a643113c9908b0aa33f18ec2288f9f1f36467a35cc3a90d720eb29d9c6fd1ce94eb63ac85c2a45f116c1ea51f1a766044452e91f1275a16c491783671cd94eb69d98bc09bdf0de46f751f1a3e24eb45af53b3860a10e49c193b194ba2d0c5b88b0b06760acc685c44f01ce342a0c8c1911f49342e685917aa75f0eac35a9236a75b0d1419d8b32a74f111423452e19f36312a6fcc0db1bad0ef695f82d2860b0c1456143a7889e20441de4305874e297496a93a723e22dc4220842914ba2d0c15992e11f3e084c8bd882316160dcc3238df908063e9c0708304a75701a40eb53a985660b327d2c5d71f494e9e5e0843104260e9c5b883490a2a10bc15993a706e6113c41180a325c310bc3f3880725f64b829d3c0a31bf310bc1d583ad04b237e497d43a782220e9c52e8b4316e20cec1b687a9033e39ea182d273089e0acc19d87e70fda20443ea880d060a049c14582cca74b113c383830aa747115c7d353a18c4e14721d3cac316e20d2428a82b3089e1c1c1d3830b10224c221d3c3a71103115c44052798b1a14f28d3cbcf182a2eb21d3cb71074e113c28a927915860cec0518a61161601e407381269bfb191c7da488181c222026fdcf8d115d37e695f82cc8a2b29745a143a794ba04441b583a708ae3e5a1d3ca5d02220dac8d18a5d16e20e9c088836b24a2469c5d643a7822229741b583a70a2a2dc423d877b1616039c6fd8df9054637f296acb4301462b0a6bfcd951afe0a8c6cd4e49a6ce39241eb52798fa23e7c96a43a794ba10c408886b904da0e9c007800b007a49e41b58472a4f3114c22b88569aef35dc6b88e5d05323a1242bc211040e17940f0451586820d3458a44f390ae1f5428a812b09e649e29cfc7e908cd17ee2a58349089e1c1c2fd539d8fa604ba9cdd07d0016418a9ccc8990a854e5e0de911aa72b10a49c9c16704494e461468e5ca71f) (ReplayFast.packedGroup 6 0x362277cc18702ee42326dccdb91df20a341528d989df3361c14c8ed69b733be46dc828b1e4d35ce7868dd3023e35ca786c123024a358a6d2ce6f232635ba6c9cda51e123c341568d929b4b52346d282971b45523614c82951e71522e0e085e30b755226034806b26cd521e1448e42a90b276c19c89d0a46b109c4954c3ba46a30eaa41c439042e483e7e9920f08410bf618082fd1ccd52064178654987730ec587834d13b148d61ab9234a8ff52041ab947ea90326ec19f89c0a8ff0d04569499581922652a3dc6350886516632a87f30475504e564834d13814ffe511823aa6f7113460152a18882205c56843c5888e0f1293ec233004e18140ae52598c6a110c93e45438c2a150a926c82f0cad48d619f834b1391488e21389d4a26b005489a4c3b868230ea802cf9b1f3e0ad41b08459200946fe3148ca2a23303f4948501b802e002c0ce4fef81fa4a4a56cc4f90196154c80d4acf99761fa440b4809a446202467b4389888218ec3d08353084a0acc67b88a911622194a24883b27e20e242324aa988b62fba549c0af0de24a82183c337060d0b3e1678b928e5f1cbc45642cf859e10d41578aa915262802554caa9059e10d4a3d8beb244e46fca098fef159e0d3c56c4fef96e208545d68f0716852b665678ad915de2c0412d842b0f360acc37892589e0f112c1a7842b28b12aa691582ce9527031c1b2822b1fde103c17782f5008e47ca542d3130ff22054383834304ea44649e842cf859e2e4a3cdc34f0e0e4932183c2b3060d19fe0cc8e06859f11eca3d8beb059e0cd41b28363282629cc33f8aa9150a2a4c9bd842b27fd19fea3d836316e251ec5f582cf066a0d941b18a7328262d0c383842d056620645d642cf9726114ca3d8beb14e619fc8ca847b084610cc19a8363161618ec2288b7116861c1c12d82cf2886154ca3e8e4b0e4e1c8c67b8f01115222b4a248815071a4b2c3b98f06859f0acc167923510ca1e6aa3ecc712462427c2905259a4b20b3a78fc5f11fee084233fc47b28f60d941b1947d1d1a2dc45a1870704b651fc135919d04d219f433f800b010640843868db31e3e0a647b1547f9de2511c77787272886154c725547d95862984a3d8beb066a0d941b18b0b0c76114c539842d16e22d0c159870728fa339240ec16f103a500a9e8c451034a4f425f5c64708ae2faa9e8d3d1262551f622787e70fae1e6c411547b855e2802a3cc375289151de0e1827907b151d684f91a1045549b60c282329433286493654698c5208c2a1cd43928d21a629d5c06f20012c1ea3593aa94332c1c50c54738c52164aa38c0cd28df06041154df19b9a35bc0898df0a8db00f4045546b803a005c0875469882e008408754678a6e14bc27354658d6e1d5a3d5c7ab05ed1d063a08384a3ff11248ff51b5885a46d2539c213042a29caa31c6052155514e315818128a53ec67d88c46a8c33eac184545f8eaa479aa2ec1b1101d516e0e28061041d4aa632292a8a87b00e410352038876480a157c305055e2e4a967c1a10eb20384381927f27dd0abe96782af1d1a0fac5e04c558c5210ec0668c54a81b02949ce87b2a79701bc7ff52d588ae44fa967c2af033d497622593caa2f7113c8bd42af86b60abc219925d21be2eb41f08e6ca4bb0abc219835f232a4e0c96750d987c24b02157c2af06b64974088846121b14b3622c940c8b33461c918909f04e246842cc525d8f420abe157943c9f83497423b42af855e4b345e08b43060a096c7e0809d1fc25112966c2af1686096c18292d51f83376c84f8e58855f0abc0cf8fc108aa48a27e0c43502220dac7e090df259d0e2e12d8e42855f0c145c982af060a2d0c96a8bad04b60f846e7909f1c890abe1c5830502222b0c5e092d5232a11ec20292cd17a20abc5854bd197a20c5c94952cd958629840b283ef25990e2e1828b9306b604441b5838aa8b31c1c9ffc2b310310e2e1828ac316862dc4159844f07164ffaa2bc831102d51563218c60a8a7033c11654519fe62c2aa27c1d318e5509ea138b92a89b445417b544b8eca15b42dc5397a11a4e5c013473f8dae1cfa3cdc8a910261e6c3ac92caa8930acc21587b09f8310d47e053ef8c864fba1c8c8650f620e4416754479fb61b94a0f54458dfa3b14a21cbc90de22d0aa20c3ed23723392a1fc52f220150f61828b92a8771ad437b5439803e0064087543787c60f1aa1ac7d719c91d0e3a1856f070950ce3ce91bca8630e041ea510d8c064432823c445208d15c62b88744a0db112c83683c8a85f007400780d6a85b007406b542b9f3e3e6c802447d821a11f24d5c3491355342e1a48d0aa79718dc9e552fd88524bf2a14c7d72805509e1ef8baca84b0fb49cf8ce4a5970ffc1b992caa84706640b38e08a84300e406b541f8cfa1c32a0ec1a9101d506e1bf83d6a823504441854199f3e3e6c2d8924701c250621c5c0a304260e2aa0cc703066541be2f8820a871741bc1c554178d9a1a62a0ac40507ad0e2e051842f04260e2c1104fdd9f3633da1c5c39307163f74166506f885641ba950d223257e4a82a09c44f08962d521c7c38f059907f60fe87eaa59b373c70491078082441a837c7e70fda208c406906ea5970f541398306a0df0ffc1c482cc901f112c3b0906f188d1ede0b0816b0f6d202e17788058d6a503a3dec27906511cae0218c9c8e37))) (q (ReplayFast.packedGroup 6 0x15e42bb8c5322fa33c2388c6110952185c3ac85b90e22167c1538d028e230d6c4614675895e137c36586af0f1e1e3412886df0d32004c64e867519b60a9c67c4675870e01dc38887730cea400c9a5877f854e0a4465e46758efe0a9c6718cf118c607dc35285770ce91dfe6868d0318ca1a942bb81ed0ce91c4667982a71a1d12bea8d93cd09be1b2c357878f0f1a182412886df0d32105c010801304da32741718193095e1c4446689770efe30e46128889052a307a3bfc5110226348c2978c428e231e3c6ab8c35111214bc3868ccd18920bec363808f02262462257c6c109be015438384af10963f9c3bf87750ee62f5c3888d1f1a8a430c6ac4bd79a4a352c8618d5e8eff137c25486110c2e16e426f85551306262c49d89930b8e0d7c3cf87a91a951b2e35786cb0ef3153ca8e46cb89c630145f886a30efe302c5f886af0f1e1e34304861704a22f5c60786cb0ef21a642c88bfd0aee260a5ebcc0b17e21abc254878f0f1a1844304861704a21d645eb87810b222ff42dc85770b3e25ec36f869897af1d6426f87848eff2fc48be877f17ae2ff43b98bed181e167c7ef551d8f1e1bdaa8dc61b0c124f348f18524aa33186c304851f099a1472a8bd3cd08e55406a0b82510d761b6c664829119cd148e30d8609108254042915515a79a336a401cbe505262fa213bc80304ed505e12886af282d1b6e3c7878d09121b6aa89c59f095508f6625863b0479505e3c7878d0912505a7a5c04305c604cc7a55511852e33329e6c78f05ca4f32a87c7690b7154360fa85ceaa1717842dc55098f1e1e3412884870d761a62a83c7a32435541637889fa98f310d411547638b3e1b0c3b14155873e05521fac03b18f107f60b381fd27250c2e220834708d20fd418553378e0e40aa626c4430c6a40ba449c64108ae090a433c4f9189919d68a585a10cea173c3a4889310cd364699b829505123642a81c2891e2954061718c70a9ff07b42d085cea3c70b8c8f150518d8e4142a7ec7751d1953ee6b594f99c8a39741458d70a9ef00dc1304ef39e7e15dc7984ee99de63ba42bb8eeaa9eb0fac23252b5a56a3e1aa5cc5c7183136d6a5c921a9b5736ac2bb8db4a9e718d43cf8655204e312aa78c6150c0e1642a77d38308f610cc1b554eda9da362c6d882891b3953b6a7682a1052a3b6aa76ceef05163c725f1c63317c553ae0329020a7d3005c9f452a988ae4aa2a74c1a508920b5294fc00d0016021c78f50858bee4212876d29f0dee1e3c87654e7a19208e2a0ec375283953962aa9036a823504423554e386a6205a8f3c37923cd53861a98464905b0acc4168cf6a9ab10b411253d580d6407a9e9c44f17cd460613f90150cfa4602135c26904d6002c33e82829ff318a47fc4d418eaa3502963c42929a9313e21a93828e1305e496345718872313a20dc10527a90e0e1c18570857b1c2415e4139883604e4377840905e92fce2288bf2892b11fc24a4819888e206252cd3d314b149ee31d927aa383112c8e042f980d20be23efc47f0fbd537e55b85c71569533e2258b4ca7eb10a4a67518d81fa052a814c6332052194a0c9c75527ea064c70b918d0b2d53762178226a9b7071c86d54d98fae528a6fdcdfb1f0d4f269e48226a9af3b649d354d5885e2cd2a69c18704c60ea2a68c01500160372a67d39f044d45a60bb91688d6f1adc253537b81ce4deaa66c4431811532e0379088a083110c82054c981ce43c2a63c6110c3614faa62c6430b75150e3068542a9871fcc32a46db8db61a62a60cb6d0b8e2dba786cbbb0b8e2efa6f8cb091b83171c5824d658c6a1f9c3eb8f9f10f608ec08e86549ac737c46b18d65023e370228dc51b1e1952fe80185b8a97b18cc81754bb885e0892a5cd481115d2f8e5f18654a96f18cc6168445205152d62068403075552ce0c18210a963195c3d6846aa95f007400780d8a95b14446e954ab82ae065aa09c25128254af621b82f1257a0bd2a54c5f909dd4d3e222902a85570aac9a754a78c22186c29c50598862416283fc43920fd44e62b591388e9f0df43a74def843237ba9a9c197075d0aae9a982a70556341a6cdd2b708d9364e6cd8d929b4b10dc13192c31b4a0ea2a52c09d294710a4113541384aa0bc282fd41306ae417a93ec439256e4b7493e54a18dde04e28b4c56f22d1527ea4f8a7d068a29daa4fc35106762a2aa42c6ab0d5e0eaa902d48513e10f26225920507912936a4f8a4d0b962edaa4fc5cd0b8e293a9c5d38b14b6172c5e5538b8b9a171c52f53738c66194c43c8f9f0b62271a6d2c4372715265e4cb85cd13892f9e3198be69ae735cc6d24d9ba6e6366c14982a91b29366e9b98d9b051e36baa4ec43925ba0eb41d58251256d526e315851ca93311446015497850a16e2a4ac1a105a9524e4dc89a51976270aa48c6350f7e08daa47c0c5004d44e61bd9138a2d30dec8b4548d83b60572952c44308d1417e4dc834b28251d3e3a7905e9d0b3a147225193801a002c0875161886e458289bceb11cc20a5c7414f2780824a9278dc7d719753c3635991369ddb39c473082871c99358e08c81151ac53b662148427150d1fce3f9823885ab18d416a82389b13110c9564d7f9b123bb476c828d054a35fa776cd89055a0a5c6bf4ed99b060a647694d899b123b6414482a11afd3b6678d828b1b5d36267768ed9052a) (q (ReplayFast.packedGroup 6 0x15ec2bc8e96895f188433342ab8dca507c37b40038556320c0019155095e1aec0259370895f000c257804b0d764042257c4af000654248aa83870aea135c26a84c1096e2fb46838d031a1a33ec34e80550962343c36c8299197912de00184d509ae542425b86d919160ab414b8be4896f000c26a9155203212be25782ab190512be26980028557000c15584db0006542425786d70a8a12da257c4eb095e1b74001901922a913ae155854500061aec243878f0f1a131c33a80030a8a45dc2918c13095d12c639b90bf20ba1d22257c2ab0006137464544178eaa0eb2155c2ab00061aec1288417095e2fd4a0b852a895f105c1558003095e540466e82a719f512be35e84178556105c00186bb04a221046968d09282e1b6ca888d4e855712c425485450f1e000c243878d0d7619d49a580032a120aac3bf84a90a8a1a7c60042ab8dba0aac40144178a8a000ca8486bb0c36184412884af096213ac20b8c0117d214ac29c86d50a2114ae5f48c010db6144220bc00318e21bbc20e840b09620bd42a284170a56000ca8491550096121c30d86110832185c128853b0e1601840988093021e022c8098ef92222057220bc4170a57131c00144eb800615142759508896315140019509096213aea0b869e8963000c2a2852322ee186c30884b109d617b466c84ee89d712c400191550a8a148c8bb804b081610642f684ef28be451c63a8c8b052e31ba25bc6d1294d12c600185450a4645dc8aa86bb090e1e3c30d841f0c221824128873f09864062257c4af0006151425895090d76094425b94170d92105a25bc07709de1b6c48c44b18dba12bc03b85450006542425b84ee895f01dc2a2800309b2130c2578523183a45da257c00309b20aaa20bc545294d0aae03b82aa8007000c25794170962337420b85452a321ca46028d2c896312bc0019417082e1514a8c878f0c36184437f8d2d0e262ff469844af800631fc25784b109d514461498be4896314446478489082e1514a8c878f0f1a094435a86ff0db61a6436984b08a231c5c20b44eb895e105c2a2951904a2353c35a86ff0db6302c67344af895e322a258ccd1052633ba257c723082f000c258852b082e12bc2758d2a895f505c2718bf4882f14ac25880030e2234ac36f800319f612bc128878d0f1e1abc34c801322ca009401084170006344c153829519ba3304a8d83111aaa0a046228c2906c2144408988be8e23505c645852b8e2214ac258472180c6456a295c00318fe14ac649471189621c3c25746bd8dba0aaa257c003095e34b435a8778895f0944a0b84af1a9e1ad49e686db19ce332414884eb89963002257c4af083a104c60990090b1912c600182512a32349ca0b8d37096234ec35a86ff0db633841498cc48963000c69394171a6e13ac67f80031a4e505c2588d3689d71c3c69f44b185520ab414b8ce117f24124662400389621af4001951909521e3c30d878d0c22094446184eb0d5e1b2434c801322ca5474386853b110e0c74086871119d633341478d088e23104c285890d0e4e4c7a275c8c30d7a000ca8c8c0509d6353c388872919cd1c466028d4f0d461c4466487211e96303c61844eb800612a460f84e709d600f44228061026e224260fc003183e230a605cc0b1991307e254861b0c2214ec4438c13982632e41548cbc98270a4c14b8cd6981f432c0c94c0b851e341a602c78f28751af600195190f1e1af468d86af180a1bdc68f4c058d7a346c0018d1709521e3c30d86110e261ca46918cdb17fb1b24386831d0a75230e2548003294d211600187218952186c83d46bd8006345ca8c86bd19b61bfc3918d1e8dff1e3c35a82e50dfd1af61548cf88d3f1b24a534675a09a529a258c0031905064e0198cac800719d42e28193095213b40c98bfd22fa322c258800318ae0a5c1548c5118a64f348248c5b0e1e317a258c193191633e46058297055232fc66d90490e1e348a001c1930cea2ff464586bd0d3e20fc81f84b1000621144618771197a34441498721180a335a422d5131a1d000e0c98675007a2ff48b9838719161a7c41f903f108a1f740fa90e5000643ca5fec19319162ff468682970552334c67893cd209235643878d5a980b4f346844bfd97fa31bc14b8c7497fb19d42e286170c1216445fe81930f0d2ff630b84a90c2219d42e290030b76230c6028c0b0aee2ff2605ccf91a3e0aa4a8a4c058d7a1c3c3928c050aee348c8248cda980b1b2c63a48c3a006319415488c318c61c3c8248c6897fb16845e548c398c64f3463346cb83de452a33ac6cb0cea340c156829705522ff46638ce3279a41246a2870f1a9119d633a84e10d96064c60982ab279a1c8446146758d9619d43bb8d0f055a13846074bf1a19632c25ebd3f7033519d65f884e10cea064c6028bd7192530165f884e1032635da5f8c6750326350c6a48bf119c60aa46814bf18e22331c14b8d0297af1c44155491999920a5468347118f1e0c649c04675832619d4388879109c2304a388c7590f1119d636586751a061c449e682a919c51c4633a86cb0e1e351233ac6cb0cc61ea433a8710918734241568c048e231c3c64746cb8326322a33ac40b0826545a257d3cd191d064e2ab84df0d9612bc33a86110952185c3ac85b90d5e1e3c3c6860904a21b7c34c84170042004c64e81930e22336c671859f12f6) (ReplayFast.packedGroup 6 0x10d4393801b002603642be8ce306d60c5c136808b29d915f634886830df204d4012801b002600840a0836304da0a04a7640d9886a04d406c855719c503662be84350e4e04d4012801b0026008406c8c79033641642398457186d15f609a8c650c52211c09e813f090e12342f6859110ee15f2632c8910c5210d401091cc98a71144604498380f20d3460648918a9e04d2393c72700261a0c1368135004a006c00980211fe60a04448898298030a247454a93862e2a4a4c1ce451c820a5c6b584e31c9d22464488e8509c653e2448c289054635ac2718e628e4f224428e81350a8a33644c987270c663192448c0130d0609b428e81350a8a33644c98695090e31f462987571122137c4c1892f129a096c6008e470aee3952448c01b002642844488787122a33ae3ac94f298a7004c0108c5299cf3f0423d4ce38dae12240109351239920b6227882c98cb24149438c6499bb3644746451d8aae04d609a86910d06122c243851d0dae122483a4a93a82a485a32cc435242d04d634886830df604d454945398de2341209ac4890dae14f4070848b0a72191c09a85c519b2264c32c9499121b336439346598a8e243209ac487091213a4273918f19b2264c45f86d70916122429e9349090e13a466c8993004a006c009802101fe04dc14086591dd903660098021026a036266dc99319b317cc4604cd79da63b841488d8299a704dc0004cd181f63052664c7a3269d331e8a694cc998b10c486f4cc18c661e4a65fc44b2055304e6098ce4997b03848e746d581f61b5265cc433264532c63d1896a995b02740a44c0f8a1a142c6eb4be98886538a549cea912ef24bc378897692e3110423448d39d2252b4754451d8df21472401c79f12e11b5e36b85f313261c9c34586910e1a200c46986d70b8a1c0c48a897188a240a2428c089029509de13b885092df027411148038aaa200a47ac16726f1200e34586910e1a3fcc4c985450dae171438187271006195a46fc42f1525200e43c8f9b10051076001841d08160d7c17848d38912122c323810d0a7522d67e7823a8daf230439386d68db710d492146d78e061a44345870d0dae3fcc46089930db618cc40188af0ff620bc62e88c1132618cc2448487091a24342288239034253144b88c0911be3fe45f4896e9007491c48a46db8d221a0c245848710051b5e348868b0e1a1c0c36d8ff31182264c2448487091a153c27486d701fe022430991030c5e190c6568ff50f3e009400d81d91182264c5fa88791f36426492388d28daf1c9c45a899311ea1b5c75748f5a04a1ea245ac6910d06121c9a086f90a411b6e46089930db61c9c45f86910d161c347f987030c6640ac32a83f308a221ec45a88f51f9a243236dc48d090e1a2c348870d01fe12242ab910309d2022465685931fe6122c29d8643120a303c36d4cad804a004c243848d270a385c0ca4c8f886a11ca645c44308523f0a45fc547117d320ea668fa1254532062148c4c98ff407ca7d4c75891a1e941ac83eb08d620cc41c87d7105e3e1c62e815f27b225da634c85910fd319e3d6846698cb2334939892e98c73c6c43d4c5f82de310a62dc6511fc633920fec1a903f9315e7cf94c898a744ec06c923e98a31d542f88d46987306142f88c38989312242468c28988b032483f4c43896e383261cc487091a51ca61ac431241130ce315926698633b9476e82911b1d30a6322948a984b022410847e98fd2089260fc37908a60f4a60eccbb18273f8c32b48bf8a9a22fa607c98302ce23ca605c44f205130162a6865491671224243854509d202242a688b298033ad474183951c992ff60d087590b7d2fe675c8e9b0af23852401c54f1006526a5fac489090e194c32a85450cba13a25f4c5c70ca52f9604494b292f7152432a491983423e12388c649091225ac48c89830b9a171c479898b29b6256c1f28711120a060c4bd87a91c3925ee24485cd11e6171c4c594db12b60f9424385791cf91c462e3898b0c6612242e688f329b6256c1f28429280220c47cd95070eb21c4248cc489090e12343aa8e17184e165c301890502be062c7c388f30fce172c7cd898b0b721d64474c6332a0d2396813864e9187188c2a890369183230431f86910d06122400d8013091600842aa94e50a761af4312862301c21bdc06b88e5021e0c74461868300260bcc8b5826e91cb1a442aa86bd0d1641a2461c8cd12ee2414497854b17ed230631f86910d16122424585590a761af407f870c908b1bc46eb42c98036004c83082c890073e4437c478f898238a2291c5231e891dfe22b91828cd3189433447798c0611b23a4c7a91d711cfe85a85808e4f1e7c4c94711891212348a246ff8c6a1124a6146db931623cc012801b122a07640d38e008daf153446646d588ba3e9a35ec63f18651aee31f861e8d470d74235465b849a093c3d8452b8a563204641865b1d5d1a7e1b191a28d3b155c34e465f814a46aa32dc65f0cb63f2234ec4890916191c07e853a8ceb111423346638a1e3a5232ec66312f617342a6865d11d1198e2e385cb11ca153432ec089118119662a389710b96153446f8089117d14ae3318c990cc6196432e8c9b1f91148e7a885a71c7514468038459203d13ae320866889a710d462c41938d46064a260c4c11c4e168c75044c18b42167c71844b78962382c2bb8e108963))))) (q (q (q (ReplayFast.packedGroup 6 0x50644184d899b1211aa793c6930d0a1be278fc25304a239767228e5d050e39b2789c25304a2521c72d4ef986ea50da776c42506b20fac2314ee580d201c48814ed3aa0a2752096c12d0fb31f6432a4eb5802a002c06b4e9f8c8612d43094a23944608e2687c6411a1d3a5e2208339159d3a5622183452562532273ec553220139562a48c4c9c8f069c2e582d49c7703f488d4e3588ba03ec11f4e278f5239ea712d30d0a7a068470ec70325d138462a290a69c1717848554d9b8c7e15443354893886a18948cb889308d936463238d839f4e4d845fe45bd8ade072c2de401d803a005c67f4d658b963062449c8931a5a32226afc6352991356e21480a325c653726acc7a30d210ba63d182e89aaf12d4a6245838b8e159432890b50b05197615a83291fa219741774d55856a02ec08292449a9f10a43f480209a9717cc6a24d499f3e3e126a3c567215535162aa866c9a87110c380c70104710ba62228be685bb0b7417484209a7f0eec1db8f129a7738f41dc8e349a6f021c04080269a6b1bdc37c82e7207134c645390aa89331db40e39368806700cc24c4d2d812601040094d2b9f4e349e20182308d0f1a1c1bc86890cfa2fb2692c351237249ca39dc6e50da61a622c3c73b0b0e1d5a691c4450c6e47142d6411b9d5a37d408d8d7a9a3f049c3e982269a3718ec6884d17893a033c28f4d138aa217cc88b4d1188a23e7c7cd85b10f3203843818c4088331064205800307521d5a687c6230abe19aa686c1b9038620023f9c6350fe61942009c0131f51134e00984d29a0f004c9544d0380264a7a680c0131b3533fe009949c99fb004c8b04cfb80264b7267cc01324f933ce0098ef899e3004c78f4cef8026483a671c0132905336e0098f2699b3004c95b4cb180264eea652c013272d31d6009911098cb004c9b7474d80261d3262cc0132789145600985149893004c9aa4c3980264c12085c013021530de009908c8203004c0804c2380264b5a5fec01318b129660098a5897eb004c6114bed802634d23b5c0130ed52496009892497c3004c94d4bbd80263fda5dcc013241929460098d0085f3004c17c4a4d8026449a4c9c01320b51a660098698804f004c013498b808e45624bdc77d075525de41d896b87be50024adcb870de22c824a6c003129a2fb414d8be0929b000c14e82a7194924ee3bd83aa922b1b3c992415782ae3f2c201846c920b110c21482270fae359496f48bf87da320a111c167044522ce1ae854d205d1ef60098459056a0de441592c5043a04e49f9802729121ef2450c08f19f90b4612d82d09003004c05c948e8e73004c06088a08daf38946b881e51c110fd600983f5004e02d40ca4487949a121a32ec0130d6a2002245c00f215d122639c9430890f2ee45de85c914a111f62ab84f085930fac1a5846a81b349ec43c401399b2264c23e87a30c66036436b8489090e004c3f388790bf20b2421482270caa02742a284e9011244bc45f42c981b217e4009887919b2264c23e87a30c661b5c244848b090e194c32a8545116613a461c93490cb9004e24480d908fa33644c98f9b11d21d647cf82c91f0a06849b485f9002523062d38e9e802733644c9847d0f46004c24487a91316168c2d38f6c806f0924353803724391c462129210883b0d4440b42c9922a0364164841d132617ac460441d88fa107438882c901b2004c2438cb10f5a31441f5894c883b10744824711883a1c44482441d883a0b22388c71101b231244c5471188fa1e8c16485c508fa18c4009871118ea2532486c54529010b2606c801319b2264c624863319620b2443c898b1f36311c6fe895a91e70ad4345452b81f64a4a246c379233d107661c80d98026036466c8cb11325036620e8993118214ac20e89930dae036220ec48d083a17140098710891b23cc23e841d0b8a122424685cb129a262c21283ed0c66111423388311f361a74a8389150eb241c2466c54d06ba52c220ec01312d61074466835711e634e441c882f18591eb661687ad00411c9e2a686568d7b450443d432f856a0d841974691884a1a4234ecf9f1f363e145fe95068d2b0cd4197469187da119a345c45d235d1a0e7f18c2c8ceb496484e8301205115f632286d488fb004c4b5441d99b61a7424486d70aae14f407f80e1002632c4319841c8593194c2e28bf481b3151435e4021885219d2009c0d900260d9466c89930dae0b24486863300421c9c23e42fd81c20bf223ec57d083b245449d8f9d0b610b265f5801380262332012c79f266d004e009845512ed004e009847d0dae1a44345868309121a54a1c854f0a79006e2288c090b964a12009c02501b20d7c16480d908661b5c348868b0d06006c009835f056a1c9c37b841d22ae0bc223ec97b19b2264c3cf847c92f733644c986d70912151487d88be92ef036421986d70d1600941af82b5242e474223ec47d12ee1c1c49d497788fa33644c9902b089e24ea23ec0d90dae11f2497c349089e4782012ccd9132615343cf8025127522963cf802491230d7c177487788a645e2140c63319ed009622793368043036481280250036004c01082808e4f11541af88a48afb038436b893b05fb0bf49ac451d834a1bfa09ac63312f5036628e80d90e4e04d42a288f3119a2414497927301461fb43ea929684db10bc9c940d9912225dc34886830df2) (ReplayFast.packedGroup 6 0x3a262a986a900b2087410d84bf1002009c252903a9ccf13e42a98d188e8b0e043a24e538ace17546ab4cbda59a20c2633c185240530f6221841c923b4c2c6388c50922f319c32948fd88062fba45bc8b711fa245c49b891d0692232248ec3350866379248bc8fd120f259c19f893691fb0d644b39025116f094c19a82c7123e30f419f88b7122e23f44839235197a394c22c83e51239394e83d92a2997b094c12a832b06521c0c65e4de183420dd440743018b620c04923497b92f6378217ec2fd12cd37861288e5304a6399c1448e8892f7100c349868d04ae094400f8ef11bc2414c3d48c4312ce0bf4803897b0c4a230c1d991cc9de31a4c34690669bc33784717c7a112cd3796349868504aa094417785c18b82504a6f0c6930d1a414c1288e5904a639ac1438e7a9b2b094c1288cd7050e0a746ca4ddda0c20b1a6c6c3471f66492269fc429088618d46408469022e4ab269dc42902de4ad2698c429256914c630a85310b71315e2228c569a1f1f5c43d8c5c98df10b43d9493d9f9225041f2893c98db094c1288ddd1bc20a246f24c578f4652f261ec3571a7525fe25a8d30804b15340124973896a1a72499c4251ca923be25a85428e5f1a4c346905308de100c12a825106c21cbc17b80c702761ea417e89330e0e094c733825111de363414a8ef091df0a241458db28e5f23bc173872f0d261a3482986850a7a44340a284c71a69242638392e891df0504618472f826e30c22a0c72f248d0ede219825304aa095c6368e6b18de461217ec2fd18ae24046218f6d0812102c21b87a11256111431e842911de11a4567883312e61f5c2a083b691df0d2c49543b792fe4e5447742fd98ae1a4c34682531f820bf494781c108ba1c3449b89570e0e3a2471783b71ccd0bf61298c571f82177c4808c431212118461e8403086e0bf449590090f422b3a61ec9090852095c12883a902be24444ab87a11a9e30f41124c9184aa095c6488c930841315e62b8d0f07e223ba17ec25304aa0cd417e91d71a7d343e62b8d0f1201373e07e8d458ab22252687cc430bee10a41298257130e18dc2228d451222373c6878f13080610dc1e9892b034208e43fa87fb0fae22bc65d8c4b12e6422e3ce85fc9e27310c214825704a20ea40af82250fce3e6c3d08c4a9a8b4754687c3e512ad315e4808d0f1a8a11146218429130e244431b8dcf1e26068462b81b112ad315e12885f704a6095c74593672116100ca5a893707521dc40af822523da1f9c62b88c89e271e845114dcf8c6e094c12b82510eb21d844ab83d907aa0684201823907521fd40af93f89a8b1a3434b91d50ede3a2c4ab8761130d343e621868d04a61a5c12b8d450ede3db420183d3004600640ec8c431eda10dc495890118863db421b8011003e42bc7898f6d086e004400f8d0f01ba373a857c0a3015e232468789729a8b008c00c8d4503ba255c4c388ef0ec24d8a6a2c2531a8a0f62853c62320c942363b690aaa0f720c47cf8f9b1285343e3208011004609442af86231a1e199c2f4877d26a541ce31a9030a0d310a49cf9394928716c49ed92469213110c21f890891fb094c12a845d20d123de319879891c3173432948cf91ee233c47048f791ee23f44a14d3f9a7e0d741a988b69a7f22ec69dc355123d0bf617e891706a624ca17ec33d068e247a163c47b058e100c17e825704a20eac129877b20790f0683983c11a7638da1e0c3c11a7e3c22839cf411a7e38f2773c25304a23b9ca818f4285fb0b1c22b8911058e115449b907304a60b1c31d88a9087a1fd411d936b087a1e6438182fca0e708541638453087a2524495947912ad1fbe3f791b6a0e318ec4164da79b4e24aa768c5611f71399626b84e10b2d0b1e4958c3108e610d42188e6508f60944129903d0dde00440118257003e1dd426e84e307aa255c768852101aa02240ca88ef04a2252416389009da309444ad825b1c070f841a78ee09b4f1bc44b94d819da23602163c1651c0e0b1c7014c3184a60944a7d48d79862235c788828b1b4d41a607d83289da30a547684da39b460a2c7844e658d261a148348e650df239d2732c6930d0a094c14386f91cc941a612886930d0a1be4728506184aa095c21994132942108246bc29d050e367a467c8cf11ad366e3118d9a919f05bc467505d8aaa425282dc561212941362f985fd0d261a1412a82512722404e37b82f691fb059447e4d4584a60064011825703b248bc0ee4c438be6539434280110cde18843128c4298bf1894a724c438046317c00881950d0a1a5c3ab8d4512fe23dc6214d4591de317e2fb8c5f0f3a3512808c79d23b9317e2aa8c5f0bee41cc4804c5f8bee317c80887a712ce10a41ab844508d220cc3eb92f9201140462fb866d04a6094472c8e6b051a0a2c76084e31af940264618972a00f1a4c3428f9108761bdca0948a384a6095c4514ff78c7e46c262fc8c9129217dc342801100461a5c1d9866f0c4218943ab897f033a317c4804fdf9aba30fa7e6c76123fd07f62e481fc91ef059c0b488f69a8718e40d38d429f970d742314fc987c20fac4a74fc1838e21aa41bc7b1106d3ea621694249f3b16e42dd87590342481a7b6c0110046095c12883ab07521d540cb4f1f9d063a343268e809e2703546e74dcb9e263c7a6e4c25304a237246e582891b9d3d460898d7c9e8b)) (q (ReplayFast.packedGroup 6 0x23c891402d8ef2090a015c02b1d7e00b408e8e78805b00ac75f915700563afc745915922b500ae0168e690056300472b402b808635ec10280510b8a010c6bd84d11d42463c128802d1cd200ac74c8e8b006a16742df90511096213c7f3900b00a6384c8be81530e423b2c5dc86a50aee00cc6ec40538af2543201ac0431af6138c0168e6909a23a840158e9900a6384c01a8bf11d9500d674581f51d5a00b47348035051e39e201ac02b1d3215e401a80431af6478c6678c0f029e19343bd8ece80a73a2c0168e69008635ec2688ea10d8e463c357843700563a6464b917d1d9615dc3658e310c3a32a488a8dee80a3010c6bd85c509a200b47348063010238c426085bf22863a2a021ce8b217a00b60298d7b005a0aa472b402d805a014c6bd8c9500a239e408f81191bb237d4021806b20f5014601680531af60c448f18df502263762016c0b100aa014c6bd802b1d3200b4709803501660c446fa805100f61f1480584df09923adc750857929fe2124718932b1d8d02ce73c80531af60a9c74540b180a635ec74587c1005a384c0158e9900a635ec75680b31d160a8472b8055006a0c448f18df51bb20144047850d00f61f0c7f387c9092e02c4339849481673ab46bd812502360c4473c405580a635ec0168e1303e23a2a029c02b1d3200b47098035192a3f240328e57203e0bec0298dd900aa37d42718ead022e02cc73c90491d8e13444508ea0816737d46ec8ead00563a6428682c501661f2c4218cd480ab0c444438e791d8e1c7c8b0405380563a6464a8fc91cae1a9c032901f0d9e4c9422c83b5005a384c01c80530622221c18f813114b213440458ea109ca06e475b8e3100ba0152029cdf500a609fc2688ea084ff38c402b802b1d3232547e48e570d4e1b3c99283b5005a384c2548055040b139475b405589821f7a029c02b1d3232547e48e570d4e01940168e131d1613447508055040a3adc0298cca80ab21c426b4053907e0a6c81f8e79057e4124763402d8d9e094c0158c95192e01542ce829f005a35ec2728065264a00ec2688eb7203e1164260815304061c8465483cb004e0be47d382bb0c1a180c3078421013608a41fa83a501bd00b614f8ead00563a6464a8077005a09fc71880530552395c4c5917d1d1601ac76581eb02361a9403d87c31fce125c285850d1d8613346ec427f8d9e09fa14fc0550d9e138c6bd84df09923adc260827f873e4aea02ac29f1af63a2c02a8ea1062a163202ac02b1d320a7c6bd802d1d161b3c254805509b24f5480f92bb04fe37d4718928d03d61f1c26f820f0b7e28d450b80e70aae268226cc29f1af60e7e7458315992a325c15082a71cae39e40239165193a0c541cf8fbe853f094c032803b203e0bec14f81530e421344013811101e23a840468df500b6435c256429f80ca407c17d86cf264a116464a8fc91cae139475b803b1d16094c71883d703de0dfc013808d09c613447568ea100ba0a7c6fa831109af0a6c73c429f80563a64256884b109a213c7f387cf201632dc07685490ba100ae0158d7b053e137475f429f89ae395c0158d7b053e39e414691591cd1135e0158d7b09ae3ab4391872d1d86210473c402b805614d475f82a91cae3a2c64a804909b238c485790bd852a39a226cc02b0a6a3afc26c8eb70552395c74581f700ee32540d0820f052a39a44c5806b23061f061538e7885530a84745402b855235ec0158ebf0a6b0ab474542a98552395c0158ebf05463a2a154c2a91cf2333c761802b1d7e135c3918eac855300ac75f811d85523a2a015d16722ea45cc6fa805b217a39e4709811d0952325426e84d91af63adc015829103e639a403d87c1207e12b4260806f0a6a3a2c14d8e56a17b136485e84dd1af542f675b91731c2600ac0f990c109aa37d403b811b22ce014403d87c1207e41544248e69217a3b1a860ce131d6e07cc01591731bea014403b91ab1c6201c40378ea11cd2135408d90c0a357384c75b81f3005645cc0d080771d6e46ac2628074a35737d4028807700e6135475084c10f8f046c3e3518380ee3adc6fa91e31bb2044c26285bf0982268426a8144a2e745cc030806b1af6460c7345173992a45cc72b85351cd213746bd9183852a3a2a8b9d1731cd20c4473c84dd053a35ea8bac4d51d5945ce1468ebf09ba0a2c6bd5167898a3a828b0c4e31d59456e1568d7aa2b341247638e8b0546395c667870f1d85455e73482971d15219e3b3838107ad15a62b48866a29b1b84a024d27848208fc3018d26a297003c00581dca25f05441dd81e70369449e3d18a52a22333947f18d64a1f732c463950f3885240b2872c54527b9437e214883110663e7c3eb8f8503d20892865c7031ccd3db619c8f6c9b2b0cd46ca45318c1e14c220cc78d08310b7600182dc9a2f18ac68b48bf884a22fa4c5c0031315430e2189382a16b0f8ca0e494d929a4d2a29ac0030a6942be0019174a0f7000c8ac50678f3e0a02390c03b0e4116f632285bc803b003c00e506188a6405a81dc6a729ed402631d82369f93000c8b346af8d5e503a657c003195d32ce0018cb2872310ac1c84a85888e2a127e0c3f9259520f610c883c97db11645f64495806a12521c4c21507113ece89a93268e9b11643a64f6d888249ba789c637238136960c38da49a0310e4680479b888e1e6a778c45d2771) (q (ReplayFast.packedGroup 6 0x1de46d6828b1dd51de614482951b0d1dae76b82a11e311d3600c8195033602eca34473b808e327239cc43b046113ae3b082e884ef17dc275405f80be09dc82a472f8f3e1bee2a692888df31b949f646cb82624d5a362c6b10dce007a008c0111b211a9e00890fa8d4b00447444699802234b234bc0111a6d1a4e0088d0c8d1b004439d468780221a1a342c0111b0519ce00888928cdf00443de466380221ce230ec0111001004e008801289a70044269460f8022341a2e8c0111a0517060088d008ab7004467c4535802233ca28ac01119e1143e0088cda8a1b004466c450b802232c226fc011194913660088c7489930044632449580221d321fac01118b10f6e008851487630044624432b802230e218ac0111079042e008810a85fb004461b410180220402163c0111845095e0088bfc84ab00445f6425380221daa128c01117c1047e0088bbc81ab00445dc402780222942011c01117e9007e00886988033009c008c01f092a1e7400c8011062a047c1a788b68023094c00882fd0d261a3412b83d508b21c3200cc02300221a4c34682c7204a1c32008c2fd003e008c129801104aa006412b825106560f5406a811f062a0b1c6ee8433129a3794045425180460ec406a8dca823f008c1298251207a12543bd878105fa047c79b8ee11e123d0426e84d11de63cc41fa86c500be42ec85f43b18046094c128903d092a1deca5a82fd1146115449e8e5c85fb008c1298251207a1dd424a40d5892a1e7401188b7120e0b04163401f804612543ce801f0992372a00fc0230d261a1400f80d507620b1c2e082fc87630f6c06a801f0046094c128903d092a25043bd80890046094c12883b1023e253446b8fd3127a0e5422c89071b010f6e06a802304a6094481e849504ae24ea06ac4030046102c6ee8966803f007c4b38023200e0b1a00fc4950f3a007c16088b707b5007e0118011003e0b1c48f80d5117623ec1a680a318d9135e115822d08061336301824289930d2c45b4495804611ec1298251092a38bc264828f05363b7a264c25304a23bd41438f22892b008c24a43db8046372a18ac31507b6253a24ace2f1dcd0fd6011825304a23b8c78582891e650f6e1f488da876f109462b439f889e3eba188c55d02990bf6011825504a2437416342db887226520f5d0311f423e0a01ac2b32749008e01a82db004500d601a80230f3a07ac34280110cde47aa092cc0f1ba100d6011879d006a366c16d4035824a008c717803500461e740f586930d1a094c128836306ca369c38682db23d6443409b94ec85b71e7c4c7412583d61a4c34282db03d63c9c1b280230d261a1417e86f7024a188c4c742fd8d261a1469a42f9819218ac32380fd1a5509fe2a980c9261d008e0f586930d0a094c0118c3102760be41b2847108de1be41888e7d1b4e323413f8fd285f307ac618813b073e0be417e439f804630c41cf82fc874b234c607866285fb07ac6188137004604ec0a086930d1a1a1412982510df21ea46218a431b4e09fc17e9053296a1df444a42fd8022095400c801f19c60bf21cfc1eb026e0504349868d0d0a1a5c12b872f06c21c343d494c719fa310a17cc25504a210243d5414f8eea25fa011c1eb04a6094401a83b7004500d62ab81ea8047094c1288cdd004613e40f5813705f2137426891030a3d008e34986850dee094c128802307b613741624023806a053c128825505ee10dc61881eb04a6094409b82c50022008c04484d109ca065488188a71c2a164c467403583d61a4c342801900460f6c0a0813702760fd41cf808909a2139426e910320721bec1d2828929fa25fc4418da71ef637ac7b48f6f1d8600d471f439f87ea0e7c24a86930d0a180c37c9100892f3b041468e6a873f1a4c34286fb073d125684d8f27098e14821fac2511cb10f6e128825319b90f4e7f98beb06d10f3e2f9866c876f04ec66e439f874a0a347bb8de9073e3dfa1d2c2531e5e3c946f1839f8596143c491431f8c8e4332012c44f00490c561f283f111b10c46304860b1fa50be61298251058b39ac72c828d1d810a7e2f994e483d707ac349868d0d0a1a5c12b8e2f053e0b1448882191fe624dc386870719263b244bd8cfd18861ea2162c1eb12ce111471788c9066a094c12a825704a24cb449b82c512ae1164a0c88310d4611a47768d6b084625241e9872107510b1631d833504a609541f28c111ada3624418898701c23e7c7cd94190c8612d461f921b0636150c15fc1a127590a7e1b881eb919207ac4c7829f06d6115415f8ff312210afe319879f0a9a094c12a941910f2195214fc43306be0a7a0f5c01f03d610d4312829f06be4734154c55b21290a7e349868d126e1c34383897b192107ae0f5879d12022324008801f053e24ac06a80a31b910a7e219904c83d723243d38c9919360a7c21981eb1fa50a7e4808011003e24ac06a80a31bb509fe6578ccd05123422102c5f529c907ae2378ce7076e094474682891cb1053e12a825108760bda092c7a312cd047e129825119ae36546d1411d83de07ac6ba411b9bee3d446ed41198ace175c85b889f0b75045e63880470b2d02ce2b385d70c8612f4a8740b1810e084203dc5d71a8d01ae44c94be80ab0d7c15a8ef080a7098c67d4051879e0f2c210404384a2009c15d899322da408201ac50d196e42ec1ed403380ae) (ReplayFast.packedGroup 6 0x1214241929910f619542a282131faa17144548951089623ec2c3896292432504319892d036a1214241929910f619542a286010fe222a43238e3b01fa2fbc21e87990e0614fc28084d901062ffc04e80c32946537449049378eaa30d2496c79f128118060da89410426121424186330c011d163a2801e8ecb1da43b2801e923f02743778e7c9207191c07e8553219923f62b3945491cf1db443b48e389f23d3233cc4410cf1233e25a84f90a9e354a445c62b0aba085c27c86431d3e345c30f80f301f21f7e2b780188e13191410b854f09f23a7c30f8d170ade0bf212ac4570c8a2ee43bf41b584aa06d44c8464d8c6e411a261c4b9114d095e21d80c7046508a62ae940880db08a40c784c30d32095c036888a8a27142c11f447f8a9e438a1fbc5671d3e13e49ec8699206506d648183f7036a11fa003c5130b9a001a289c8e30b9625e2240d27f1a3111fe4c085cd0b8e23c44c4847f0a8a18cc25a879f09021f7c43d86548903095424082151a66244c63587a888ff18cc2e284850902120c25a849912b2112c23f8587115231ec413447f8c9a24da1ddc95f0b9a2372067c0bd019e00620dac1b507ed0c3e24d855d29e2147a0dac1b512260c3c47885cb13121e7c93b430f836a244c63e89690f4618cc93b8855131106d618789890b9623c411784050e1231f44b487a321aa027420584030c6618a45f783151196514c0da8974861f171404a41b588fe120c2a4851318d21952003c5c711cd00160038005090a120c10a844310a60c3c41881b50776119a45fc8fd045d21562428483042a470c228891e8ea3024c10492f50072006239fc697042119de0c19169247e198c0e2807d041116ce2428483042a209c33b45939152161e3cb87990eb21c0c467409986ea3e7204ac6451942159c314821701323e942368593045a1d44201840b093e161c121809504a10266322856702fa063c261809904a2006425d888a898719142b38629042e09047d38d2b04a2104c87743fd85660e7a0abc10302ad0fde49e898912060fdc4a0863307fa244c228873f11e225043198a51061e1e740d2892c87fb11fc24086450b661a140af8981098621521fbc73f128218cc4b488f10f460ff44a683f71226252c1f388bf12b11cfe4a0879f0e7e2504481893d13122ef40c0817517c2244c0e084c897c32ef40c2815f0c66085442a8980977b18cc242848312d231ac89989130c0e08542288827115221ec3cc864f0e0615149a4473f92821e8c3198903127a262439f83fd1f76244a39fc7a30c66057c0c2898108fe121439f86528b67191423f84810efe115c63c80930486183c0228e930b663a3a5dcc699048529669af82fc94a3121424182150c6a3f5250bc183041526862b781cb02f644aa352c0ff0d49263e3d28726931706e40e18662930f349c077c0f501dd253e949894f01df03bc00c497b88ae0caa4b3c45d020208fa42ac47f090a120c42a495786e24b324a7c0f525190ff62428483042a3f521fbc4850906194c1fe887907ee214a4a6c42507da0ff62428483122e0ff47ea49498f520aba342c43508ae1a124a0c255132124f612a8991127a18dc24284830f3e3f5226dc4db09ba3daa49ec47f0902130e6428c7b098631da49dc457099a44ca49cc7a308cd24de2408e9c925b240c91589589257157c83249238f4e19a248fc30f1223168c6254907826e083a42ac8550b0124060ba84de91f7121424186372386311a46dc42907da43dc672465f86ba4bf212ac2550cbe244a46cc4b52156224e3ba84ee8cbf236432f88931c762aa40d085f31b9e1c0c24284811a461d844ac48d98cbe2624464c5db0ac203f425a88748cbf155412a85f30cbe244c88b89028cbf095448988cb112617cc32f90a712e9197e2a5865e917f0de498a48bb8c0a355a449c55511751ff632086250cd5197e23f84830cbe4be22d4c83b17d10c3e10a8485090618043fe823884ab352c44981e3046a1214240879d0c7623244c481a70f4e25a4a6688bf1ada4ba43fb8f9f1296256438387b910620de449c85ad0b522fa422c87590b9224b480b83d713020b1c968806f09160c3c6618254919315543ce85f31191233e25a90d3269122de03380188ccf18943334679868a4bf233bc4430cf219dc45487f51066312c11c90cf2545224e2f98215090a120c47894e50c4a240c45b88cb0112224c46789890c72214c3f38f8711af057c10848cf8aaa17cc336879d1193539430284b5215621d43ac80e119d9224e3248892916f17cca7286251206155445b88bba12a25a245bc443085217cc10a8485090618ec45b823b0c0220ec3f894a325f204544ba908b08d122de31d8215090a120c41387f4914702240a248a18112083244fc4b51c4916a62428481034e16a2449c8cb1322416c4b4488b8c8a47ba100c07907de0802443c3790d72094c8bc484986822d82421c305140120de22282b3084e20da420cf651b7a0a5479643019f3e3e6c180483f814a532407383491f9d20f61a387a51901200609a8fe318dd1f7e2418485104d1f2e2128165273e08823e4c82f11c11f1e399888b248d0e9674183bb1c5104961d281248f8b190428582428f87109ca7041578c8e13e431582fd02ae104c2058243002611b20abc21702ae187a3e0c42718ad1ef66d482951e291eae15d809a8ef3)))) (q (q (ReplayFast.packedGroup 6 0x1ed6383839e8cf7033c7f046798176181426f84d902b919ae3da867a8b27191ca29862b02ae446c2c98d2a8bfb10dc10c8379037e116c94992d30a6a221a2f3d0c924e5154615693e4809b127402642e185ae0b8421043dd8c06471a1a6c181019a31e2019c9ff01a600cc1ae835506922efc5a0894516dd00ce1a68bbf01a6297c01983dd16121e8431d8d11106234e21eecff307b911e61368bca87bb0f740198d9b01a50f763ce89ff11ba11e43d085e716de11e40198a5f01a611042a885fd0ffa2b04214846910661f5c9ca83dc8bcf11e45b7803301a613e42a8879d0882297c6898ac1085211a441987d7272a2f2ca51809d206511e65df834d81a60aa4019c34d177e1e8401943dd8bce2f2a1a6c03313fe0f741a08b6f28660d321eec0330f3a2f1c52f80d313fe0f74584866b16de11e45609433168249cc3f687d50a96345223cc45500661e745e38a5f01a627fc21a919b237a11e49e3887116821bf437892aa8cd7039c8bd87f50fae18fc4698625233619ac04e854512790f765e380d30ce62b044ff80a5191203840198a5f0cf22d0421783dc8cf3115c3ce8fec806727fc0198bbf06ae00cc5df867916122f1c4ff80d308864bf44a8467993fe034c5e38033177e239c33c895192822b024a6c6f11ed92506312829e869b0d345a0403393fe034c019894111b9252e06d86fd108925065e3894516821bc44a049458f4e46f2469cac1014a088c7fb8bca8067297c0698673128a2b02002c005006500de00280368f6f00143db47af800a1eba004c005001119ee002867a8f6b00143da4125824a234a4a2c6410f4e430c8d881991c2a05940b38b8892831e9c8de93e6927b3f3c2d849338be6476a3e2c4390f8924b608093e0924314049ba49138a9a1f02487c3510f81242e962882b03b924162a6835d18ad034e0698bce87b74d941ed40d393fe034c47dc02511cf3fcc5b7488f972210d45a09475111d0f7603c8d1e81a7034c5e7438187ce453a069cb090c6a034c5df8a5f13fe0e043d187a91932326c2a6835d190207ac73d8ac117560dc44158f91172224cc5e34381870227fa08ac9051a7e0454091947a87032efc3d188dc81a72f3c52f89ff07022c2422a88e707ba0d7c06943dd93fe0e0458483dd11cd1f467cd8c4b0eb23e7c61f81a107b209e48cf837f019d0f7621a8635168215343cf84511306038447d87d10faa3e7c7cd887f187e4c4c9238c4b18ba23840d08bab0e061d645e38bcb10de4f8483583dd04f2006247dd2971a2a02747f08bc691cf27fc47388f18a9a2fca473c63513fe1cbe560872f16810e0647389fe85bb3f44177865d07020b72473ca5f16122dbc31a854d01ce113403c83411819034e15a879f161250ac2a68879026a195c5e3938b01a6238a46ecb09265a2dba468c4cf0a79232e9668878917b494480a806f226122e69f08018912f115421a8fbd2276060c91f93eb0c06181ca5793c710ae1054859939890ab21dca6590608fc73e6c67447c58c4a465c236804108b61f140498896899b4d7c7de923f0306181405d84d9099a10340ae84de8c033e6c9108c408b6711141a38f9519ed164e05e84d8877f0d1c220902e84d3114410a8f9f1f360efc411411784d2461c08b448590f23172241cc6318b912061af9058884711449fa928129450fce3fa88a9189630fc3ac81d3834221da0dac66328dd001e2e28480800b06d41098483090a2504319892d000e4a6443d86550a8a3f542e288a9000a26041f994b90b0e2622003c1d3000b18043f881b5044a057c0028423122500160038005036a25042428483125a084c3198fd50b8a31ac1058989037e23ec4ac44238c021fc40da8941044a057c0038633125a1214241929904263f542e287f51fbd074e00381b512821214241892d042618cc7ea85c5253222a41f98423085a1e5c4a5875917aa31443aa901923ce256447d84c522262622003c8f1128206d42428483125a084c3198fd50b9a18043f88ce5000a164c228844b0b66243c003894512a6074c47345b3836a18043f883f3044a057c00285b3126e252a2d9c44b12b1164e2428483128206d494c892d10f635944c481b51282084c496848509064a6443d86331faa19542a285c50b250eee3aa93c2800b2504319892d036a1214241929910f619542a282131faa171445485b3000a1f8c46e83bb1aca258c2b3929d12a2112c2c347e3928218cc49681b5090a120c94c82131faa18043f88833085211142338f8703ea23c2002c5b30c021fc42428483128206d494c8833125a084c3198fd5119610a422284671f0e07d400288d08b6722e445e88ca800b25042428483036a4a6445488e9125a084c3198fd50852215400287e30b65232e4a08633125a06d42428483253221ec32a854504263f542e287f51152242c92388550b6230fc625870312c603840d08759090122f64a081b5090a120c94c87f5117a06847c28912917b12142418941036a24b431986010fe23e1c0af82131faa171410548b991722aa44a08633125a06d42428483253221ec32a88cb0a9a22f2465c9410c6624b40da848509064a6443d86550c021fc44198429088a528c2348123119522e649089410c6624b40da848509064a6443d86550c021fc4419893d0852111423394a308d2048c1f288b8927b2504319892d036a) (q (ReplayFast.packedGroup 6 0x18cc6768c4b01c222bc486889e813325e404ac2470322315431485e100da10ec04a906b08da1d3425d807b0c6606442b3876d0c8649dc4e089bf137a11141ef8098812b091c2f08094848f01b412382e9934617344fe424780da091c319865310f222147cf883b26e603844c885e126be0ba43b685c103aa073460742e985d21d642e081a1187e271a2e0c5bf19c612ec2e08738848f279c60a806d0c660ba43298759110a20ec123899193ea11144d1869113c9091e2f08247190a10ec4c894630465091e2de86450876091c2df927f19c6103c25d88e70466026c28649e7a52a01b44c185e105d21d6463490aa85d32f9c174844b13cd2fc621d818322d22fc2671c60522dd336e20a8d2899b31bd4379801e991b323400c4cd7a5a6324a66ac4451ab115462a88840999f1dc41d64ccda5a233f2658c0032679300638682ab180132be222844f299d32960e882511326026a4c8c18d1321321605d8c84932307440e589908a670bf42b785332989325e4348c95807613b2649c6df0dc2007a25ec4bd0ed216fa648c4bb09ce1dd42df4c8d93264472642c0cd04a131ee30b950a98ef181c04d4c0185720bda4c4c989180131d62a194c498db17947cf8f9b0b6230fc62592cf248d30461ab8c109887071c8b8496b884a25aa5fac5671aad2f860e28be097e308cc473c0bb11cd1f7e3218b59026a2fd443c469d8c8649d2036c06d24ee17840368bf1188631b49af8f910c921a743ef8bc50b9a1d223efc649026a21e44428f9f10763e143a481ef0d451a7652b86430c6a152409a947b10f2039c51b869d18c2355425f87de98db3e4463485e10c86114431a8c6518c220c443c8d59026a23845c04c69887618142b7873908da03340cd4c659846318e2a48a56984718d46118654988701b493b8c4298b3151444f4c4991fa21e2621cbf100da3e44525ca4b188321e461bcf9b248e1c0c62587591f3e30fc0d085b101c230da61cc1a1254d30de25a90fe97e301b45f88f9114b2179431a8c37170e109425a84990d3a2e84418896a986f18d409a8c2392e621e2607c993124200625f8c06d0bca3e44477cbf10b6203842288bb50a9204d4321902b10f21c0c4778c6097eb12d4630861524f52fc67cf8879026a2ed2036cc0f17ea01b46118ca117e230c622286331165308e50d86490f522c142e68c0c981f2fd40368afa981b178475c406d8c9201b42a687a91fe628bc1ae8efe945f19243d488a51fe617845178b5b0b9a3ae2600ca3f171a18cc470888510762d2c1a28f8316e926264c48c011789262621284450c6626245fe8a56980310942228549026a315c442834510761a445194bfd87da173448b4989884a11142a4813518ae22141a2883b0d2228da264c6451342260c2648989081e4d844c94a4b8c6604d43298baf0b9a292a5facf9114b225e457d8b030a922ba42228633084a0d5c8174bf1884a2ba25f6c27507852f860dd801897af02ec1774bd5837605d41054a59a6be29625dcc5e317712ef64c984209773006434b926a94b3060c8b4923f017600640e285e504152946302884680db10ec31485d70e7201b423645c1817617024c8c251132624824c4c92104a1260e4d08a5892f31ff44bbd28f081a4a440e0810309be240492f497584ea0d0c383946120cd1efe31a87bf1abd252e813906692271c0c2a1490b80762f5a47dd02304010b9e6ed82e71cf50e3e432842508820acc1c7944891cf033400c425f9fe62d7212ec25d04be19aa46ec7e10011225e03c83ef03fd223e037890a806727fc1ad80328fa3221421289768e5f117415a843b0ffa00b44b3810109b24ddc7d3402d836e05d401640338e5e23ec5a0803313fe223c56087d1177e225c584863b11ba366c3ce8d11261123764ff888f158223ec5a080a312962f1a44bc8e7085e084c15988971a162c2244bc707089e0acc22b8c8923aa03845d5918b06ea2e4421892568fa323ec5a0888f158210bc397803313fe11143d08acf102e2f1c41889790fa1223e01982050e5d1f465b788dd05661c1c8ea83a717551cbe5e788fb13fe18cc397891313fe00cc47d8b41179e1e7c4ba8b6f086a1154319854d0caa21e47cd8ff31612491c38188971722223ca3a825b18362eac4c187d11fc1260e5a08bc70dfa26063788e5092eb18cc2a687070566419c682839f11521bc407387d7178e2c2493985931581244e47d8b41177e2f3c48989fe91f723ec4ba84331302115492b498193fe23ec4ba843316de1c1c4c08b0901ce4cb48bd879d0ff2465440a8bab04ea0c224c0c43308ae495a491c5f7124525d65df88fb006627fc4ba84450f42081456084290cbe11a45e3883112f33fcc68d8b08840b18941024975977e23ec01989ff16de25d43d088dc92eb11044698ac10f4217dc32f896391862f1a4afc42d044d23ee5e789ff11f6257c4b188f1161123ee47d8bcf13fe15345df8f91158225a62148c5691f72f3c4ff854d178e23ec4b18b09004a2fcc5b749639fe6257e4ff8bcf0a9a25664528b6e91f72f3c2a68bbf0f4a23ec5848e550c6a51ec2128c5d01ce2e4443c888516de20ec23583e51756254e22c848c92a3018c0f049458bd612ba469c6250ffa10ec011846d002a240244bd025086a225c0c1923f06f24622443c189041521c64b3860d02ea44923fec43b28e1) (ReplayFast.packedGroup 6 0x13c2b3859d1fe64a5475785d5096a355c2dc8ea3023641e42558e6b109e402c75c85750b9e0a4c27194fd03ee35f2027c05b00ba035c89e936d00be233c02783f480bf035c0368ff3006218cc2a6865510f2017c7f9803118da2bea02fc6330a9a195443d87d710f23e7c02f8c3f034233ac95340d7806227d489e81b30062035c4ec89f1020b151c45240d7a27a035c2e28c0c81af00c406b8afb265a1f7a06bc05d006215345179169096a30a406b82ab0a86040c29a873e81af12d42a6805d22d20704614836f1b4a0ec417e843d0a861c0c815405f95ea29ac50988f515e5016e01889f4809f140c15a843704ca1bd4178805b05ee02fc0e840318062017c02e936d020a00c4027805f00ba4db415a843701ae0bc20e8ce59193632642ce831b063233bc73584bb1d4641444258fe7196e3a6c24b84dd19b9013e018805f00ba4db402781058dea0232027c03100be01749b6804f01af0994046c3f5119d013e02e805f056a00c402d913d086e0b0472c82f7017e233c3218c9b19320e1c2ce831d06360c646778e6b009e12fc751909b0d8e12cc28b884b0d863a6a02dc4371f8900c602f913d00ba4db464d8c9910560ad417d806d03a210dc1c3859d0c92178425a86431d4612ac425884d0ffe1f3c018805b011a035c2b391ef215643b43ac8607024615149a491031dca04141938cee81af0ad40468643193610dc1c3862d01ae099437b86e70e6e1be206bc2c11cb20bbc81d851b1d35023673d82632652396414e8d7c80b710dc17882f5257a098c06b8df7011a016c076403185820cd43c182e505ce396401886a1207609847608e9b0d36324c26a83f51f011e0e76282bd19263b04387872319911cde39b810a8ec70de43b68459188645e41d693e301bd1b0e3ff903a80bf178402f4285a162037a02fc05f227a3a3425a84990d860dbc93182848d873a343c492ef203e0dbc142ce6b051e39ea02fd13d0ec615d42b38eb90b3a12d4855805f1aae3a8c14284ab1cd6213c80586c30b9d1d8e0e8913d05d23ae2361c29307e253f2149cec105263bfa354cc9b19321aa20e8c06d03a21f843b141d19fe601b402e86c30f0610a422285d70eaa159c1ae92b508d2057c4198d570b2e1f5c0e581d1093e528c4c9801905fa4ed2482c3bb00b91e0e2a686330f061952436c13516051f8621489048d871b0c2148c308f0721e47cd82808d8701b436187638a9a17846118a748d8701b43608abf00da3fcc2f088791f3619243d4863311d21d6495381c11d72173467b8a0485030a0454a46c18a9a19c63198654895b0d144b841238c6636d202fc4b51d460ed48558d5707a23a3473586c700be0bec1478efe80bb01742b3857500da16742eb913d096a42ac6ab876d02463ae475184ab109e402c2e781e321620bfc84b8e14895712b482a84ab00b639ac3608df7223e3b2217fc84f2016173c0fa8e8c8247159c2eb90ab0eda355c25a80b30aea167461481cb03a23ae47f98ea3200239ac82a884f2016173c74681f503ee38549fe8d7c80bb01b402e85e50ce20bfc091805d096a126403689c70c6a06844fa89e30886288c2dac429136d0bfe02e84b509321794321913d02464b6c0e08c29254e16d430a856f0a8a14ec4fa81030d2e52a44f194fc824701742f2812305fe0174321806d097a12d4a2585bb19b215bc361819d04151b0e06886c325cd048e89e805d038a06ec17f876317c2323405f81051bb6153c757836f024639ea3b1c05d05fe12d42a7849d010e13a239bc21b23e11b0e01f804904110bfe02e84b529b6017403682ff0ce3355c2b7820f0416021c0ce461f809206722dac5b526024a422dacd570c32185c30292a7096a150c4cd8533010e08340238cdc85ff190c89e805d00da192464c8c9b05fe16d495c81bb096a190ca2584ff0a021d94649869717c2128427642ff80ba44f40e084b5038a06ec321944b21561534751802b0d86068417f861f0a86042c04386710dc21d5c3c246718f065194276461f87ea1b843c442ffa02a0dbc7358e7b28fe1bfca4880e700bd0176036864903320bfc2f0806d0c92017425a81990c8616743b6944b19e600ac1da913d1d723a8c36184ab1096213c7f3886d0ce21d8a089ceb500d2018c6ea8df3022635d202ec6490f5201740d9c54f0a9a3aba02ec06d0c9212d43d48ea30332385475c859d0c3e38cc0a881e900ba12b442787e103663194525461f80da192431684b50f52326464d86432896046c39b90b103ae15bc2dc861f09fe324c801808b1aed046e75a806900c6046a4c4cf511bed1cde7f989890a9a28ba338c6710e6e332c76694651d350bfe17f8cf38f523852678d07d287d323664680bf00310bfe17f89fc99d337b46b381131b85339e27784e919b71ab42534cd785720bd2607c43b0032239c6074c558876239c4c98c0f830208ca4f1c3eb07ca278a384c62b0e112fc631a945893cf512c64b838519ad1ce666d8cfc848f0fb48234099a59a278204ac44510f2221460d883b127101b604a85e100da026412389f5088a271c4f284250e72119c1ef8973921a27ba39cc63312e620c2123c0950bc201b412387390c6617843ac88e9115e20bc32a8545138e33b44c8c0e1113d25e634b820c848f02542f08246921b12d424c424780da270412387590e734bbca318bf0848f))) (q (ReplayFast.packedGroup 6 0x31aca05945b04224c1c08794fb043a055413242f1896a190ca2588cf0a9e4bfc277849d0eea1b7c85592a718f63364302856f00d20c5467841df896a190c01881130866077c3168bd3260e4d1c80e90db18f601420efc031096a190ca25846f022610cc10c92950486072c98382fd1aee1dd464990ab05720bc413194fa829f077c6b38d7103ea35d2089c1130f3a1284a059307029e0d6c25b414f8f3a18cc25a814f1b26151436e87750caa42ac43f85430f761c0c1ad873289433a7c25a8113006201d421992170c364fdc25084b1269a51b4a628eb50a860aac8a9461b806210cc03a8113242e4c1c74f84a11b2653ec2398d630ef61dd42068eb50e564a9c7fe83ac89431dfc01841d5808a128428d414f896a053c27741138f3a0cd408981d5096f021c0408077096a18cc25b94c527ba15bc2a286971326195443f87d5225a491225bc64303762f844c98501248a14ec04e85450fb204ba0eac113281600c42378433041e08440e293070c8612d4a258d7729f6324c023815519864b4a089c0310866044c0ea876d096a3a7c95390ab00c6150c9ab888928da0aaca2641d5822600c4237876d0c8612d495390ab12fe512c0ea85670a86151444484bb210e405c6bb94fb22aa1cec3ab84b71d0635d414a8e608227044c98380310efe01d42198643096a3a7c258803d28da018c2df94c523de4f743b894ab22ee151425d84b71d061dd430d44bb914a2db2258c4bb1d6a018c25844bba7ee4d5c0eb84b1a98a12f4600854282274c1c018877f0f3a01d432184b51d3e512c6bb94fb0ef61dd464982e505ae0b8c2df90ab12fe1bb492281a1216215bc2b394ab0a8a1354381801919d212ec25881128d4319f47f5469b8c320bc2344c473242e115c583462da32635dca7d8775193a16fc8308b068c373ac414b8e608c1f306c74145cf9e9217047b987191ef1170638a87251ee915b610d900e8a3746941794517a1764142264cff124a247f480a9263262112ce3bc8d98853b12d42f088a705390ec624482f50df21bda03ac79f00e90cc625a85e10c860cc458394c523de31a2198c4b50bc2190c10b843308ae040c12186850c1e32140e589e718f10a7632184b5076214f4a87807ba2ba1c3203ac075006201ec23d4261851e368203dcf9100ea00c403d8191090210cc9af84730992103420792d1270e0a742f084b504c241f424b80610eea13b2130c5170bc200c403d80750866485c239840d081e0a7425a854501764b440c8938726be132452c833126ba018c2e08d570eb2150c3818260866312d42f0935f099213b43bd877519fe1704869833103421c0c25945178bc200c403d8075086611cc20692d10322103c9c38a5925fe4d740318c90853b10cc9af84c9242e2964321848122a608c415586050c0e4fbc583829d097e14b49ae8d7284c353cc13044bb914a4ba456b44b3a5d2098224bd07d00d24bb21d8c605096a355c85591030eda2c1a03acf910bc201d4018807b090210cc1d882e3232a3a3472c9307051239aa1d8c03100f601d46278481086629648ca8ddb046231e43028d57160e1c844c440758bc200c403d935f08de10cc1d880bb05c6125c28684bf00ea075486d407585c60274018833509024c1c03a806129f501d625f84b300ea4c3403b8545025e1f5443f86708967018ca7d44978c8611b41d483af0c0a33ec3b884bf0b710ec60188433046218148468031086608c430486070c0a31e49af84c914b2190c9b68481042e0ec43b48497097e0a7458393ef0556421c39c449794b24d7c2648031086608c463c86051ffa355a1d8c60519c647642dc407b9f2201ea0d9c76d076101ee0d98031237a01ea244c2f50d6a0bba03dc1b3006210cc8ca807a87631e143c486ab0eae1a2424492bb10cd01ee0d98031086601ec2f2834d17aa4c1c7468e6b177202ec1188c790c0a035c10182951af901ee32181b3042e0ec42b385d70c5201ec876914d0eca0ae48ae86ec876306cc01884331d1a31a42f08d57260e39ac14a8d7d00c64d721c2d0b90e1a336466b41b3806240940d9432784f2075443542f18c2e1d0c21042e78c364d22130ccbf15e106ce01881b3086641ac314884711ce175c5fa807b00de018c3ba8d7683a30064473809a836700942a680310366085c219864303a2485c3b6940b066a2b6c63486350caa21fc3ea82e704c21e0485542619aee42842c6800305ae01442e141d18c8600c410b843303a217941a68bd5096a2ee4a2580bb056e24841c2823118f2181430480d7215610841018775133611bc6c941d18c8600942a68031036610cc56d8c690c6a195443c887f1f3e1f540e88473087a08e40d084b505390746219833505ce0bc40e8826129f50bc66bb918121410b9e03b890b24c10a762e187770b750a4e2b6874325a6007a130c77504c23272132c00308660b5c8c24261a1624a9a0e8cff10f021dd436793ab0b7d06ce01884330c8a115c635824326c232140e58c790e9a011c0d982b5112106ce01884570c8a090c6428c7908664d8463581cb0e9a011c01d8fa7252a4944a7d40d78bc6355a036c42d1565017e0b485cd11f61942018c79f0061016e2eb88fc809f159c2eb8e16806300c44fa804f120a013c2b380310a9a016c57d86350baa19546ab8879034201767cf8c3e80b719142a6806d227a) (q (ReplayFast.packedGroup 6 0xa247608d7d1cb2137426882e505c63a6c7518ec50326376a025c0310232022c2ec80d90ace1e74635804b281602cc72990ab0eb21dd43b88d770406399402c80e119da055206cc4330992114c148408b809600c408c8c6b0c661e74219940b0bca0b1406c8e9f119e0384a2d8703210e41f40458385097a06849748155937e25d44dd408b98d63a7ca35919317720874070854f119e190c2f284b5289611bc178808b0a661542045c79d0a3609940aa83730116082c3c381a10eb233b44df83311375036632181190bca12d4a258031058a1e74635843301b20a4c3ba8c9321564bbc14e86e5206a0a2c30c4293896a40f48bb84e7051715141d040d98c8604642f284b52896012c018940b0f3a31ac219846f05161dd43bd86e10dbe324c855829325de4a9c86992c3094e0a740d087030dca03642a2805925d241f409289c28517190c08c85e5096a512c025879d006231ac162940b0a3635dc01e82d705c645dc04084e7124a1514132828b02aa0384105924517c10a460e384c90b1a0f349a385be84c309847a18f23052236da130c7bd054e09821d0c04b0062046463586330c5a0a2c32a80e107410cc613a83c881b318cc06c862c858b502c99d429d896a00c408c8c6b009618542a1934901c21514145c62d08a21ad20eac8a513c1046608c803108660a2c08c803108661e7c73581d508ee3a3422b8295268635f20eac11900621e7c7358c990efe3a3414a82971afa3b04271829c81b3036432a411b8e0e40a208cc0310866190c08c82c50ace175c90b81d5096a394c855877108e61a249e1840f08ae046c1d842c58232190c018879d009610cc25a85e1242e1324319847309fe104422b89970d3a185493d88790caa151414e93430941077e22789d6832f1c1c60541198c8600c423781970ace02cc2eb8119096a394c855876d0eea1dc40ef8b0700ea127c64a859683bf00c4729864327464cfc6bb4119a57604620cbc04b03aa00c423782c50bc2077c8c9946b2686065c178814f133e04144cc41df858a00c423786430866086494a810900ea090c92885e1066251b439081df0a350cc62f08d7729f61dd41318292858b012c32180310f3a4e8c31984b50bc2135416241d580621b0c19884b50bc207543b690ab092e29420eac5e126860752198c6c30062260c94a83308d8700c402582170c861e749d18633096a178414e84d58a8a18b432a83a190f23e6c1d081a109a91ade3a08bbc8d6b2fc431646ab9fe2525a316c8a5137516ee92489c680b312d402c85ba8c3726f4a0189a48c3300c42198473087a12d43ce92f3058a1c0c2e290288b7712d432192f3062a229c03d45779afa3a3414a8e6a81af2f8406b45338dca1b24386451780d23ffa27fce611ce20a3c74143cd8c8616fc2dd8c75079a1b6430c937e89ab16fc63a87590e063302259c7191d5512c6824927887431a7448992e8862b12d488142c58c8614f429d90d309fe1b44386411ba1623ad408d40758c86090c0e582fc809700c402591bd00e90a2e8ca84c880eb1784025803100ea11ea087c10f0f15046ea1681d6821f139c25884ee81171cf41d0875680eb1e7c0458567058a012c08790ab1aae1dcc9e186e10eca13fc3b69307066a01d4a7e828b09c6135466e85970e76054c628811b03ad0a2e03a8633096a190c025853b01c2464c8318533062906ce25987790ed5022e3cf808a8327145c0c94113822606cc259828b0512365c2bb8d9e8517363c2bb8d8483670a8414a8edd1dae15dc76a41139dd2044c3bc828b1b55044e7908f190aee3c5a045c10f058a190c018804b096a1b7ca2581b30226153c74f8cd90116154626e806120fa1482045c54f0096022c66e4533852a3c940908de281170b8c04541138062012c16286df03661b8432184b52896007c36e84330a66044a0d9c4c925761db42298877036514ce31982c50dc2190c25a944b0dbe007c27f833500ee138c29d80e10629044e31984ff05720cd466e811305ca151437686550e0621fc3dd873285271b8436f90ab0c320a4a162c79f0589146e742851b052e4cd228dce4f0512398a258c03f0d6d0b1602587890eda4c1c3c584b1229a1d54096940f058912de2a78cd921c512c602587890eda4c1c258854f1e3e3b0414b8e6a8963012c3c4876d260e0b143c5917d096a45dc273854517f212ea096c8410aa236dc14c8f2282274d2497f82ab094e45dc02282f6821f00c422b804b1fd9022e6be8ddb02423aba02ad44f00a9012e2f08031204a00c43ce843302260384087804b2326190c25a944b096e01dc03090350116502c983812d0a9e1bcc64984b0825b18cc15590930a8a0d6c09644b78226012c25a810f006210cc25b88cf0a9e13bc3ba86df092e0e1225bc113009612d408780310f3a01d4219863327361284a0593071b261b743ba86e125de42ac28d90350ace45dc37792ff0a8a195443f87bb0e69128690b81d5a60e18b2025c03118d619140878113086612d4084944b00961b2ca36808b05de00fc15c8c9309ce153c28d867d204240f2025c45705e212d4635821908661a24a6292a70c0a185c3ba853309da012c0ea410f8f3a044c0708335021e01dc25044b18a9a3a9c74082971cbd128631983158a9a04b20efc77b0eea1b8436f83af052642aa087c0310226190c25a944b03be) (ReplayFast.packedGroup 6 0x29d4442883b10f619ac01083e715b904e63b5874d00620d8439c8885107621ec32487a90272326c66a866f14cd1dae3a687658e722bea3a6c739006218d43a68c5c8eaf10a43ab90df25461f9c0f78d488e9b1d343b241398fae3394a51809d02720b1c57447658c6a21e443d88851f3e1f5c41d903117363e143168aaa8eaf3e1c21490df03ea4a8a3a6d00510f11d0e22186910e832fa453c473d884e298a39cc03108aa0d8c6478738894303fc25047398f3e1ce239dcce519762c8239cc03106c61ce453a86330e7a3174240887b286a2ba239cc4550e761ce420a863518ba21e47cf919f20622aaa39dc63508aa1d047cf942b2062105415a919f0e751d0631a84848e7b120c568473b89062caa39cc6350e6350ac24246bd8a8e2fca28bc44704ea0c1a1dec5470a7102ce31988e50f2501a665d80af077900c63cf803080b3113ca3c403180d22da40348a57006201a40cb85cd004a18cc2ad829113ee0acc452833d073e02cc2a280e100b1105e4708fe304d900c6034803116d10a762198365242d00c6227803117d6190c034829d142a419c38388a5115622b48148545104220542e285cd096a0f2457e80e101f2159c8f780352156068456587590eda10cc57685171ffa3be420b8ae0853b419c45288af0a8a1fec417829c80d3151c034429d8c6a113411d82390ca603840d086bc80d31ce403480a706aa1bc409a887f0f76190c25a829d0e6101a6452806913c11ce6452806900962c5a344c9d50cae21ec3eb8cbb136d01a639c80690d1200c239cc5e10ce221e47cd8633089e1cf239ac1a10e5501a62f087350c6a195443c8f9b1f3e01a439c873b145a112439ec5570b0d1cee31a90310b9a49dc5a847398bc21db451b85cd1a8e2db2034c5e100d11cd631a865510f23e7c2268bf1047203840d085e10e57155c9ee46bd8b8a4f72344cbeb15b5192e51b8c13169518565748c1314e9170e3788a2a8b731bc456844ab8de22caa15fcf9b1f3e190c93d8c3f1896185415f429d8e060a7217fc0e12745028631a848280d3155c752403181421e8c34480a10b86111403480310a8a178439586330b0e22bc458882f107623843488bc50ace309c93b8ae083cf079c35e406981421e9432486890f5202842e1872b0a62190c01885450b3a12d475185e11d720f2432585cd0e6a394c2b380690b721db42558ffd05fe385239ac5b316c51a2601886890a8a1cce2f083c88e57170c52b44b789f212da0e8c99303a11756222893887ef17541fb47158f4a23322d9c7a10b651be63d08d8c861f189c18741b5801e06d2376c3ed0f951b9e0c089008b0718c42c145c38a06170a145c35d0515064e85c81928b831ca42e043a3874632c226dc4c709b500d619e80348ad31e342b446d18f461eb20cfc79f033d0f2e1e593ca80db109403646cb809600ca030c0610d951a1e22c86868d8f112c7ce46c38886288a35ac3e9150919be21b866e8d13170c05080fd00960db434486aba27a39ea346c0e1073d1a261ae92048b87151c018455b809627422a8c3e7174114c62148aba899310a448b44bf87da109448b40078c6a22a43fa887b1896491c61f85b10ca61d6438181a101c2001a050c03114a6178405086490f521e7c75c85cd0a8e2bcc93b8bae8143294c0508030824711440914293a9d22e6a091c4b50c863e7c7cd823b047203840d092f3114e1c0c98e85c2814319142a685450a8e2d643cf89f10c66419c45780fd096a20bc02c92f30a76238436885310baa2eba018c79f052616742648551014228dc56d863508861954442883b0d222d2c09187591992110c31a865510f23e7c11c947b034240c4442883b16ae0de48bc840f0062538c58b40318eb21c0c0708031018e4cc487f920b097e156a050c0a115b618d4221865510f221ec4428f9f0fae20ec11c862d152902860508a0e8c330d6469c40a1888618d451888d5140a048c32a947b10f221ec4428f9f0fae20ec11c8f87294600840a88057225e00bc05088dc8aa32d84264c4c90c3218cc2a8466b886e1f5c01093951f0e0f9c0af8af124121d5458245518aa21952316c4291f0e079c95144c98c66195443c8f9f089e2f8c3ac84c9092730e461f44918926124433546198526186450d947b0f7e03844d18cc90e06128230cc2931426113c8158bf10f7e1c0c07084a1133917660a880048aa3221441d84bc89e740c45cd44e78fba0022264c29315f512862ab92f285271e7c27384c900960a4c4f0890f162d0a4e27384c900960a4c91184a113a9132627380fd182a22942228b57146e0f9c3198655110a20ec01084c907422a52273c8a516c113560b38d30870b0acc1c244c98d222d2a25ec33f1a71125e220849689430ce462b44978672205a153c6f1054d10463788bd884a3094412143cd8aae0f2602c876912fd0e8632289a10742030405a80ef04a209021d0c645134206344c3825101de077a1c2c42f04260dd43f742f18aae4d220c6c439031a08aa153c33d0e610a7643d84f310fd0a4e025913d05260a2c1b6879f1cf50a4e3cf804b227a0d7487e42918e0e276a145c34906aa2c3a0efcfa7081e31dc6954193a10e1a320aaced900da429208cd2c7044d012e0189025009503667f886ab2989022e22581de809700c4219804b232a132423d879f0b3a39ac7468297052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fcc5b4464b80221e7c3254223988e06a4111466f8fee1f9444b464b80622f1c3438b028c2b0a8416645ab88624652008c79f002107561ba81d48a3b0cdc9d444ed83521d847e344bb892e2b6a20fc4270833151c1a98c4c87530d4c56242d78a8e0b5c241432f936632ec4e942d78de247220eac44703a90a061d18afa84c70fb438a40ad932637ba008c0ad002107ee2e5832f185902b630c8633107220bc62e4011802202b40fd813510fe1f542a48690815b02b400889f483f700c4056801100661a1c0fd89f50a9204d443c8f9b188e098c5cd843b042e0de4163933125a20a0422d92d304a6405c8bc806f0392239c4c98def0006404a140c8a515a5098e056801113ea00945b080310066172c4fa8281026a21f43f2807918e606840ff83ef16fd07ee01880ad002200cc31982810b96194c43c8f9b188e27d443e87e505ae2e6c021c45b06f24b4421b821925a6094c8bc81c9039e068480b807903f6057c90483a90eaa106413180431bdd0b5e5bf880115650a063bc803283ab0fa45f64139835204e2008c0ad00220752111c7610b550046018822300220a047f980330b96152416b80a706aa220494142d7914a2c5a140c03100661a1c31985cb0ca6088c2a4801110fe1f54372426590ee4184245806f21124f3a008c41f1fe6107c1118549006200cc31985cb0ca621e47cd8c470502115c2a48633086a09940128b4b00be00445b64265886a485c8ca8457042e32841bc82d726be4b4c968826504a6129c1d58d2120c21dec3be87210b1a13b220fc031006618cc2e5865310f23e6c6238687083e2bc41af8658883f00c401982230d0e0a9e0128ada8447151c01880330d0e271c4528ff313c1075605681d5054e172c319865310f6088c2a489b70fae32ec4ea4223815a0a9c2e581d501b61a2411186fd0e862a1a111c6330b96194c43c8f9b188e21ec3eb80a50e764de4944822302be2cac49b8b3e85a301bc80f41d58a8e0a9c31985cb0c9e21e47cd8c4703aa0a044f78aab0902107a140c8a516ad075621981d506be485a0eac2a703aa18cc2e5864f10f23e6c168828085af0de49688433075a24dc1d4841905ae37ba168c6330c9e21ec3eb80a526f2088c0af82d1126e12ea168c0250c95075631985cb03aa120416889b6883f20045ba42d198b62792153c0310065097e1a78fa2815b18540188633083e02b4168854704be172c32788791f36419c62386d484bf097c2a386330c92419c38388ad115e1eec41782a70c9e2cc48df848685a318cc2a382d10b961a1c3278aeb26b621e2168caf70a3a2e62056c41f00622aa43bc80ac83470d3c16840ad8a8e18cc0888af712c21144a798c5d114a2fc43ac887910f62d747cf8865200a30fc59881a103461bc41a79171015a2dea20fc61517d618cc3378c5d10f23e7c7cd841f0d0e311c578441f80622c24319841e8fb31d845f3466f886a00c435c8547114a19bc3438ada8cdf151c4ac46158cde18545f585cb0c62194c43c8f9b188e2aa483386d59fe62d32337c615043200c4319866f1562151c2418655114a2cc443d8b5d06c21f5c22e80fb0daa38d415a8ce50c220ca44478b7a8cdf2fac30ac0310c6619bc3438afb0a8e229430a46b986c6485a337c6330cde1ae457b84830a8e31744528b3110f22d747cf900520622e62337c6330fb219bc62e47d98c662c243ec8363119631723ecc7d906ca151c62e88a510f62a4478d8b128fb3468c2a38c5d114a21ec5489435168d18562e5864f10f23e6c623868715e22b6c1b191a30c291f3e381910c8f9703ec9db8e348f7b2fac53847ad95522e6a3bcc68715f51d5e07c87788d732ac4535868788a2391a337cb0910f23e7c20fd03117550e8e2268e4684cf0b1c20f866e839b1db422c821708721a1c1bc936d22e20c9c863801f039a125435c826700320eac15d83a2894311146ad41e7885218d422187570ca6245c0f382d4827301e41f481fe806300c47f9879f02722c0c09c84a113f61ce62a687388f27151400344a182722c0c018879f01fe1284974880303421714395478d83461e26054800487170d3c1c540698de20d4c034478386a62b3a2b1c56310a51d0e0538844827300c47f9813880d3109c56783fb00d104e63a1813914351de603f814a8e871e7c3a144a18e0612823b9d2cd143d1dae2a281228ecb05ac0b08004831f0d442138e5482731e7c09c8743031e1d0c09c89c70c66195443f87d51a2a04e40258ad08e9b1114a7147438a8e1ce631a86f798821952372cd1515a11a4668a8b348cd73e6c7cf8c3f1286068497844f388b2413a249c671031f15244e341398f3e19ac442883b0c3204e43b2417d831e05f41d8c0f101ee006209cc63518ba124c31a8139006221e44428f9f107640c42a384f317d251ec595843b018e0d847e882b50912038437b86e5065a190c44c83b089e7124c39c863510f23e7c279432f910a20ec30c42dd88b2085c21d82b5018e0d8416e832e815b0b440568004892718d462e876d10f23e7c249462d81fe227a09cc79f0e7200c409c862d0cd621ec3eb8a7519762b42316c6350d22317431a887910f622147cf87d7107640c47c281a10c5a1d0c3a68be914f51d363b691708d2318d462e8ab310f61f5c65d8b34827304e4335c63318b904e63a6876b0272221441d84450d22) (ReplayFast.packedGroup 6 0x2dc4822883110223e6c4198b4305862b0c109803500b24c6407091a6858710940cf81d1066a2c2c221846510661f5c16183ff179a500c1c68ac287ff032c47142c3866a067c2128b0b088611944188f9b03a22d0c16180c90c5649245b8825b0f52491c381855309f203fc81c853d0a4a131472587171e010e3e2a9920b12260512161cb43066a067c2128b0b0886119441988650fae20c47cf821503a204445619403179a189c1c78b7104b61ea46598c3f0342154c35282cd12b21bb41ff8a610586057c27dc5f104190e9e27d852127ae0c3a1c7c4250886119441987d728062f345a18215071e0e7604e88e2871b18ac65141d1871a07441b28b4283a32e4c1c681d106c22d0a0e8c1d1133a278c19a8bc1120e2aa42228425073a20c45b883a71759241e5e08b0b0df22dc21c6c9e305821bf4a2189e706c6281c5c983630582510c37e825b19563c1477783ef07c2108c4dd877b0f023c0c1c68bad141e4a4c0df8906941f10ac4dfcb0b20e22dc24ddc9bf054a0b144dd4a07a29246648ce89a493cf0b04a2186fd03a21ea44ce8f6693c71e74167819e82bb10140ae49c3801e002c0f049bf937e0a8c1448f2a937f3bf414b8eda934b26944df8297055a36724dfcf2b052a36ea152c9bf054a0a841518dba854b36c41528f60937f3bbc77e82ad1b1526ee09b8141000126967b08db105323c720f6ce0d1c0207b46b349a1810a01fc00c499d87de0fc45be44ed89da46a492e499b885216ca4cbd1770249264e0058194931303f41e647338aae1cca294c529057d261e0e181b901a9174e037820e8a1f02242e94241a52245a407740f589b2181430182430482103407a80ef0a1e05724c2c08309b1260e41287ae89db18dc276497fa5d6081a4bacfab0a2d25c605c811e92c30dfc0bc91fa92b345246694021a5c2008249ed09f2292050a3cdc79b1f56492246bc8d70441249602c88a8923f15140a2490b885e493a289c45b0a2522063ce82ce832703f4323855303251e3607e85530c8e39f40c9d0cd0326426a353cc730aa6073c0e4861d083640e424e86a6847f116c07e8647047e13e42a9853f039e072484d861d032639f2376cc090c762e3c4c2823b04721e843c686ec8a3f129428f452584e248c429242cda7e2247c166439d888a11921c8c15102da0012165c0e121950b0e40d87d704420e6c1ce82cb05860e4240cd4fd09dd1f8e1e180830fc51e46044810688cf163c23e4401997a119a1e2c375103210043c8882107890e3e3eb838f044107465e0890b28a207423e5c361056a1f2a0e8c90b033e108c44081d106b22c2c561842911232aa488c8891175a23ec5e741d1994610ec3fe80c70c0e08ac0ba8b0b018e03bc4c381bd03a1242e48587a9033e24941b0893986b239ea492c7a9033e5112485c4230c76067c440890b184211145b88b93249224867c98710922703e400c48818f52067c37e94431101242e56184290b662dc2482c5570295240631d844f03621d8492e906d115a0ffc8e945439132150c2f2864300d631d2428c55710a1141e283850917b10f0e5f78e3b081e06dc0de84d901aa482a1d3c81f10223e6c3838cf704ea0e9c317830907fe03841e181a1048123ee2228fb08157085405548f59316083a476c1c7020d1f8e71d80fd036e06f406a8142815710a43d08445004220cc32d80aa8cd71f8c33540ab8c7610a4222802127ea1b0c6a78831015605447cf800504752356009820e919b17c486a81851316082a3e5c52b08ba1f2a465c5f118492326422801901f22132448c3e51759223e03e801891130de452e488186d20d647ac486b8be21f0e0448fb68eaf155c3ab42d386a61fb43eb880d10660b4c1fd87c290cf0224981484f8aae16be2fc85ae82ef05dc0c38018909b155c451484b83424ce2422c2b72415093e126824f10450dde2aa837690830d241cf47c78e0e0d243e3483f85663c4a1bbc4b520ea49c2004c377001120de07090908fff0d1c19e8a2087131bc41c447f7815e2022128c64504a11fbe524876114bd1f7e1f58a068ac718ec10a856318c11656310859486473e6c7cf942b259a250c191924a8fbb11143f387d706024b7a3e9c3751f991eee21c8d1d02f6198c118478386720f7c1ba88368e871c7c75e46cd89e21b34274442394c2108c3d38a5720b6268c3c186fd1456170c05387d314361d0c3dd8a368fa719cc6fc47bb88aa48a482d89a30f0628ac52b80a70b861bf42a580db0aaa379a3c1d05b1346295c8de8a370e86286c3398c89218628340708a3f014a26ac3e98c6e8e870d242a5863b01ce20fc49e8a0d013a466a211c42312822982211c7430846295c5298a0d14c21114214865f13461e0c51587dd143646cc94a8a370f76297a3eec4450c7616cc51b90050fb320c41ac84688f7718dc2d945d9987e17642d847438f42294a211ca570846294c4d18a0d088a197a211c42314a628345308429236628dc2d986371192297a211ca571436108c2288a531346197c50644238846286a39dca1b14be1c866b68a48884729240888a53141a23b431d8429084616cc05583e506b21b0ca0881ab00091b969ca8bc48aa315445da41a98352069c57646d58a9a276a348c691153605a455a469182ca059c5c046898b96112c3ec464b8c9600443cf8031178e359443c8f9b20ce)) (q (ReplayFast.packedGroup 6 0x1e7c1d088e5188d17f61208b5d0b8a171c3e18b5a8743151c3b38b5881a701ec006804316962d8422b8c6b24a600cc3ce83a10bfa2784318854d0caa21e47cd8c4716ad010e03d800d01a6010a39fcbeb1689034e5f58b60808700345a5873f001a1e1451b879f13c2055c06986cb0b961c9c43e87e50b961a240218b5681a719243f785cb0b9a220406947ef952a30ac43d87d724e62c5a39fc00d00f62d82006c00d17d61cfa006c00d004a27923bec36b0a7d1cfe006807b16fd15ce4a58d6482af191c21a886f02ae4e8a2b4d03d2292364a29fc457191d104e43d94b8823715345fb40f58b8a0c3a006c07b023600345f586490f52090431980f5043219242b480fd0c8e2fbc71d87ef0ece10342018413036e1e7c39f85450da64fcc06e85010a7e42e42b992b88e7f113c39f9067115e20bc32785c7175e13ac597473f889e2ec42758b308d4b113c53e8aad0f3e13ae19e86a4801b046c275845724a60e844bd800d001e061c961877d0e7d13ae03d84ea87b7161c01943a188ae0dac7cb411b80f6046c1ed8beb120e449c48383a081671d8405949078c960b6c55943db80f6046c1ed84eb804a27d21edc43107b6283418f84eb08ae323c21886472746090c9b081030a1a31e47a58f8b25910f6e22b864b07b600944db478d9f36419a275c45707b50c7e01882558c5644cc12a823082371e7c08d807b063e192c5f58a52863f046c03d844f17d613ac3248553063e1c0c81485c51312121a275c44f0c66189c2a98193063e1e3456c8703013a4b1c9e4411b8f3e046c3258025114a151c4cf411b89d6113c08d80330b9600944d144eb87ee009422782e9023513367cd890687ef153c1fb8e52837b1c0c481407b80f606f45a5431f81fa0c7a0dec4cd09d601ec3dd8a9f036b03f43238bef1c76100c0db81bd0cc606d40ef84de8fff18cc2d946d397de103c71d8bff24162612275c07b09d61612352c6330e0e1bc491e44eb89d601ec26682f9153d13ae03d84eb0b0b192c51f44eb8f4601ec2668a27088203f43238553219a1c0c2758429145e40a451c85c7147513ae32380fd0aa6426c86686d30852086435287fe860728dc0b38b6c80f70c0c266807b0b0a1e145b7886b144653042758b568f0b192c51b4585848200c203dc4cd0ece01ea2b4c91d047f10dc1be407b86061334513807b145a03f43238553219a1c0c3cf94b680f71d5431384610432192407e864709f2154c0c9909b0ad208fc86693a10da61dbc03d87a90b0a1e12516ca2d0b9617345b54a35a27205fc0ad90e694634e2c8144a2d9466171c51a4a27899a03f474f4a2388b60de4999499b8c9600c452b8a0d14be151c21487a5133511e6214846910661f5c9c590f30c622d0423c8a5e933718c41df47c9884e0ce49d443038f460c0c26687c90fdf10dc5f783c3081a534a15bc2b722391f2618184cd0f761f2416d864b07411f262208a0d0c9618cc10c80fd0c8e154c866909b0e061b4c47b86a5115e1f2455f47bb8c66266a3b3c0fd1c7606dc0de87ba874328341d08ca114b6297c5548e3b14921fbc0d0876686071e8c18142418bca0902181c4cd0606288c07acfbd247e030405a80f4944713345118302848309040c382410382020c1044a23a2323fbc5118ed916821c545954a239db2110419c8497106220e47cd882f01fa191c71d81bd11ee315c61687030a8a171429f850102ee136404182108f7718744264303899a11843248a2d074210e4650899514461c0c07e8aa91c761ea46fb83031cd63fc403793510f75288e32584411446289c51285c7205128b62668a2d149603f4323855314624332525c64b141928c65438703144711045118496945b3b643ff864b12b11ffe32380fd0882118427c85530a7e1c0c51687ff145f18cc814904711ee07d46fd4a2d88d2288e4188f9b11ed28863258a56942b43cc8168427134d1aae55a86ab1501283e3b08767988e46a45ef4715867e0f9447d46ab8a92243a250c7a30941133638a84cd13ca00945a544cd8d561b2c26687668f171e9421488b28ecf18c4222876713c2266c4db47678f4a15344598655085221e47ee8a948d57118461d836d0f4a1aaa38dc7670e350df62f8875528be479c3c5878506fa4fea503cc4713d5279e2c98b8693c70db471349bf82be415a4cec7a30c660d142208427092e243c81688310a92171c7cd8c4717391c5638a89a30e2a009451b49598c6616cc2138a2a8e2b1e94325871513ca2d2c2a689590d9618c45fd8fdd10f125664ac89e48e2b192c38a899d13c126ee0708e9e933b1e943198cf70b6622bc2149223105e26dc36594b91a9a27f238ac7150c9211843d4835d0f4a43f238ac6cb0b960fc438a49598c9211843d4835d0a9a1e941b6854f1e9d241e319879911231c0c467488187762db2376d097008200ec0a1451d8886331a1d3c69312c218720e8c43528e900d65c9803517d600d41b28b43006a074437682cf08de154c9138a7306c60d9419a842b16e22c2c4df82b304b618ec3838f0724920e7c5d688a9115a038443288150a3a3f0404e876d074d1bb64408035806a2f02352cad90ad23362292c1b928350e9e4ac8144871b17b4161c49b074e40ca01acb9307d610940cf81d1066a0b0c01a8f9115862244a208a60806b0b0c7f982c303a20be4212819f066a) (q (ReplayFast.packedGroup 6 0xb5444281b1107629045f48a1e80230c4413f82e7027e00442618105178d130e36583650bf90046008879f0d961fe4065819711c64e2a09fc31105ce130c28180110dfa2d042a3803311be1bc419e8e751d522b0409f923e8023140c0088a5e89870034188827f05ce2c24261879f178e2d043468431158225362178635042a1c1c833882d25d222a41b981a10fae4bec4bf44c386220b9c3cf84c28d1b489c01944c38ff2065c2e280332716154c3138755146a0e3424d861d1c2e03e426142e785ce041418843bb83421e42173c79f05ce0eec188868d0bca1c1c97481a111170224107468d87760c4434686350f7e0a442ad880305660cf445285c5073e15144c8468d86220eec02586350f7e275438382b3067a1a3474f42e787760c443cf8031089a18d492488af0ff60b9a2f1c6350ca621ec3eb94e9174e2cac1368aaa87770c4400685e307751fbe227897511ed178e2f2894d0bc622942a2850111161fbc044858f25fd2616041888e92a31a6410743bb862200340188a1b0f3e065c2e683bb1609253601289c6920f17145f248d59d2e2b023fcc64b14a9124e41c882f092514062f285008603113431a8653142a0c0443c47c3889a19d219bc2b3066e48b239ec0930031127681690f30e7909fe3cf827f00660c4400687f916121f0c5df88d5093a2b023e1c033177e241c610923f013a1f0a483c64b14bd12761a3844d0c6a10a469890f308d2057c2e2849d106123563258a0b14aa151c41e47f984fe00cc188800d161211345df834711aa1fe42e28907158210a4698846902be20c47cf8d5d1f09241e56081e714bd2356622913b11374e2c0cb449d81123e7c48c820c879320c47cf82e7937608ea13fc311001a0b9c1a3827f0062179424e889b0f7e23542808907079200c2483c6351db216ca46ac04b06da3b4c9d9489b893a00c41a3857f00961efc9118c4d0a8e27ea24ec49d068e110453a842906170c2c234449d806215fc025889b06171e34418427f84fe18d4185427f84fe45a42f2849d0bca012c483889b11aa20c43ac8f9b11d1241e025889b10661f5c76c8a75044e2b4405189c691ab45a421c862b2402060c11980bd019e2f84976427f868e110432487a911aa09fc1dd84d51101235602590fc89ab286c26a8a749137125c56842e78622003457d82e70062179432488d50f52241c28083c98c8617948b4936d096a155c1e48089111652a407c92ff0b1e324c06a9177113634ba483c0310bca12d42ab83c9011252a407c901f06d20982445c4b50aae0f2404484e901f203cc8bb8177075d0b9e006831105ce2bea3b4c5e5093b154c24e42e7889a18d474f80e104761fec457906684ff4db413f888b05ce336430b87691c15105e59a8a531776105c55945418e0e150246ac9f50f7f15343df43fd8e0e0ff23fcc63521e62b02185c44d1d3e233c070870304761fe47cf881510620c2a280c5670c8612d42ab808909d2127c06b85010a7703cc29d449d896a022474f84e901f203cc24e48818f7629ba3f9c6430aa6496a3e1cb41129a2f1a173c553111609fca2382e68e670d1c19e8ac88dc715344e245fd8196143a188c1af1695074e0448310835f17f400681d3035d19de1bc945e83a719dc3198adb03a60a743cf8b571ada2dbc8b48c410e65074e36589e10a9a1e7c22886331ada2f8c32a875910f23e7c0e946d58a8e1b5233bc677123a2db233bcadb0dc615d433b8b170f3e114431a848316d217e42f180892982525410741d3987e074c5ab467795b61b8c3cf86350cee2782371ca950c6a3ef489d81830c06181c5b486fd162e1e7c378854718ba3aa443c927b09964c0a33bc6fb162d19461bc8439030648fc4c5897e835f06bc3288b610f4617f46108a95001a2b6c2218935086e0444371875523ce19da371cc21152a24d40888b6d0dc6502c5b794b90723110c31a887910f63e7c3eb83908e67179432a8c5d0a8a2da4065873301124bfc42280f9093b127400c43919f0a08ec1c88f868e8f336c27746518bfa24745b087a3001a17f43288adb035e2d842218a95162e18d4371940b29820d2c87946e3888624d4088867796ae1cfc41883e520810e461c894a28ca32d843d181af0bfa15fca608b6f001a2b6c5b08443030610e46b682d516ae06841bc897e8aff179433b41af8bfa00344408437009606bc0c585f10eaa517c904837b041625447db41af801a06bc3e18ada835f22043658631009610dc2fe800d0306480c49a8adb16c227845b694c116d2085422185650a9219443f9887910f606c40d681af1f3e3e6c42e8b57047648243d180e30e8e312c814857f10a61afc3ad86e309211f0e3e18b6113c2045454a4881801a2b6c3e18b170c6a2d844f08443084e22ca2f1c0890fde3a7c2f1818701e623523f7c5e318491cfe31a8f9f18363e1411d93f51a9e06ac39f476b8ed620c22fecb4b0f3e00342fe8a3715b618d422887ef1c8e21e45b788e124ee2db23f7cf9f20e62d5c229848c8bfb17f43e1c7a516c11cfe01780048bfb28dc00685fd15b62d840f38a948bfb192c00685fd188a2b6c39f85cd16d91cfe31a8653110a20ec30c8b608bfb19247c883a19876278a120c8030596300a069c42f25f501ee21383532139010e5f48b0c801b01ec006804301a61cfc5f5824114462d345ae85fd0c62) (ReplayFast.packedGroup 6 0x2acc6a88455091a2aaa174c27905d2044419780330703171c59f432f870e00741408b2b0a9a1bfca7981a127bd0ba61748111065e064613c82e9070e00741408aab0a9a0642085c10b119e13a427786ad07e90cbe01985c7157d0ba613c86350df509e613c8ff3057729d4149c54d0c664a22140c76d188509e67f98ad084db30fc00285b084cb2fa44d7410b810e1a5c20d810b1d3e036a0fdc1b10d85079e6238ba6827f0cbc4fb4139a972159487c408d93de226c9448b2a803b09fc00e80f5011a1204893408d803a0e1c13f813906c2099c07a8681011a00c439d408d803a0e1c13f813906c2192409f87a901ea1a0473d81e706b20a041c3827f003a0ad421b813906c2032c244936d0119079e1ac8a12827f00741c3848104fd04e609c80f5003a0e1c13f9433224d04e600e838704fe19242408139058e1ea464c413981ea0074025813881eb1e7c00e838704fe120432487a925b219241c3827f003a12043d48681027e03d42ce81a703b638ca07ac01d0d96079c00e838704fe192c065813f090207ec3aa80f5052507ee00e838704fe04fc2408a4b0c960a4c2e68a3a827f1a044ac801d0d9604fc0f3c38704fe00741b08649090205ee3d48938827f00741c3827f09021a0457d41398d021cea069c3f70d190076340801d01a604b63259127089218c450d8a2b14a6295c21383530886151c81740d38f3e00743408449009e18c41c3827f08aa192c52b82650909013e3258a1a803b1e7c02781391942007406981e70a4e05ec9008439042e297c9c5812d027d079e1c3827f003a013c06981cd05b6079a069c0d3009e04e4293817b194200749008439042e4e2c0fd812d8d020e1c13f864908b20de48638495143e0aec00c8279243e405c65487a904a61b8409641fba9d22e6c2d48ba681a7013c293817b19420074900838704fe073406984fd003203dc3f94139803a013c09c81fb0d1a489c1c3827f08aa099443c898b1a824e2a132cf9f1aa2123452441fb8272013c913801d070e09fc0e681e7931229240c8d4f30dfe1d6461c4139809e04e43468687003904e60279227003a0e1c13f8191039a034e069889b08a2224481540d3834a53a437f854d05d100763408a1b009e1a0400e8ca115f62b445828353084e17343198445205900763408a1b009e489c9008681070e09fc4e3854d01a62c2431885cb0cae21e443e88610fca007409c8af0803b2c2422a8439042e0de42b890c7160a125461a8a1f003a215415d80190eb24c5c90f40d3a44e1a044e3854d070e09fc0e68af1112232fa027c79f009e1a0406981e71436294c5068a2b08860d4c69889bf08f1079e069804f0d020e1c13f8a1b14a6283408a8a2d1345034e0fd80d3009e114425181e71566290456041e783ce1a1c5df41fb809e034c3408b0903f62bea069c0d30c6a013c1c3827f08a209945598a871db20e045f48aab12a620c2132c0d30c6a013c0f383f7082d034e027868115f62b441a98649088a1ea426a86a91609013e340804f04da286c1c3827f0d0210c452f8a0d14561c841bc83f311e609943eb89a3297611d40af8cce809f013c13680d308a2128e7238b4081a709b402786810946034c1f9893704ca1f5c0af8759297642b40d38ac081a71d54228838704fe1154723803315822eac1b1842f277a1f9c0698d3c8947114431a838704fe391c019836309464b3443c899a89474e2c2f1426d88620e1c13f8455063a11ca027c681009e128c5688633161229d46b2826d10f624dc3eb80d28947013c1c3827f149e1db41bc84310ea652143b185d72031013e340804f12b22c22027ca4f14aa189c251804e94ab18cc340826d84da29463eb887b11c22c12527d36d070e023413f42818502293a2d4c4430c6a238472388850b522c9a525c649090e53a43438b98948353347d08be894772e5c0d2889125d11126325803114bd04fe09f84430892290223ac45908620d8c23a404d809a006227ec2bb01e213f405c809a946b15748194a2f9582354455546d991324c9436c85be84cb0de42188264945b03fc74f447f89f211fa513c3f70065288e39b8e9e863b3a7c18e88ce91730c5c13c88b88e6f190c27c8736943f0de42798003075528562f693c093c71114517499fa7f221ea4cdd38b0ca5264686384948c27191c309496fa90a48da479c7d724e628aa472c87b0fae21e47cd9273188e2caa3b7c54718c6267a32ed4dd13a9086607d845d04320d8415a843711e6032c8c8865c8d030e1c7f9827e8ae718c42a688e5263109fe3cf827e89871a0433e876e84ff0034188801104fe15cc4cd899113c6130c49b8a1b02be28344dd83f311c61f5c4b749e3a44e26ee0828a56933718c450d899108a60de48cf8879131219524c8c7211435262e32b89898a9a268a2b9c79f0ae5147e31384f901f203cc30e851f003125d66b68ba68ae70c442b9801092b31a24578426d94ea2c141368ad0913715344f747f9801a286a140cd6d148109fe0088311001a09fc140912714a61fe450d84410c620d1c44d85c512b2283408a87551336268c065830e92b316749c5489ba1e628323fcd1271942130e2ce889a85031e7c14084c30746172c3188441068e43cc53a44c39f22192a13fc0110622003413f895914a509fe3cf83a30e663594442883b25422bea09fc6310ca6)))) (q (q (ReplayFast.packedGroup 6 0x21e432785450da602745078a7b15122a8412d87c8891f3e6c6239067151112366fe89eb124a281a244c54d136d105e20b8aaa890b171c0194479837e083c999808306fe253a23acb2f00b22e5a21cc0c50aba02140a24417988e2b021fac54716050fce4e194d11ff603721bdc18701610cce43c8f9b188e2922180cff3001906c69208520821f13ac55d40e98362283a060c88115e901ae060838700d6004400681af003a24746e08196818303040878387003a03a40358011035e0c04199890706f50cce985857120fe096404e833308290dee2e3859d13fa3f947cf8831092e3c32180c0c1021e0e1c00e80e900d606bc00886310b3a4dec32988851076125c4fa8651082d0306060838700d600442e38485003903061c3801d01d2060c21c806b035e11349bd82d50342275491f897f016a030420d837b111d043e1c3801d01d201ac0d7801118fa22241f9819681d30fd41c3806b035e004423a8479076a043c07485c706020e1c00e891d157d0c061c3806b002217140d7844d003a18c41808339092e34c4418815f1f3e08e40d088a086030e1c0358011003a167448e8f0c81d318c432988851076125c55986310ca621ec3eb82b3258e04640548009889a0b540d68c0301d200249e9410f88ea0fd41c3806b035e00740088301123a171c22689fd1fca043c19d8f9f28ae2aba180d37b060227d223cc38700d606bc00883f508ea007448e83f3089a18c416a86530362221441d8497173511d61fa838700d6004423a84790b8e10c41c3801d06f2517c55f8431070e0074035894d035d11e62298379070e004431884790ca511d61c3806b002211d42e3801d123a25d223ac38700d6065c0d743f5870e01ac00e801108ea0fd2242c91d167d0fd61fa8485070e01ac0d7844d166a3b6433a448586f20e1c00e806b002210c4a2f848529722cfa242c45306f211e68cf887887eb0e1c03581af002200741fa8475923a0e021fac44d07e90e966b68b968667125c24787c880131d6c004410f8bce3f92085cbbf03622e6a035c387003a247403540cf95e2311c584406b9fe601ac08580cf06662b440878387003a18cc48386528667033c9128ff300d62bea097d4b91609033e0978ff300d62b4406780330c62043ca5c86e30ca9043e442883b0e99033e7f98387003a042c0358649025e2b44230936d0bca033c3d4810f0e9a20e44178670825f3fcc0358387003a042c199818315f63ef463c913b08aa3e5c04e93c7295e0cd41d2885700ee42cc09786330caa151418a412f90fe1f544e3854d025d106e10882070b8a525220bcbbf082b35b45cd41cd8c6a316432a406b870e0074085806b039a0ccc20a8417084e0e1c00e8353120e427220bcb4116560e1c00e84430362241c16a4415839a01ac0198415088618d403d85c7084e22cc4fe441582160e1c00e806b06660734019838108860fd616a81b116550fce2e389748667060c21c821706f211644c89208819f45a40c18439240218ac9e7823306e2033a0e6c06b08c219241c3801d0216060c3d485e526da15fc0e691690c6a10e41b8866b10f21954199810f8a8a1bf425a82bd1926043a035c387003a042c0c1843900d648fc05a80c127d633ec03e930280d70e1c00e810b1fe618d40358033074a0dc41f988791f3e35449668b9a87e752e432a854d13e50e960c18c7922764f1ca57888903c217e450b406b870e00742f291690216060c21c806b06e20e94199d2010c564f3c11980cf881a105405e80cf17c24e3c106406b870e00742f2810b039a45a40c184391fe63ef463c913b08aa285c302860323124f1c42b81a100d610548598e1d06650e9647789f4872318d432a854518ba18b42ad42798a8e30720c8c11508861cfc126826881db0454221863506a6538c698883110663e7c3eb8f850476537402b81510152027c0b980ed0f9a1f6a085cff302162b440858191150e275459f9225166a24a44ea863505f60e4407f8c2d0caa52e42e28545113e2d02085c279021606447f989c7244a2bec197c34b05d318cc222849c801318d4329887b10f2085416a8c030cb6208c02b800884f3042c31a8653110a20ec0c88279136e48945f48ab284f3042c31a865310f61f5c43c8f9f03220beca6e94bb015209e44fe88c702c609b213cc6350ca6221441d922504f22fa45dd42798c6a194c43d87d72976058c91294dd0152221441d88791f3e0bec5f4896504d9042e7f9810b14ea042c0c88ff3070e00744e38b05244a171c57d8b0900d245a43b48b028217042c2e28191136e2afc2e382791581042e31a819105f60e1c00e810b05d22eec4be844317d20d4c41888331a623e7c3eb8f85047653740a8878885d318d42e282fb0b8e120c174844317d20d4c41888331a623e7c3eb815f02da058c7c2823b29ba0684002820d0112231a174cbb5177e28b44fa427981fe09e2085c1910c6a17141c3801d244a27f42e3848313fe27ec9b69169096a153c08542819762171c5d742798aae227a0c8c19104f218d4174865310f23e7c1c3801d02220a042288be7187e1d640d0917114f606c401985e507490a0613c863505d2194c43c8111050200cc4a9863511ca194a140c279032218d4174865310f20e1c00e85e50502183c595419184f218d41748653110a20ec61e928b10f23e7c08881910066) (q (ReplayFast.packedGroup 6 0xbfe02c83a905fe2c1421294030fae20cc222921085ff29bc2e382fe875301ac57185c71d3e2b92148c05907fa0a421cfc73307510bfe74f8a708013016403585c500120e7c24282ff0c6a194c43d87d708b50bfe2e28adf05fe1f5c43d85e518322bda242c39f1565116e1d08b2f088f500c58c43a1997652ec5d7816f16ed09e65358ac904f22bca1cfc009073e111c22186350b8a0e82223c5c50c6a01ac223845b08bb01ac590445b8ca621ec3eb8cbb170d111e0358a9e873f002402c82910b8a01641cf84470c662bf432988850fe232ec56644478b8a1a0ca01443d80b229d219bc059052301ac57440098b8a016414886330ca621e443d87d700122acc134d403177500267cd8f9f022201ac56f8b7915322c6449f92470b6230fca5d94dd085e1c0c0a8816d000a399c1598b7b04d20022148c5c50522151419b83b507fb01641cf8c2d10f61f5ca018b04873f016419743378b8a0164180863508860cdc1cf90f2866f110c31a806b14f2194c21380950cea21e419b909c877b065c13643b5888618d41d0c42507d6245a197c32f14c50e7e329833510f61f5c65694a2870b01ac53c807b14cd0dce1f592a2866f0c4419a92cd152d0c06035832f158d0bfe535940315e90a462a986490f523aba046c09d12bd022ea3b84590a4a006202cc08d00b2022c01981c11ca508be1ba83df101d06262e8897a816327d428289ee811b022c046822f0806061419585ef016102360c4808d0c623fcc006829110021bec0128b10852302340c48ff30c8e3ed414882ff020a29da17fc5fb15290a46006863114fe2a3455183550e0e0acc282839f05fe2ab20c4c647011a18c402c8ff31f6a00340c48213085a0a447f98059060204144e443018a8e3fcc37883368523274414889db107e27a20c4c9a713620ef44d4408d8b26062431883011bfa016404643378c6234144f04301831218c402c8301031218c43238ff31f6a003453d8aa1151210ac2d9430188ae191c7f98dfd1f4e26b453d8a8901c20d541fe41899fe60ed4045805900d60c044bd818906d622f4a77877b0ad10c0632483a08527259c0bc820a83130624252908280b3022c2f8820900b22cac3b38059011617c41048ff3174212545ab42098a5610f202cc33700b20a4c1b9830107be08245a04373811622fc88c8a8280b31d9c19b86330602112c04585f106e6084c7f9838500b222a43cb875921520cc21c2d11916dd0dce19b808b117e44645604337811622fc19b82fb001a311c458883b06e625ac5f58b3486e7022c45f8337088e0bec0068375188e22a4a248213085613543b38beb0d490cde7f98b171fe62a5462388b110760c044b5842b1fe622a43eb808b0be21d9c5f58b59015e022446b4293968231ac59a41b5884a128a045cff3036a0a4c3be8373036a0a4c04583370065022e04583851fe62db4006806b1bfa116c5978b2521460d14251445b933a2eea1b9c08b036a27f2045c1b51fe6022c0198293066f4a440e085e512ee003c0c0875109ad022e6fe808b0a9a171c319864f10f23e6c623857316ad022e6fe808b13c227544f78a0f188e0684456911b102a038419b415d9f6a06fc1b98603030250f4116402da8a600b40db892d09b100b622e8967048605d4016860d02b90e162c9829286e73ed40df8870836b06d41494331893a2f1a149c48506620a4c6358ff306e618cc3f08b2f16b649cc944928b089e1f9c2a28f9b0b8a161a1b9c3311fe60034216829318d6084c242838513ba274c4f9844f092e0acc3c188330f6227ac1b9845b182d0a4e1988485091a0a4c59f448d9fe600341988213090a0e144ee89ff091a274a198c485070a2a044d9833118d62abc3558445083a13344184331890a18cc0358a9d157a123c55784571fe62a3c3238dfd04862a940d083750ec20cc2247c485157a18cc1c289b3150201ac54e84450a0a107455288311f364acc67b8a8e890b0e1424286330602500c3f387d71f3621eca5c86530caa17142a28ff3006631ac0e084b50b0e16fc3b68cae890b37f4247848518d62aca242c3850c66121432988791f3600cc6238aaa891f191c7da86331fe60034222842508c20e14293949f08d220c47cd84c90066123c81785c50a8a161a293c4250ffe26a2264c6310b8e123e2128461205a245ca4f83df135911e654983d888eb311c550443d88b611e21c2caa9091e3fcc1c28beb223211d2104c633251e10f420681c12522353c264815f0b8a497c2ad820888eb084c006876708ea2e8c59e8b6b0f062eda23ac21308ea14145928b511d2e2e72282cc471f2625aa247cff3001a0e145548aa5091e446455e448f988e22c441d896b0a090e167f9800d091e500c3f387d71f3620cc43d8767070a52e400685710a4e3ed40df862f0ca61714445457183824a44319921b185a1d642e285bd041e156e04180ee8a4f25ac5a98497164d123e5f58ff30ece4464554848f15622a4454188d5156d11d67f98aa916b62e5c23a93448a0b2fac55744d58672128e1ef88fa870b2fac1c2449d96de2d0424ac44f09d50e160358495093a3fcc5f79119155210f45d88b3116ba0e145cc449d801a4b6c5bd4495842618c42e38565060205bc5548e3b0342283c5ca8b23236e1f9c3f587d710a6217c43d85050c9d123e18086310b8e38ec0d0848f100e) (ReplayFast.packedGroup 6 0x584418883304e25362076c1e300d603b404fc353088618d42148213213a34c4234809f049903b631a84290b6602a407685c7091d046602c8009138d02e65438009023210f461e88311f3e3e147cd8351084e110c31a8c4d205a15142e280b911d1046600489b68173168c1ed4057822a21e443d8f9f0fae3e147c394030342057c837813e809b01644e340098012015c0268151017100260048118815318d432981970151054659a863509062ed2004c057009a00242e286490f521aa45df84150112126c2ae84e902e60b0a054c8791f3e30fc43d87d7085e52eca6e80a902a104660048057017218d4329887b0fae01ac0aa8119044a02740af822882a30544138cf9f042a09b6228824f04d906460e1820c81730134559405780b22bec026c05704e20134004819105fe02e40448557059a2cea05cc5c50112126c2ae84e911c612e405c861d0ad60a0217fc009009a09c402b819106a62fa464088330fae528c04e854509290a462a285c52811064631a806b032229e453b8249884a16ca0c8cbe91062109c31a85c5032216cc47e8a9083232fa44188f9f1f0a3e6c2d188e880430fac214802080af09c402680090aea078c0c882490522015c2ba82910b8a044417f8b4118920e4217fc4290c6a0fac010c6c30b460082166c6350a8e3174640887b066a0bfa02bc63500d62c6c2a38c5d28f621e443d88851f3e1f5c41d80571f090a4621482fb088618d410a811103c603b41a98be91a620936418883302d605847cf87d71f0a08eca51865b0009092631a806b049229fc53c829118b9092631a8be9107220bc62e8aba83230bec138804d00120c042a981e30b8a09240358b210322022424d88e309d205cc59542498852189c22186350aea0444076835317d234c4418883302d605847cf87d710ca3e1411d94a3000a093412482cc860309c40268009150e17145f488311f3e3e6c7c288fd11d2168c560427184e20ff217fc7d7294a051a174c059160509c6004843d05ae111413842d780b22b42138c353102e20cc047c7d704e101360268009011e0164568843d00d6016417f8069059220e44178c190a022bfa026c009011e0132148c443110a20ec3884281a7b212e408f417389720e9a047c5750c6a194c442883b10f61f5c22182d524b2078c5f483b500af015c035874112363e1ca51802f02a205cc04784e6809b002402682810e3e52da140c05905d109c61ce94a2845317bc114404d8cae221441d887b0fae189c02c806b0aa60c0419784251f0e528c04e903904e2392c1c985d48053016457d400985220164004804d012218d40148aaf165e120c5d7402980b20a44004804d012218d4035833900521f5c43d80a198ba2ed2048ca6b15922bcc46f8ad2809b0a4402c8bbb01222bec5dd86350ca621ec3eb806b1566500c5bf400985220164004804d05022bd45578b2f01422eba140c06b156600a43f387ed0fae216443d82790c6a19542a2863518ba048c140427995922bcc05782d6809b0024148805900d609e431a865310f61f5c0268aaf07422cba026c29100b2002413c86350ca621ec3eb806b156600a61d0844680130a44004805900d613f4014840115ea2de4557855301123a7c5db83a528fa01343f384759f3e3e6c22dc911187d01364af94d5013a057c10681c303720132200c029052202462e38e9f177d00a617d829102220164035802915f618d4329887910f63e7c3eb809116f22574597895f29aa02a40b0826c81230a44035805915f618d4329887b0fae21e47cf802905f60444a018b19127e52eca6e816302da09b2014c4fd0a060a4402c88f9155e29ac10a86350ca621e47cf8f9b08a2200c2d88c3f1896090438280570eb22ac42b28475035a3f540458091104a00a43d7433985222aca075d1b7257e242a04fc4010852110c31a8215092e0ce43ee88311a62089c7cf8f9b049e05ac0b0809f1f0a08ec3cb85a301d623748744401842a1e0c0c8438587d610020c8c42912d6064441841fb87be07ea148c29100120e1422d8485093a10a431a811109922cdc4938c5d0a8e21e443d947b107a3e7c3eb84a51f0912760048291070a116c2428429088618d40888be900d20d4c4188833190234c47cf87d70a8a05bc0b581611f0a08ec113896d013a1272242c42900d612142668b1a890b18d4035848d0ca62fa4034883117023e7c2e38f850e6a2e0a22dc485084a116c53f84cd8a8e128e1ac8c4c88b712141da845b0c6a2fa462e883129be3e7c48c872a890b01ac54d841f14f10e161488009070a12142518b3f099310a4a0187d710660dca252c2250eca089a251c291070a00242428429088618d410a811117d20d4c4188833190234c47cf87d70a8a05ac0b08f850476089c04e865b093b001417d849581120da40a34485890a01ac24a8b1d0b8e3a7c58f4495885218d40f184950b6603b224ac635090a10a4088806b0b8e16cc247c429088618d45f48353106220cc6988f9f0fae058c0b68f850476089c0028e9f128d123622188851076538a242c429088618d416a8653034221ec3eb910b04490e161488abf070a171c74f8ac088b7221441d82c8870b01641da838485230a441fec3fd00b22b440348b0287fb01645318a6d06a6151c3e042ff958e2b840348a6685230bfc14843a9888a34c40b7888115ad))) (q (ReplayFast.packedGroup 6 0x24091922705d1048e004806b024605540b9811101522aec43385f90112157410781b90d2606740e98049008e0d8c274858d036505ce31a81710ca621e443d8f9b0fae500c0f38bca82e32b0455580e9157d0556091811100d605460548a9e825f2dd46b68b908247048c02c806b10ce17e4044820f037206744338047009202242fc8b030aba10e42748cdf0365048e02c806b0087219c2fc80892036083c0a981e080431c1c3f7400980122cd402180210dfa192437887a91d89046e2fc85571ee1010e00480211769002600481230c6a010c010806b21462cec22e81510066179408d812f0caa152448689cc8237110c31a83df12d61b0c418883903423e7c417823b023619520a8c043024601ac851845d0c6a04bc3298475027f20c41b9412f80d6428c091804302a21172004c1230c6a010c004812f027e02244768b2b0fa231720a8c88510760dca09fc06b00862c82004c0090086054409f8b4082a30614465413f8246010c04485f90886083c0d0838105a904be02180211675048e02c804315a1013603e884e8087048c2218635009a1794021883110723e7c4178f85047619540d0811b81c24392021c2c90246046c021806b031e2792091c11b0086016419b84930591046e021841f009a01640358ae9023617941f580890aae12d440c92a6823701ac02c804d00122ba40d081c70376071433185e515e20f7c1ba843f084e02641a58465106220cc40f881b078e0e6c3ac815f28c608b2048c6330121010e021805900420134581863513f6243c3b58c3c8087008402680591606046c2f286350aae227c09184b501fe20c424c849712d6010a08dc06b170d042e09f89e4819f171c5c6404d809a016400480210c660444019810b019e110c61e88311f3e08ec0708f85034220e44178f9b030a11d492386570e06151427d88eb0a7a131c7fc40cf888a107441c882f10d90136067803302360132067c10b0042033c097842702a904be06785f10c921ea40978eb8819f002402c806b019d042e0858633084e00840a8815588322f1a0a8c48d0ca604be5f484751061042e02c806b021604bc58440ed87ea1952067c8cd019e03b4458410b910a03b641d842715d211141a594f48133096c57440218042026459a402180421b04076402182a203b4319887910f6206c7cd924718961afc01080991f3e16c407280e3187e5324281806b16fe1c14215896516c2255c5cd810b06ea06ac60d875d07ee1794321825d07362eec2b181711305054602c809915f503b604c802113e9027e7cf8f9b013d026602c809901da0544221863500d6428c459415180d62b1c2128c3081db026401089d4813300840a8803301da18d42218099079230f20a8c0ed013230f44188839105e3e7c7cd845b131d04fe0fd89ee8133008404c83f7006603b408dc63500d62794058842717d220c42d9895713c102660768021013200cc5f48c371061026601080ed084e01ac22189e513fa02c4a5c85c710f2427433a8335013103b6076854d121d03b6010804c8123111448b408f84a6022a010c021001100a688e888f028900864ca8407186605d4a2980c924161a5c1c74009801201640108029011e03b407f80910c6a038408d844d17e204ae2a38bb482372d642418b0e811f00a4010800901c2023c59a811b13e9023e02c8009004200a4047806b15f62cd4070811b025603fc4fa412b8c6a2dfc5dd94030fce2d847cf90f0822b0c44a018b5a811f154c07980f90a3e047c24d85ef0ad63fd2014cab3004304ac010808f0c6a0024070844304763e7c4189041022a00a403583eb139504ae04780210c6a0024070844304763e7c4188429069611a2047c0590052008400480e100d6023c09f8acb158e26e40528c6f0a921fb43ea905f025504fe02c80210052023c004806b02a21f5c41980e1027d05469399492827f0b244de8ae106a21524439408f80b22b44014802100b201ac047883310721f5c4178f87294649cc30d815f013a2714319865305221952047c0590052008400480e100d60b2421489bd014649cc20e83511a4a347c3f683fb101a1852014c021001200a431a80e1088608ec7cf8831208210a407f83eb08863e7c4188469067e0c42014c2d700b20084014800901fe2b6c74b8b0280af06e44b04029804210a4004805901fe0e7c0148ac508820c2a014c33701fe016425d88330fae528ca01809d11c62c12010c00901c201ac010843d0c6a110c11d8f9f106200a44d38a79084a3f0a014cc3d04c90086004843d0c6a0384221823b1f3e20c407f8a87092e2a52004c05900d600240108057011e00a409f40ed80d603b409fcac9139e2cb458c81198c6a343c63740ed81da18d437d848313e103b613c89c110b61fc493940b991521fd443d845b0ca5027e22d8032811f015c0108059001201ac0148ac9139e2c6431a842d0a9a195443d87d7044e500c04e88e3165d00a602b8021001200a431a86fb13e900a6010802880af2acc010c05900d602e4010811500ae12845658801158d015e05c8021022a016400484a120be111408a806b158e10a4698846902de20cc0478acc804302e400481190c6a03b4035809f1396015c32985c5039a00844ff409f8012046405c806b013e2792076c0090172046403580ed13960d6431a84290b66110c698846902d6) (q (ReplayFast.packedGroup 6 0x8e612684430c6a109400480cb152a0d1c234909d10623e7c11c823b034203842e288e30e56074a126c00906c209342a2854701fe02240a380cb1575093621284a2846f002453a822381fa0f0c061884c809b088c0268547046e229418842378c6a317443c854700120d847cd8f9f28f60384664900512861c0c2a18a2e809b2a7c111804d06220b9c00484370c921ea41be81d3032d0746065855303a10136004836104ce013400485451576032c0e8404d801218d432a8cc90e0608dc298804d154508de07f83610aa6492a111c009004229d20fdc50f0eae03520f3c347036907461b091048273171c09c41978f3e065a0e6c42d1039072e2218462835f18dc11141ab8ede108a0cec435063d066e00182e082f315648c641739842194208dc43504a904661888b4881eb078c07a4117870e09fa00ec387003900461c38010821f02fc15b4107870e06ba05bc0b7108903660f1864a813f325c0cd40958f4a0efa038c1cb194901363d1809480871e9445940218f960032004c0430042002402c8c7d020e01340358a8715a2275408c8b20809b010c59d8021009a289c04f863500e20084021806b11c60274590895f0fce1f5c23a904281530e744af404d809a008204fc05900862b42038c0430012008463e8a86809b126c46588e3009a25c2021c11b00e200840218635015249cc94587e724ee027a054c635090602a44fd83f711c600cc04e84750fce1972021c11b00e200842f7808908a2010a038c06b00e200240108c7d01b22a7c2f78489022e096c725854f0dfa036c55d86f1014e377a06cc0710012008463e89b680e3008400485ef0112083c465817900e2174408d8c7d08a2043c06c8a9480e3157424d838d09d201c430e411b80b2041c0b98633023505ce004802118fa10f208dc6fb138d041e004802100d617c405a80890ba2232c107817901b253ec16890a081b30d8c1d88904806f1a5c7d680188043008401b8b3e808318d432988791f3e0ef201bc041004200dc22e863500d627542a6865510f217e461b80d9006501060108037008218d400484352486489c59d8547020e171c2e2808910ce083c0c08b4117c203cc1e641078c9e252c58b4041806e008422e8041023605cc5434041804200dc22e805900d62a1c2169403020e1f9c7cf8041077630fa091c1232485063e216810682e718d4a0181558fae21ec602411b934e10b40aa403785ae008601080370012046c21a806b171a1534a3a825b1c96153c37e89811789008601b802113f9046e01b802100b227f458286350df62afa067c6f10133029c0d14037823602640108037019e17e4035854d01b21ce401940d98b8e3a0c0d583950726160a067c0090bf210d403580cf13fe2f540c786fd1da651d412d8eef07c225ca067c00900b201ac2e380d90cb20dac2fc843528ea096c06786fd1da63bea067c435232a19642fc862b28a63f8423680bd02ea022c34b88b90eea36e201bc0090bf218d421a806b13ca153422894f30caa2fc481586bf10f2038c0728705186e3e7ca3a8033019e30fc3ad8e4d1d0606840d685a7006e0a8c10784db1d25026602c80090042046c19b85f9086a01aca3a809902e637c45ea818f0dfa2c0c37884b51dde12641f08af0831f514c7f080bd177105ce02c8009138e153421a806b28ea026472585f90a9e1bf458186f11df5046e010811b02e6067421581cd24e6063c08341cd82e6046c31a8451004206742fc806b091223fc5f88be30caa40ac07180e50d7e21e43828f9f186e30fc01981d3035a1d6c12e81ab816a39320cec63500d62a7c939928b031f1f9c2e38c37006505ce03580210236279421589b702ab041ca0185c70fce30dc4ff411b80b2008415d89c6820f05bc0a840d9938e03a44f740b5a3424524108405d81122544612402180b2002401080b5244e10d4921805d02a902d6010800910ce06040ba811b0b8a022421a924300d6171c0838bb911da02d442386050c0603640e894fa820f0024913833080bb11445e284eb16d9010e31a841b041e057c0d094e729750086083802100862afc433879102be0684a5d805d0fcd048e2038122820f008402181ab001201ac0c788670f2206840dd819d008e05cc228810682e70854555825b069e05cc1f083631dc1041e31a94e72805008602c8009008606ac0c7808910ce01ac08381bb033a011c010836315e202647014043839a06ac215811b00b201ac020c5c503a6022431a804310ce083c0af81a10372067402082250fce1f5c7cf887b046e1954070891e83a72afc2e38ac0839b046c02c8df0836729c42e38a6e835701ac02c811b15d206ac31a806b153e120c3c88b8703761da20d5c06b019f033c5c841518c6a267c329411b823617940048151244e1b6c03581d128160b140d586fd04b63bec77583e109562e820d5c6fd12b63d7c77d82891e510556581863302a9054608d8151031f0224476417395563c1c54a415182a2046c2f2800900d605cc1b182c504b644dc8ce8e4c82e7054408d85e500d6096c27f826b1c9900860108af104263c1c56d402194ca00845344151822201ac0a88336824703fc8dd411b8246140c37e86f10a8e046a0aac50307ea14e456d41238012048c9138155178e00249138bc50012489c0b9865906c6065c5b441738012489c0748ba082ab) (ReplayFast.packedGroup 6 0x440c580ec8063109401840ed80221e7c1298635001e045c15380ed056e0b0c164879f001e045c83388af105e23845c642c98f3e113431a804d084a0fb482382cb27fd0b0e16182c585762e22161c635049103b612980ed17760aee2e6819681db1e7c12980ec854f1e7c00782a70d0e0ade3cf800f056e109451f42b78c6a16ca153c59d0c92121c0cb423b8022062e3cf804d021f032447140b98c6a1e7c05c41079f220362018c79f17f900460188011054d041622280428063271c008c031020e1e7c996810700221e7c035801d0c6a08ec0c58d6d020a33dc38388af25d21fec0d085b12272038415b810f032e17144bc42b78f3e01ac00e84370cee27a211dc79f0022041c31a8cf7115e20bca5c89fc806308ec01880330c6a15343cf86f6806308ec2a6801b0f3e114415b83110062140c31a82150caa2f8c5f8902b10f221ec07280e30e0a3e7c61f85a510a613dc15d8a9504d628da15dc7d7085a535432d87b680371e7c00d42b7857608ee4f089e5056e18d4226879f19ee22bc3fd823b114a065c2a285c501c21e7c44f89fe856f00c43cf85bb0e0e22a445792e90fae20bc0d394b9134627f40048c67015226da018c2b705762da401880330f3e04d443c8f9f187e1b542288bf120562f8c35f875901b21d6c2d285a7146e08543cf8635026a21e423a8fd509ea3e7c61f81ad1ada068443d885d01c60394188880105862d8449a8a9516ae31f41ec8b6d0b1a12442c08139072e39fa161c4510c6a010e212804285771e7c3df42b793c204144fd42a3801e28fa148c0f516fd0a061fb8ac0831f1e7c2e3818e84ff29d43c589c68217042c4e342798aba0e32138c79f03be0022135c79f1f22002212bc7d7082500c63cf8031009600220bec25702fa0b72133c3f7177d09963cf800900d628fa12ec6cb0011034e2e580d284ab2aac6378ba084a71e7c913804c846708cc12d854f1c95077e12981750dce077c00a88e684a71ff4195840d087608ac33c846c83bf191c0c081750dce0bf40ef424d856610ac1c3836704ea0f8412d83c5193e466465a4233a13e468411942398fae257a11bc62924d908be7c4895e83b3018c0ec422da13e468411640298106050409b802884532a1c12d8a9e822b045454542238c0608c20dcc1b9224906ce10c800d084a0fb431881b30099086600781d1001a28fc026821900d5074602682f917d618c42ce804d001e294c03684450a0a16cc5248a3712061a9c3818627146106ce0de9046827f003c50640a185f20136050813f0db602841b1804d01b2003c52b8635036628342418a2a8367115431a82b50e6104fe00780d9146e003c06c89ba825b171c0cb412b803a28fa076c00f14a5028600780d914a6003c00e80d9147e003c06c80a1009a08d4224872101da04b2060c335018103b6212804d200a04fa060cd6d08ea01ec3b940a1801e0364529800f0062036452f800f01b2007451f804d014210943e18475106202ca050c00f0f09013e0078a1a809b003c06c8a1b17d6013c7f9800f01b21fe406c80311c762aa40d0804c809f003c027404d9492294c1178a5e801f0024007804186ca00862fc885100ba143a007c009001e0744060812b0aae0084228800f00120ad41b086350caa40ac43c87030645003e060804d0012010405b800f16c23c340cb404d8012010406585f1046d010602080c1004218d402680a110f221ec7cd87d7248e1c1c08a4041818204ac01085f90182013408886350caa21e47cf88fd187e18d432a887b0fae21e47cd924929e60c444988b5d0b4653544af81ad02d60102060c021018200241b080ff009a02242ab8147013a528c3f38f9b200a4efc92540c1801202dc01080c10366003c02685f9011203b422182230b8e0044a6082391721003e00787688447013421486350b662db20d9c00907fe0302076c443085206ca060c021009a030421486350b662da2060c0210a8e013431a865510f221ec7cf87d71f0a3e1c0d0815f01124b92010c22315f601342148223001203b41b08335043e11142348839105e03041d480210621030602680ed066a088c4b48429088a11a441987d729460274698815f04520fd2010c021002252e406042238446002211bc0890aba126c1878a350a421b343a586c481db03b400487e315f503b6004823703a208dc319804d011203fc2ab8147013a528c3eb887b00121f8c0764237846e17f40044239868e34ea11bc0090fc62b6c0828b028043008418841b382a2212c16a400f801e0252010c0210f762b7a0b8c3c301861b4a074c72d1d8102ce212833f24310136026800908660d940598027018e08ac1a680d7828605d405b8912816702cc08280e881670024026829d1556002402680b306ca03a406b829d15760d0c1f082750aa64bdc78440e981ae2a52059ca9f0012013414e8aab001201341b2843308e61034a2f80d705ce004407485470622008414e817103661c1c05940e98012013414e8aab009a035c11b804d001210cc1b28473081a08e454d801128be03a455a4239801201341b2843308e6103c206829d0196154c17a82ef029a2014173945f02e108de004802106ca17f453640d7801201342199242812b15bc06b404d809a0024063843b045605d43fe88c900110136559804d046e18d4212824d04722a5404a85471575))))) (q (q (q (ReplayFast.packedGroup 6 0x36431582170f3e19243d48bbb15f6326c2a686550b9a1a1c75788791d7214a40194025804a001c01889f50afa2efa018c02500060364133802513ea2bec00180d90f3e11445dd813f177d0096001879f216a2e6c01289f50006036400384fd01f610e4289402580061e7c3bc40038006010c0548265000601ec012854d000e18cc0548a5308aa04443cf8a2b149210ac2258375013200cc0188a1b042a195443c8823057e0ac444c9418813301ec0018098815301ec01281110d96000c2a680998c661e7c199865480f7000c03d8043825611143198043004901ee04c8265004a1534001809914a601ec0018a2b086a18ac00e823281333e4403dc003004a007403d8a53020a161203dc0030f3e18cc01281110356195443c800708b201ec132879f022206ac32a887b10ca288451585c3013101ee00180070f3e0ad41af853f2856286a02ccff3000d000e012807b00b2001c3cf80090e5e0034001854d088a1e7c5f1876115e1000e05480070f3e002439782b508762ba410b80028153041402c400383063e2c00184f280b3001c3cf80090e5e016457d407b84d601ec01240818f3e20c441c8475249901ee006879f1ada18c4088800900961924040846100f6153408294f3199251ec32a87590ebe1d6c38280e501c621e47cf8c3f035a1ea44aa8ba116ea08fc4ba8491027217e4a0340a1800e1e7c664947b076e1c0c0708694810300343cf8009000e01ec2a68bf3082901ee00684510f3e18c4003800908b2153432a8be310f21d647cf8c3f03423554292808b0bf21a5c0c0820c80b31e7c02bd0250011009602b80250f3e003c0268007145a297a02bc79f004a003c10c8a1b0f3e0094026862b001e032400380570e4205f413c40578f3e0094026862b001e00741298a531946428c02b84510f3e289403d84751062538a02bc0070f3e52e42e3887901824272012c9a3000e1e7c004872f138e00343cf8d6d000e085c0049025004a279416389ee804b1e7c00380090e5e00344fa84250c620e1c012810b0f3e002421d8237017617c40c2862900ae303c0408190804b0034212879f13fa171c00cc3eb012100461fb8a5e801b1e7c004800f0d95001e3198011004a016400c8007001a028443d87d719ca2a52050c79f18090166003805917d6009400880d90c660064006879f1352444467289ff0fae0fdc43d88e113b90166012801101b20064003800d0f3e02841fb80592222172c0548263151501663cf8b5d00b22a42054c00d0f3e44444d481b3151502860128115004a006400880d90c66001c006879f0142240c381806d048e2d82050c79f13b226a402cc4451f5100960128007002203640ab80a10f3e192402c80330d960a2c1b687090f5233d202cc007002203640ab8633003200343cf85cb16c2111425f4025800e028400c89e08023006451b800701522fac00c8633004a045c02c86cb0312004202cc79f00b2287437d8a048023009400c80a9022e18cc003879f0a9a195443c8f9b188e00446fe8b5680230064003800d140a00445194117800e2fac22b8647003200343cf8999022e37f412189d707c23782054c0250152006408f87e11529047e00c8b60822b00643198007001a1e7c2a6865510f61f5c08a81058c660412054c01913c21e7c054411780321e7c12e8998804b00640038271146d00660128018821321ec44287d71076339466a8ab281db05a4100401980320364003800d01da055c5f5811713fe0fdc08482bb1365045e2e5819681db0064003800d01da0426672878d0fcd03b60768007003203642278633001a1e7c084890303261c0c47b88af116220bc41d88e119aa11fc5574109849226ba076c0070032036417c8633001a09244fa4019804a006205cc0ed1419006600c800717d6268c00c800717d625ec2e8879f00121b2c09689fc8033009400c80b90c66001c006824914a503b6a018a5a81731e7c00780090d96001c00680b901624a4c0df80570212040c08f869709f502e63cf800f00121b2c4db89fd00231e7c0084019804a0062018cc6b03390066003879f0c8e028401884572746090c9b08103134606dc00c834d001100c600380a10f3e00c43658059134502863cf80a08063001c006879f043202c46fe89a28023095ca014007800e2b6c003879f0022003c08b8ae901da00c405c80070f3e004402683f70f3e29d48888b0881db00443cf800f022e001c5748007002218cc124825315f500c605c80070f3e00440078117006229d457486330f3e294467240318172001c3cf8011001e045c5748253089e18cc57d8031160902e60038011009f1e7c0274007800e0c4431a879f017203b48888ce50fae21ec32a879316dd03b60088007017203b411d8a9481db114431a80ed152904fe2e6824081db0c441298b6100622db205cc0070f3e0044054c00f146d001e00880ed000e02e4054879f001e045c09f8ce524ee2e4209fc79f031d02e6054879f001e49dc52f40a98f3e003c08b804d074602e43eb80a9147d001e3cf800f022e013409f8553056e0a0400387d719ca0aec5c642b78f3e297c52d8a3f2852001a140c2c50f3e33940c7c7e703173e6c924413f8f3e003c1d1813f031e296a09fc12d147103b63cf80ed002201340c582810f3e04fc153c1a71211062e09f82bb157d04fe3cf813e81db) (q (ReplayFast.packedGroup 6 0x6e31c90111d290066458883b0165004612d8b28801f004400c8d9b001e1e9c00cc00300223e4431b8a0116162dc45a182af01ce1c1c159879d1081004600791df0006003c63e8637179228045858b71179a0abc38383490a96085422880e70aca1e7492387c71fb222a445688270faa2054284812905320c22007c205001b000c5e0400980060b3a003cdfd13dd000e0038ff30f3e0024035801d000e1204001800f001a18c400c801115e22bec225827e80231e7c004806b003a001c240800f003200440068d6d082a1f844f74019800e1e7c004806b056a120421b86490f52326464d84f28023000c53a879f001201ac00e80070902000c324800d1ada1ea496c8aaa801300640128beb00360094008879f003201340048b7f085206f44f1402580122ba4012879f003201345168006804b1e7c00d868700122e4200dc0090f3e0a8c00cc009000e1e7c008801b0c6627942a686fb16422fcc00c401b8022002400d87e116fd006e00489e480333fcc57440118012000c54f40098036002400c80110b96010c67287ed101a1e7c02683f70f3e013423f88e30dde027406581a3168100463cf804d001e010c00880430f3e003c0268031004a286a021c79f009a003c0038a2d2715006e00480190f3e01340078003141a172c2e680431581002600c80090036012c319804f00ae1b2c3cf805902aa339202cc79f0df628aa02bc04f0b9618cc003879f0df61f842a68a2b14a619541af843310f23e6c62392171491013e4d185cb0b9a00cc1fb89fc8097006c0048019000628342e585cd0066010e1fb8abe8037002400d879f01b2295c40089a28037036404c40098f3e002402c80190036010c027879f0012012c3f0800d0c621714003879f1e1a153432a88791f3611d46238afb00ae2e6a027c00d0b8e1e7c0048007009e0d7c21993230b8e1e7c4fe89c7004b11d401288e2809f1e7c004800d000e27f4058847f11c61bd437980d1017e023a021c01b0f3e0024003804306be10cc991804f100223c4581404f800e27ec35e89c680871e7c02188010fc22ed2021c00d0f3e27d44fd80b1000e1164222800d0c621e7c00482b50006151c05092b304fd006e00c8043009e1e7c004800d0006001c4db8489003611541af8433264629d498f8d6d155609ec38d84b68037003400180070f3e01b4559801b088a0d742348081256629d2027c00d0b8e1e7c0048003000e26cc0828aaf06be10cc99188f114dd010e00c8043001a000c2e280070f3e2aec4db813510f221ec7cd84750fae311c53a805704a9010e00c879f0012012c00181d280631e7c2e58218804b1f9c0464019800e1e7c00c803100be18cc0128213085a194c43c887b0fae3394021836300f6112c1ba902910461c0c158868b009d01ee3cf800f142207442be8a44808718cc3cf865310f61f5c672800f0085009602f80310f3e00640018007004a01ec0488689015215f453a40a980061ef2048c00317d629a202fc0310032044404880a90f3e000ca74868700be2a9a054c11101221e7c007809980062832048c635042a001c17d879f085a0544329816b02c221e443d8091047100c63cf80190c6600c4329879f000e0bec0888213085a21e443d87d712be53540b58161012233940078a1b03a2334452f40919f3e09b2018c019004a00c45f5800314e901ee3cf800f0006001c50181d10afa282a018c007003200941b186330f3e4b3443c8652804b18cc3cf8019001e00c4012865280bf11443cf82410099010e5298a4907be1b4200dcab30a0a2aaa00cc043003600643cf86330ca621ec3eb8ce5000e268c94590251455006600c80430036000c50680d900b208a42cc807a80b34094003401b8036010e021805900be18cc3cf865310f61f5c6728a5280b3010c018805880871e7c00c85f10085017e1f586d080b3000c5594057837e221c14940438c921d22012c0030212282200cc0030f3e18cc329887b0fae009467280b90f3e0094216801b00321e7c319865310f61f5c134802580062afc01280030f3e18cc329887d0fca21ec3eb80b901da26da012c79f004a1e7c0048003000e40945594031884a000c3cf809107da1f7a012c4250031006e3cf8057000d000e00180d9004a043c00d40258036009400180f501b2001c01885cb0b9a28b45c440318036094c00180f5004a00c485280430f3e18cc22283592059010e00d82530085006e02c801a8087009414880028037017c012800301ea03640218ae90a9a006c1fb8b9080bf010c012800301ea2ba45c6854d0b9a006c04c8b908087009400180f513c900963cf802500060fb4230864926350096012800301b2017c06980430a9a1e7c32b887d0fca009400180d90c5644cc0af820080f70fbc722405f8086017c012800301b2172c34682530d961734003854d0c562cfc27c854f063a3a7c1aa8ce11a2e1cda02fc0071fe6010c03d854d000618cc02f8b0480f7010c012800301b201ec34680998f3e026443c872681331e7c61b407b98a6069c3374043800e3fcc00180d909f20094129862b000e1e7c2a78d1700861a3451185e1096a185c34e89c680870094001879f0d0e094c4e34031820e000a012c0250222000c06c8031144e009400180070f3e172c2a6801b0cae2bec43e87e518e6068444b403180b2009408886330006) (ReplayFast.packedGroup 6 0x76c0b08e2b051a3882013c04101060604013802d011205c406bc0b701ad06060448171016e000c06bc86b0aae219c2fc8177030e12e43a385ae81071e4488c80b7038a071c5f081bb0106035c001818710ad035e0dd81fa804f1ff401380c70876035c115417d8b82173c38f872d1ef905c62fe80890196000c2a980b7028a03e40bb886682d701f4810403583c6087ca114003800600d20b4c003084505860018a1882bb000c15741558006510a0a8c003271104fe00191f48273000c6ff413580062ea2097c003145104b6001898c8257000c4f641298006277a08fc0031629045e0018bc8822b000c561410f800627e2085c00316a904260018b72820f000c5d6410580062e9207dc003179903d60018bce81db000c58040eb80062bba072c00315cd038e0018af881b3000c5d940d380062e12068c0031479033e0018b8a8183000c5be40bf8006291a05ec00314c102e60018b388167000c59940b180062ae2055c003136902a60018b668143000c5af40998f5217d43c34093812604c4a10405f800615545e040599aae42ac3b68284806f000c5e080370ac202a4938403780062f042f98bbf00062f042b0803700be2bea01bc003006e294c5e085610c8246cc7dc8b6117761c1c27687ac806f000c5e085610bea028433686230c4a1e74559809915f646cc5b09119177e1b4c02c809d166a4b1c01b8637101102660018bc10bea028404c80a9177d02660018bc10ac217d402fc66d0f3a028404c88af2492491c02f8b608153000c3028bc10ac20c542ed8d572156038407e866d03421d6457d879d0479028600183b3178102663fd809918a6294a04cc00301322eec2b28bc10ac2218c7c687fb0c6e02242fa80a1201203840a280a917361d842d684a910e902a604e88f51566083c108898702be4b1c11040a18342083a04cc003242a2f02048c4290a39023e2019150811b000c5b8407b80064c82027c6251a3900b600680198006006401a819f17262f3c5618425088a18dc0278b0b0b6600b41c28b70809f000c5e78637084a1d9c3f18ff31792510c5a187f716e100b60018b93009e1f4c5d64019803200b42fb807b0f420d4c2228acf12c501ee3d084270bee18dc046863f0ab2230c4a2807b011e46cc5818b05015e1bc48db83eb05a5023e1a987a1036a02641048ba1174e03ac5ab407b85822ba403d895b236602bc4048b4a811b1e842fb8be910623e7c7cd85b1248e03843818d4480f7230c5c3402d958217dc016807b14e900b62fb91ed0f3a15642228a9f005a03fc44a87031242491a016c5f711862a541c48aba80330064016808d16820164584408d8ab217dc3d084290c7616cc5b780ff011a22541b08703163e0fac823402d803200b48d980fd00b20da4428402d8bee230c0478ad10f4218dc22284290bee02442ac80ff011a225419a831b06260c640164091885216cc58b408f811e024457491e501332c0c3d0863704262b6c58293190aca22a445788290fae141c8da40918c6e024404784290b662da421485b302220fac05540918c6e10a42d98b4b011f0d84046c0ff10a1006600c808d00b22a0a046c5f700f7082403d40818c4624aa03dd1b3153e1e8455581e7152900665608a750bee2a7c00c84430f421c444188f9b0ab203fc92387031129006654f8019152901b62f5824a80d71304460802a80bf03fc3e740598ab205c2012c00f00664a44012928e80af000c4a4404d80062c2a011c0031685005600780330046005431e8922802b000c01182cf00460164237800f0066008c812940b0bca2f541a68bb9002a02ec02688472156182402b40598046003c01985e517aa0d345dc8059017647cc8a94059869a10ec5ea8c8f1772103c5eb40578876085c5ea8bb9002a1ada011c00f00661ff400d8023002a005c5dc404f8006509a026c43b0c0a15bc62a869a801f003c934804a806f2cd43788bb4801f0814007402d9e8a11a2007c0031726000c00d800f086a013ca3a803708aa48a45008bad0f3a0dd41f0844b009a51740168b0a809f003c812801a806f000c00d800f086a40948ca801d0f3a51d40ae8b0b08a201343158fe128a602f4899808b02ea1ddc01b404d80062d0c12d863717921bf4a21854b019e3bbc725880710ca3e6c44685f90f2e097c77d8d8b0b3e132c77b401b80062524500400f809a49a40078b4b009a477c02b804d0c4a49a4007801b04ee234c590879d0bf6279a00dc057009a49a4007859d003601645748b7f009e1e74097401b80ae0134934800f15d22dfc852801a80b317dc0118f8f0ffa02ec00b803680af0134934800f13c9013e0268f8f013a0d1422086250c72039c70888b4809b003c021804b8006210a021c003172500c60018304804b100c8e3400f801e009401891d50ce6189413b88d316ae2d843ce8c3b036900c60018b71004b0094007803123aa19cc31282770bee1e7488b85450086234c2c983450c6e06d459584111741010e31b892f0086164c5da40438de2077c59a4031800600940078031068a077c5a1844108c237f45d6824d036900c60018bc108ae48a43ce81df168617ec2c98bc8804b2784012801d0c4a003c8ea827713de0d1c3ce81b4804b003c00e867313e900760018a008023000c008400f8006003c1028b70801f003c00cc4450c6e1c1c3d080190f31))) (q (ReplayFast.packedGroup 6 0x244576407181ae014c0ed806700560d841b291f702d203640ed85510b8a3884038827515aa2a345b281671a8503660d481a515fd01c671082750bd22d8a033c0d702d2014c1b0836501b22d645ca8af30ab2069413a92f71c41014e1b08aa91c7648cc1b28181007b17cc015c365006e014c033814123ee035c1b08335005619b43ce88c302d218fc257803d07e211ac41987d7272a1e7423588330fae3e1c18186f9160900f61f8879d08d620c47cd8a7524922a52015c053026e019c6a2814110ea19b43ce80d7118605a431f84af02ae47dc09d807706c20cd45548e3b17de09141559087088a0684206840f05ee131c01e826f00e2037c6678125005614c423488350fca05641f881f903fe059c2e48ab682b32f0c3b08b9c80cf014c1b0836500ce2aa4894818080cf0d940cf8361011a0d940068053028204ec09b800300ce04cc0ac84bd10623e6c09b8141009a05d49df853c82eb12d407a4067886e02dc651822b0a1a019c881415987e204542148c83009904ce06b80bc80a7035c2ab8053000647dc31f88c3095e01660b48199029d014e2ab80d7086e05648fb863f29ca230c3368fb90c0a182c0b4805306f22aa40a793e900b2422409983ab22ee066c27885110eea0f62099c77b08cd014e0ac94e50c16155c05b836106ca4bdc099814501fa03e422f94fb00a6066a099c15929ca182c3048557086e02dc1b0836501860b64171813310ea12e406a8cef08be387c88d4159886e155c06b836106ca056406382e302e906063d4819f027239aa0bac17125ee53ea0b8c3791f160eac056875527d105662ab8145027e1ea40cf857681c707b407181e503e638a2071cd7503d235a206bc08901c6009c06b80e306ca009c8fb808902b205bea7286050ac2236433640d79186035a09fc58d27aa13ba071c5f7004d028609f80a1089a038a0acc019006d055e30391208257338c8f440b386b20d3c0594129801a0d1c0464121a5d6084208ec09b1309046e3bd94b4822719047684105966e059c0b441018abe1992027c023168218dc0278a871db216cc58b810115a204148d989d4820b16cc58b87a1088a0d7432f8469167604343008830820318dc2d98b170f4211146b68b2b06f211648cf87d8809f2d043d0802324d228ac31b84451942013c59f815f0aca17240d78b2b0f8a2b440d383f10e01033637e87a902aa3b1205dc43f07ce3f2a041d3250ba60a0a032c08d01760d7c011803100ca0574066836306be010c05e825b1c8a0f840838101009a041404181550dfa3942082c79d0062010c1f0810704b6045448685f90066393423a93088203115494981bf17a211e41bf87770202301c107408386c6003c3158033226605d4193867a80cb3fcc1b180cd02ba11c4026807902ba08d40328bdb020901960ae8079046a044c04185e10f3a01943ba84d109c616fc86981a125d21c0c6a9406583c6178411a851b06320c5c03291470b36426485883d1096a434c9f74083806208d403c815d0066069c04187810a36428418c831709c22342041c1e30106122c84b915f029d020e0f18d6901064262089c1e3042e04149ae806500ce018c28d87750f020f642df81610f1e00ca082c1e317ba4284a7d8d710f02403408e83cb1ad102ee05d808c819b0d7c06680bb02ba11c4a3a8105004645248d0919d213e010c0aa81150b32028c07d816f1b8e37141568d60820b0d7c0669231229246746bc8e87055a3aea066c363009502ee1b1801c815b53ec80f90a0813f152ca0640979c1235c4041d3f727f901d633e8ca6807316e45814013802619cc5f5801c802700e4009877f0ce6043404640398222004c3bf8c6b023605a422b864504861a1494a867305f6040c03a8039010602b4024804702ba09f403c8d7f265e1dec3c081130209020e3398083004500e601d803918f1020e19d80830026046c33981552765020e0888e1880272fac019800f012e4b5489a8083013e10d40ab86471f66004c1154083812e2fac019800f08ae10d4041914b019a088c121408397d600cc0078f9102d23fcc04b8673117a4b5489a8083025604a41f492c0810710d405681530026020c11140ad817631e204fc09717d600cc0078457086a452c437913107ba090a04bc457227e2fac019800f0392073c4418beb0066003c0e481cf0cf605a4339809718f2239c85981550dfa3a1c6bc81f11c1d025e21a845708e61a641188609039e134c5f58033001e085c090859b015a4204023809f012e0144a7d409f8d3219cc5f581c9039e19ec019800f0b36027c2698159003902b61188609039e07240c680ac82b305a403c803110d235c409283ef01a5048604f8699039e2fac0e4867b0ce61bf40aa8dd71d5200740908d7900760bf204fcbeb086a027c086836b242d027e5f58033001e073c2cd8217086a1a641188609204a134c07081c90cf605a4339810305fa14b4297850d008e00243ce9217066a027c3c08d7f2042014435082b1054a06040ac807902e204a20c0c3ef023205c631b87b482b336bc3878db2813f31fc04f401388ae4e8c00982428177044405d8457019a0944019800f226624ec301850b26c207740ac82d90a7d056622b8435042e05c49d1824302b2004c2108609226505c622b84350c0618442b691328107115c9b288e6808302942a5822e805b) (q (ReplayFast.packedGroup 6 0x56c001800102b203ec01a804d00520cd402d883107ee05a469c800c82b7000c000815b00ca000c0388029000203ec48e815c82e3041c02686b50179057607a804d054e02f20adc0fb123a006a0acc91d01f5049e2df84cb024d023e207880b011d053e53789c50cbe2bf20a1c21d04361a5a09cc8bb29c904cea728555062904be31f853a825710dc17a412989ba165a069c06b0065034606880d2824f177c09541258f421d3200cc4610031048e01b89f4800b1be40029410802f005c4c941218916425a00dc01b017904661b4800106dd04063118100807b17e482d86df0dc2158433687750ef60224107886702a600f400086fd06d23fcc2b0802b011240dc0b782bd1dca1d140f040498ac217e4044820f10ce13bc38e91770092163c25387870b6e130c1e88d7e821f00042fc80890dfa055408782a522ee11f2087c0290002000c0aa86fd01121ea46df8f6705423c1400085f906f64592086c5230b42167c71e406b80d61e3a085ce390a46168c7a3410982a6075c3b6908882070aa40b440eb82061362058c17d0b9e02c42e787170e463d5a074c699029d03961ab884881bf08440a7816881a73d8c7ad871f1e7102b606980df0159034607280d11e69039639687191eb903862b588b7114d037e39684b281b3036406dce751d521cb475d40d981b21c8c3928e6e81b339cc3948ea681a739cc3a18ea681a31c5c79e4029833e1e7423d879d02ba0074001843100ca11dc3ce800908a6103c206834308620bec0ae801d00e2041c09c804d0e0e240407a936b0002008c28b88130fae219406880bd0bca45a452e8121022a057c0c3890b085e088408b809d00520e3a068c15d003a041c03886b50099033631d82150e0e4924416833d115a20547e040c78062010c12d83ef017a03060058022815b39bc38b8e76808f0fc41f780c0801703343ce8027003a03440058047015a01941af80c7265a03aa063d32d01ca0f8486c870726f902b6066879d008e02b4005802701a2115402682b5020e10cc6b6863b00864c7c01983e106ea22642f2869b0c861b1a056c027008e002c00e80cd0f3a02b4075932d021502b60468027003a0334068800b008e0d6c3ce8275265a031c38391fd1ced011e013801d001610cc90b8065019a1e7403d400b9bfa32e41af80cd117a25ec0698d770f02084400580470159034e043897a81a3009c02540cd82ba009c00e40c781ca0f84784403d8ac200f205cc63b03d500460088108812b036c6e680c7012a02e2065c035009902ae3ce87590ee2312c1d593af1152096463888650361025e1f78079012d028e0b280a31c0e441c6e6405d86c62274055403d8bea00f4044805d029502ae34f804306c61ae4219802307161ae4219869f008602ac1b1919d234245246c983d1040e02f41f786d681773abc0748e7a81633d4c3898f5481570d8c091836308f60d8c05580b108b2323c34f9243080a1024205843307aa0f5c192893d017613f406580cd0dda034402183ef1c8a382412d8165150d0346068838b025d03363498525130a050a065c55f029218740ad862309f21aea05dc7a706c6490c21986fd02aa1a7c22c840507aa0c9449e8e511cea0a6c74340b188b247e2055c3212229006e006801b01ea0154026844318123e7c418819f0c31006e00683f1006a013400d86f90119006e0068035009a0d641f88057033e007431d846b03d620c40839005019a0034011842706b20fc400d8071009a072c41888110a3a03d422184f905e228b474f8703106e0232053c0310085025604a810f015e02aa04ac0a7014602c2048c7a113e900d601a801300ab015c0504035822a02ec08b80910196025401d805501a601941fb9295117a066406c80d10212033c1f4803481b3036486c80be81b3059409c8e0481a7034c04a803b017a010c0b280d787ee19fa069c0cb01220154050834101190246050815d00764a547f980bb012a1e7404880d301a2046408480c107ee11041f39069019d0246216879d01423fcc01d80bd001a02340b280908197028406580a30045032e01180bb022e02841aa803b017a49cc3f687d51d3e038403c8126818f02940538a868177028401d8645018e4a542818169020e04542168c6f014a1fb43eb87d5106602ec00693a301c204344d5808c818f025402140a180e2007204ac071009500ee94881c10bca083c105803b0206025426f40918fd212b2038cff317d6003403381290f42389a033c00107a5014e0008fd6807b02242b0814c805b069c974402b8c0a458a000c03d06ca067c01580010f5215da000c02b000610dc00080d706c200b406382e302e100b61b2819f06c200ac2ab814527aa1ea47468d7d055a3b02015c02b06c20d940a0813709621ea40cf8e8d1cd60a5c2728ec0800300ac1b0807100ce155c97b809129f6139406b802b00a600f403883610aae4bdc033809129f604dc2f0802d000102462f682e305ca265a038c09100e204ca048c623053d01c61b0855325ee032c015807101220d847c880cb00a600ac1b28335000604540508ad90c4e0b942ff858b0b120eba050c0a1001a0fa4214846310661f5c9ca80fa81230d842a992f7019600ac08380719b36290c17287810a35019e08b802b0bba0d9406b81690aa2014c1b0833503b6019c08b91f70ab24bdc0388b9f1546) (ReplayFast.packedGroup 6 0xa4009801d000200fc002805b29fa019472180670f021dec79b8f3f00c6030403d80110782080c70d83990af604a4067407b88a63e6490b406380260074025918f00c601741ec81a100a9018e0258013003a00040318e37078201c405f40638032018c7fe83af0252032a033c013003a0004032802900b63d0a032c34f0045016e02d829b0096463c1478e4080b7012c8c78013003a0004721803f00520a2478a877b1e220e540218431296a11ca002c03f0096463c009801d0002489c21a81550dfa485c02d847b191e1dec3ba94b51d8600147218f0f0772004202dc013007e007491386fd02aa012c8c7805b1dde0a1c78e405b802600740008f3a807f02cc01487a9007d0156014801900aa013202bc0290032013405e80fb00ab2424046404b805253ec009801d0002098402583430026007400087a900aa41640464055a33a4094046404b9cb639b414a8d6e808300040a5403f802600740008e7a806b004c00e8037000200a40bd4031800200fc02d40198142004e00980bd00ae029c1c385f9001602ac05a80671c86015c00580670156031c736401380ae004c0538111006a00cc014804d216a015408340138062004c00c8111006a00cc0f18029046a069c020806500f50106020811108a6078c009804b022901ee71181211c0d01060888035006600a46b68106802700d40f1801300f6028c0b081db06b6388a01ac035009a015c04d81e301520064018802908a601041ad80d700cb4cb40324041822a078c088804100970cd40254041814e0454088804100ca11cc2198094808308d401482fb01ce010404b40a980ae028e03d86588137015c014803103c6026c08a80a7019610b42eb88fd0fce1ecc1fb8116813700a49968065011a1154647407b80f617cc62f807b80ca00a4009807a812f03b499680a880fb45dc17986b321d5019e0008e1900c9016e022814c802b49a400a405580aa2fac02d404b8096010c00e84730866008c1aa80a280b701540258043003a004c6fe81030032025a027c637088a3e5490d40498266519c1bb403d821a042a00cc10f02290016147829b1db5000e20191ca8003000c31f85591f7200042f980028003046c01e80491796012401e84450002056c00c805b066a3b64002846910661f5c9c98ac08093012400183b3009e18140018559009204cc85584b5026e224a027c07d0092000c31e804f0cd2040400c806700b6000419a86fd006e3b1476c8039023e4a9441987d7272a089c59f80af178901f600180492425013e001862124ca01262ee8002807b012401e859d0032000408d94cd009e3e7c418812480db17cc2744049866a006401e81110002016c09190a3299a14747cf83ed10620494590403d807a019c001894114e900f601e811b00da012400c83f10002016c963833500fa4504419407d888a118a036c0190002016c9638067000617a458293930fae20cc0928ad080930064033800102be059c5828755255d00f6033803d160a00640338001066a046c57483ed11b60fe4568825b039900f600185e902c5006600185f30006230c0018169028a00f40ae85590032056c02d81190092228c09b80f101ee14540ac4049800604ec03681588033056c024813b11da006408d404980b6054408c84590006055c3368775061a14946438137023900f60a2800302d200f42fb807d028204ec09b8003000200ac0ab8049130a05dc0dc404986f2026c3d5840f080e4bac1018e48807b05a40a2815d00061584001820f0386037c0bb8157025e000c7db803d098a012201ec003007a11f20aec15d02d1058e31083b3000505762fb8002828b000c0b485f7028a02240b7414582d2000c2fb80670002051409d820f07e6056e91c8002828b05a4044816900b6000c08c85f700ce083c06f89c302a60ec42ac814482b3083c06f84f102a6187a0a8c5590005047e54386f11575046e02d803681d3180c30285dd2211009e09880e88037015c00e80270035043e0b280a682130bec032905880e301c407dc04d034a041a065c0bd008603ec083811507c610b40fe939301ea1f9c7cf93130195040e08180bc81cb100c86840c188f6046c7cb40ab80ae0d54060400f801e00ca034c0691fe60392034d2551fe601a4005815080d30d241aa811e80b7416c00140058f422efa001c0030052001402d80ab08c2056c08b801b02e601a2055c0010046000400281550dfa01c4001805b06f200a419a8117009a00dc2188065089a02ac08a81730b561c1c9248541115a1b7440a830704e6307c83089a5199e018c08440ab8156242a034c0690229016e0ac801b000a016c2ba810e82b700040114159805200040328071009a04b401140ab8316201a002c0290006000419a802302b201c4026800500ca02ac096c79b020d02ae011843100e2013489d8115085e114c8ca855306f2008c15980ab01990016001815900e2013402d913b022a0004011842f0052044419a8037254a056c4188833011a1f5c11294a302c605b40028953020d001695288311f3e04b41f28005187d056e17d811882b3000c05e815b05b600dc05e805b00520cd408a83f102b1056e000802300b600a40329227022a01c40b3804d031e52ea0acd1b92729016e001800102b6016c21880fb0eaa24742eb815906f21db44b7901882b30194038817080b7)))) (q (q (ReplayFast.packedGroup 6 0x2ac0b4804300021d5c01c80470042052c0a686cd08fa03cc07f813f0eea1dec013805927620f6467d923b01ba117c666402180420044002907509a200d2010c0110026011c02e879d007e01cc02b8009015605a400080390e06002c0069467029202740104037800240f2010c021006d011e0088013015600fc0218031094e012c263804700f603fc843404b802200c4055803f0086129c35680130002052c6738537016100e601c806500c603f426786128073004c02d8ff300160aac01ac01100020362013c0110002052c013814c805b0004008814b11a2019a011c0290f3a0172007c00f0026083a00bc35b009d003e0098089005a003c26887750106034a007c013002e00e43ac80130112008c01a801b001e0134001876d045a0dc436c903c806b00b4009820b02be050c04480350f3a01dc011804b06b6014c559835b00aa304423583eb29ae027c5558a9f265a0b1c54a405590623e6c625809e80a7013c5818bb525c2322a027c54b014a4e749bc404b80960234019404b936e048c1ac8429009d00e6043801304160224041800f004600cc016809922fa01ac00f851b0b1a2264045917121e9007e009801e806b38ec055911b006a090c20180390036000c8e340399bfa00d4617912900460464009820b2236024c121803b0a6a023c2b48033002600b4268877500d500b6014805c804700a4029401f807a0152005c0110026002c3ce802280170254005801f005a00240b4801300ae0044381804b007200dc08f806f088a3b641f8802b20d219348558bca8097002c870802d001205a40098eb31d0e07bc0fb81f51c5a35e4707815309a2021405080a7228900b6009809a803f002c00481690026015c3818071006e3b6431d83f1208d002e00880010016007c862807c8043111401083f127e90086560802d14e9007e4628013002200042688089010a007c0308046803f1b2417980b30d5e02bc386400b8026004401e80b5001613742c8877b0045002e00980110d92231405a800b00da127c370800101461dd43bd807f0042012c3a7817f003e1bac15c80a901aa004407c8074809701fc01e804b032a086c1c1801f007e4572051c0130145002e01e8013098a16443bd800a816b004c008802a8153004400080a905e604ac29b915500d901f60098011000201b467380c300f902ce179916b193902be15c812a8157004c00b40a98002051a031c00100c5029e2b394aa81470044011409b8022026a050d10f01de0762047c403011d027e53a8afb160610a41ae809e81371dd4011402f88524a9200ac02f0bb1000e00a8002812f03a400140959282000a036c06d0005023609c80028107049c0014081a0ba000a03fc595000501ee83b800280eb412c00140738cce000a015c02b000501c691c800280df044c00140679a8a000a032c0810005018e0bc800280bb0f3c001405b9b9e000a02bd05b00050156a72800280a74214001404da4d2000a025d1f70005012644a8002808f21d400140439f72000a020cfe9000500fe31f8002807b188400140358c82000a014c5550005008e3368002803b1984001401b8c4a000a00cc6230005005e4618002802717cc00140118ab2000a006c0490005002e4998002800b0a7c001c019009a00d4009801d001a017422a80050006002c01480010086041c98f837507c609cc9e8400d811a00d40028003001600a400c8013003a013402192491156208414e810701f60752002c0350026007400091a3000a002c0f18056800b042401a40038006004c00e8001001a1bbc0aa855301621c0c0028011001600a400c807100450036009801d002e154c00280ff00020524009801d00020014006905900690046001802900260074000805d0f5202ea006c013003a005c00880750aa6000400280ff0016000c006832d01a214f4039804700ba0a0a006c01700260074064800d018a00442a9800509fa03fc7ed801b0d62038450a4011807a005a006c0050022002c0f18013003a003402e80ca807b004c00e8553007d006e009801d01fe010200bc0050006004c00e80010dfa005c058870b006a03fc00d803c807f000c009801d0002036a01ec00500260074921803480474ba4026401b800a004c00e805d00020394992814a802f004c2ab801c800b00440098123011a008c00581e30052005c08a842f000a015c02a8453034e03343b680f4802f02340028013003a00040148023086a485c096401188c200d2005c0bd00260074004c0010041001600c804c8007001400186cf0026007400080350022114c02e90212576323c00d801700121b3c95d94eb0016040a00dccc50eea21da008c0350006004c00e8001235a115436d8f9700061b3c141806f122a00140148013003a005c05e800b00e238ca005c78101c5001600186cf00260074002816b0d9e17e495d820e800b0014009801d00ba00d2002c0030d9e00143c08082800b004c00e8035000211ea001c0050096000c357801b002600740008f9708aa0d0c04640058096000c357801b002600740008f97081a001421b847b0ef60eb43ba87812346002c268801900fe3ff42df8010800700f4002801b0866012c009801d00024094029808f000604f4098853309a214f201ec01b0026007400080c08037006c00240118026007400083c1007a04d2002c04b231e) (q (ReplayFast.packedGroup 4 0x30fc2128ed91f3e2a7c418882b0d460f945554011807600cc31b8dfd0076001401e801b082e2aac55f88ab0ec206d42b287b9153e003c0d085ad095200a400880eb2205005e001932d152900560018c3f1f3e20c41ae92a4800f30fc58140038102048c00080ab003e05a400a803b13fe08d40038003002e11847f989e101221c52001c01b0002000c0124015812a00044db8001138e000423080910886084c00b8021106220cc3eb8225002a528a010c359005d007e0008021003e27f2010c00108c2024401093950fae20cc30c4021800202544db40159f363e7c1278014800f000400389c6802f00042da4015a4920052008c01306f5003603c801680170d7405c4009808a1cf2000c011007e010c0028021000200c428c40018022004c000800900160524a3380ac801302ac01f801100421bf405b8013001613c44d08085001a1a84002860b0c1201cc015804300021d5c01c800902620bb416f802d211e009c0cc803506524e340288a4c806b103422c948c804f02ac010800b0d421bf417580050c161824000875722fe00da005c0ab007e004401086fd016e1a3c002860b0c12004c039805d008600043ab80090ef6002c64990750dd213440a6805905d60bb406194b519dd0086002860b0c12004401f801300e600ac02e80570012) (ReplayFast.packedGroup 3 0x6c00c854b157e004c00a800b002205a2005c0010016172401940159d720074752400b80063fcc2228a950e0e0d7494a8aab1f0620c47cd87950eb2382a003c001000a182c304801b0032001c0b48017001600540d08a75034a069c55580970065002e0008003003205a400b844506ba00f43058609003610a432f8d5b274e20cc3eb8225272a1a44082814f001620ac5ce40178002000c222835d007a006c00c80170852197c9d388330fae4e545b1932d029d005e00d8016800f001430586090036003c0d08007002a005e00b8a74800f000c00781a1088a0d7400c84290cbe4e9c4188f9f000d00560018a75002a))) (q (ReplayFast.packedGroup 2 0x50bc3eb804926f200242bc8e90801b001c002801b1566000c0058007000a00f45dd81670019002e003800500322ed2003c0030002001400c835d088a001c7f9800b0852197c9d3883110663e6c0088169007637f40198c4726322d3a008c7d7007a0064372400b800a01040018001000e0d74002803d0c0a) (q (ReplayFast.packedGroup 1 0xa408c8e6e8003001400c800d02d2004c00580070036003c5598001000606842a58015007a006c00c80a515f6017c5dd8c3f25d2374c77287f50e06) (ReplayFast.packedGroup 0 0x8c0408003000a0064005854b001a05a40008ff300d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36669 : (runProg 6 (evenMask 217) (s36669,get4 s36669 0) p36669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h56 h62 h63 h80 h84 h92 h100 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z591 u16 16),(R (R Z4896 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6008,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7173 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨(R u100 Z176 100),Z3762,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z985 u84 84),Z5095,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6318 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,(R (R Z4182 u62 62) u126 126),Z340,Z340⟩,⟨Z1158,Z5280,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6506 u92 92),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7556,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z496,(R (R Z4667 u62 62) u126 126),Z496,Z496⟩,⟨(R u93 Z1293 93),Z5618,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u46 46),Z6794,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z692 u16 16),Z4955,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),Z6054,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z256,Z3868,Z256,Z256⟩,⟨(R u20 Z1003 20),Z5127,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1754 100),Z6354,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2526 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z4327,Z366,Z366⟩,⟨Z1187,(R (R Z5441 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1973,Z6554,Z1973,Z1973⟩,⟨(R u56 Z2851 56),(R Z7585 u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z512,Z4745,Z512,Z512⟩,⟨Z1342,(R (R Z5678 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2198,Z6817,Z2198,Z2198⟩,(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z772 u80 80),Z4991,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),(R Z6126 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,⟨Z1095,(R (R Z5181 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u100 Z1845 100),Z6416,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2587 49),(R (R Z7478 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z398,Z4426,Z398,Z398⟩,⟨(R u20 Z1207 20),(R (R Z5497 u62 62) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2028 103),Z6630,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2934 113),(R Z7641 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,Z4773,Z545,Z545⟩,⟨Z1380,(R (R Z5745 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2240,(R (R Z6886 u16 16) u80 80),Z2240,Z2240⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,(R (R Z5049 u62 62) u126 126),Z908,Z908⟩,⟨Z1606,(R (R Z6234 u16 16) u80 80),Z1606,Z1606⟩,⟨Z2475,(R (R Z7416 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z300,Z4094,Z300,Z300⟩,⟨Z1132,Z5238,Z1132,Z1132⟩,⟨(R u100 Z1862 100),Z6464,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z7501 u92 92),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z465,Z4529,Z465,Z465⟩,⟨Z1230,(R (R Z5540 u62 62) u126 126),Z1230,Z1230⟩,⟨(R u100 Z2074 100),Z6714,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3018 63),(R Z7718 u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z564,(R (R Z4824 u62 62) u126 126),Z564,Z564⟩,⟨(R u20 Z1415 20),Z5976,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6959,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z613 u80 80),Z4910,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),Z6018,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3823,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z991 20),Z5103,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4206,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1171,(R (R Z5301 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1934,(R Z6516 u92 92),Z1934,Z1934⟩,⟨(R u103 Z2829 103),(R Z7567 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z500,(R (R Z4687 u62 62) u126 126),Z500,Z500⟩,⟨Z1309,Z5632,Z1309,Z1309⟩,⟨Z2176,Z6800,Z2176,Z2176⟩,(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨⟨Z35,Z3594,Z35,Z35⟩,⟨Z714,Z4961,Z714,Z714⟩,⟨(R u29 Z1503 29),Z6068,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨(R u20 Z1007 20),Z5133,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z376,(R (R Z4361 u62 62) u126 126),Z376,Z376⟩,⟨Z1195,Z5449,Z1195,Z1195⟩,⟨(R u103 Z2004 103),Z6578,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2856 56),Z7613,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z522,Z4754,Z522,Z522⟩,⟨(R Z1354 u92 92),Z5693,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2211,Z6828,Z2211,Z2211⟩,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5000 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z6152,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R (R Z7402 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z288,(R (R Z4042 u62 62) u126 126),Z288,Z288⟩,⟨Z1111,Z5211,Z1111,Z1111⟩,⟨(R u100 Z1850 100),Z6428,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2602 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4462 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1211 56),Z5516,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2045,Z6640,Z2045,Z2045⟩,⟨(R Z2970 u60 60),Z7661,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z550,Z4799,Z550,Z550⟩,⟨Z1386,(R (R Z5809 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2246,(R (R Z6932 u16 16) u80 80),Z2246,Z2246⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z930 u84 84),Z5061,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1630 u16 16),Z6280,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2484 u80 80),(R (R Z7421 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z314,Z4100,Z314,Z314⟩,⟨Z1139,(R (R Z5245 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u100 Z1866 100),Z6474,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2714 113),(R Z7512 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,(R (R Z4547 u62 62) u126 126),Z475,Z475⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5557 u62 62) u126 126),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2115 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),Z7762,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z569,Z4840,Z569,Z569⟩,⟨(R u20 Z1421 20),Z5984,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 Z2280 124),Z7026,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z617 u80 80) u92 92),Z4925,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1491 93),Z6026,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z995 20),Z5109,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1729,(R (R Z6334 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2516 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,(R (R Z4246 u62 62) u126 126),Z353,Z353⟩,⟨Z1177,Z5422,Z1177,Z1177⟩,⟨Z1943,(R Z6532 u92 92),Z1943,Z1943⟩,⟨(R u56 Z2842 56),Z7575,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z504,(R (R Z4703 u62 62) u126 126),Z504,Z504⟩,⟨Z1316,(R (R Z5641 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2183,Z6805,Z2183,Z2183⟩,(R u63 Z3216 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4970,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z6080,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z269,Z3886,Z269,Z269⟩,⟨Z1042,Z5142,Z1042,Z1042⟩,⟨(R Z1789 u36 36),Z6386,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2553 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z4377,Z380,Z380⟩,⟨Z1199,Z5458,Z1199,Z1199⟩,⟨(R u103 Z2015 103),Z6588,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2864 56),(R Z7633 u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z531,Z4759,Z531,Z531⟩,⟨Z1358,Z5719,Z1358,Z1358⟩,⟨Z2220,(R Z6834 u92 92),Z2220,Z2220⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6184,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7406 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z292,Z4055,Z292,Z292⟩,⟨Z1118,(R (R Z5220 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u100 Z1854 100),Z6436,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2612 113),Z7489,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4471,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1215,Z5525,Z1215,Z1215⟩,⟨(R u103 Z2058 103),Z6658,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z2986 124),Z7671,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z556,Z4804,Z556,Z556⟩,⟨Z1406,Z5954,Z1406,Z1406⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z6936 u16 16) u80 80),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,Z5067,Z934,Z934⟩,⟨Z1647,(R (R Z6302 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u49 Z2492 49),(R (R Z7427 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z329,(R (R Z4115 u62 62) u126 126),Z329,Z329⟩,⟨Z1143,(R (R Z5256 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u100 Z1870 100),Z6484,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u56 Z2750 56),(R Z7518 u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z479,Z4600,Z479,Z479⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5579 u62 62) u126 126),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2128 109),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3079 124),Z7798,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z579,Z4850,Z579,Z579⟩,⟨(R u20 Z1430 20),Z5992,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2284 124),(R (R Z7070 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4932,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z7213,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3856,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z999 20),Z5116,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1736 u36 36),(R (R Z6346 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2521 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z359,Z4316,Z359,Z359⟩,⟨Z1181,Z5432,Z1181,Z1181⟩,⟨Z1967,Z6546,Z1967,Z1967⟩,⟨(R u56 Z2847 56),(R Z7581 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z508,Z4737,Z508,Z508⟩,⟨Z1327,Z5657,Z1327,Z1327⟩,⟨Z2187,Z6811,Z2187,Z2187⟩,(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z4984,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z6088,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z7334,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z277,Z4003,Z277,Z277⟩,⟨(R u93 Z1077 93),Z5160,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6404,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2557 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,(R (R Z4415 u62 62) u126 126),Z389,Z389⟩,⟨Z1203,Z5476,Z1203,Z1203⟩,⟨(R u103 Z2024 103),Z6610,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2921 113),(R Z7637 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,Z4769,Z541,Z541⟩,⟨Z1369,Z5733,Z1369,Z1369⟩,⟨Z2236,Z6863,Z2236,Z2236⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z5036,Z883,Z883⟩,⟨(R u93 Z1590 93),Z6210,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2466,(R (R Z7410 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z296,Z4074,Z296,Z296⟩,⟨Z1124,Z5230,Z1124,Z1124⟩,⟨(R u100 Z1858 100),Z6454,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2616 113),Z7495,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4507 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5533,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u103 Z2065 103),Z6680,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2999,Z7681,Z2999,Z2999⟩⟩,⟨⟨Z560,Z4815,Z560,Z560⟩,⟨(R Z1410 u92 92),Z5966,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2272,(R (R Z6944 u16 16) u80 80),Z2272,Z2272⟩,Z3399⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3758,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z979,Z5089,Z979,Z979⟩,⟨(R Z1656 u80 80),(R (R Z6310 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2502 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4145,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1147,Z5263,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6496 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7546,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z489,Z4651,Z489,Z489⟩,⟨(R u93 Z1281 93),Z5601,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R (R Z6788 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3086 124),Z7808,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4871,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1473 29),Z6000,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z7083,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z593,Z4904,Z593,Z593⟩,⟨(R u93 Z1484 93),Z6010,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3763,Z178,Z178⟩,⟨(R Z986 u84 84),Z5096,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6320 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4183 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1167,(R (R Z5283 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1924,(R Z6508 u92 92),Z1924,Z1924⟩,⟨Z2787,Z7558,Z2787,Z2787⟩⟩,⟨⟨Z497,(R (R Z4668 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1299 93),Z5619,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u46 46),(R Z6795 u92 92),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3099 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4957,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1500,(R Z6058 u92 92),Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3875,Z261,Z261⟩,⟨(R u20 Z1004 20),Z5129,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1755,(R Z6358 u92 92),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z7460 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z4334,Z369,Z369⟩,⟨Z1191,Z5443,Z1191,Z1191⟩,⟨Z1974,Z6556,Z1974,Z1974⟩,⟨(R u56 Z2852 56),(R Z7587 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z513,(R (R Z4749 u62 62) u126 126),Z513,Z513⟩,⟨Z1350,Z5687,Z1350,Z1350⟩,⟨Z2199,(R Z6818 u92 92),Z2199,Z2199⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z773 u80 80),Z4995,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z6132,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7399 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z285,Z4028,Z285,Z285⟩,⟨Z1101,(R (R Z5185 u62 62) u126 126),Z1101,Z1101⟩,⟨(R u100 Z1846 100),Z6418,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2589 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4442,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 (R u20 Z1208 20) 56),(R (R Z5501 u62 62) u126 126),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u103 Z2029 103),Z6632,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2939 113),(R Z7642 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4775,Z546,Z546⟩,⟨Z1381,Z5796,Z1381,Z1381⟩,⟨Z2241,(R (R Z6902 u16 16) u80 80),Z2241,Z2241⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z926,Z5058,Z926,Z926⟩,⟨(R Z1627 u16 16),Z6248,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2478,(R (R Z7417 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z302,Z4095,Z302,Z302⟩,⟨Z1133,Z5240,Z1133,Z1133⟩,⟨(R u100 Z1863 100),Z6468,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2693 49),Z7503,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z466,Z4531,Z466,Z466⟩,⟨Z1235,Z5552,Z1235,Z1235⟩,⟨Z2083,(R (R Z6716 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z3023 u60 60),(R Z7719 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z565,Z4826,Z565,Z565⟩,⟨Z1416,Z5978,Z1416,Z1416⟩,⟨(R u100 Z2277 100),Z6970,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z614 u80 80) u92 92),Z4915,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1488 93),Z6020,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3826,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z992 20),Z5104,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4211,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1172,(R (R Z5305 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1936,(R Z6518 u92 92),Z1936,Z1936⟩,⟨(R u103 Z2832 103),Z7569,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z501,(R (R Z4688 u62 62) u126 126),Z501,Z501⟩,⟨Z1310,Z5633,Z1310,Z1310⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),(R (R Z4964 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z6070,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z265,Z3883,Z265,Z265⟩,⟨(R u20 Z1008 20),(R (R Z5136 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6381,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4362 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1196,(R (R Z5452 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6580,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2857 56),Z7618,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z524,Z4755,Z524,Z524⟩,⟨(R Z1355 u92 92),(R (R Z5696 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2212,(R Z6829 u92 92),Z2212,Z2212⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5003,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6154,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2440,(R (R Z7403 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z289,(R (R Z4043 u62 62) u126 126),Z289,Z289⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨(R u100 Z1851 100),Z6430,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2603 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4463 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u20 Z1212 20),(R (R Z5519 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u56 Z2046 56),Z6652,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2975 124),Z7662,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z551,Z4800,Z551,Z551⟩,⟨Z1400,(R (R Z5841 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2249,(R (R Z6933 u16 16) u80 80),Z2249,Z2249⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z931 u84 84),Z5062,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1631 u16 16),(R (R Z6294 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2485 u80 80),(R (R Z7422 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z317,Z4104,Z317,Z317⟩,⟨Z1140,Z5247,Z1140,Z1140⟩,⟨(R u100 Z1867 100),Z6476,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2719 113),(R Z7515 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z476,(R (R Z4548 u62 62) u126 126),Z476,Z476⟩,⟨(R (R Z1250 u84 84) u120 120),Z5566,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z7776,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z573,Z4842,Z573,Z573⟩,⟨(R u20 Z1424 20),(R Z5986 u92 92),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2281,Z7030,Z2281,Z2281⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4926,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z6028,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z996 20),Z5110,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1730,(R (R Z6336 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2517 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,(R (R Z4247 u62 62) u126 126),Z354,Z354⟩,⟨Z1178,Z5425,Z1178,Z1178⟩,⟨(R Z1946 u46 46),Z6536,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2843 56),Z7576,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z505,(R (R Z4704 u62 62) u126 126),Z505,Z505⟩,⟨Z1321,(R (R Z5645 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2184,Z6806,Z2184,Z2184⟩,(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z722,Z4972,Z722,Z722⟩,⟨(R u93 Z1528 93),Z6082,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7306 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z270,Z3980,Z270,Z270⟩,⟨(R u29 Z1044 29),(R (R Z5146 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z6400,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z4378,Z382,Z382⟩,⟨Z1200,Z5459,Z1200,Z1200⟩,⟨(R u103 Z2016 103),Z6597,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2865 56),(R Z7634 u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z534,Z4761,Z534,Z534⟩,⟨(R Z1359 u92 92),Z5720,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2224,(R Z6835 u92 92),Z2224,Z2224⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5010 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z6188,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z7407 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨Z293,Z4056,Z293,Z293⟩,⟨Z1119,Z5224,Z1119,Z1119⟩,⟨(R u100 Z1855 100),Z6440,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2613 113),(R Z7490 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4487,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1216 56),Z5526,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2060 103),Z6672,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z2987 124),Z7673,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z557,Z4806,Z557,Z557⟩,⟨(R Z1407 u92 92),Z5958,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6938 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z5068,Z936,Z936⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z6306 u16 16) u80 80) u92 92),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2494 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4116 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1144,Z5259,Z1144,Z1144⟩,⟨Z1871,Z6488,Z1871,Z1871⟩,⟨Z2770,(R Z7519 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z483,(R (R Z4614 u62 62) u126 126),Z483,Z483⟩,⟨Z1254,Z5593,Z1254,Z1254⟩,⟨Z2133,(R (R Z6785 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 Z3080 124),Z7803,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z580,Z4852,Z580,Z580⟩,⟨(R u29 Z1468 29),Z5994,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z7075 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4935 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z6046,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z7227 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z244,Z3857,Z244,Z244⟩,⟨(R u20 Z1000 20),Z5118,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u100 Z1749 100),(R (R Z6348 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2522,(R (R Z7452 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z360,Z4317,Z360,Z360⟩,⟨Z1183,Z5434,Z1183,Z1183⟩,⟨Z1969,Z6548,Z1969,Z1969⟩,⟨(R u56 Z2848 56),(R Z7582 u92 92),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z509,Z4738,Z509,Z509⟩,⟨Z1328,(R (R Z5661 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2188,Z6812,Z2188,Z2188⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z4985,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z6090,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7336,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z281,Z4006,Z281,Z281⟩,⟨(R u93 Z1082 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1800 100),(R Z6406 u92 92),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2558 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,(R (R Z4416 u62 62) u126 126),Z391,Z391⟩,⟨Z1204,(R (R Z5479 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u103 Z2025 103),Z6612,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),(R Z7638 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,Z4770,Z542,Z542⟩,⟨Z1370,(R (R Z5736 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2237,Z6869,Z2237,Z2237⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3679,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z894 20),(R (R Z5040 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),Z6216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2467,(R (R Z7411 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z297,Z4078,Z297,Z297⟩,⟨Z1125,(R (R Z5233 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u100 Z1859 100),Z6456,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2617 113),Z7496,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4508 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5535,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u100 Z2067 100),Z6692,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 Z3011 63),(R Z7706 u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z561,Z4817,Z561,Z561⟩,⟨(R Z1411 u92 92),(R (R Z5970 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u100 Z2273 100),(R (R Z6945 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3412⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3759,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z980,Z5090,Z980,Z980⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z6313 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z7433 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨Z1148,(R (R Z5266 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z6500 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),Z7547,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z491,Z4652,Z491,Z491⟩,⟨(R u93 Z1286 93),Z5602,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,(R (R Z6791 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 Z3089 124),Z7811,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4874 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1474 29),Z6002,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R Z7107 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3510,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z600,Z4907,Z600,Z600⟩,⟨(R u93 Z1485 93),Z6012,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3764,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z988,Z5097,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6321 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4184 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1169,(R (R Z5296 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1925,(R Z6510 u92 92),Z1925,Z1925⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7560,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z498,Z4673,Z498,Z498⟩,⟨Z1304,Z5620,Z1304,Z1304⟩,⟨Z2164,Z6796,Z2164,Z2164⟩,(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4959,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1501 29),(R Z6060 u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,⟨(R u20 Z1005 20),Z5131,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1756,(R Z6360 u92 92),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z372,Z4336,Z372,Z372⟩,⟨Z1193,Z5447,Z1193,Z1193⟩,⟨Z1975,Z6568,Z1975,Z1975⟩,⟨(R u56 Z2853 56),Z7611,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z518,Z4751,Z518,Z518⟩,⟨Z1352,Z5688,Z1352,Z1352⟩,⟨Z2205,Z6823,Z2205,Z2205⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z774 u80 80),Z4996,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6136,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2421 109),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,⟨Z1107,Z5208,Z1107,Z1107⟩,⟨(R u100 Z1847 100),Z6420,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2590 49),(R (R Z7482 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4443,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1209,Z5510,Z1209,Z1209⟩,⟨Z2030,Z6636,Z2030,Z2030⟩,⟨Z2942,Z7653,Z2942,Z2942⟩⟩,⟨⟨Z547,Z4777,Z547,Z547⟩,⟨Z1382,(R (R Z5800 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2242,(R Z6906 u92 92),Z2242,Z2242⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z927,Z5059,Z927,Z927⟩,⟨Z1628,(R Z6252 u92 92),Z1628,Z1628⟩,⟨Z2482,(R (R Z7418 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z305,Z4096,Z305,Z305⟩,⟨Z1134,Z5241,Z1134,Z1134⟩,⟨(R u100 Z1864 100),Z6470,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2708 113),Z7509,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,(R (R Z4545 u62 62) u126 126),Z471,Z471⟩,⟨Z1241,Z5553,Z1241,Z1241⟩,⟨(R u45 Z2084 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3028 124),(R Z7722 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z567,(R (R Z4836 u62 62) u126 126),Z567,Z567⟩,⟨(R u20 Z1418 20),Z5980,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 Z2278 124),(R Z6971 u92 92),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z615 u92 92),(R (R Z4919 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1489 93),Z6022,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R u20 Z993 20),Z5106,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4220,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1173,Z5419,Z1173,Z1173⟩,⟨Z1937,(R Z6524 u92 92),Z1937,Z1937⟩,⟨(R (R Z2835 u120 120) u127 127),Z7572,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z502,(R (R Z4701 u62 62) u126 126),Z502,Z502⟩,⟨Z1311,(R (R Z5636 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2179,Z6802,Z2179,Z2179⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4967,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z6074,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2381 u126 126),(R (R Z7302 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z266,Z3884,Z266,Z266⟩,⟨(R u20 Z1009 20),Z5139,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6382,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2551 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4363 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1197,Z5455,Z1197,Z1197⟩,⟨(R u103 Z2010 103),Z6584,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2859 56),Z7622,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z525,Z4756,Z525,Z525⟩,⟨(R Z1356 u92 92),(R (R Z5700 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2215,(R Z6832 u92 92),Z2215,Z2215⟩,Z3320⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z5005,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z6156,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2452,(R (R Z7404 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨Z290,(R (R Z4044 u62 62) u126 126),Z290,Z290⟩,⟨Z1116,Z5215,Z1116,Z1116⟩,⟨(R u100 Z1852 100),Z6432,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2604 113),(R (R Z7487 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4464 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u20 Z1213 20),Z5521,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u56 Z2050 56),Z6654,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z2976 124),Z7663,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z554,Z4801,Z554,Z554⟩,⟨Z1401,(R (R Z5845 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2255,(R (R Z6934 u16 16) u80 80),Z2255,Z2255⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z932 u84 84),Z5064,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1632 u16 16),(R (R Z6298 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2486 u80 80),(R (R (R Z7423 u16 16) u80 80) u92 92),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4113 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1141,Z5249,Z1141,Z1141⟩,⟨(R u100 Z1868 100),Z6478,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2731,(R Z7516 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z477,Z4593,Z477,Z477⟩,⟨(R Z1251 u120 120),(R (R Z5570 u62 62) u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2121 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),Z7781,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z574,Z4844,Z574,Z574⟩,⟨Z1425,(R Z5988 u92 92),Z1425,Z1425⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z7038 u16 16) u80 80),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4928,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z6030,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z997 20),(R (R Z5113 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1734 u36 36),(R (R Z6342 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2518 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z356,(R (R Z4248 u62 62) u126 126),Z356,Z356⟩,⟨Z1179,Z5426,Z1179,Z1179⟩,⟨(R Z1948 u46 46),Z6538,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2844 56),Z7577,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z506,Z4733,Z506,Z506⟩,⟨Z1322,Z5654,Z1322,Z1322⟩,⟨Z2185,(R Z6807 u92 92),Z2185,Z2185⟩,(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,Z4973,Z724,Z724⟩,⟨(R u93 Z1529 93),Z6084,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z7320,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z275,Z3984,Z275,Z275⟩,⟨(R u93 Z1070 93),Z5158,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6401,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2555 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,(R (R Z4413 u62 62) u126 126),Z383,Z383⟩,⟨Z1201,(R (R Z5462 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u103 Z2021 103),Z6606,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2866 56),(R Z7635 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z536,Z4763,Z536,Z536⟩,⟨Z1360,(R (R Z5723 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2231,(R Z6836 u92 92),Z2231,Z2231⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5023,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6190 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z7408 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨Z294,Z4065,Z294,Z294⟩,⟨Z1121,Z5226,Z1121,Z1121⟩,⟨(R u100 Z1856 100),(R Z6450 u92 92),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2614 113),Z7491,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4505 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1217 56),Z5527,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6674,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u124 Z2988 124),Z7674,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z558,(R (R Z4811 u62 62) u126 126),Z558,Z558⟩,⟨(R Z1408 u92 92),Z5962,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u100 Z2270 100),(R (R Z6939 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3395⟩⟩,⟨⟨⟨Z139,Z3741,Z139,Z139⟩,⟨(R u20 Z941 20),(R (R Z5071 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1654 u92 92),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2496 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,⟨Z1145,Z5261,Z1145,Z1145⟩,⟨(R u45 Z1879 45),Z6492,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,(R Z7521 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z486,(R (R Z4615 u62 62) u126 126),Z486,Z486⟩,⟨(R u29 Z1255 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R Z6786 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3083 124),Z7804,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z581,(R (R Z4857 u62 62) u126 126),Z581,Z581⟩,⟨(R u29 Z1470 29),Z5996,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u100 Z2286 100),(R (R Z7080 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4952,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z6050,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z7247 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u20 Z1001 20),Z5120,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1751 100),Z6350,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2524 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z363,Z4322,Z363,Z363⟩,⟨Z1184,Z5436,Z1184,Z1184⟩,⟨Z1971,Z6550,Z1971,Z1971⟩,⟨(R u56 Z2849 56),(R Z7583 u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z510,Z4740,Z510,Z510⟩,⟨Z1330,Z5673,Z1330,Z1330⟩,⟨Z2189,Z6813,Z2189,Z2189⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z750,Z4986,Z750,Z750⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z7341,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z282,Z4007,Z282,Z282⟩,⟨(R u93 Z1083 93),Z5172,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),(R Z6408 u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z392,Z4422,Z392,Z392⟩,⟨(R u56 Z1205 56),Z5488,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2026 103),Z6614,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2928 113),(R Z7639 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z543,Z4771,Z543,Z543⟩,⟨Z1375,Z5738,Z1375,Z1375⟩,⟨Z2238,Z6873,Z2238,Z2238⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z900,Z5042,Z900,Z900⟩,⟨(R u93 Z1593 93),Z6218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,(R (R (R Z7412 u16 16) u80 80) u92 92),Z2472,Z2472⟩⟩,⟨⟨Z298,Z4079,Z298,Z298⟩,⟨Z1128,Z5235,Z1128,Z1128⟩,⟨(R u100 Z1860 100),Z6460,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2628,Z7498,Z2628,Z2628⟩⟩,⟨⟨Z455,Z4525,Z455,Z455⟩,⟨(R u56 Z1221 56),Z5536,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u100 Z2069 100),Z6694,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z3012 63),(R Z7708 u92 92),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z562,Z4819,Z562,Z562⟩,⟨Z1412,(R (R Z5972 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u124 Z2274 124),Z6947,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3417⟩⟩,⟨⟨⟨Z172,Z3760,Z172,Z172⟩,⟨(R Z983 u84 84),Z5091,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z6314 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2506 113),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4162,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1154,Z5278,Z1154,Z1154⟩,⟨(R u109 Z1906 109),(R Z6502 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7552,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z492,(R (R Z4665 u62 62) u126 126),Z492,Z492⟩,⟨(R u93 Z1287 93),Z5603,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z6792 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3090 124),Z7833,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4887 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1475 29),Z6004,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),Z7112,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4908,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1486 93),Z6014,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3773,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z990 20),(R (R Z5100 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6322 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z4194,Z343,Z343⟩,⟨Z1170,Z5298,Z1170,Z1170⟩,⟨Z1928,(R Z6512 u92 92),Z1928,Z1928⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7565,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z499,(R (R Z4686 u62 62) u126 126),Z499,Z499⟩,⟨Z1307,(R (R Z5623 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2170,Z6799,Z2170,Z2170⟩,(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4960,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1502 29),Z6062,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨(R u20 Z1006 20),Z5132,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1763,Z6362,Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4341,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1194,Z5448,Z1194,Z1194⟩,⟨Z1976,Z6572,Z1976,Z1976⟩,⟨(R u56 Z2854 56),Z7612,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z519,Z4753,Z519,Z519⟩,⟨Z1353,(R (R Z5691 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2209,Z6826,Z2209,Z2209⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z776,Z4997,Z776,Z776⟩,⟨(R u29 Z1564 29),Z6146,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7401 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z287,(R (R Z4041 u62 62) u126 126),Z287,Z287⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨(R u100 Z1848 100),Z6424,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2591 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z402,Z4445,Z402,Z402⟩,⟨(R u56 Z1210 56),Z5515,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2044 56),Z6638,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z7658,Z2946,Z2946⟩⟩,⟨⟨Z548,(R (R Z4782 u62 62) u126 126),Z548,Z548⟩,⟨Z1383,(R (R Z5805 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2243,Z6911,Z2243,Z2243⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,Z5060,Z929,Z929⟩,⟨(R Z1629 u16 16),Z6276,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2483 u80 80),(R (R Z7419 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z308,Z4099,Z308,Z308⟩,⟨Z1137,Z5242,Z1137,Z1137⟩,⟨(R u100 Z1865 100),Z6472,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2713 113),Z7511,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,(R (R Z4546 u62 62) u126 126),Z472,Z472⟩,⟨(R Z1248 u84 84),Z5554,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),(R Z7726 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z568,Z4838,Z568,Z568⟩,⟨Z1419,Z5982,Z1419,Z1419⟩,⟨(R u100 Z2279 100),Z7011,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z616 u80 80) u92 92),Z4923,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1490 93),Z6024,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z994 20),Z5108,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1712,(R (R Z6332 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z347,Z4227,Z347,Z347⟩,⟨Z1175,Z5420,Z1175,Z1175⟩,⟨Z1940,(R Z6528 u92 92),Z1940,Z1940⟩,⟨(R u56 Z2841 56),Z7573,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z503,(R (R Z4702 u62 62) u126 126),Z503,Z503⟩,⟨Z1315,Z5638,Z1315,Z1315⟩,⟨Z2182,Z6803,Z2182,Z2182⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z720 u80 80),Z4968,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z6078,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R (R Z7303 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u20 Z1012 20),Z5141,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6384,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4364 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1198,Z5457,Z1198,Z1198⟩,⟨(R u103 Z2013 103),Z6586,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2862 56),Z7626,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z530,Z4757,Z530,Z530⟩,⟨(R Z1357 u92 92),Z5718,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2217,(R Z6833 u92 92),Z2217,Z2217⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z5006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6174 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2456 u46 46),(R (R Z7405 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z291,Z4050,Z291,Z291⟩,⟨Z1117,Z5217,Z1117,Z1117⟩,⟨(R u100 Z1853 100),Z6434,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2605 113),(R (R Z7488 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5523,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6656,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2982,Z7666,Z2982,Z2982⟩⟩,⟨⟨Z555,Z4802,Z555,Z555⟩,⟨Z1403,(R (R Z5855 u62 62) u126 126),Z1403,Z1403⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R (R Z6935 u16 16) u80 80) u92 92),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z933 u84 84),Z5066,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1641,(R (R Z6300 u16 16) u80 80),Z1641,Z1641⟩,⟨(R Z2487 u80 80),(R (R Z7426 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z328,(R (R Z4114 u62 62) u126 126),Z328,Z328⟩,⟨Z1142,Z5253,Z1142,Z1142⟩,⟨(R u100 Z1869 100),Z6480,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2734,(R Z7517 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z478,Z4596,Z478,Z478⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5575 u62 62) u126 126),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3051 u127 127),Z7790,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z575,(R (R Z4847 u62 62) u126 126),Z575,Z575⟩,⟨(R u20 Z1427 20),Z5990,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u100 Z2283 100),(R (R Z7068 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4931,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z6034,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z7212,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z998 20),Z5115,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1735 u36 36),(R (R Z6344 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2519 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z357,Z4314,Z357,Z357⟩,⟨Z1180,(R (R Z5429 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1963,Z6540,Z1963,Z1963⟩,⟨(R u56 Z2846 56),(R Z7578 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z507,Z4734,Z507,Z507⟩,⟨Z1323,Z5656,Z1323,Z1323⟩,⟨Z2186,Z6808,Z2186,Z2186⟩,(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),(R (R Z4977 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z6086,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7332 u92 92),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z276,Z3990,Z276,Z276⟩,⟨(R u93 Z1076 93),Z5159,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6402,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2556 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,(R (R Z4414 u62 62) u126 126),Z385,Z385⟩,⟨(R u20 Z1202 20),Z5474,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2022 103),Z6608,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2895 49),(R Z7636 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z539,(R (R Z4766 u62 62) u126 126),Z539,Z539⟩,⟨Z1368,Z5732,Z1368,Z1368⟩,⟨Z2235,(R Z6838 u92 92),Z2235,Z2235⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z6192 u92 92),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z7409 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨Z295,Z4070,Z295,Z295⟩,⟨Z1122,Z5228,Z1122,Z1122⟩,⟨(R u100 Z1857 100),(R Z6452 u92 92),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2615 113),Z7494,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4506 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1218 20),(R (R Z5530 u62 62) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 (R u100 Z2063 100) 103),Z6676,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨(R Z2997 u126 126),Z7678,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z559,Z4814,Z559,Z559⟩,⟨(R Z1409 u92 92),Z5964,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 Z2271 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3397⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z962,Z5088,Z962,Z962⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6309 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2497 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z332,Z4138,Z332,Z332⟩,⟨Z1146,Z5262,Z1146,Z1146⟩,⟨(R Z1894 u39 39),(R Z6494 u92 92),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7534,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z488,(R (R Z4616 u62 62) u126 126),Z488,Z488⟩,⟨Z1278,Z5599,Z1278,Z1278⟩,⟨Z2150,(R (R Z6787 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 Z3084 124),Z7807,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z585,Z4869,Z585,Z585⟩,⟨(R u29 Z1471 29),Z5998,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2287 124),(R (R Z7081 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z671,Z4954,Z671,Z671⟩,⟨(R u93 Z1498 93),Z6052,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z255,Z3866,Z255,Z255⟩,⟨(R u20 Z1002 20),(R (R Z5125 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u100 Z1753 100),Z6353,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2525 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,Z4326,Z365,Z365⟩,⟨Z1186,Z5437,Z1186,Z1186⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨(R u56 Z2850 56),(R Z7584 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z511,Z4742,Z511,Z511⟩,⟨Z1341,Z5674,Z1341,Z1341⟩,⟨Z2197,Z6815,Z2197,Z2197⟩,(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z771 u80 80),(R (R Z4989 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z6122,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7391,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z283,Z4016,Z283,Z283⟩,⟨Z1091,(R (R Z5176 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u103 Z1809 103),Z6412,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z395,Z4425,Z395,Z395⟩,⟨(R u20 Z1206 20),(R (R Z5492 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2027 103),Z6616,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),(R Z7640 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4772,Z544,Z544⟩,⟨Z1376,(R (R Z5741 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2239,Z6877,Z2239,Z2239⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z901,(R (R Z5045 u62 62) u126 126),Z901,Z901⟩,⟨(R Z1604 u127 127),Z6220,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2473,(R (R Z7415 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z299,Z4088,Z299,Z299⟩,⟨Z1131,Z5236,Z1131,Z1131⟩,⟨(R u100 Z1861 100),Z6462,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z7500,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z459,Z4527,Z459,Z459⟩,⟨Z1229,Z5537,Z1229,Z1229⟩,⟨Z2071,Z6708,Z2071,Z2071⟩,⟨(R u63 Z3016 63),(R Z7713 u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z563,Z4821,Z563,Z563⟩,⟨Z1414,Z5974,Z1414,Z1414⟩,⟨Z2275,Z6954,Z2275,Z2275⟩,Z3422⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3761,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z984 u84 84),Z5093,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4181 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1155,Z5279,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6504 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2785 u126 126),Z7553,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z495,(R (R Z4666 u62 62) u126 126),Z495,Z495⟩,⟨(R u93 Z1292 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u46 46),Z6793,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3092 124),Z7836,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4892 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),Z6006,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R Z7127 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36669 ok36669)
