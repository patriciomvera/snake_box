import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153060609204256988) (lf 8707655911099364409352) (lf 90117)) (node (lf 7896026205551422750854) (lf 900815593925050414) (lf 9076897063737167347768) (lf 7896026205551422750854)) (node (lf 65424767508503) (lf 95667980976156) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 1008916274136809536) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 13355901063) (lf 3178789) (lf 8560027918612425900046) (lf 13355901063)) (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 8264952079822667284510) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 138552827412566) (lf 6510321749) (lf 6510321749))) (node (node (lf 43433863667727) (lf 3490139) (lf 135250937036836) (lf 43433863667727)) (node (lf 26941055082509) (lf 8264925050528321617936) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 94563235004460) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 738672810515529750) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509587) (lf 10939990040) (lf 17181868148) (lf 46731190509587)) (node (lf 3288719405) (lf 774702703086764056) (lf 3288719405) (lf 3288719405)) (node (lf 128656485138570) (lf 819754093328646196) (lf 128656485138570) (lf 128656485138570)) (node (lf 13503516619794991923246) (lf 936849887965347896) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1597575) (lf 17249042656) (lf 8560226073697495678984) (lf 1597575)) (node (lf 828746454143238280) (lf 1135006073083625524) (lf 1153056758496673872) (lf 828746454143238280)) (node (lf 100617327796375) (lf 954848888547180572) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839052823) (lf 1008923970718318656) (lf 5839052823) (lf 5839052823))) (node (node (lf 684626317392527492) (lf 3457327) (lf 108861583835156) (lf 684626317392527492)) (node (lf 56628540203047) (lf 16912769148) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094074925) (lf 900806791993557022) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1044920334828765192) (lf 1826911) (lf 1826911))) (node (node (lf 783713206245908614) (lf 3244399) (lf 114361021104176) (lf 783713206245908614)) (node (lf 103915728511141) (lf 9297978747454954586128) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 11543347244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 13154345028) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 7231952429390097743908) (lf 99516339658901)) (node (lf 11879694480) (lf 98966247473176) (lf 11879694480) (lf 11879694480)) (node (lf 61028331806791) (lf 8265042163909842763828) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566565) (lf 1071971070926241872) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 130851279847436) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 548928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655861) (lf 8265096193911231774748) (lf 3825655861) (lf 3825655861)) (node (lf 5839167513) (lf 9298113886230101524552) (lf 5839167513) (lf 5839167513))) (node (node (lf 1155085) (lf 3473729) (lf 96767089967126) (lf 1155085)) (node (lf 7046832167) (lf 702640711002193936) (lf 7046832167) (lf 7046832167)) (node (lf 4362592287) (lf 1134993975838097438) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 936833944040112140) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10035389090457605750792) (lf 3539325) (lf 108864805060676) (lf 10035389090457605750792)) (node (lf 26941189316623) (lf 9664299024) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047028807) (lf 8264952088618760306734) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 828752501791981604) (lf 1908841) (lf 1908841))) (node (node (lf 30238650343447) (lf 878301993499017246) (lf 6789194543922755797030) (lf 30238650343447)) (node (lf 64325255864341) (lf 10201169944) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412305) (lf 9298122882434240004148) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 91268592222216) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617319431) (lf 3326229) (lf 91268994875406) (lf 2617319431)) (node (lf 10551960982613777399822) (lf 117660831105100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 466969) (lf 8264916051025648255006) (lf 466969) (lf 466969)) (node (lf 761883) (lf 1135024762163740748) (lf 761883) (lf 761883))) (node (node (lf 86321394720901) (lf 3391821) (lf 7305739397988488773654) (lf 86321394720901)) (node (lf 1400875) (lf 86871082516496) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 9297942734051098345516) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1044920335231418382) (lf 1990885) (lf 1990885))) (node (node (lf 936845489248256136) (lf 774702703288090648) (lf 129756331606096) (lf 936845489248256136)) (node (lf 131403519221927) (lf 6641530511643681980440) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 963865983540887598) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1062940781927301158) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171548823) (lf 819749701120606252) (lf 7674728336952530599984) (lf 118208171548823)) (node (lf 134702591025317) (lf 711654508132024348) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718232147) (lf 1135007169977614390) (lf 7718232147) (lf 7718232147)) (node (lf 974905) (lf 8707601867903835865096) (lf 974905) (lf 974905))))) (node (node (node (node (lf 548871) (lf 1139544861982818492) (lf 7305739390291907379208) (lf 548871)) (node (lf 1677910037) (lf 1008901984982138926) (lf 8707755023276515573828) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 810733700068573212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 117653516156992) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1677860873) (lf 3309861) (lf 1153018271159943182) (lf 1677860873)) (node (lf 99517413499013) (lf 14228676692) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564851) (lf 819741998700740638) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 698134917183275016) (lf 6241820749) (lf 6241820749))) (node (node (lf 81605370723245044590043142) (lf 3408225) (lf 107763280150566) (lf 81605370723245044590043142)) (node (lf 90671650296583557193433100) (lf 810727102059282448) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 954873085387358340) (lf 11543248940) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 882790749182656534) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004465157) (lf 1134990677303123992) (lf 7231871364596804927524) (lf 29139004465157)) (node (lf 3288719377) (lf 94568200896536) (lf 3288719377) (lf 3288719377)) (node (lf 51132727140421) (lf 100067638165556) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407344877742) (lf 140749837656120) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1153049057083326472) (lf 1335443)) (node (lf 101165338640520) (lf 954863182198366262) (lf 101165338640520) (lf 101165338640520)) (node (lf 135802505322663) (lf 1134992876326354972) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 16912449600) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 900803498022609030) (lf 3424565) (lf 134150351650836) (lf 900803498022609030)) (node (lf 127005875298439) (lf 5829855753602429288464) (lf 127005875298439) (lf 127005875298439)) (node (lf 8389107757) (lf 109961766567966) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1107970729612066824) (lf 6376054863) (lf 6376054863))) (node (node (lf 26939175854093) (lf 3162487) (lf 134152230699056) (lf 26939175854093)) (node (lf 130304007577741) (lf 954842291477413904) (lf 130304007577741) (lf 130304007577741)) (node (lf 963880284776317062) (lf 1008900880974069804) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 13959913552) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136316053) (lf 10469531676) (lf 8560172045895129923620) (lf 117110136316053)) (node (lf 3691405331) (lf 8264961083723387158552) (lf 3691405331) (lf 3691405331)) (node (lf 61028197523471) (lf 954862082686812212) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 1071984265065775208) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 7231862344203410636812) (lf 11074084997)) (node (lf 85837127663780156267462668) (lf 109956263641123) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655833) (lf 117658213859356) (lf 3825655833) (lf 3825655833)) (node (lf 712729) (lf 123158724870216) (lf 712729) (lf 712729))) (node (node (lf 24740957921293) (lf 3178821) (lf 114359276273686) (lf 24740957921293)) (node (lf 3825606693) (lf 7822122127965194256400) (lf 3825606693) (lf 3825606693)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 1098963530625744908) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 114908697059469) (lf 107212048007184) (lf 130855037943876) (lf 114908697059469)) (node (lf 61026049810471) (lf 1008885487811280912) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874309) (lf 7896026214343152943150) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249700) (lf 891802894427799588) (lf 15638249700) (lf 15638249700))) (node (node (lf 30238650327047) (lf 107212987547678) (lf 8707655927592038826022) (lf 30238650327047)) (node (lf 93091568025198314593337364) (lf 7896161310237346398232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 900819985864589366) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798700558169410289718) (lf 108860778528776) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764852231) (lf 3326231) (lf 108861181181966) (lf 4764852231)) (node (lf 855771350710796430) (lf 1597516) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717040857240) (lf 783713201681711134) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827037) (lf 14227767374) (lf 1827037) (lf 1827037))) (node (node (lf 6346382602072256233604) (lf 3359055) (lf 8707800033984021921814) (lf 6346382602072256233604)) (node (lf 11611234443) (lf 6715389541134645952528) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 810742496161595436) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 738675560972320788) (lf 1990887) (lf 1990887))) (node (node (lf 3422724115) (lf 819738699561877528) (lf 17181573200) (lf 3422724115)) (node (lf 131403384971431) (lf 8264843990133075312664) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455598217) (lf 1008901980485697582) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 828759098861748272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488019) (lf 107213927055404) (lf 1153051258790969392) (lf 100615985488019)) (node (lf 134702322458773) (lf 86871887822876) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 1135007169977630774) (lf 16309199059) (lf 16309199059)) (node (lf 860217) (lf 6789149491433807593480) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1106053) (lf 16577847519) (lf 7305793433487435923464) (lf 1106053)) (node (lf 31337759285257) (lf 819754099167117364) (lf 9076734940747651481668) (lf 31337759285257)) (node (lf 101717107957911) (lf 7822239228152575868956) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 116553870327872) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 82473304375316) (lf 79791760533807327459983364)) (node (lf 810742502000967812) (lf 14362632278) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1466523) (lf 100066161770526) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 10402988040) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387271) (lf 3539297) (lf 129753513033766) (lf 96216999387271)) (node (lf 90673421238057828838834188) (lf 7822230214356251344912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630279) (lf 7896107278036934131756) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1098963531296833558) (lf 15638241477) (lf 15638241477))) (node (node (lf 83418980840614172431630340) (lf 783715955829489692) (lf 9002758795676143108132) (lf 83418980840614172431630340)) (node (lf 35737416605713) (lf 7895990173451506008088) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 954862082686713908) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 1062957274601717828) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 3318163) (lf 91268860657676) (lf 872488965)) (node (lf 253979) (lf 1135014320695902262) (lf 253979) (lf 253979)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 954873077803106376) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 5033271307) (lf 3359035) (lf 7674638249566820237332) (lf 5033271307)) (node (lf 1035927981061849222) (lf 684626313297985552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16980091061) (lf 963857187447865374) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 10403020812) (lf 1843423) (lf 1843423))) (node (node (lf 44533509398543) (lf 3187075) (lf 108863999754296) (lf 44533509398543)) (node (lf 8707709976289488486564) (lf 900799095412162576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 9298113870836938735660) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 15838961772) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283269) (lf 774708756708950046) (lf 9076680879959936892964) (lf 117110136283269)) (node (lf 16308936883) (lf 83568118726680) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929432590) (lf 1135006070465986612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134706483601589) (lf 1099009161364930670) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 9076536751577721241612) (lf 13221601413)) (node (lf 990878240020267148) (lf 13423370312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 6641602572536254922782) (lf 35737953542169) (lf 35737953542169)) (node (lf 696345) (lf 639052) (lf 696345) (lf 696345))) (node (node (lf 42333143932933) (lf 3293509) (lf 134150485868566) (lf 42333143932933)) (node (lf 7046897701) (lf 6420178585559972954128) (lf 7046897701) (lf 7046897701)) (node (lf 1564847) (lf 9298167906335885885470) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 9530466318) (lf 876645) (lf 876645))) (node (node (lf 97316510998665) (lf 1008895936393117712) (lf 114362497499206) (lf 97316510998665)) (node (lf 91277957943850287122169894) (lf 116557896908816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 95662746632238) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638233288) (lf 1098968479434702884) (lf 15638233288) (lf 15638233288))) (node (node (lf 84023517438318590189256710) (lf 963857187447791646) (lf 9076626837863919976486) (lf 84023517438318590189256710)) (node (lf 134702591025331) (lf 117657945423896) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632368042000) (lf 1008906378532094006) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781943) (lf 130851011411976) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 130851414065166) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 117653516173379) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499763) (lf 95668115193886) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 15033172046) (lf 1827027) (lf 1827027))) (node (node (lf 774704907278172292) (lf 3211601) (lf 101166076067876) (lf 774704907278172292)) (node (lf 15771984011) (lf 774698305979777040) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 98967589650476) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 891797948303196180) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 107212584878104) (lf 135255500439656) (lf 14161191059)) (node (lf 131403384938639) (lf 711652309108768792) (lf 131403384938639) (lf 131403384938639)) (node (lf 936859236700815496) (lf 8265096203806836424750) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 936845489918836784) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532423) (lf 954857689941966892) (lf 8707746009480191049784) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 774704903049543708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020088513050675347516) (lf 8707610875103090622472) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1597573) (lf 140753998954686) (lf 7674737322161552801800) (lf 1597573)) (node (lf 84122774184073) (lf 954862082686738484) (lf 9076734941847163109446) (lf 84122774184073)) (node (lf 135802505339063) (lf 9297978754052024352796) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 963886874261880896) (lf 1761367) (lf 1761367))) (node (node (lf 84122371432581) (lf 3391789) (lf 91269397528596) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 15033172003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 954849988058808350) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 828747552714588168) (lf 15101304989) (lf 15101304989))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 17181229094) (lf 6420178585566483398790)) (node (lf 130304007577771) (lf 819734301314039824) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821735768226848834) (lf 94563235102764) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676901) (lf 12349300792) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 7231916400593078714404) (lf 99516339626131)) (node (lf 97318457409680) (lf 6715425574329711493144) (lf 97318457409680) (lf 97318457409680)) (node (lf 100344827939109294114947084) (lf 1135006070465888308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 108861046964236) (lf 1409392645)) (node (lf 1269899) (lf 117653516058659) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1008892084881031196) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 1135017065582280776) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 11476787339) (lf 3350935) (lf 8707800032884510294036) (lf 11476787339)) (node (lf 2617548809) (lf 83572547584016) (lf 2617548809) (lf 2617548809)) (node (lf 1135011022027194524) (lf 954849988058923038) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1826975) (lf 792710508485935116) (lf 1826975) (lf 1826975))) (node (node (lf 44533509398537) (lf 3416479) (lf 130854232637496) (lf 44533509398537)) (node (lf 8707709976289488437388) (lf 109960827043856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 123156845821996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 16510050422) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 810737553727979550) (lf 8781695104366632828964) (lf 7822230218758660702340)) (node (lf 1482805) (lf 8265042148516679974936) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 116560312827956) (lf 53331750412365) (lf 53331750412365)) (node (lf 134705544077493) (lf 7674512142180183867400) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 7231862348606289805445) (lf 3178773) (lf 7674674273965792755724) (lf 7231862348606289805445)) (node (lf 1302559) (lf 116559171977292) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 774706002426953758) (lf 3825639449) (lf 3825639449)) (node (lf 12691792315561036808216) (lf 14227767372) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 81000834017453136398098436) (lf 3227975) (lf 7231862349700968775702) (lf 81000834017453136398098436)) (node (lf 7046832137) (lf 7379409277394614468624) (lf 7046832137) (lf 7046832137)) (node (lf 1441187619047702584) (lf 783720898263105580) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 828747553117241358) (lf 843811) (lf 843811))) (node (node (lf 792713258540826760) (lf 1134996725959720976) (lf 134153707094086) (lf 792713258540826760)) (node (lf 97318524510351) (lf 9298167898639304491024) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047028745) (lf 900815588086579246) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 882796796832153638) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 1134996726899245086) (lf 1153049059096592422) (lf 100615582834835)) (node (lf 103916265447589) (lf 6346391615862070296604) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034097808) (lf 100060793241654) (lf 15034097808) (lf 15034097808)) (node (lf 7986913385) (lf 6125057697579801018376) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 6125057700878335901710) (lf 10134610055)) (node (lf 417827) (lf 1597518) (lf 417827) (lf 417827)) (node (lf 516139) (lf 810734799445983262) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 117661971955796) (lf 1728667) (lf 1728667))) (node (node (lf 25840603766799) (lf 3277145) (lf 127554355527716) (lf 25840603766799)) (node (lf 26941055131661) (lf 9297933711458680799248) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 8264961094718503436332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 10403102742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7748434236364146507923) (lf 954870333587488792) (lf 135255768875116) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 86871619387416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 9298167915131978907694) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307833233580) (lf 1107982275759226928) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7895918115861830975622) (lf 11544059948) (lf 9002947957855609290808) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 9297933718055750565916) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 109956263641152) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719085) (lf 7231916385199915925512) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 155653) (lf 1153060609204256956) (lf 9002803816279254106120) (lf 155653)) (node (lf 1253401) (lf 95668450983982) (lf 1153056756886061112) (lf 1253401)) (node (lf 65424633159703) (lf 9297942725255005323292) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 13422362688) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 13356032135) (lf 3195173) (lf 8781388847497343172622) (lf 13356032135)) (node (lf 1351717) (lf 14227767331) (lf 1351717) (lf 1351717)) (node (lf 1548467) (lf 98966650126366) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 138553498501216) (lf 6510321741) (lf 6510321741))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 17181212708) (lf 81604190059559036492267526)) (node (lf 59926672416805) (lf 95667175669776) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907571875973) (lf 954857684640202796) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004497941) (lf 10201096216) (lf 17181884534) (lf 29139004497941)) (node (lf 35737416622125) (lf 774702703892070424) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921925) (lf 819754093462863924) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493358686254) (lf 936849885817864248) (lf 1648378493358686254) (lf 1648378493358686254)))) (node (node (node (lf 1204363) (lf 3162371) (lf 1153035862943596552) (lf 1204363)) (node (lf 84122707067016) (lf 100059853537315) (lf 9076897090125446414440) (lf 84122707067016)) (node (lf 135801968418983) (lf 963856087936139292) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667543) (lf 14362001472) (lf 7986667543) (lf 7986667543))) (node (node (lf 7379382255801213173892) (lf 3326257) (lf 114359142055956) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 16912449603) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094074909) (lf 900806792127774750) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1062934733338279944) (lf 6510338135) (lf 6510338135))) (node (node (lf 783713206178758790) (lf 3285391) (lf 127555160834096) (lf 783713206178758790)) (node (lf 97318390243469) (lf 900799095143661584) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 1135001672419475500) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 13288824902) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525703317) (lf 963856087936163868) (lf 7305739405685070168100) (lf 117108525703317)) (node (lf 11879678096) (lf 819738699360550936) (lf 11879678096) (lf 11879678096)) (node (lf 44535523106831) (lf 109963242962996) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 1098992668690514000) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 135249326424076) (lf 4630814725)) (node (lf 10478164980977407000588) (lf 1597504) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543159) (lf 116558702215196) (lf 4362543159) (lf 4362543159)) (node (lf 794711) (lf 8265105225299742343240) (lf 794711) (lf 794711))) (node (node (lf 42332338626571) (lf 3506497) (lf 101165136543766) (lf 42332338626571)) (node (lf 3825524745) (lf 7379400270195359711248) (lf 3825524745) (lf 3825524745)) (node (lf 4228309039) (lf 8265096195010743402526) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474257) (lf 1044920335097200652) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10035389090457605734408) (lf 3383707) (lf 114362363281476) (lf 10035389090457605734408)) (node (lf 61026184060967) (lf 1134986279256686608) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899528713) (lf 98967723868206) (lf 4899528713) (lf 4899528713)) (node (lf 860263) (lf 882795697320525860) (lf 860263) (lf 860263))) (node (node (lf 47830836387863) (lf 89620801486878) (lf 7231916401692590342182) (lf 47830836387863)) (node (lf 64324987297813) (lf 963853888912998424) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 123157382692916) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041811574325428) (lf 96766150443016) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764803079) (lf 3162391) (lf 96766553096206) (lf 4764803079)) (node (lf 86441664369572064459407374) (lf 622627) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107974297) (lf 94568603549726) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 15033172044) (lf 778315) (lf 778315))) (node (node (lf 95117487743109) (lf 3457357) (lf 7674674279463350894614) (lf 95117487743109)) (node (lf 3154485291) (lf 9297870661063897497616) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 810742495222071340) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1071941932995690510) (lf 1876163) (lf 1876163))) (node (node (lf 936845489248239752) (lf 783709902542848024) (lf 130855843250256) (lf 936845489248239752)) (node (lf 105015240155279) (lf 6715317487938654404632) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614601) (lf 11677564974) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 1071947981182058534) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615582834823) (lf 94568939257900) (lf 8560181059691454447664) (lf 100615582834823)) (node (lf 134702591025301) (lf 711654508266242076) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 954863182198456374) (lf 5839151123) (lf 5839151123)) (node (lf 958569) (lf 9002749773083725561864) (lf 958569) (lf 958569))))) (node (node (node (node (lf 155659) (lf 17249001711) (lf 7674674271766769500168) (lf 155659)) (node (lf 31337759301641) (lf 11677319203) (lf 9002902928456405270596) (lf 31337759301641)) (node (lf 93696104703966975552176150) (lf 98966515908636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 123151745384512) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 40133852274697) (lf 3326245) (lf 7674674275065304383502) (lf 40133852274697)) (node (lf 125906229502117) (lf 1135023665269669972) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564843) (lf 819741998834958366) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 698136016694919176) (lf 8389369941) (lf 8389369941))) (node (node (lf 87420906365067) (lf 3473761) (lf 108862791794726) (lf 87420906365067)) (node (lf 90673421238059478307651620) (lf 7379508356586416799760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026930679425286276) (lf 1135001672419377196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801187861) (lf 1135014318682636312) (lf 7305658340891777351716) (lf 46732801187861)) (node (lf 35737416622097) (lf 9297933715856727310360) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928820162629) (lf 900818886352961588) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 891820488761327684) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597587) (lf 3227907) (lf 78074720927756) (lf 1597587)) (node (lf 101165338624136) (lf 1008906383028650038) (lf 101165338624136) (lf 101165338624136)) (node (lf 135801968320663) (lf 900805692481929244) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 109956397891656) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 900803498022609028) (lf 3359031) (lf 135249863294996) (lf 900803498022609028)) (node (lf 819750800901554310) (lf 6346364587667236257808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8389107741) (lf 9298059819944828796958) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 140747891343368) (lf 6376054815) (lf 6376054815))) (node (node (lf 44531361898509) (lf 3252619) (lf 135251742343216) (lf 44531361898509)) (node (lf 130304812884133) (lf 1008885487811166224) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035937878814244998) (lf 11543363628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 13959651408) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626117) (lf 13087506460) (lf 8707745998485074772004) (lf 99516339626117)) (node (lf 7717969971) (lf 100065759117336) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644900102929465414) (lf 963869282075770932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676543674628493180980) (lf 1108013062084804712) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 7305649320498383061004) (lf 13221568645)) (node (lf 103914386137229) (lf 109964249628744) (lf 103914386137229) (lf 103914386137229)) (node (lf 466999) (lf 123155772080156) (lf 466999) (lf 466999)) (node (lf 6510256201) (lf 138551887888456) (lf 6510256201) (lf 6510256201))) (node (node (lf 42333143965709) (lf 3195205) (lf 127553416003606) (lf 42333143965709)) (node (lf 3288637449) (lf 85771570872336) (lf 3288637449) (lf 3288637449)) (node (lf 12819292319) (lf 117658348077086) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668560) (lf 698139315632504846) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 97316511015049) (lf 107212048023568) (lf 134153572876356) (lf 97316511015049)) (node (lf 34637770711055) (lf 9664315408) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535120437257) (lf 8264961095818015064110) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1044925283906158628) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830836371463) (lf 954852741804097566) (lf 9002803832771928522790) (lf 47830836371463)) (node (lf 93091568025198314593222676) (lf 8265096191712208519192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553310987325458780586000) (lf 100060658925622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577880279) (lf 114358336749576) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617434119) (lf 3375389) (lf 114358739402766) (lf 2617434119)) (node (lf 999886538786652302) (lf 138549404860492) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12416630936) (lf 7822203200455068467230) (lf 12416630936) (lf 12416630936)) (node (lf 1810643) (lf 1135023662652096590) (lf 1810643) (lf 1810643))) (node (node (lf 702640716170477700) (lf 3457359) (lf 9076734915458884042774) (lf 702640716170477700)) (node (lf 15772000427) (lf 774698305040252944) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 747682760227078164) (lf 1892547) (lf 1892547))) (node (node (lf 5570207763) (lf 83567380529176) (lf 129757942218856) (lf 5570207763)) (node (lf 131403384971407) (lf 85772107743256) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 11677581358) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 828759096714264624) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 94568939372588) (lf 9076897059339120836656) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 9297870667660967264284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 8265096208204882935862) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 7231871349203642138632) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 16577847487) (lf 7674728314962298044424) (lf 1138821)) (node (lf 1677893641) (lf 819754092724666420) (lf 9003056050843736145988) (lf 1677893641)) (node (lf 135802102669491) (lf 7896026204447548293148) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098995421161226388) (lf 123151745400896) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 84122371432583) (lf 3457321) (lf 6051207677487115059220) (lf 84122371432583)) (node (lf 1026919682631049378) (lf 14362001475) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1400987) (lf 900806791725056030) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 738675560167014408) (lf 8389369885) (lf 8389369885))) (node (node (lf 96217938927759) (lf 3162467) (lf 130853024677926) (lf 96217938927759)) (node (lf 90673421238059478307602444) (lf 8264952072126085890064) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 47834058006599) (lf 8265042159511796252716) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 11007123492) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321931657363) (lf 810737553593761820) (lf 9076545771971115532324) (lf 86321931657363)) (node (lf 4362477585) (lf 8264925054926368129048) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939109294114947140) (lf 963869282075672628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662515) (lf 1071964473856475204) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 96766418878476) (lf 1409359877)) (node (lf 1286299) (lf 5100822592) (lf 1286299) (lf 1286299)) (node (lf 9076626847213796245654) (lf 9298059818845317169180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 963880277192065096) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 9597722763) (lf 3391803) (lf 1153018271562596372) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 684626313432203280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12684992669) (lf 1008893184392658974) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 738675560435449868) (lf 15101321375) (lf 15101321375))) (node (node (lf 26939175837705) (lf 3219847) (lf 114361557975096) (lf 26939175837705)) (node (lf 8707655931444491223180) (lf 900799095546380304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 15973179502) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 774706001822973982) (lf 8560181053094384680996) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 954846689523925016) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 954862082686828596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461525) (lf 76974940848136) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 6494001588452941152268) (lf 11074183301)) (node (lf 990895282651873428) (lf 1135017065582231619) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543157) (lf 6715389548831227346974) (lf 4362543157) (lf 4362543157)) (node (lf 794697) (lf 138546787237964) (lf 794697) (lf 794697))) (node (node (lf 42334217805837) (lf 3342661) (lf 135249997512726) (lf 42334217805837)) (node (lf 7046733833) (lf 6641539514444890226704) (lf 7046733833) (lf 7046733833)) (node (lf 1564831) (lf 138549069316126) (lf 1564831) (lf 1564831)) (node (lf 827459) (lf 738675560569667598) (lf 827459) (lf 827459))) (node (node (lf 114908697043081) (lf 9663963152) (lf 127556637229126) (lf 114908697043081)) (node (lf 91277957943850287122169870) (lf 9298113855443775946768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047094345) (lf 954858784151830574) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 1107975678689460260) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546404981246148614) (lf 963877533244899358) (lf 1153035864956862502) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 123155503644696) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 12214337590) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577650871) (lf 134149546344456) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 134149948997646) (lf 10134560903)) (node (lf 303139) (lf 117660831105102) (lf 303139) (lf 303139)) (node (lf 499755) (lf 9297942726354516951070) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1135030259721961550) (lf 1827019) (lf 1827019))) (node (node (lf 774704907479523460) (lf 3244369) (lf 107763145932836) (lf 774704907479523460)) (node (lf 8633859947400709554314) (lf 7822194185559232315408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 936833944576983060) (lf 1925283) (lf 1925283))) (node (node (lf 12013723795) (lf 107212584894488) (lf 17181769832) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 711652309242986520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 116559910174766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 1044931880975925296) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 954857684640227372) (lf 7674737348549831868472) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 7895981168451274506268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675216444) (lf 9002758780282980319240) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138823) (lf 140753462083774) (lf 8560181037701221892104) (lf 1138823)) (node (lf 101715094462613) (lf 1008905283517022260) (lf 8707908146763358076998) (lf 101715094462613)) (node (lf 101717107859607) (lf 900805692213428252) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151175) (lf 1008922871206674496) (lf 5839151175) (lf 5839151175))) (node (node (lf 110510650499205) (lf 3457325) (lf 96766955749396) (lf 110510650499205)) (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 1008893184392560670) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 882790748243132424) (lf 16980353237) (lf 16980353237))) (node (node (lf 711647915559436422) (lf 3309933) (lf 101166881374256) (lf 711647915559436422)) (node (lf 95119232770189) (lf 819734302119346192) (lf 95119232770189) (lf 95119232770189)) (node (lf 98530627489893313900199942) (lf 954857684640301100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 12349038648) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670547) (lf 107212853313564) (lf 8560081973902582349860) (lf 117108525670547)) (node (lf 11879694508) (lf 810731500105793560) (lf 11879694508) (lf 11879694508)) (node (lf 100344827939107644646129676) (lf 900818886621462580) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1108019665060905138) (lf 1098987171132375110) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 114358605185036) (lf 2483134469)) (node (lf 1286173) (lf 117653516083264) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 10469605404) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 7896161336625625464904) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 13624270987) (lf 3375425) (lf 1153051256911921172) (lf 13624270987)) (node (lf 7046750245) (lf 5829873768000938803216) (lf 7046750245) (lf 7046750245)) (node (lf 1564735) (lf 963857187447881758) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 828747552983023628) (lf 1843297) (lf 1843297))) (node (node (lf 10035244958226898321416) (lf 3441021) (lf 134152767569976) (lf 10035244958226898321416)) (node (lf 1433647) (lf 9298059812248247402512) (lf 1433647) (lf 1433647)) (node (lf 5436416071) (lf 9298167914032467279916) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 2097307) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 810734798842003486) (lf 9003056033251550101540) (lf 7822230220957683957892)) (node (lf 64325255864371) (lf 109961363914776) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523155985) (lf 9298113875234985246772) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135041812513980628) (lf 82472499068936) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1105927) (lf 3195157) (lf 8707691942095406694412) (lf 1105927)) (node (lf 10551816850382935736334) (lf 116553870311491) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543129) (lf 774706002561171486) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 1135023662652096588) (lf 778333) (lf 778333))) (node (node (lf 86321394720907) (lf 3260743) (lf 9002749780780306956310) (lf 86321394720907)) (node (lf 7046897673) (lf 711647911062257680) (lf 7046897673) (lf 7046897673)) (node (lf 1441187619047702576) (lf 783720898397323308) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 882790748645785614) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936828446616682632) (lf 734172511369134104) (lf 135253218738246) (lf 936828446616682632)) (node (lf 131403519221931) (lf 138548129792016) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614661) (lf 900815588220796974) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 891803996086911014) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 1135014319085289502) (lf 8560118009296671146032) (lf 118207768879251)) (node (lf 103916265447573) (lf 6641539521041959993372) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329702032) (lf 963870381587398710) (lf 123159329702032) (lf 123159329702032)) (node (lf 974965) (lf 6493992579054663139336) (lf 974965) (lf 974965)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 6493992582353198022670) (lf 11208351879)) (node (lf 1351843) (lf 138549404860494) (lf 1351843) (lf 1351843)) (node (lf 1007679) (lf 810734799580200990) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 123159530176596) (lf 1663131) (lf 1663131))) (node (node (lf 43432789811215) (lf 3359067) (lf 129753378816036) (lf 43432789811215)) (node (lf 24741897609229) (lf 783705504295010320) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 100067101294636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 10067337238) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 963853888912908312) (lf 17181802604) (lf 1220629)) (node (lf 8781505959783715618958) (lf 6420241640352802766872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 138550143057966) (lf 1663051) (lf 1663051)) (node (lf 138554371817644) (lf 882806692436803640) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7896026205551489900690) (lf 11543273516) (lf 9076734934150581715000) (lf 7896026205551489900690)) (node (lf 34638441930791) (lf 6715398554930970476572) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852433477) (lf 109956397858880) (lf 7852433477) (lf 7852433477)) (node (lf 141304224719069) (lf 7305703361494888349704) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 548869) (lf 1153060609204125884) (lf 1153018270757289992) (lf 548869)) (node (lf 13745439023113) (lf 95668451000366) (lf 7674737355146901635140) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 7379508363183486566428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 5235114048) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 7305658333200028598407) (lf 3227941) (lf 7674638246268285353998) (lf 7305658333200028598407)) (node (lf 3557138469) (lf 14228414548) (lf 3557138469) (lf 3557138469)) (node (lf 1548459) (lf 9297969747952281223198) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 85221278965768) (lf 8389402717) (lf 8389402717))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 96768163708966) (lf 81605370651179753903570950)) (node (lf 59926672416781) (lf 9297942718657935556624) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377182341) (lf 963864884029161516) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 792718756635082774) (lf 7315693605) (lf 7315693605))) (node (node (lf 46731190542357) (lf 13087473688) (lf 6494001601647080685604) (lf 46731190542357)) (node (lf 26941189365777) (lf 774702704026288152) (lf 26941189365777) (lf 26941189365777)) (node (lf 42336231399437) (lf 7822239241346715402292) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1044936279022436408) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335435) (lf 3187075) (lf 8707908112678497615880) (lf 1335435)) (node (lf 101165338640532) (lf 900827140072210486) (lf 101165338640532) (lf 101165338640532)) (node (lf 135801968418967) (lf 1008892084880932892) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 15033172032) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 900799099506311300) (lf 3375413) (lf 127553281785876) (lf 900799099506311300)) (node (lf 100617059360903) (lf 16913031292) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107765) (lf 7822320294045380313118) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 1071941932593037320) (lf 6510338127) (lf 6510338127))) (node (node (lf 1187857) (lf 3482023) (lf 129754184122416) (lf 1187857)) (node (lf 130304007577765) (lf 79169937997840) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 954857684640317484) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 13288562758) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190661) (lf 963877533110681628) (lf 8560118002699601379364) (lf 99516071190661)) (node (lf 1466419) (lf 819738700165857304) (lf 1466419) (lf 1466419)) (node (lf 52232238784527) (lf 9298059832039456702516) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566517) (lf 1107999867945271376) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 6493992581253686394892) (lf 9463472261)) (node (lf 10478164998020038606868) (lf 138546787147840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953558553) (lf 9298113862040845713436) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 117661166649416) (lf 6510272537) (lf 6510272537))) (node (node (lf 24740957888523) (lf 3522881) (lf 107762206408726) (lf 24740957888523)) (node (lf 7046897703) (lf 702640711807500304) (lf 7046897703) (lf 7046897703)) (node (lf 4228309023) (lf 116558836432926) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 1062934733606715404) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79724190736521) (lf 684626312694005776) (lf 127556503011396) (lf 79724190736521)) (node (lf 61026184060943) (lf 954842291477528592) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 9297969756748374245422) (lf 57729259986953) (lf 57729259986953)) (node (lf 860233) (lf 891802890870751259) (lf 860233) (lf 860233))) (node (node (lf 47832447000599) (lf 86866519416862) (lf 7674638259462424887334) (lf 47832447000599)) (node (lf 93089501971846011145191444) (lf 10201186328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388905489) (lf 9298167918430513791028) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 101164197019656) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3211543) (lf 101164599672846) (lf 1543626759)) (node (lf 105014031999119) (lf 1335372) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717040857240) (lf 9297933719155262193694) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007711) (lf 16912449612) (lf 1007711) (lf 1007711))) (node (node (lf 95118293082253) (lf 3490125) (lf 9076626829067826954262) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 6420241635954756255760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 7379508371979579588652) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 698140415546802196) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 810737553325326360) (lf 134154378182736) (lf 1204243)) (node (lf 131403519221903) (lf 702645109048705048) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 954858784151945262) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 1107976778201088038) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118207768879239) (lf 94563100622883) (lf 8707800048277673082928) (lf 118207768879239)) (node (lf 134702859460773) (lf 7822131141761518780444) (lf 134702859460773) (lf 134702859460773)) (node (lf 102158438002440724053245970) (lf 1008906378532208694) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852597305) (lf 1153011673687425032) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 548883) (lf 17249001663) (lf 8560117987306438590472) (lf 548883)) (node (lf 1677910025) (lf 11678277678) (lf 8560226106682844512324) (lf 1677910025)) (node (lf 93696104730989123407757334) (lf 819740898383806492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 622656) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 4899086345) (lf 3211559) (lf 8560117990604973473806) (lf 4899086345)) (node (lf 125905692565637) (lf 1135023667417153620) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564827) (lf 7822239229252087496734) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 698139315229851656) (lf 6241820701) (lf 6241820701))) (node (node (lf 96216999387275) (lf 3490145) (lf 114360350015526) (lf 96216999387275)) (node (lf 90673421184014633310388236) (lf 810727102864588816) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 900814488574951468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1044920335768289302) (lf 15906709733) (lf 15906709733))) (node (node (lf 83417800140907063963435012) (lf 734173611149213724) (lf 8560036937906308562980) (lf 83417800140907063963435012)) (node (lf 4362477613) (lf 783709903281045528) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 98961147297844) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 81373255860236) (lf 7158066364012550996100)) (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 900805692616146972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 954873077803089992) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 1138699) (lf 3408183) (lf 17181081620) (lf 1138699)) (node (lf 1035927981531652258) (lf 6420151563962208682000) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12685058221) (lf 86866653708318) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 698136016963354636) (lf 6375989279) (lf 6375989279))) (node (node (lf 26939175854089) (lf 3342711) (lf 17181311024) (lf 26939175854089)) (node (lf 130303739076749) (lf 9664200720) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 7896161321232462676012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 15570526312) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670533) (lf 1134996726765027356) (lf 8781532974780047196196) (lf 117108525670533)) (node (lf 12282405043) (lf 900803493190172696) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 1008905279020564532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576213) (lf 140753058881640) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 8707601870102859120652) (lf 10000375941)) (node (lf 121506572181645) (lf 109964249645128) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825655833) (lf 9298167905236374257692) (lf 3825655833) (lf 3825655833)) (node (lf 794709) (lf 116553870327884) (lf 794709) (lf 794709))) (node (node (lf 42334217707533) (lf 3227973) (lf 129752439291926) (lf 42334217707533)) (node (lf 7046832165) (lf 9297861653864642740240) (lf 7046832165) (lf 7046832165)) (node (lf 1564855) (lf 9298122870339612098590) (lf 1564855) (lf 1564855)) (node (lf 140752589652176) (lf 698140415144149006) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 114908697059465) (lf 954842291477438480) (lf 135253084520516) (lf 114908697059465)) (node (lf 61026049777679) (lf 1134986279256702992) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028805) (lf 100067235512366) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542600) (lf 1062939682415673380) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 1153018272770555942) (lf 47832447049751)) (node (lf 101716973740197) (lf 116558433779736) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 100060793143350) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880247) (lf 127552476479496) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 127552879132686) (lf 4764917767)) (node (lf 999903581552459926) (lf 138546787221571) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416614552) (lf 7895990176750040891422) (lf 12416614552) (lf 12416614552)) (node (lf 1810635) (lf 1008923970718318670) (lf 1810635) (lf 1810635))) (node (node (lf 774698310208405636) (lf 3539279) (lf 91270471270436) (lf 774698310208405636)) (node (lf 11745452171) (lf 7379472327789397770256) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 792718756500865044) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 900803493190197272) (lf 130857453863016) (lf 10134659219)) (node (lf 105015105872015) (lf 711652308303462424) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035209) (lf 1135002771931119662) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788191944845590572) (lf 882802294390292528) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 118209782145171) (lf 94563235029036) (lf 7305793459875714990136) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 774704902110019612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 116560447045686) (lf 16309215443) (lf 16309215443)) (node (lf 1007731) (lf 7674593206973476683784) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204357) (lf 140753999085790) (lf 8560172030501967134728) (lf 1204357)) (node (lf 3825410069) (lf 98960543318068) (lf 8560226107782356140102) (lf 3825410069)) (node (lf 105015777091751) (lf 8264961085922410414108) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 639040) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110510650499207) (lf 3244331) (lf 7674521155976508391444) (lf 110510650499207)) (node (lf 1026915284114751620) (lf 1135024762163740739) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 855787295240175770) (lf 86866519392286) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305045) (lf 747682759421771784) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911371) (lf 3309923) (lf 134151559610406) (lf 96217938911371)) (node (lf 97318390292645) (lf 98965710602256) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687948871) (lf 109962706092076) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 11141341222) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190675) (lf 819744752848519196) (lf 1153012775078117412) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 95667712540696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344237589254090412032012) (lf 1008905279020466228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880275) (lf 936857584546742342) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 101164465455116) (lf 2483101701)) (node (lf 1302683) (lf 10939383872) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 85767142080540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 1008916274136858696) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 11476770955) (lf 3473723) (lf 7674674278363839266836) (lf 11476770955)) (node (lf 3288653861) (lf 7822104113566684741648) (lf 3288653861) (lf 3288653861)) (node (lf 16980091053) (lf 10603823134) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 747682759690207244) (lf 1827031) (lf 1827031))) (node (node (lf 44531361882121) (lf 3375485) (lf 127555697705016) (lf 44531361882121)) (node (lf 8707709976289488486540) (lf 7822320286348798918672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899528773) (lf 117659287601196) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 16375513115) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822122132367603810436) (lf 878296495940796446) (lf 9076689887159191650340) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 1008889885857677336) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 12080234548) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 78074452492296) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 8560081960708442816524) (lf 13221666949)) (node (lf 990895282651873420) (lf 10939383884) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825639449) (lf 774706001621647390) (lf 3825639449) (lf 3825639449)) (node (lf 794649) (lf 963886874261880908) (lf 794649) (lf 794649))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 17181098006) (lf 81000833945388945089052676)) (node (lf 3825606665) (lf 6715326490739862650896) (lf 3825606665) (lf 3825606665)) (node (lf 11806208975238779568176) (lf 6715398563727063498796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 747682759824424974) (lf 827427) (lf 827427))) (node (node (lf 114910844559501) (lf 10939924496) (lf 129755660517446) (lf 114910844559501)) (node (lf 91277957943850287122137102) (lf 117657408552976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436416009) (lf 1008901980485582894) (lf 5436416009) (lf 5436416009)) (node (lf 7449960491) (lf 792724804284579878) (lf 7449960491) (lf 7449960491))) (node (node (lf 84023517546408279848181766) (lf 10940039198) (lf 8707908129171172032550) (lf 84023517546408279848181766)) (node (lf 134702322573477) (lf 9298167903037351002136) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097864) (lf 8265042165009354391606) (lf 15034097864) (lf 15034097864)) (node (lf 135805189939383) (lf 135249057988616) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 135249460641806) (lf 11208302727)) (node (lf 319523) (lf 1335374) (lf 319523) (lf 319523)) (node (lf 1007677) (lf 6715425577628246376478) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 16912449614) (lf 1826971) (lf 1826971))) (node (node (lf 1171471) (lf 3195219) (lf 108862657576996) (lf 1171471)) (node (lf 1417261) (lf 8264916043329066860560) (lf 1417261) (lf 1417261)) (node (lf 97926681115943860034904130) (lf 819749694476828716) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 1044920335634071572) (lf 1990851) (lf 1990851))) (node (node (lf 14161207443) (lf 954852741401444376) (lf 130857722298476) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 7895918115857467949080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 117659421818926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 138554371817700) (lf 1062946279485440048) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 118209782145159) (lf 963864884029186092) (lf 9076689898154307928120) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 8264916049926136627228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 9298167919530025418806) (lf 5704933445) (lf 5704933445)) (node (lf 14020088513050138345532) (lf 1153012773199069192) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204359) (lf 135255903944894) (lf 8707754990291166740488) (lf 1204359)) (node (lf 101715094462601) (lf 12080930868) (lf 9003056051943247773766) (lf 101715094462601)) (node (lf 135802102669479) (lf 85767007764508) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054855) (lf 14227767360) (lf 6376054855) (lf 6376054855))) (node (node (lf 110511187370117) (lf 3506477) (lf 101165002326036) (lf 110511187370117)) (node (lf 3691372583) (lf 15033172035) (lf 3691372583) (lf 3691372583)) (node (lf 4362575901) (lf 10603724830) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 891797947497889800) (lf 14832803997) (lf 14832803997))) (node (node (lf 783705509597364358) (lf 3342701) (lf 107763951239216) (lf 783705509597364358)) (node (lf 130303739125925) (lf 7822239221555506102288) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217785703672605851654) (lf 963864884029259820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 13153894427) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283283) (lf 954852741669879836) (lf 9002803831672416895012) (lf 117110136283283)) (node (lf 97318457409680) (lf 7379508360984463310872) (lf 97318457409680) (lf 97318457409680)) (node (lf 100344827939109294114897932) (lf 7822320306140008218676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007157) (lf 1044949473161969744) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 127552744914956) (lf 4630618117)) (node (lf 33537050976269) (lf 123156241842240) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825655861) (lf 954848888547295260) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 8265096218100487585864) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624500363) (lf 3408193) (lf 90170020102166) (lf 13624500363)) (node (lf 3825606695) (lf 6346382602065745772560) (lf 3825606695) (lf 3825606695)) (node (lf 4362592311) (lf 1008893184392675358) (lf 4362592311) (lf 4362592311)) (node (lf 6510338129) (lf 882790748511567884) (lf 6510338129) (lf 6510338129))) (node (node (lf 10035389073414974177288) (lf 3473789) (lf 135252279214136) (lf 10035389073414974177288)) (node (lf 26941189349415) (lf 79170072313872) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874311) (lf 138550008840236) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309060) (lf 819744752982736926) (lf 1153049058962374692) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 9298059816646293913624) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 8265105214304626065460) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980596) (lf 7674521149379438624776) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 81373390077966) (lf 1006706695)) (node (lf 10551960965571011592206) (lf 116561319460940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532537) (lf 7822194193255813709854) (lf 532537) (lf 532537)) (node (lf 761931) (lf 1008923970718318668) (lf 761931) (lf 761931))) (node (node (lf 95117487743115) (lf 3342663) (lf 9076536757075279380502) (lf 95117487743115)) (node (lf 10920724719606016802824) (lf 711647911196475408) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1441187619047669808) (lf 8264925065921484406828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 891797947900542990) (lf 1892581) (lf 1892581))) (node (node (lf 7674638247921714299016) (lf 734173610880778264) (lf 17181491270) (lf 7674638247921714299016)) (node (lf 105015240155303) (lf 6346382606463792283672) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 109962840309806) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 936839992360697894) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301511) (lf 783720904101576748) (lf 9002839867066505691184) (lf 87421443301511)) (node (lf 134702859493557) (lf 711654507326717980) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 1008906378532192310) (lf 1728595) (lf 1728595)) (node (lf 974953) (lf 6789140484234552836104) (lf 974953) (lf 974953)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 6789140487533087719438) (lf 13355835527)) (node (lf 1368227) (lf 138546787237955) (lf 1368227) (lf 1368227)) (node (lf 417835) (lf 7822230222052832739358) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 138552693194836) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 43433863553039) (lf 3391835) (lf 130852890460196) (lf 43433863553039)) (node (lf 59926403964965) (lf 783705505234534416) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 9297978762848117375020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 738672804676984854) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944596496403) (lf 963877532842246168) (lf 135255903092846) (lf 15944596496403)) (node (lf 8781505959233624260750) (lf 6641602569237720039448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 819754092523339828) (lf 5302231115) (lf 5302231115)) (node (lf 138554371768492) (lf 891813891691561016) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7896026202252887867526) (lf 13087637548) (lf 9003056044246666379320) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 7895990175650529263644) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704818709) (lf 954873077803057216) (lf 5704818709) (lf 5704818709)) (node (lf 141304224719037) (lf 7674638242969750470664) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 90119) (lf 1153060608667254972) (lf 7231952413996934955016) (lf 90119)) (node (lf 31337759301653) (lf 954858784151855150) (lf 8560181070686570725444) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 810733699934355484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 116553870311488) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 1122313) (lf 3260709) (lf 8707655914397899292686) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 14227767363) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548443) (lf 819741997895434270) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 108862054031430) (lf 6510321693) (lf 6510321693))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 101166210285606) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 6715425569931664982032) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276696404162) (lf 1008900880973955116) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 828747553654112278) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801155093) (lf 1134996726496591896) (lf 6789149506826970382372) (lf 46732801155093)) (node (lf 4362477615) (lf 8264916047727113371672) (lf 4362477615) (lf 4362477615)) (node (lf 59928551710733) (lf 8264961099116549947444) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 1071957876786708536) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597579) (lf 3195139) (lf 9003056017858387312648) (lf 1597579)) (node (lf 828746454143238280) (lf 100066497511478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 10469507100) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 1135030259721961536) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 900803497552822404) (lf 3391797) (lf 129752305074196) (lf 900803497552822404)) (node (lf 127005875364007) (lf 5756068777307456864272) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094009373) (lf 8265042151815214858270) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1098963530357309448) (lf 6510338079) (lf 6510338079))) (node (node (lf 9346855575561) (lf 3277173) (lf 130853695766576) (lf 9346855575561)) (node (lf 103915728511117) (lf 79170072215568) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789314) (lf 963864884029276204) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 13959299099) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235077) (lf 10940022812) (lf 7305793448880598712356) (lf 117108257235077)) (node (lf 3691421747) (lf 7822239225953552613400) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 98961281613876) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852433461) (lf 1062977065811017832) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 6789140486433576091660) (lf 10000343173)) (node (lf 10478164998020038606860) (lf 138551552344128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543159) (lf 8265105201110486532124) (lf 4362543159) (lf 4362543159)) (node (lf 712777) (lf 9298122893429356281928) (lf 712777) (lf 712777))) (node (node (lf 42333143932939) (lf 3547567) (lf 108861718052886) (lf 42333143932939)) (node (lf 7046750217) (lf 702640711941718032) (lf 7046750217) (lf 7046750217)) (node (lf 4228243487) (lf 9298113863140357341214) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 1071941932861472780) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 97316511015053) (lf 711647910458277904) (lf 129755526299716) (lf 97316511015053)) (node (lf 25841409253391) (lf 963849490866487312) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416069) (lf 819750794927980590) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 891802896575283236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 30238650327059) (lf 107212987531294) (lf 8560081975002093977638) (lf 30238650327059)) (node (lf 93091568025198314593337380) (lf 1134990677303214104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 138550545711156) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986667575) (lf 107761266884616) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 107761669537806) (lf 2617368583)) (node (lf 122606218043535) (lf 622659) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416630964) (lf 783713200876404766) (lf 12416630964) (lf 12416630964)) (node (lf 104576584825608356753915930) (lf 1008922871206674510) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95118293049477) (lf 3539277) (lf 7674737329858134196246) (lf 95118293049477)) (node (lf 11745468587) (lf 6641602564839673528336) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 810742496027377708) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 10403086356) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 810731500307120152) (lf 135253889826896) (lf 1543675923)) (node (lf 96218744414351) (lf 702645109988229144) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 963865983540903982) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 828759092217905179) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 94568939356204) (lf 9003074054247129382960) (lf 118209782161559)) (node (lf 134702859460757) (lf 8264852999531353325596) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 12214452278) (lf 14430150867) (lf 14430150867)) (node (lf 958521) (lf 6494001586253917896712) (lf 958521) (lf 958521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248936127) (lf 9076626821371245559816) (lf 77978150488493595035746308)) (node (lf 3825410071) (lf 1135002774548742190) (lf 9002947964452679057476) (lf 3825410071)) (node (lf 101717107957927) (lf 819740899189112860) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 138546787221568) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 4899151881) (lf 3326247) (lf 8560172033800502018062) (lf 4899151881)) (node (lf 125906229436549) (lf 14362001443) (lf 125906229436549) (lf 125906229436549)) (node (lf 1466539) (lf 8264961087021922041886) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 698140414741495816) (lf 8389369933) (lf 8389369933))) (node (node (lf 87420906365063) (lf 3514795) (lf 127554489745446) (lf 87420906365063)) (node (lf 90673421238059478307651596) (lf 810727102998806544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026937276495052932) (lf 7822320301741961707564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 1071941933532561430) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980732527781374738436) (lf 878288799225069596) (lf 8707610890496253411364) (lf 83418980732527781374738436)) (node (lf 3288702993) (lf 7822203197156533583896) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162573) (lf 98961281515572) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 1044942876092203076) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 3293443) (lf 90169349013516) (lf 1089541)) (node (lf 237595) (lf 1135007172595253302) (lf 237595) (lf 237595)) (node (lf 9076653869361651925158) (lf 8265042150715703230492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 13422395464) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1006739467) (lf 3424567) (lf 7305649324896429572116) (lf 1006739467)) (node (lf 1035923583015338118) (lf 6715299469142098378768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685058205) (lf 954849988058906654) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 698139315498287116) (lf 15101321431) (lf 15101321431))) (node (node (lf 44531361898505) (lf 3449251) (lf 107764488110136) (lf 44531361898505)) (node (lf 6936768500368374268044) (lf 1134986279256588304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 116559775957036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 15570264168) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 1135014318951071772) (lf 9002893903664964468772) (lf 117110136348821)) (node (lf 12148170899) (lf 83567984508952) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 12080218164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 1071986464089030764) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074117765) (lf 3211535) (lf 8781388846397831544844) (lf 11074117765)) (node (lf 846763051944411276) (lf 13422362691) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543157) (lf 138548935098396) (lf 4362543157) (lf 4362543157)) (node (lf 696393) (lf 117653516173388) (lf 696393) (lf 696393))) (node (node (lf 24740957888517) (lf 3260741) (lf 130851950936086) (lf 24740957888517)) (node (lf 3825508361) (lf 6346391609265000529936) (lf 3825508361) (lf 3825508361)) (node (lf 12819226783) (lf 123155906297886) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 10403037198) (lf 843877) (lf 843877))) (node (node (lf 114910844559503) (lf 963849490866397200) (lf 17181474884) (lf 114910844559503)) (node (lf 91276186993368266130636814) (lf 8265096187314162008080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4899512329) (lf 9297978763947629002798) (lf 4899512329) (lf 4899512329)) (node (lf 15638249672) (lf 1071946881670430756) (lf 15638249672) (lf 15638249672))) (node (node (lf 84022336846697872777953286) (lf 954870333990141982) (lf 8560118003799113007142) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 8265105198911463276568) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632502259728) (lf 954863182198341686) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 129751499767816) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4765048839) (lf 3440925) (lf 129751902421006) (lf 4765048839)) (node (lf 999903581552459918) (lf 116553870327875) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516157) (lf 8264925058224903012382) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 14362001486) (lf 1810587) (lf 1810587))) (node (node (lf 774704907479523466) (lf 3178833) (lf 96768029491236) (lf 774704907479523466)) (node (lf 15772016811) (lf 774698305845559312) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 828747553519894548) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 83567984533528) (lf 134155988795496) (lf 12013707411)) (node (lf 131404458746023) (lf 7379409281792660979736) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044949476249747652) (lf 7896161322331974303790) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429720636300764741676) (lf 891809493645049904) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488007) (lf 107213927071788) (lf 7674728341350577111096) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 774704902915325980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 8265105215404137693238) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 8560036922513145774088) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 140753999085758) (lf 8707745983091911983112) (lf 1335429)) (node (lf 3825410057) (lf 954862087988478004) (lf 9002947965552190685254) (lf 3825410057)) (node (lf 105015777091735) (lf 100066027552796) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653250196) (lf 138546787237952) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 110511187370119) (lf 3375405) (lf 90169885884436) (lf 110511187370119)) (node (lf 1026919682161262724) (lf 1135024766928781398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548349) (lf 86866653610014) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 792718755695558664) (lf 16980386013) (lf 16980386013))) (node (node (lf 96217938911367) (lf 3178861) (lf 135251071254566) (lf 96217938911367)) (node (lf 97318390292621) (lf 9297969740255699828752) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834057990151) (lf 9298059827641410191404) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 11812429872) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235091) (lf 89620667170844) (lf 6789194542823244169252) (lf 117108257235091)) (node (lf 97318524526737) (lf 9297942723055982067736) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827885064449117683724) (lf 12080119860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577880243) (lf 1044943975603830854) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 107761535320076) (lf 4630585349)) (node (lf 1269907) (lf 116553870237760) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 954848888547278876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 13422411848) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 13624254603) (lf 3506491) (lf 9002839851673342902292) (lf 13624254603)) (node (lf 3825524773) (lf 7895891089861657165840) (lf 3825524773) (lf 3825524773)) (node (lf 16980091037) (lf 1134993975838081054) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 792718755963994124) (lf 14967038111) (lf 14967038111))) (node (node (lf 44533509398541) (lf 3391869) (lf 129754720993336) (lf 44533509398541)) (node (lf 8707709974640019669132) (lf 8265042144118633463824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 9298122878036193493036) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 16375832692) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309074) (lf 783715955963707422) (lf 8707908128071660404772) (lf 7822230220957885309074)) (node (lf 8929043885775664726162) (lf 10201071640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 7896161325630509187124) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 81372987424776) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 7231952416195958210572) (lf 13221798021)) (node (lf 8117414155484147122316) (lf 13086867532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 466997) (lf 7379472335485979164702) (lf 466997) (lf 466997)) (node (lf 598041) (lf 1008922871206674508) (lf 598041) (lf 598041))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 6125057705276382412822) (lf 81000834017446539126980612)) (node (lf 7046897713) (lf 711647910256951312) (lf 7046897713) (lf 7046897713)) (node (lf 11806208975238779568176) (lf 783720897457799212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 792718756098211854) (lf 843843) (lf 843843))) (node (node (lf 114910844559497) (lf 9664225296) (lf 130855172161606) (lf 114910844559497)) (node (lf 97318524510375) (lf 123154966773776) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 11677466670) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 828753601303609382) (lf 7181262891) (lf 7181262891))) (node (node (lf 87421443301523) (lf 10603749406) (lf 9003056034351061729318) (lf 87421443301523)) (node (lf 134702322573461) (lf 138548666662936) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027391120) (lf 109963377180726) (lf 14027391120) (lf 14027391120)) (node (lf 1112522164304265398) (lf 17180983304) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 17181032462) (lf 13355786375)) (node (lf 352291) (lf 639043) (lf 352291) (lf 352291)) (node (lf 516147) (lf 810734798640676894) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 8265105231896812109908) (lf 1728715) (lf 1728715))) (node (node (lf 17043571204107) (lf 3342675) (lf 114360215797796) (lf 17043571204107)) (node (lf 26941055131685) (lf 94567664025616) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926090784102505085681668) (lf 7896026213243641315372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 1071941933398343700) (lf 1990819) (lf 1990819))) (node (node (lf 14161436819) (lf 954846689523949592) (lf 134156257230956) (lf 14161436819)) (node (lf 8781442908838841073806) (lf 8264852997332330070040) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747592) (lf 123156980039726) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 1071953478740197424) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6715326495144419672198) (lf 11543085091) (lf 8707800052675719594040) (lf 6715326495144419672198)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 138550679928886) (lf 5704933397) (lf 5704933397)) (node (lf 114852565098911132447113276) (lf 6789194527430081380360) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 1153030365385375752) (lf 1335431)) (node (lf 101715094446217) (lf 12080144436) (lf 1153049061915164752) (lf 101715094446217)) (node (lf 135802102669463) (lf 85767141982236) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667591) (lf 1135023662652096576) (lf 7986667591) (lf 7986667591))) (node (node (lf 110511187435657) (lf 3359023) (lf 107762072190996) (lf 110511187435657)) (node (lf 30239724199943) (lf 15033983072) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389140541) (lf 1134993975837982750) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 936833943771676680) (lf 16980353181) (lf 16980353181))) (node (node (lf 783713206245908618) (lf 3162479) (lf 108863462883376) (lf 783713206245908618)) (node (lf 130303739125901) (lf 100065222246416) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217821732469624815622) (lf 1008900880974053420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 13154607172) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657349) (lf 954848888547205148) (lf 1153018272636338212) (lf 86321931657349)) (node (lf 97318457409680) (lf 8264952076524132401176) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523139599) (lf 7896107282434980642868) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389566579) (lf 1062963871671484496) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 129751768203276) (lf 2483200005)) (node (lf 51129237020685) (lf 1335360) (lf 51129237020685) (lf 51129237020685)) (node (lf 31339772813337) (lf 10469621788) (lf 31339772813337) (lf 31339772813337)) (node (lf 712789) (lf 116561655005256) (lf 712789) (lf 712789))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 91269531746326) (lf 7453250302387237781643)) (node (lf 3288653833) (lf 6420169578360718196752) (lf 3288653833) (lf 3288653833)) (node (lf 4362592303) (lf 10603839518) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 891797947766325260) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389090457605750796) (lf 3506557) (lf 17181376568) (lf 10035389090457605750796)) (node (lf 26941189349391) (lf 954842291477512208) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453641) (lf 6715425586424339398702) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 792723704772952100) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 819741998096760862) (lf 9076870031144286797860) (lf 1237015)) (node (lf 64324987412517) (lf 1008889885857775640) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523123217) (lf 117659824472116) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135041812513849524) (lf 90169080578056) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1543577607) (lf 3293461) (lf 90169483231246) (lf 1543577607)) (node (lf 10551960982613777399830) (lf 117653516156995) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543129) (lf 7895981169550786134046) (lf 4362543129) (lf 4362543129)) (node (lf 1007709) (lf 14362001484) (lf 1007709) (lf 1007709))) (node (node (lf 95118293049483) (lf 3375437) (lf 7674638250666331865110) (lf 95118293049483)) (node (lf 10920940896786848186376) (lf 7822131135164449013776) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1441187618913452080) (lf 95669054717996) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 936833944174329870) (lf 1925349) (lf 1925349))) (node (node (lf 936845489248256140) (lf 711652308504789016) (lf 127557308317776) (lf 936845489248256140)) (node (lf 97318524477583) (lf 6420169582758764707864) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 954858784151928878) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1044926383417786406) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985504407) (lf 878297596391964716) (lf 1153022671488221232) (lf 100615985504407)) (node (lf 101716973625493) (lf 7379409283991684235292) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 12214435894) (lf 5839167571) (lf 5839167571)) (node (lf 7986815033) (lf 8560027915313891016712) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 7305649321597894688782) (lf 11208417415)) (node (lf 1400995) (lf 963886874261880899) (lf 1400995) (lf 1400995)) (node (lf 94905178124558540946620442) (lf 7896017198347805163550) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525))) (node (node (lf 43432789794827) (lf 3473755) (lf 134151425392676) (lf 43432789794827)) (node (lf 59926403964941) (lf 7822203192758487072784) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 94563100786732) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 738675561106538518) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465171) (lf 10200834072) (lf 135256305746036) (lf 29139004465171)) (node (lf 1450033) (lf 6715389545532692463640) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 7379517383576880857140) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 936849882931986459) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900678) (lf 1135001675037114412) (lf 9076843020541638803512) (lf 7896026205551489900678)) (node (lf 65424767508519) (lf 8264925057125391384604) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433429) (lf 963880277192015936) (lf 7852433429) (lf 7852433429)) (node (lf 141304224653533) (lf 8560081958509419560968) (lf 141304224653533) (lf 141304224653533)))))))
set_option maxRecDepth 524288 in
private def p38187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7da491c01103f1149e275852690cf248c43343f580fa14aa1f8c3f509060fc29cdc69527331abc36352a181064a829cbc1e10d6e18da9cac1a30d3a18429c9c56727231c443a3538f893e126424d8cf2a71b19a42668818a7170114050801b01d907fe10b8213213907ee0ff801d03f54e269c4938b21f20b3c89a538b85a60b6c87853899f9a3f141688fbea70f09ec0278290a70b118422e8b9aa7074e0c84e820f21214e0e10a820921851f0e0b681b28f7f1a54363477d8f861b843df477b8efa1b7c3bd53818fd61a3c06693030ed60c3c9bfc93d1137249444d537d8f4a1e9c70f537b85c60d4a9bcc71f05314dde302867ca6eb02cc07453738f1e1c6c3de426f890e1204359826ea6e31c6c9b7c6cd26d50ace26584cf05654db634c936b8d621b1a9b4c4c908594d9e0b681f8a6cb033461c536382da06e29b0c0b302314d7e05980eca4c708d4931867ca6bb1cf415946cd89d21a5428746cb8d9a19a436548af925e22ba9adc4e90e36143c34e860b09bd4d66198833905d203aa9abc41f0c6909561198254a6ab1acc3635353816603aa9a8c239046603aa9a7c5e90f354d36059811aa69709fc174802c9f471f647d153498e561476271851ca4031f8c3f49200924f087c236488789c601bc28f47ab8e120a1c3d588871246249a9a3c3ad09294d1602a81b4a68709f439c86f8a6831ce403a82aea67f4cfc58b87a316214cfe3d287a716a54cf6499883ea6774ca447748d591aa24c441e5339803a008c08d533785ce1e2299ac72d0e914cce2e08e6ea663117c2268dd2a65f11fc45d894311614a6e139929b050d4cb625f84d6a657127426c44f989c213e228cc4e30a314ca649888d4a64f4c9c994910f056a43e2994c2cd058243b2993d0ef22460aec88247f18fd61fc2992c7eb094a1fc2991c72d0e8d4c8679c87dd1e594c7e27086ff0a9213e298ec7dd22894c6e3c482e709294c663c8867ca62f4c5c09b812920d54c5e815813120754c563db8804a62705b40da53118afa1a0c2ca530f83c21adc13840f38d72134c40d40ef81de004c07952438996490a986c6b50fa62062985c231098a070412f53098462131c0808260a60f12fc97653058f661eb437c530389521dac3fa53018d7e136c2cec90d121e230a136c23504d9165e2cb865d0b3906f640288070f1e1c5437c41b7836e00540de40d58016000c2c680d4815709ec024871d07c20a5a054c0ab002202a297fc073015120a602a8508904f003c4148826a5fb1d7c2c052fb816e03b2297c08109d618c439d852ea5f3134440e52f78e22141a42fc27d08360ac2418c83110bd181e30186070cf94bd613e8733055d4bce3878748a5e30ed424a52ef875a10ba976c49f09b54bae2ad92d6a5d313a413d805700594b9e2f3867ca5cb157496e52e38e2e143a42dc93310b5247e498891e9dc73b8c33e52e18e3e015c28548d1920a2342441c93311054b7e3c787d6a5bb1cc496b488b82de125241ac8351115218641a8860a5b700b405fc239017d4b661ae8357092923e649188f8a53b02ec08d4877a53a21da294c4eb0a514b5e275852aa59313ac964483b90fe1afc41d8910a5ab1a9c3568d28a5a7008c10052bda57a21da968c5ad259f20dc43e52cd85661ce4965c73d10394b2639f852aa58f1cf415852c584fa0aca961c17303ed4b060b681f6a4631a6491852bf8966094a474c6a50d0e16b435f88e9257b250c48352bb835a066c01652b9832e069c01652b785ce0de2129c69d04a54ad639d92b389d614ba958d29f0d7d4abe275873f0a5d4ab613e873f05654aae466884992562122954ce63103e3992953c94311d12176491885c923324ac48c52a58f1e1eea951c93311954a8639f82b091d721b44844837906e23aa44cc93911314a7e49b8908a53b250c49a529584664a5294dc8d1120a222294cc8a9125e21ba94ac69f25294a5e11a823902354a5625b8254a5271e9425287f2a5230b9c1ba528f8e5e1d1a946c70f0f7a1ba43a347518fc61f9c89a474f8e9e1b743a8528ba2761fa48b75289907224fa943c0c10ece49ea942c0891f854a0e49b9271894649c2940c43724ff123c1be527d84fe0a0424a527b85ce0cd293ccb3907223452923c7eb248d49de11183cf045149d603880a50026046a939c8bd09b149c63f586930f4a1fca937c4bd249549b692784d8a4d720dc42b813ea4d322f4436c93910d9499e92784d6a4cb045c137526382ea09b2930c8bd114f24e4453525f89da13bc33e525d874e0f2292dc17b0f3a184292cc3ad24af0b9c2568494a4ab08bc3498244a4a7107c40e52518fd6114c3d284d70fe2493e49b88bc973b117c2298b9ca49b12bc0d084dea4970e9c20452498c923912923c6930fe549160d4822aa48708d40ef826c92271c3c3a341218e36143208fc11f00360482462c83b1189209641289130db549060f1822891432494450489f9286227a91fc16d005948f611a826ea477179c3084937927224da91cc8bb246f250c43b523581820cd2919c4ad066148c6259825490e712fc24e822f0706136c06488c3048e20e641c8872a45f04fc436893910a948b635286be84a708cc0d18252a4571bbc373823504da07840ef87d689bf08cc12944dd89be11bc26e5229845e1a1c24e8244a44f08c435384c104bd48963b284930cf9) (ReplayFast.packedGroup 6 0x4fbc039852920be4e8c87a80690b4638cc30f91010e5e0294963812521da4d2415e88d921de21440a8902f015e041c19d834d21fa4fec991531f8b1a4c7aa2fc53d0a6646a21f3c3e70c19513e2c684f6a8971c5c28553f38072209a9f7c7e921f14e8e29d90f4a743036c016538189964c46359923ca6071a642578254a59b1a6412850838b46168484152938a5224cc87b528ba516466c15e918ca5170b1416b9184a4df0d84932c739055d250e2a3853b234d24e61fb81fa801f217400749338aa614ec8d9452d8e7e14b2498c7310a5924be10493f28c771cd431d41d180da07423d5c2730f5524ae39393ee924b12a49c0491584fa4b323a8c7512515243e03d944e8f0301143c0490d80e2512a482c4e9274510d6271843492071fac98149018b724c42122c22f0489096e118825a84c308c413047f78fd61fda143c273050d091e1178246849308bc1244241845e0902121c22f048513d627084f489ef138427b44fd89c213f247fc43b24dd098e118826284bf08c412f425d84620972151c2750545147e271851e91fb133c93248fb8fd64a4a3f9c7eb0fe5146e271851a8a43138c29047f58fd61fd2463c54d274121fe463887e90eb231c43a48b7921e22da472c90f121922e648788e4906722e441948a39172228a421c8b9108520be482882e9097241442548e3924a238a449c9251125215e4928856915324bc45448b5927222d2416c9391059238649c88e091eb250c47a48ab928622aa172c92b05c923ce49588f2916724cc45948479266211a411c93110451b6e48a86da8ccf240c33348f791fe199a47ac8fb0ccd22de4808666916b23f433345e591ee1792459c8f50bc911fe45b847e912b22d423f482d916611fa172c89505c9003e416800e905720ac00748239046003a417c82f001d20ce419800ea8bb1cac03785a30a394ffe11993fea8b71cdc293541380d2504aa2cc69926a94f7e2a193de87eb13ac1fa42b384fa0aca9bcc27b26f14d260379348a61f08d498752fd89da4bf2984c6ad261120a62748828a5c713a497152f789d24bda42fc07f10bd48c6119923082f308dc0bc42f384fe0bca157c27d055d0ab613e82ac8b0313b42c0424f8466093a128c23304a1095e1198256853309ec14c429784f60a5a149c27b05250a5613d8294855709f4155450989d21422287c4e90a1d14b6275852c876f0a041db45f189de17c2148c27b052109ae11a826a84e308d41384269846a09a2923c4ab248d142e274850a8a0f13a428352c780fe4b1aa13c73b284d4ede03f93b6a7cb01ec9f2530d899a4c32956c08325594b8627492e0a0f301a40379078a8af00b437582aea8ab0dc497c54538bce18ca97fc14b25fd51460eb802ca89f052c052478182a20282368c10b00590ce6368878086670ccc2428338a89b157c96b544b82960282a24c07725650dbe333847f06de24029d0c0412741511e03b94458e6e4b5aa21c7590ee9510638b93f0a6830e8492b83a2a4b3132492c436f921e22da158c07504fa4d0439c836906de0ac2a1fc0752791223e45c888e85630ac4496c40f092921a64968868a87b0284a1dc01302394b1e13e842b258d50e641388d6a86f09f420e873d055950d613e82b1055e103c96c53c984fa4f229d0c4e10dfe4e82a19d26909a94fde27193f6a863020c957537782e219f2304c60926ed13ee27084faa85f106c235535d80fe09f4215935ca77f1c549df52a184fa106c950542d816e19f2a15c07d25654f563c7871b27a94f2639e93c8a8531d6c33e541f82ce08240e953e1843e507a317c62f27c1509e27580810c6214b2a12c7310a5713ac03b852a909b24c442654238a621d3a490c92b1241508618287030b224fa2a0fc047014d22c64a188b108fd50763738748a8370c9c0ad5419895a0fca9e9c72f27a5505e2d494012825505638693cca8271c9c2d4851ca8231bbc3c441d581f20752a07c4eb0e621594295540d84fa4a8230bc219014d184e309866b0c2d502e9e18632a8131c3c99a54078e5e4b7a286c4e90a1950161a694038a3a5006083885111b14ffe34e8250a7fb1d249fdc6df0f114f4e9e987d6a7f31cbc97953f78c42147a9fac7330ad64e429f9c0410bfa059c27d81d31192218e4988862a7e313a4028850aa7df16a43c053ed87b611b29f5c41f03f50f3e1ed83cf09294fa63a9876e8833104c20c8326a7cf17ac33e53e586be4bd29f1c6eb0dda00b29f0c6290cf94f7e03187288853108c2148494a7bb1cc43a4492d917224b29edc70d27854f6613e82b0925324c449453d78e6215749c853d58c160f8c3e053d38dc21d229e8c02301e14f3e3868748a79b1d643bc53cb89a212529e4c41d05614f1e270803709f54f163ac8788a7871cbc3a453c18e1a4ee29d4d3a90ee94efe3c787f90f754cf6436887891974cf446553bd849606ea9ddc037274d4ee63998748a76f1ccc42f53b589a61ae440c472989c61ca430f851ea7670d8497a53b189a64ebe35c826ca75b0fdc2354327864e0c5c24a53aba546235a9d4c6ef0f754e9e27087070bf613ea31dc7850df118e631c86710c754b2604192c8a74b179c31b53a38f1e1c6c37c53a18bfa13ea090c4e902410746271851f03a2219c46d44358e52189c28f44338866122421a539f808a05149af4851925621429cec0150022)) (q (ReplayFast.packedGroup 6 0x3bf603693f6820b1d740824103807a16342e688f111de4a8c9948102968f01a4a09834528012ace1d683ea92731cf41574933876a4d3a07bc2ef0df1019e0338939287e440407b87330fb624ca49cc06721e251dc39987e712674bcc87f48918e1e4ee23c1d3ab2825182e305850e83ab1b9c3ba410987ba11b2082c0b505e503de87c94770fba50fc88040d58caa190c5e84067a0be43b487b8067236a075407b80d50a6204242b590ef21e601a4a2e88dd111e1cac1a082a307ee168c46c8851020a041c00088d725464e9c85e84032341187639693c48213187416090f8820b0414084461d80ce43ba30dc94325b5162638180af007a0c1406b92ab09f1075606a893303a9160e3df86710c1d07560339326820b096449c82a281ef035404f806721ee46d407b81d50aca462c2d1810483ab03dc87b8067236a035404f8531231a07542d180690e46147446c88f328f1075607b80d52316157c86d918881ef43dc03391b501aa027c29881d5043a087c2c1856521ea43dca2e88d72546168c07b458383aa087c10e80d5013e080c298878300ce436ca3991a9058246620eac06721de0af487841d18e1a4cd2033d05f00ce43b2082cb470c42187c86b9193043a1cbc8c387e725e6464207bcb470c424374849872f21b21d22033c1d101aa14c487b91b928ba235c95181050ad603dc0a880670c9a43cc817803d289d019e092945d11ba223c46c88510e56168c033946f03aa160c2c6858b209a1c3499a904f069a4eb4151458380ce4124057858f020e46ac1a6870d266a46b20ead04720a103de0e880d50a6243dc8dc945d11ae4a8c2d181050ad615942c481d50b0643cc85e893101ee425c30d91010e5e43dc5e186510e921bec38684f50b1643ea30dc7db21fe0f8c23640f78e56138c033827502ce082407b4583a1ee162406a856b0e8214c4043858321e5075687b945d11ba223c46d88670e56019c87890bd126207522c4c07315661e04a3341d181aa027c101853121ee46e4a2e88d70e56168c271806704ea04142b585650e82021c8d7821d043e43cc2c19097217a24c40b380f78082209c07b81d08b0710e41bf947121ee51bc2c4858305be22445a386210c3a186c77e8f0111e946be08290f10fce1f8487f93f922014686880940721fd41468d087e70fc246bc9fc91b0a08f16342c59047209a1f8438693c320a146e606a81051267159487a484d92861732082c10528ea436c87690f900ce43dc06a84f10ade01dc3c0946712661f7442692b520a1436e87b80d509e215bc03b893321b643b2499c5a723724acc3ee873b1265436e87c87250fba51dc8809103043e202c84b90fd118e0d3494088c892671cdc8df4105820a43b406a85110ade14c486d815121f21f8c3ee893328ee44049ea90fe926743dca2e88d709c624ca86dd0f9217a51dc3ee87e3220243fc9ea87830412425a3c1d0f728ba236449088f30a22436c2d190f90fba51e485e8931212e440488181671016074487e80f90f0551e687b85cf28e3190c5a34105a8f204148c687e90fba461ca389192820b43dc039878128ce168c27180d50a62517446b88d910a20412a3cc21d28ef43e43f490f0a8eb0354a39856f235201dc3ee92b5236151ce06a855f21e951c620f846aa8df4d2499d85caa8db17f427b538b86524e2a9f9c4cd0929059692c846a820b019c13a902f015e041412c81f926ce05949f99096a8d7121412a41d5841e0ff455b81d50545213605792db007a163446488cd109a212408380d706760bd41cd4b4987c61832559c0a1002a07e40fe84cb247a2d1c55986b30c8a2d22a34c7372565073e07b81cea8cb1a54307545f89a64e8e35c923ca373169c959873723714c7e0ce8178a5b700f498f52938e0e13ea7a4cf49020d4a2e388850aa503247c3c151b5826243ba86dc7250e5646ca86cc7110e1e436486d91a780824e9a86ec61f21b9468e16b90eea15f0ebc0bc486590b62192840c075014941fe5878453164d41f61d98178a0f74a2c8d291870582465a36ac8cd0daa13e2825c6cf09f13d26428882a9e8b1ae41354e338ce61b1a599c07524dd250e47988cc81ab035482f436f84d619c41b740d58b4a03521a5c6b304d5035687b834b01aa43d42d18e33126324c487a493380ce09d484b902f217a059c01c80af104d24c631090bc8fbf182c09045a580ee14a22cfc07712610dbe134826b0912122c339817925b50d2e3a790f7252601dc499423f9e8e19f211ec4c9250105a62c684f8820713e4367851c81ab03549d18103008a012c87b905f0b4651a206ac0d500e624c487a410380e6035449893a30096250c87b40d5a746005403990f728ca2ccc0fc81fd0152517c06a92c70836040c840907f20fa420c93782d720f5040e2d191b3236a1f7c8d140d5824a09640238045009600bc87b905f0b46167c2d291b31e8a3d2482591a7215e462c05784e1263e09d403388c9119a208c426884902d605a406a8103047e08f41a3834b06dd517e9d190f700960114a2f9469a1ee38ac879858d205d2ccea3290f72746012c022945f0132519c599905f0b4643d2a33d05f025640baa2fc07328bd51960398528a08f46842c69046a8bf14a4a2f91b30a92469a9d1c0732746029c10e90f0a8c71c8c28e5461a676173a9d1d3a321ed4fbe3868746a747) (q (ReplayFast.packedGroup 6 0x1b8c14a474b846e08e413e802d0dc657bc762874b052a3d323a5c4e91f221b8c39c830113d216347cf82cd1f4e0b2c3a5856d1d4557beaf7830313f957be37195ef060a27f2af7c2951d65277e11b823913be277401655ed86063aca98ac69b09624c52af5c3e1052557a60698246abcf19345a855e58e2e1c5430655e38d0a49b43fa55e1897a101426c95df915e22faaeec75f0cf9576e34e80bb0cf9576634394feabaf4a54026959aabab07ac0f8802caba7179c30755d185da0de2ae7c6832ad557363d787b50df1572e26586b703e609b2ae4c6e90dba1f02ae3c5790ae21cc495955c58d0e56caae1c4cb03be09a2ae0c6b703c209aaadfc6b703c209b2adec4cb03de09a2addc5c10d4a56e634395b32b6f23ac35f55b5871e02340a143138cee19cc31b430d862611cc18655b3894e032412355b1896e2012ad7d2f9293a19f2ad6c68f29a655d2ab9c69f2ae5566e34f959aa36f3f848db82c7231d567634f959c86f71ad440c437786f6122c1bb55ab83464ffaac6c4af2b1956a611886ad0afa23d42fc859aa9c315f4a70558f8fa6563a6bfc453088e35faad3c6b10d321b22ad2c1a30c1d17d62fa88f4ab47079411455a189a2206aacfc699249956760d0959b896e137aaccc7a50ed655d49288935127622c4454956cab2f1e943d38e40ab2b1cf4156559385c60e14492559180f60aaaac7c1e7086156360d0824eab171c6414a551582f65452ac4c3e30f79561e3ca85f0ab0b1e5ca59558380fe0aaaac0c82d115a1012abfc69529d955f623e83c6aaf70e9c22083c6aaf3227441c8248aaef1c7438c8808aaeb1dac34787f6aae712dc40349038d1e240aab8c8c511cd55be25b8252aadb11f417b83c6aad715f42cc55698dde1de2ab3c6b1103920be15293688db720bc36d55658f3a491aab1c94129ed558625980e5049e064c0cf94d10cda024c016934b2a46052c05f55318d2e12d4358881f099a201c40c881b0ee254c2aaec0e32ab9557e173839709a20de2aaec0dd0059556e1d683eeaab31c5c2865557915655563e388feaaa7499c3f95551874e553e3d49520aa9b135caa5d24f0fe9551e34b9546aa9315f42c955418d325502aa3c6b12a8b207c3645543837e088aaa0d23109be013406f8193005954862529520aa7f131435581cd0f8e098c204953d915e21eaa9dc71b0a1554e639c82acaa6f1ac4a7355358d32137aa99c07b06f154962599524aa631cd40de552f903e1b2aa96c5eb02f154ae15c91c6aa530a940888372aa4f24dc3f955258d325342a91c0e5049e0cd4197819f0e320a5aa90c3c9115224ec3f9551fa52a1a7c1948806aa3b12ac34987670fe9546e3fc8330aa33179c31a551781ca4a52a8ac79d07dd544e072824eaa2315f42d7550f83520fbaa86c07b0059532e37094caaa171e8c3d28d9ca9b7057c0b1832f00e2536aa84c68b11f5541e1f1877caa0b4b3c2d755038d66490aa74c4cf29d1540639d8526a9ff060c12254fd87e6123c19854fb8bce1832a7cc68b0f461fcaa7bc7a3248d53d60d784dea9e71dac62754f1838a1022a77c3a7116153b635786c8a9d7537c2ca54e982264c42a73c6950d9153960898378a9c71ccc15654e18b32537e4718870a9bb1d1465454db8092029aa6cc73b0a5522e645c893ea9af1c7414954d58b0219f2a69c93d11c61662a68c0e504a9533e19782eb0ee9533602a944aa9971bbc3ba54c980a60a42a63cc6301a62fa2a62c5d30e9d530e3898292a9830a4c14886dd00220abaa5fc69904a952f60408528a977215c43e54b984324d9aa5bc049052952d62cf856503ce029a2cfc5650b3d093602681bb0466093433e523f80f248faa59c16f076d411e03d9046a9631ac440c54af80fa5112949c60125253c0603d8f00a8231ba4a0854ad8066153c8d654ab8e3e015c14a54a9a7564d22a49c71f292552260299488a94f1e4c1db54a58e264cd29dec04d2779528e5e285b917a552860288508a93f1c7c02b850ea93b02dc97e549b862a52663b082f2a92f1bbc36f87c087d3014c1f493aca92b0f8414b549380ae1432a48c3f72819523e388856727e1523602b91aa8fbf01543ef48f791c623daa38c71128e1522e0e9861925655226389948787be0a5aa42c08325c9520e38584f8a8f71cc4a3d41698e1605a2a40c7130e9151fe398855d122551f60419434a8f715841fa547980fe46aaa3bd475286a1b7414b8295079a0c5496c8495082a0aaaa3ac32107b20a42a39c5610e9551c62ae850aa8df1cfc157546d862a12521b1c321062a0f3424a83630741519e03d91aaa89f00c409393f6a8731c9c03180310b4204d49ea851ca7ef01749fb54078e264ee29fbd41327ab235404853ad8e3a0a5a9c8c3ad099210c2962c6690c6d4aae36e8294a50312b493d5265835248ea8dfc1db02f146e6039821d014d46d60248075235546c63898294a35f19c436351ad8bfa13ea8d5c7330e2646a69ec82af052e496414a51a18e3e0a5a8ccc48b0669464e3999390a3171ccc2b6874aa313012c2b480a4a1eb059c057803921b54376039821d0141436e27194391df943660248290a1af20cc46e8520a12f01dc2b280a4a12701dca075051809615ac052504f80e20282826c58d25b64aac06b5049808251b2823c3710e724b12368c16d0da24d9a780c37124c9) (ReplayFast.packedGroup 6 0x2c43868f610472124c246823502464ee41ba522587062bda7d7c0b11f1b1c34a0e87789eeb0b2c16a8f409ec302c40e88ea31e593d4609181589d931c5c9e64ec5827204cc7604ebb82c64a5a755c0af02522d1e2d48b469d473c5c11b82391d463aac74d92e9059a3a4a757c0550f853aae16c8f169d473c5c05884f10fd21f8c3ee82d90cde19e474c8ea71d563aa438a93bf0f1e1fe4ac4860e9d1f018c28f4e87846e08cc02981b49d0b1d649a14d2785763cfa68dc4e909d615d24bcc2370cde19e411c8f6d16923bb430785fd041225e44ba802c969308dc119866f0cf206d45a481b299b318dc9594bef8dce1de24f7c289065d2796031806100be3dbc7aa92a11e0926d616d82d31ed2521c79f4917a79e02c2412c23704724f8a3c5c34d1ea91d2e249848d047208d4396873306ea048a058c0b11e2d162627885310b124a6c27c422d826e163457740b19e621d2c2438493066a19bc33c80b1045a1e2c18288250096011c3078917013626d466c89e51f1a27bc09b8aee93cb15b41668f8e936b0c142c88d1b15de17f409481371d963a8c77949178cf219bc02580470c1e1e2c18289b50b22346c2fe8917288a3bc24dac04b19b20b343a78f8e923b02bc09480d6922f14d46864825845a3a423c5ce89009601240238ec51d660b34761878b104a27bc7578ebd0cde19e430785fd1a352096396856d12251e2e7578eb31d7a121c33784910cf23b241f986151ec108b61168eb0872b08e411a812306e20afc75a422d81621d2c2438493066a08b43c58825072a0b6477095f106e2228e15f8f5e872b0b641ca8f8f00ae20d61658f4a872b04cc29c8394904b209416c8f96904b0c1439b92d70ab626d42c88d208f1708b43c5858f05b23e723c5c133060a021c2438493066a058c577422d859608b22fcc5430aaa3e522c4c23317de19bc33c818b0c1e346a116c22d010e3e7ca5280b0845b0b54058872d290208b21cac5910b1108b67a093c91ea650243ed8f5081631d2c00b8019090e124c19a867b0cea123433784910cf2489441a8375072a0b2c16c82d50bf202c47a78fa9045a3e1a2fcc4910cf23acc7618ebb045b1c4c39993c91d0902c6337867b0e9619d433c92250926123441a8375072a0b2c16c82d50bf20de401780170032121c19a81330f163cb4058859113de51ec7c540b18e660c1433a867915de02c47bd8f8b25424f2431b92ae81630c1411a8c5904662fbc11687032842246c48e884b11a2228c27e84f9016214c496b8e868f171e2c7c787032842164429c891b11a213e23c5c72709c60c143a987331a4e3d047bd87130e0650842c886f9122e27943c588249a4f1ccc2488679276e4f2469387131d0b1be4af5879a9a4f19d428886790c7a3d0c77f8f530b22277e3138d1c8bf3005c00c84910cf2015c02a8eb31e963d0477487330e224f244ef86f90f36244ca3f85310ace3d1ca1c90f6872b124c246883506ea19bc33a867b0cf248943a580170032121c19a84911e663dd47448305072a13c466c82cd05923a8474c87330e224edc9e486f91d1e3aa43cd891328fe159c74e86351d3e189c2d08d26872b3dd474483051d0a121c24983350e96123441a83791e6600bc1168233047208d474d87032842164448d891d17de316442588d1114613f408d80b18d1a03d419d812501ae0e5468c80b109821274356826110f221b445a85f904893dd62438493066a1d2c246883506f2012c0248ec51eea05344f78d209eeb08e411a8493091a20d408d83789ec318041e18cea99b3336402b804b1d25336674d80491e8527f620d939c93bf08dc11a8203042208147a08eff083607da41ac9df106a27f45c1ce931f3e0b6415787331e9527f641a89df1f3e0b2c16682af0e663a8241aceb10e96121c249833513be3ccc762804b106a3d0c2c88cd9068627f479e483580960b3415a88350b223e3c97a8f58906b0ad438280470ea600bc1198cd917de1dbc1c4891d15de20d404c89fd050e2e0c0c18eea9e9b048c77149df847208dc974874b0092121c249833513be3a2415f8eb5055e1ccc16c8ec293bf08e411a830513be164466c89fd024657d24fec675091a4b2c15749df9d360afc7ac82af0e6626d616c8f8e8e97121c24983352bde1d2c2438493066a08dc24682391eea3b144da837504fa27f24dacec5046e08e44ef89b51f5e0d0c7b0827d28ad26d64ef8239046a048c11b82392bea09f401684e913693b167a695ed1d893d3618083051e9957d6afa834506823d8aafac67b0cea19bc33c8ed506863b8aaf8c239046a048a7bac48709260cd47ba95f51d6d1d2e2438493066a1d2c7ba8eb72be257d679f8307046e08e44f3858f0b223dc47b684e9005a09f43728f550a1615a4af9c2b91d2d57c62438493066a57be11b82392be11d2e3a5848709260cd411b82392bde0c0c1828eb32be30a5413d86e3005957be2438493066a08dc11c89f913fb27f401649e9898213624f3c2370472279c4f4802c93df27bc2c7858b1d7927be76085911f1926d611a89ef13d226d40808edb0b223ab27d3cf910ad63e7e7cf82b505963a527cfcf3d057e3a4a7c8cf91059a0b0479e4f919e960ad47af4ea3829a4a5a3a5c23704723b143a5802d04f63d34180848709260cd44fc474b890e124c19a874b1ec23a8c15a8f4c9d47)))) (q (q (ReplayFast.packedGroup 6 0x19ec33a866f0cf24b7494b88a3856a08fa2fcc0d90bf23c5a21ac0d91e2e10d42fcceb5056a3aca21ac48d092613dc1b98435090e03641978f29005e3c5c45188cb0bf2163448f89df0602343404d822c93bf04dc79e90791da61cac2d180af0682500a48fc237047200b44f3891f14a9232e246849306e6228c11b82390096209401686f311961e24afa491f8602168c76948cb9f4e2802451c237047214cc2fc804b104a00b437987892bea27745028301210517e67a18edb1eb20c042d1834119b513de06c8f1709ee17e47c8474b96622b0c0698aec8bf302c4243849301b20cbca0a44f78926123494d4435890e124c06c832f01620ce637186f10ef105f61808f4281b33ca40178f171d6208e411b827b009200b49748f1f0cde19e42c68f1505820af47968f192912183c77385fd14b900be78b8493091a08e411a8d6f005e036474f8f951d8a3d847d0817d06ea3d74091834302ba3b7c2d48afc82fb3c5c6b78ea3005e228c3998f61092612341578ebb06f1036619c80d91e2e3a8c6b7802f114602c421a84f70bf2163475f817d072917e67c585a10b463e4c76d87590e5a1e241b882bf1eb113de19c84351e2e35bc751802f114602c433d8493046e121c33a866f0cf208e4974832f282a13dc165823e89ef16841658f4e872b0e5475f44359e2e35bc19c8ec501623c5c7518d6f005e228c386874b16950ce606c8f171d4635bc01788a30162124c11b848704723a2474e858d1d364ba41978e93282a0c0475285a11a5503660588f171d4635bc01788a3046e08e406c8e89086a3a4c9748e9b03a20ce2003c533007a173408188f1000e211c06b43399d3a14cc01e8137047208d475285a10e4e3aac4fe8e8b11e223bc09192a3123e0cec19c84f8886b121c2498283065e03647448f17060202c47518d6f005e228ca0a8e9d1d4a168468c40d99ade00bc2fc8f171ade02c4751802f11461c3406c82bf27723ad21cac5a11d8d05f62d183951d59036678b82cb02fa3c5c6b78ea3005e228c33d8493090e19d4337867901b20cbc11f8f9f1eea4edc9e48eff0c7a277c7a940d99e2e35bc0588ea3005e228c38680d9057e4ee47ad40d99ade08e411b92e902fa00c478b8ec51d4600bc4518063086a235c46e92a3108e210c48e80d901220afc16a82031492168436784f70be6061474388ca8d9f3e4c3678eda9197232c7758f011d95292611c823725d215c471544359ade05f478b8ec51d4600bc45180b105aa10d23a5c15d0e961d22367cf011eb110d60318239046e4ba401884350d9e4f0452493490a3a412c7ac4a498b42168c0e8867b092619d4246866f0cf208e411a83751e991b3ea44806311a6210c04882bf2782084c775443580c608e411b92e900623dec15f8f57086a20fc47880910d9e2334424891d1db23c047c389fd8b421732367c203047208dc9748f7b046a13e427b86cf0be63a3c74386191dde07e41028f06886b4a8c42384f9123a1b3c76c851d1e0216847c3417d80623c5c6b78ec501623a8c01788a30e1a0bd4180817d107e20f442092a3265223cc4fe8435282a08e411b92e92bde014c52485cd0b423df47c58ef12bd64a4c7cd4a499f26232c7c392932bd63ec221ac67b0cea19bc33c823f1e82018c7cf93b727923bfc21a8f5293fb0b5478b417d9e2e35bc751802f114605f4031806100be3d6c78593b705aa3df20becf17060200c46b78ec51d4600bc4518091057e0b540be8f5b1e8e3df49db94891e160814778417d9e2e0b541808d6f1d8a3a8c01788a3016208dc11c84e313fa173447793290a3a1c9c0be92e903a23d3a4fec4e31e2e0b5415f8301046e08e42d085a302fa4ba479e8f4f17060dc4769417d9e2e0c0417a8ea31ade00bc45180b1282a3e4c0be88cb9e9e3e1ca448ef682fb00c41198c3b018a06140be84f71192298c41148a3846e08cc11c82351d863a847ce8f9700623b1429f84e300c6228c46583011e9609ec97485731f1e30ac5248a4b018a00b40298ef51abe20fc04882bf05aa080c1028f5f13fa3e126afd2a3104e060427b48cb9d863a847ce8f971d8a228c031853f006208dc119823905963d2c13d92e90ae63e3c6158d0d149600b402982891dea366c0c1818b0122232c27b48a3846e08e42c688a31f1d00be7518f17046e08e46af8ea1005e228e9748834805f3c5c7518d6f1abe3e747508ec5047208dc27588a304fa00b4017873f1f1e152c1658f4b00a63bd49e68f0d29223a329e6d2a11d513a3602f8167040a024441e88632915357e058870d11461cfc3a448a3a79a3a546b78e9f1d12228c0588f17092608dc246866f0cf208e415e8f9f1d324ba4a448e9b1d1a183c2c685fd03a20dd475283431abd4f364518d6f1e2e08dc337867904723b1415f82d51f3e3ad47ae8f5725d252247ac860f1dd616342fe8163167d4a5e7ae8f591e7a16341808d0c91473a8c78b88a31d4135be7518d6f1e593ebe9e4881c9d530b547c249fd93fa3c326b7cf611e2e02c424984870e1a3ebc19792970e923a9411c823725d2124c24687330e621cbc4128e9506ea014c1a18e8d1d523a7474d86750cde19e4319860f0bfa187c6b752979ec2123433a929725971cbc40e5297a8463c5c94b84931ec212341bc80b10e1a51cc15782bf1d6a3d8c7ad8eab1da94a6e1ba95f0a52f) (q (ReplayFast.packedGroup 6 0x19c06c80b100e201d403b807306e63c0c7828ecd1e160b0415a83411e1a3bfc0e8948901563c3c2e68ee51e2218542d48f090c023592058c0d900ce08dc11a802f008a029c412823f073a3be40fc81f7083e02c21cecaad10be3bfc78282cd1e1908fe196823e81b308b40338237046a3be403981f903ee107c20d8f1301b2228a116c049170503663a780b18cea19e42b2863280cf019c023804b1dce3c7c33786790c1e17f41048bcc80cf10d406c806701422094058822d0ef20e5c3a48825055e247a116c237047208b2058c23704721bc4379802c80cf019c054853101b224340588075086a124c246891f03a20df41ce83291e5201dc03a86cf1d6204ac767491f91463c4a033c0d9121a10d405880950e9e01dc03a81bf0cea19e431a806711473c5415d8f2c81b310d405888a301b201c403a8077155a247c0df86750cf218d45a48b31056a019a48fc1d10e1a01dc03a807127862bfa06cc8a3086a02c40df86750cf2029c05080d9028a247c55685650c6a2d245988067056a25e248fc825037e124c11b8675091a19e411c827d27920abc016837909d618f40338f17059a074479648a3886a02c445180a7123e09f455f48a38e2e06fc2498675091a19e4038807500ee0dcc55f8aad03a24a3c31e806715fe0ad4afa8f5d1daa3d6c7b288a315852bfe33a81bf0cf218f4246849306e63dc476b8f6f1eaa3ddc7bc88a3069a2b0e3138d66955b3e445564abf8ad63e9c556cf731a4e3d5221ac0b10e320a5c5c18295065a00bc03a84350b9a1622500c7350f1117362b5874e886b0cb4017807100ee1234249807506e60ce41ef80ab046619bc33c8615140230ac0e88ac32bea025455f8aff155a2bf42e68434985700bc03a8588940300bc038807706723dc476b8eb71eda3dbc2d18a009587124c24394db015102c6058815302ae00bc04a80750e9e1622058c0b1037e19d4337867901520284298856d0ac6016c03880750c6a2d243078b3118561c645c18295065a33647c78ef515863e5a66cc2750e4a0b0476b8eb71ede43d47764c2b8cf219bc3078675037e18d46158cd915863e5c15d8f4699b33d0c15d8f8e98573bd415d8ee897070c94ac54b318cf219bc3078675037e18d47ad8f591dd62b0e31085fd04122f22531c71d2929295e2498487046608e407580ef009e0cc252ac5390a3929260a98a05808a0292501c71327b928062c68533167a025471549fd80fe106c15549e78022048a4efc94309f1277634984ab0fe9252e7bb82bf1ec525269848917a4721362465cf730a8a3dba2e6c5cd1147169c2d18f988d9f3b3c7588f231e663c5405785a10e4e01a4a02461d810651ba30dcf4f05a63ea22e6c67b0cea19bc33c8edf1dc6168476e45899e2e3cb41608f1489ef13dc7aa82d91ebd13de15f82c71ee50e5616a8f56801f003c0c84339805e3c5c758812902663b3c0388e90845b1b8c372802c81631c5c02585690a1500be1168f17005e09ec13e8f90805f00bc058839509ee3c5a058c3951e2e08e411b802d05ae00bc0588493090e0ce41978f1901561f8c79b43959e5a08b606c802f02fb15b43a740d9816205f411680d903a23e7206cc02f01b208b478b839505ae3e049e480ab1f463e9221ac5f3030a3a1c7794395845a3c5c16690f6845b00bc06c827d123e0e542c4822d0a7a15247c5422d8b120e5406c817d0e720abc19d8f17045a04dc3bf802f04fa247c14d84351f161b3c3918069015e168ca014435847208dc06c827d086a00b478b817d1e0208b409b858d02be252221ac5891e2e0e5405880d9005e09f448f817d03a23c041168137009210d42c692db119a23cc2e682cd1da6168c7a345899e2e0e5406c802f04fa08dc11c84eb005a13de02482cd1e2510d6024861c872b02c406c802f04fa247c0be81d11e023c5c1168137092608dc24382391f1e163401e839509d600b40248047065e3d2c77a83010e1616242a38d0c872b3b8448f8f8f046e08e47cb85330b46295c7158b3d013600b2116c17d016208b40e88ec2845b3c5c06c817d1e023ab4098802f04fa08dc11c822d009200b42758ebf0b46057c4a5422d859a3aca0becf291e2e00bc06c84f702fa09f448f8493046e123411c8235045a0124412802d055e0de408d812509d610d2116cf17005e036427b817d04fa247c0588493090e0cbc30d83950e7e228c30e822d01364b5a1cac3951a3218742c688a28c3b3e3c1668f42872b0e5430e858d045a026c68685330a923e5a30ecf8b0b423e4a30dc23704720ce4016417d85ea08fc0be861c847f0124af7417d84fa247c0be823f0a923b0c1808f4a847f09f433a86790c3608fc39f88a306023d2c16b8f4125424f2466c461b923e05f430d88a39d660b34761461b826e0c042c68f4b1e9e186c4fe461d9d820c0487b417d82fa3af22fcc73327dd13de06c8733122d10d67948eb11e463ccc78f80078b42163400340d989ee036211fc67b0cea19bc33c8ebf060208fa06cc49301b23c5c058848d06e610d4afa861d1f2110d62fc848d09260dcc24380d9065e08cc21a89dd1322034c50144359e2e10d406c802f123e232c2988f910cf619d4337867925ba228a48fc237047213a4025802c91973c5c2fc8493086a121c06c832f005e19ec33a866f0cf23e4446585651147228c7ad48cb9f22) (ReplayFast.packedGroup 6 0x34e477594f918963a9473d4f5f874644b27aec0b905e53d6e07d86ad04c13d661c88d389e9f127c21c839309ba22f449b8f4f1e053d5e9da8a0101e53d560df85252a313d4e14483329e9f3d3c2358f3b24b13d3ea7c8e7b035253e473d8e711cc6176434785bb0fe61f8c3ed879d243e488430984ff27853d361988f4b879a12527a3c6b909a620727a1c1af04ad3d067388e630bb21dac2dd91e49e7f1e1c37c4f3d879a0cda789c38b260d3c463e686f89e1f0334786c5bb2ad53b7e3b58ede9e1712f49364f09918a1362783d24702f61e743094f058d560982781c3a122593bfe07a923c9def03e477ac1c104b53bce07d8260924b127c4818925128211e446284da9de3132c24a4eef837e0892752c4af1d493bb60e686ab04bd3bae34995b29dd30b9c91943518efe0d42772c48f066d3b8e1e983369dc30ccc19b82e707413b7e066830e9dbb068425782569db712bc26f4ed995865582081c53302050f0e01f83c29daf08ccaed4ed5893e578a769c4a12ad93b3639f947c9d9701a4a0b4ec78e36141a52ac06314a93b16266958e9d87179cad24ec18b72573a75fc4b52a3d3af625194fe8a7f14fca1c4169807605a275dc041235922ce27388b28bcb139c2f242e584ee0b92747c4a71d1d214625588509d6f010ca414eb58e3a57aa759c54f27753ab603994b89d5312a4aba4ea789665342752c69d29e93a8e24f92509d3b1f7490048fd846a23f236cc3d70db1182e38d860a9d371a7cad8452d810614b274ac05726f13a4eabe83089d1f1a44af44e8d8d2250ccaf44e8b8d661b22744c69109b249a4af44e87a5c251041974d9b84aa575c0764d6f835a095a6b2c4ab0d2621b449b82452a2a491a6afc68b030a12ac1224d2789360e4426a4d0d8d1a56ca427c691109d3366259954095870394ac64abf904203ca0a0c261297605024f2c4af04a5003e0578039001d26d635581c304bd25e62ce86be9297077c265842c91970dd41bc80b32a19228e24f94f890a31a4c123484f8196091a420c6ad1032205425d877f2a0a0982206cd5d1c060e2c59c43f988fa12f426a83f9069d102e2068477081520d635692d104b92096159826c878717fc1e181908f17013412593d127791b660b794a68d9f1c6419582948c170154305463d8ad6509228ec0430e1613ea27bc7152751124600892d6886b01e4091432d9e3e14d479141d18dfe13e2083c7d30c79036695887f480633cc406c81d1065a13dc08380b1005e020c0e8832d020e1c64058802f00220e5414b83e109ee01ec03f8021092619d42468679086a0b647cb8f0d1dc2124401886cf06f23ea431e8fab068a2b0a248cf970e32121c33784910cf216a428e8fa8886b074419684f7020e02c4017807b0e3200441ca829707c201fc01084870cde124433c8f6f1dae10d42d48f770a3b1d649a1879b101620143ba4107820e3dcc1698f3e820f0b6441a40318eb20744248867909ee1ce41ca885f086a0b641658f971dc23c347a584e300c604b438c80b1005e3b0c0108011006202bc9a1829707be0f8477a879b040a059ca1b833b020e213c428882711b2210436c8a5501223e3c29892e0886b07441ca88cb1e0a3dbc7b989e505a61c8c79f851d0e3202c446e802f06723adc4218011006202444da82051dd90e561ca82db05b23da21cacea91ee507469ed839500ce10d40588e91005e01fc040807903a2252c412878b1ede0afc7ad48259dae0afc76a478b805e01e4246807f09260dcc19c85a9104a57d43c5482582b22bf21cad3cf092212343998437086a019c74883952912088c2354395904a0e547aa4825857e0b0c7b440b1809e02c221ac067278210d2367c493091a50dca9993c8886b3e7c7aa95f31e7d0366798843501b1186e0408632886b1c349e18675091a336206ccf3100ce10d406c8719064a57ac30d86cf1d421f8c75346cf9e5a0b1c78a461b9e62036421a8b830022209206cc06701b23a42196c0671d21036603386cf0b120cb4008807b157e186c092812701b23b0a30dc43500ce1b3c45189790b120cb40418f970a8601ec55f8f4b006a08349fb8aad0c350cb621a80670d9e228c4bc85891e9600d4106805f0cea19e49e48fab0c6e0cb4686883d012214c42a1852d1f2d343699493df255e3e5a196c0670d9e16241198125065a2afc0938ec3065203ba451c2370cea19e411a807f258e106c9508633040116261698f12886b019c6868589086a228a2c4ce990b123a82686c0670e322e0c192805305263a443bd848709220fbc3fc8fad05b63e2266cc1d110390366119823901b130ae9e1881c9693048c0ad4825a4de19d42468fae8d9f20943678ea096631f4c21b4aff809a056a55fcee105a63b4a556c73906c24f124bccf0d05a63bfa48fcf1905b63cb2451cf8505a63d0221ac2db086920964128f5f05723d2a412c2c705a63cf2367ce9505763a4a2c4c2d105b63a4a21acea1059e3d2a1cec1e704490cb611c823506be046211fc2190141036619480e881631c64196829480cf036403393c11e29019e0338f19057a0adc05840d980ce3c6479682d105ae02c6789822d1e2d019e058806727924f0499040678162019c06c874f013a20949e740b180ce025c03a80b101b31624451822d1e2502c638681d1251e123433a881c80cf124c246866f0cf2))) (q (ReplayFast.packedGroup 6 0xcbaafac01503f957ce1bc83730e7257c603a93d8abdf117c88d51e589a24792af6c4cf24ad57ae0548fc2abd3039c19755e3838210227a1c69d1e85576e347858f0fe9573eaca92ad055601fc31c4fe59fca0aec81453db87264f6aad8c4bd088a1362788d255248e05ec7885589869e11f4202408d811202345dc53dbab124f6cad855b5904244b2ad8c51708d656249ed85170bc6563e410913e922b1ae426989149def2f546bc8cd11dee37d2ac5c3af02da0faaac4c821024a3c0aabac49f0fe555b63e9881ca9b7536c625447388e6135233dc67b0ec93b962568ee507d555ae231839ca9771e1c97c51e58f0e1e148f24517a9760684acd8516aac303ec93545178a2e3a0aaa0c5c52b69252e264823503be252c24a83671e8954ce949884eaa3f4cf4427551588ba446a928c4cd08c60eb40ef894b08621cf4928550da4be06f2a7fc4d10f0e0dd4a7ac73d1e8d536e24e8df31cc612f4a19884ea9770e4c625849d08ba52ec26e54d1873e446aa5dc8bd10da213c73154b9866e1fe41f8549581f640aaa48c48b066d4c3e3468872991f527c8974517824a145c3f783b9018620841c9912d074612b41d082e70872137445d88ab246e3cec3a7846309a212547b883a507a20ec49878fa9191e45cc88191810fb20aec203481380a2183a28bc8130a2d522e2608f5aa90f4b2431c548383ca149431c547f90da0e44a0b547d83520ebc2df547385060fc2a37c28121e951b62c891eea83b134435c8abf06ca48f2409d41d0fde4f6c3f7882110254c3e35c84d1104256849da878706ca4c3c3eb54579e2e4962a28c2eb092951260ee94509f47127c7d184daa87301c40525425888e477aa0ec393024a1fbc41083a108ba477aa0bc8bd09b5501626980f5274549ae935887ca80731847758be6a7c733747758bfe8b7f075ca9641418b7e05029cac5e727294f7e0618e24a7bb131c13053dba4b2208479d53d1846e0ebc92b53cd8d2612ac9d482449de7045c77953c990424ed29dec90311720d529ddc0f9098e3c12928c94b03be494415753a9a512491a9bcc89b10e14c8695b958ca5d34d84008935ea5a31e743f952b7a47a02cc7ba52b180fe0aba957c6b924853eae3dd83ee9bcb06640d5802c991f323c6f286ad191e3eac130529b8d5a4c2a94bd23904b54a4e93484daa51f48e426d52638982117c48b89b4a4070fc4a5586129e1f117c81a4515a47209821aac68f0ed63c3a061d0831b86030c4108355093e03cc6378515103613344094c6f897e1304637435590420d544095201895a123c1e9832e902737cc223913e86ab0d5439a881310420eb43e692009727117c5c952019e760e4c6bb9307117a24dc4518e7b0a2e12b46b2849518960bac0d785e105160faa1aac77f10423cec1c9849f276a48046a584db117648dc44f8d4b072635dc6f98ccf088e03e412d920308060d52900d3b5075a13342178739240235a408f839f2111494603d8f44922b245403d93a2a44322ec91b93091ce114561c984db117648dc07986a10a29487e36e93fa9e833d6469c85e10eb23d02900c4ad075a13347afc49505d61e22061d0831b8620840618f591ebd46b62478485092603da5bbcbcf039a2dda7d7c48f090a0fb2779c11500592a660ca802c8fef09b493181fc8f372ea46f781c3191d1d561d8879a8bc737cc2228bd28bc32a7c54d86f88a2f3d6473189251a7114567388ef3199d030e7d791ad10421d9c268849f0fd6568407986750d421ad492c92571f520e947388e63199e030c2be80fb0b7608c4130887910fa20b441b87550b5d030e3f58a9d153239c47318df3199e39fc2be80fb0d1e16ec0e6823104c220d443c85150a2e238449b88b51e1a164c3fb85e30bc200f406187070db546b67d791ad10421b7437084d12b42205c33a86b524b21f5a8d6cfaf1042568433a84d124b20e4c173849f2b4203cc40b86730d423ea43b28a9f23ca1cf41be84db01ea22ec91b8261199d43d61d7802c9f5f20842ec878521ea0d848d68775064a1c347388e630b763eba8d6c5d9235a48043888e63229e45ec2c59168a4031e1c3a451ad953e1e143c384d11e7646b48f2c4ad24ae49f41d886f8a35b0a2c89f917305a2440a87ac7850f0e134487a87750e2a1c343a850f585ce12b4940833114ae09ec145925707622a7c37c50839e9e370a788c79d07e51f463e88f10a0f30dd47cf8378a0974be433e873b0f2a18a43eb4fb185da0df27d7d15f21ee0aec8864fad80a215e27cdc4df1f36095207bd27d01ee12527d5cde501f6323a7d4c4c1097a323a7d3c38b072233727d2c04f2361352e25f8d4a9f4722f449b88a29f4301ec9e44f9f80f64f627cdc04d01d93e6612a84df009a4d7a7cbd26909b93e561c889249f2735541c490631aaa3744ac8829d071244127c8c0fb20d5352e25e8d4a9f1f04d48194f8b89a24ada7c4c3b109293e1e83687dd20e93e16620884f1cad3e0637086dd0fad3df677283f29ef7125493e82eb0df13de608f8f789e9b12b47a64f79a0c635a67bc8d6901f631ba7bcc0f901fa32f27bbc91726153dd6136923d00f204727b9d23909a93dc625683cd28d93dbe028850e9edb008c0fe4f4f9e9e38927b4c5d922d13d960388f449ec715e4a24856e9ec301d41554f4f904210e47a78f5909ba22f449b886d093e) (q (ReplayFast.packedGroup 6 0x32c68f4ef780260282778c0b929312f560448bd49d735834022801b01d1384e0b281250a2e0e647094e778ca239da630c69f046655ccb16875901e5225e064936481870494061889718c21ae426992b7252935e63e394f09ad317bc33e4c6182ca0494620839f1ef12e4e24d84da912f208444b435185360d420a0c90326fe050244ec93529f1225e0928165073e225c0618e9b2ae631042578233252a041471285172b36446c1eb93f30bc5225e0b28c41024a389428b839f112e22745ea489782ca31047128125073e225c07993b50e6a280437786df1e81227622f91de912f04947bc489587d61c741f746db8ef644921a7c3ad1de10c3625494f8828303343b5830c818705940928d79018612c40a08165024a08bc1a786db073e3c3c25380c905c6225c9a883a5172620243b3830f113a226c41c95b30cbe4c3c25f889497270b8c06484a70db608bc092867f10e603bc75c930e8db70e2c1c28d06869f05940928d550a2e3e9c1cf8b932235030e0618c4a854306a4a3940c3828205940618d3b189a38947d38d7705c6225c44f92370a2e2f5425f81251ad20d3c14d82a10d72134c63042a199a23bdc12d84cd0541030e3498e251aee21cc7128d770a2e35a406142a1837e587a14fc2a1053e1b6a9a1c07903ed225e253886b112e09049a18308a6a3129c1f683ef050605ec7c88240a68705eca39530f874a0eb445884c31ba105060b28125028235e661285171f4e2da422f94d08283059409281410f6e0e7c78796351c4a0e4c88d8b93261e35e2787c12502ca0e7c6838517072657bc5c34d7988be2f2a694d24f09b5050609296350f3a35e46b480c30192050426986b91f262f547138c61a56e3c3a0a0d635024a35e40b28d69018603243ce81411f262f5422f8e26828340d4832936100224dd2061c165077204946838b871a7612fc0618d130116050426986b92c323dd400980a308be3f120a0cb871a26022c7d38c6125aa05046944d6981ea517c6b452cba49e491a8cdc58b1d6d46160c29562a24f1adc0f982709f274ea47754f91a6f20c226bcc79d02ca35e27c2c2d1238d35e66bc8bff27524f8a626cd3b0192313275fcfe91fb20b447f74939ac3e24e42184e998cd2183a66ed6011f8a441c163913498830e241c78cdc977f3afc8964bb58e5a4b2a494c5bb0edb03f409f46278bde18d2224d26909b105969ed8125089205943b686270ece0e8401892592c6a11aa3b6c4ad2b360f8cb1c462782ca0dfc224843927b612b43b682e72c6a11ac92c866f10120f8c3db83e11dce0cdc49484dd117a21b409293510c4e0114b0d8b6892532ed47c98c24910b17647c84881898a3a623b6d5ff02c91c1634694568c4f12745df868d1f090596313963508921c143b3803102c91c261c98e248e0b189c173963508924f6c8cf84c908d5189e9ed87050ee658a478b9635089212b417a83b9024a1db4894846b075a133424a961d063e43bc1f990330e1200ec1438881125222141fb861d286e106c9dc911f2256430489187230c4e1e343e44885a1de441499382b927863f0c21b804721b91db69ed87052c521fe4896470588924f6c25687050d3e566c1f188088e0b58a4b1a844908724f6c25691850e0a202433f869b09ba22f44368bbf188219445b44705ac52112489293db0fde12b417a83b9024a0f8c3d787b507c2426c877803f0e0a0a1c4428919224a43bc382833105d60ccc17a876d0ea64d648938019008a4d0c7e182b922094616b1a844927b612b40928bb5184a02247e191851012382c34d80cb1c3640cc0c2960d008a589c84d518587c61edc84d8f93830a386a709cd551c263e4a7edcfdb233654ac7ff4fdb9fb60b1c169918488931124b18963527b658ac7128f1924b20dfc268925729b612b4acd83d72c712efe24e8f85048a213c0c28bbeac731a7c94a8329101158c6aff8448aa2b1a3424e9457830a091274bc2bb220d112609295152c6258d474b844924b2515c78c82d51d21112609295152c6258d474b84490bc60e4c88d4449976a11246e84e9785ce3a5cb1bc07100ea0dcab1ac5171c4958ce2ec9120ac631344a8a482f83c620baa8ad6292a2a3892b17c48f07aa0cc2b16d3b501e61ae439a950cac5711742308bb4ac530e4c1c48d54a33f12b47a683310cde0f844045005a00a473415c919eac3b12b41e6961c9fb73f6c15d8fe6abd312b414495e8abef12b414495f6ac4f00740da4ba9889611845d45625895a1ed43b988028487032c1214e9990d648dc74c56238956213ab10c2d505b20afc8e74e1381fa384a415c4ab24a90b96172882aa7b74f6c7124e999eb6384a74bc4ad2c1a58821cac3951d423a5c16b8e98ac4327bc050561f875a10b27b2c0731ec93c462558f10ac3b0c7424a561b81123a42b0cc26d00f248f2b0bc4ad0356039c127561581425834023824eac2744147e19611857243bab07d10520c60d34893560d808a0282b05c7bb07d9582603981f698574cd46154ff5891e0cba7f2cfe51fe9581e386870f1ef9247e48f8e90ac0b1cf403d82ae889302242248fc4902f1d2499a872f102d558e255925510ea558ab01d603059e0b0c87656039f820adc7df5601ac020b141618fccac03443c16d8fc0a87b01c4a1e55ff824a0e82afec2d121d957ee03981fcabf311345da55f7808a) (ReplayFast.packedGroup 6 0x582ab52c64d198d34a624f8d292ae92b4656883932d492b46568838715ad5a961c48c66ac171bdc372960aad47228c24f926cad431a9c260969f8d7e4af4130569d98aa0e3c56b4fab8caa3eaab4dc91704c1321e2258c86ad33111c6294dfd8ca619346fe56978d0a1a0c3408e5aa44b19346574fab8c9a2eca44ac3ef0f1e22547d54ae5a44a0e3457256958936127c57c4f6d80363db2ad6c76b095256b21c0c38907022baab49c69d1d4d5a4600e801103750d1e2638231068d098e35581cd04c55a3e747926917255a3634d93051009366e3d38d9aacf31e744024347a46e22ac458825b068e1012384c08d2cf21c247128ccf1b8639c424c844f09823dcc7ad442388464b62b45c6491cfd5436ac2849496ef08cca86479b96ee1e6aa86c69f2a19578e26295e2ad131c743de52df8f7a1b7496f4ec38d3a3b0a987d67709292dde9878b76acf31c24b3c912cad0f1a743074c6189a608cc25b927d18c159e60929678ad0b039c0cf824eacef1094b3b5375897a4dd277bc0711dee046ab41d0331f86049c8314bd580262f52b40c21d04d959fe0098011023559f65fa95faacf7012405053fb8e5a4feab3cd53d074159de0b996758f2e0edab39c3a71d531314754565bab36064cb2d95c2ace3093c3d4817b2a4159be24f843b2a12493c996566d80e208a2a4cc1c1293159ae0df93689adf1a7425980e71add59a635b93a4accf0a1469c50ad830a42b2b32c2cf0285598e14290eeacc3114c6e1565f89320f22b2ec1bf11fd596eaeb8ef2acb30ca41cf5657893e1fd27fdcfff0a823fea19ec33d0809578e43d88af074e10fcaf156558026008c0dc5653ab36575c0dc43bf913220b41df830aa6c33a0c9b08d38aca311447cb8ebcac9f39c426095df922e3d6a203c3a7097a4a1caef8406aa3f547c7ad564d896a1252a2bc4a328ad4a0e94188bd08a613729bac43b26e9592e19787590e321dd26cdc4a31b364d42b24c65b0489591e012801f023159163b887730fa158b6269823524fa58b440356438046007408e562d8ee258b2b20c6df0f7953be26194ee9e7f128c0c18f3f1d7958fe3e993a4ac7b468445e563b8f3217bc1db56359102200ab18c3a7078d58a62649290ac4f158c051561ba06a44cc09b911aabc30e9c21d95e0ac031ea434581872a4157fe1c59533893a54ca74bc3a708763a5aafcd35125125422afac45108923af2af7c57d0b7616ba6cdc18b1b3557ae0db8185213956d602280eaaadb0ecc218554f8d26349aaa0d53d22590bfe17f88b0aa7b03cc1b2945eaa571a4478654f1899a55b2a6dc7a707914ea63ce93a8a9a3114c26a51278996449aa4cc4c5115648dc202825b28e70a6c07a8372a8af4a0c45e940388a613621e0c4ab07813bc61b58ef088ff03cc9da922b14010bde17b847ea7c70a941b953df876612529edc713052d4ea614183c6a6ff1c3c30953798e1e1d2437487bca4ab21d44a092709a4f349c9384b9f88ae11845cf43c190da24dc92a83c1248d4dd647f95df09a94d46251868d0316091294cc6930316553a943c4bd09b14686255869310da24dc8d05261808e06ca776c4c51dd9468642892870fe9420e43682449e9f015c8d04f3f90de22a41e24ea9839a1aac204953d04bd3a5e26a9261078d386e38787bc887b10f46c3844f1ba110f621e84431b29366e94c83c89a4f24fc41c8ebc97eb005400e80a091030cd41988165809e4eb2061c025002e03aa046c12502ca030c04684b111020eb42648bf504661a7c24a82ed1b35341e74b913497eb04940b283a326a22fd2626c04f009a0faa617c12f1f852206b1a816526a20494235888097971e1479f4bb9917257d40764b8789360c3a5b4c011036922e600d801101d9178e25887b70d3620222e2c04521010236061808d02ca517c9a88abf06ca56d22cbc41f1e8d145e626804907d5023674181250a2e165c2318f4f0119165eb1a816526a204941d1962b2235145e6f981250b2e3d3c2e28ea50a2e178a046c16526a20ee409283a3011a57aa2f1c5e30cae194471e45e39796193c5dc45179d4a165c0b283b9024a145cac68d071c36382c06087a31d5224f442b9541210638022e2c5970bc610e40b283b9024a420c45c85c51936500c7d492691a4d17162e284c51a4e22f44368eeb16d2195c61748b9970e195c68945e38a2e171464d45979be6165c41085e3227d22065d483a32235178e2f195f88b8b220461245978772049428b93df193638040b285171a0e22046128ea52b1a386c70580c10ed6171427985971172240a440cdd102ca220468353658dd21d22440c8811dd54d863b58e628fe30bf43f853598e261c3c1f853519eb20e3c683530f838a07046644fa78dde1b9c3eb4f798e7a1f5a78bc27f04fa0dd275cd37f0fe1384e35a881c989b0fac44a829483df07bc0f4802c98830e6403f8372912f13147ad439986f20dcc082c73927b1030e0b281250186310470983ad07323c5c62684b1112e1a7cacd929507c6202408293f2912f059462081250732225c0b2812501dd31360b280c318820494709839908c60ee40468fc30152420c62684af2c2a3d947bc4c4d824a3ae462690329c27030c709846a9e830e7cada4f0f9f9a3f0415d8fbe9a3f134c95b4bd580220472046c12517aa420c0464bf581de225e819889717ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2972530c0cb29d5271e528976f2ef612ac34984e914f21a9435f890910da24dc415924729f205ec3ce8613151125ceb5b897292e31afc35084eb09de1afc32186550d4e29844b896b7138d5dbebbe976f09d21b043618f1f24bd5dfe0bd882aaefb13a48a1577b8de21bac37186f50bc1294652897798b6a5dde27484eb0ade1bac3718748abb7163c8a34a818c862a02783c4ab10da24dcaed885094d329e42dc8a68949b21b449b8f071055292e52585b914991806436893710561804923573989d213bc34a97390c1e5dd63ce817b27995ce627484ef2e715dce358925eaee317ec2fe93ccaedf13a48a744fd8c0213f27d6c0451f5924b620a892c97df1b745f7576d80ea4f8274cc5e71d325462bb5c21d2bf5543e3db950e8243012c09057578e065d5a863d76b218e188c8ad576b8c42187c86950a9aed6427c2fd90a8aed717fc2fe914aaed31f748b357678c1e54ec30857658b8616f47285763a2461fa488d5761aec2457c2a09150aec3154c29d9152a95352a489182d1223552a616682c9226924ae29994a923351d4e3a9892aaebf15ac38893229c931d14724575d808613ea936c4ab24da277211fc073047d5d6e03485a30256040aa31c0690b46518ababc03d2ead5d660ab80a8911f223c15153c791aa146a6c5c6ff0aa24f1a6bfcd7f1b9211046c557578b2213e24efc58b0e06277c2e856c980ea5b22baad2fd0cf95d4e38d9732aea32d6c3b58b40ae9f1c4c19282928edf1d4c183876eae9b2bdc1c68b2cae973c3c16982c721d92bfe0238afe868f130424c83a709aa0d1c45d574989821a9c980574781f61704b505745888e4a1a0b2c3e102c93d7e25692571ebd185e03980470c2d5d0e1918fa4910f1cac4435741a5920dcab9fd0f1220e0ae47e2573d80860a1ab9dd2932451599eb338dc2ae731a5430657378cee19b430656cf9a5e1dac72c4a05ad9e2812b9ac075055d2da600e8b68ae671a5491d4f3d895a123c79e5429abca50a43ba550f875a118ca875731899e1ae4a2f826d03ae3bcab97c43b09ad5cb63988526ae571a1c56557298932500aa82c1012a095c9e2518244ae4b01ec97a5639896a58e2121c6910485569634e95a49a1712746854263898a098a2e2c1510b8916fe0cb85be9d171a5474555d989465762ad4c49300621d9c2438334ab3312a4acc4f178d1256a2465cf1711953a4e2508e92aa4712cca9150db80da436a368c0790da124be270892e9d1b129c74651c5893a4712b91c4a90fe55c8625382469a17129c685571f85125b42b8ec01b002203c2b8dc64d17c947162248246a37f06548df4ffd9ffa0ae48e249a193421e8c4d757198e36143a944d28912055ba626089b49acb21b442880c1095a0cd42478d64a46b3594428848f24694cae260932aa7bb03e49ee56cf8036004407456c7ad8e1afab41c6a710d621b491b890904c204c435f502bad065b3c7da8133205530be96386328ecb30bcb748fb5027241aa178c2f10ec95c5e7be8508ae2b19dc3368610ae2712c44045711891212041f6570f80460054076534f87624d3ab86c59120755c2e0b881b49fdb0ad41658fecae131a7c4045707891e0eb483c4d0b8956342a7a1c4af1e854c7e2f5931eae0b3f0c89182c722090d3e11a834e9fff379426f4fef9fde3ffab72c49d048d5a76b4e83932dc95c0e3428681151946fe2f791beae03194c4cc56ff8d061a0459f56fda44e321c26e56fb83ce587ab7cd2e10a0e20a438d83f09c3f1a143408e1eac5f48e45c94c378d0e1a0c3408c369efb015c7be5621895a58baae6c6830d022972744c4a71d11403625895cd10113e3eb5d8f8e9fdf58847f782c105ae3fa27f7d6211fde0af480656f7ad9a27a29aed6f7159d209639e935d10495bde55d8e8f15b55bd60658bd890771a9c41d825cade7194c6ff56f18ca6391ab77cc5f199a1dac658531f875e4c7ab76c719296d46fe1d791beadd750dcb6e846aad630f7cb5856e9985e04b40988fcaadcf06a411156e5959e0e34b4e4d079a0e43c2b71c01300220462a13cf4709a6509c1364f7b895a3deab70c8bd126e55d2b6fc6850d0e1a04622546da8da47da54cc04d15315b76266881cadb70e1c7ed54fd895a53f2b6cc7170a0d3dbe38b8f6eadaf122424083f2adab011c54c80a6ada710e426c4c8788ba321ab68c1a500b15b3e09681291f655b3624e849b093e2fe25e4c65517915b2e03b96c980920292b63d2bd04bd30be8318c2f22415b1606680c917c15b0e26085149793190c3268bc8ad830124a1c4f4b87b23d2a9f9c3ad27e546967c092a4a31b088c1ef82289d7f4634b6091a505760b4c75f56c1a31a0b6c1628ebea34b3f741639186a31b46348d282b7059e3afa8d2d1cf057240328c6d1a5231a0b0c7ef56bf8e361eea7bec4ad00a201547be56bd897e34a2b5dd1c7207604cc7e551c7826e04e47d94f8fa2423e3c7e14fff9ffe47048e382db1fcd3ffeb5d8fff058a3fdab5dc2c70586476ab5cc6430c9a3862b5bc1e10c695ad603c807b2c3d5ace15b90ee95cb1a143418cb687032b941c056b1a5c20f8430956afa46e4c2ab56c4af046643d693e90f509295aae03b8160ad530d141a0911299af493c26e4b358c9a194c59a4afb8d4e23d21c0c38119ae0e3c57d4ae587262b92b53c6e90dba1eeab05c27b0502) (q (ReplayFast.packedGroup 6 0x1fca402c81f09622012bcbc6b10d2e2064b80881aaa0b54149845795893a117c224c4490e095e1e2e986caaef3106c7b0432b863a0cac24a5777813a025c01657658166013400c575da47a5cc62408254ae0b0e447cb95b2ae071a5c35984b709be52fcaeb931104da02cc00c57018e6a201c3ac81bcadab11b488d56b5830611447cb8240ad5b1c2c2fe975cad1b1d6439b86f8ad0f459c83a812f1fa9003e415800f10a15a0e24f94f9249e2a32b2dc6af28a5591639c8361125a0ab2aead3f30fad565e0288f6f0a1e1c6c404555d8eb648fe05b85808033006491f553180325cc27ffc0191ffd3dee00c8f7aa01b0064806546f803251ba87ac01921e9542e00c96aca8c30064b464a9980322a62a26c0192da9379600c8de4a8930064b2241ef803207baa0bc01928914f8e00c965a979700645e54ef380323bca8f2c01923c903de00c80f6a35b00648d647d180321f42465c01911953a1600c8e8499b3006466c53a18032575295cc01925714aee00c92baa6970064aae5305803254c276cc0191db11b4600c86d086df00641b7463b803218ea92fc019269548b600c9304837b00640de46f980321be2016c019005946ae2a5919a9f834b5c37385809e6314f4a3094629d970534a1c4aff80ee513254fc05323552a5e024829695032a047e485351f8d2a062a78543228129a602585089487536431a4a259b8e33c43b58dae93a7011c039816d03fa4e6c0dc49cf8e6657c24e3d5972a1636924e0c5c124592696260849d0d0e091c4369683282d266e2289790931f006426482e7075a49649e882392b52313401696b527c5262e247848507d525c60578eca9247006407093a08dc7006457f802d01b606ca300c0190e323a12277c015124513aebb28e2e89d3170c2dc8e36882308ac2088222820f5c140838fcd057e443a083c2d905823f02010c44f071a137200cc019153e25c40108a4309d613a427786010c8619344e989cf020e1ad476189c10c6a263c223869b1e62497c10d8f188c03006454f897113362a0430089a503465a1a300c019153e266c54086a714861a1c30086e302f648a4436890914d11b8e00c8a9f0dc63cc44c549a580322a7c32189a49337006454f86a712e2290c27584ef020e1ad431a81bf244e48dc45d8907152e271cbbb85b513361afa4e3c9c700322a7c5218a2529d65c0254bc6b500322a7c4b884e91d862a5cb818a6994d21afab86c45d2b9b0e4c26e499b80322a7c4b884e909de5734ad2899aad530e445c955c388a65e1aa75c49d2e8900860108970a9cb044cae151d985ce0e5c1bc51d38932114426c51cf899e53928c3c6b1102941ee35a863292e300644b84f8581ea3e121a6d11722fa0d3483a4f85ad52583a525cfe505720b4c8ec46f5a0f61bd416482cd056a473a37aca4b056e3e12371c6e30dea13a4a754a818c9a2a024edc7490ea100860108f470d72276a4b8c971153d408e2d190709ffb408c15c91d29fdb43dc7f68ffc9a37461c8cb82bf1fb9292e8e082bb23b5009e089802692fb16342c5903e8e8f12fc26d46eba2865c348b045d5894e0c14123402ba4d60982010c019153e271c01097791495008600c86eb0e8e175437180210e92346a010c0190bb22a7c275802b004213bcbca814d12fa517c35a86330c6a1f4c0fb47478dd61b8cbbb874722be45a43ee880b22cd5e562ec809f0ba95e4e089945eaf235ba4bc7d23913d15e36343849d2e915e2e342849f2e915e2622d8d06af0f167426c41078d6a13ac2778106af0b1a94bb7c5b90d7d041e0f3810693b7490cbb7498f931e18044ed499b8d0e1a0c4cd497d8caa190c4be5783850a0e348cb578189e6427a784c4530f4a127c47d9521128211dc784577d87c6183abbdd24f13d15a1e27484ef2d0d5dce25b8256aee3134494847898f123d1abb7c6eb0dea1f5cb9fc4d32b7d5ce63d19552ad8f0e9c22087c71d5146768ce9191057e3f8ab5bc4d31ee9554e24f9552a4cf12949339508ac071adcb5b54eb8c263cc43de5289813e08aa798c4e909de2a9634d860e952f08cc34f925e951b127cad84a89abde4a9c4354a47ac065cfa518c909126e54224d7c1bf244d262e523898b0c9a2a324c5c4eb09d21954321898b152e3b0c0d48e9903c2079c4d781bf13b628c424e922724725d1253cc11d28bd29ce33a86c88033551c00c8aa494bb1abc31a49c98d6a18d24e3ca5d0a82272427489c7228929764e484eb09d245024e4c5351391293626795be935719a426f49a18a8615642a7920693331ad433e46f18a6a150480a44ed8a9a406a196c6a7098a5b1a013c4cf247900663f78601065a00644d586992ee5006637886e3003213a401382331e3e266427685d301d6266c3ba8eb10b223cc2276c2330cea1b8c37a87bf13421eec79b432d89d613a41968a4d09da13ac4e3976089db13b427786c114a31b0c33e4a4d949a13ac29a915c949b5dbc27584e90a764502300c60109d613a44e38a4d228215048a24a4d8c0214d430089c9938e13ac2a69152938f14c437586e30e8d26162a38535203125ce9448e8e8c0325cc3008a8892e75dc44e34601ae725dec30089c712e62424436893710a216444ee497394a21a4c35f86a10d4e1a8c35284eb09de2724539865512e525c632a89848c0329443498971138e13a44848601149a) (ReplayFast.packedGroup 6 0x5f54b0f8a2cad671174b5984c1097a2754a818a2cad671274b5192cb150a1e74bea81a92831400e4c089a71542400c50b954f2d6612b450e56b3934e400c22f97e107465acc37686e504fa005c00f827b0e9202847ed57e189a61bb437b94e92fd64ebcbf087d7083e0e6c88d4f318b463cc2801d00308be2602801c49d13022a44bc889d492b7400c4ad93cca8330a0413d941894e719bc53957a98f3a22f4bd483f0aeeb0a0413d83ed2eea0faabf8c17b21055fbe4ff8a6b9d1229aab05c28104f6582abf6c4ad066d5fae37986ed29d21e22968c93725a1587e13e828104f6118cb0f84812c170fac0d4960aafd31a14bbdc49f08a65dec47d57d18d621efabe7ca2d088a2602b00d7d1207e5f3c81783032065493e92784772c015f9e1d39600afcb1a14aba52cba596136250bc235142d112624e84489663132c13e828103e62cc2bf1c6a70d0e13648e288bb1186030491b88e504c21afc07a85b502b926f626084bd13795d2e4158d0d82f65cca4d6c81f1d3526761c88f97133a34344ca89ad097a5a8a4cec99d1dd62a2a50bc4d324f9264e26994a292b7264c4ad89749327264cba58a16aee71a7cbb956b3947e5acc4aa57e1941a27e41c18a3eafbf1a9c9ee5751aea227e2beec5d30f7d5f362b48612aea32a843b58a64a3971bb43728748a33b5f34801c7a52ea125968ce896523960ae480157db9a363fdc15c91c0afb31bb4372827d04f65f5e3a49326afab28743d28aa092cb0b2c15a8ff292b725940c5895aae97060c4ce4b87927a250444d88c5170e11e426b4f0fae963c3c88782b921f15ace1c889f8a5d71bb400f92eaa49f542492791d2932706140c38992abeb128cafa54a3846612dc93e4a79803e009453c406b93f201ac092838f0746528cb5957d38f4a0e8c894406b824a0fdc1c783a300d55b0eb6184dcafa35f3c87d830122495f3e183830521dd5f3651087a715155d463d18a16a20b04941d1406b84fa441413d90ef04fa4c9c00b801f05723f0c86e80a50142425c82890c10a62087c88f911d00d6188484d870b125d5ace13e827b21e2441c15a911aa94709f413d96b3220949963db9264a1c71cc4a154b39967242d62e485bd169542562e08d2aa0175d4457b4fbd8d0a313a7dcc6bb29462f02742ce851f7a438c10890949d0b3a147dc820b21693a16103820520150de61bc8e8506e55f2ebe08398af93170465f57c795ba16e456d498593422614808c6f120215f165ab97c38b722d2ab46c6f92d1a1cb42b757c180360044075524b839a11043e384c52495245e48b825eaf6b006c00897b4af7f06a4b9957bd875a118c1f757af8d22032c8e25665897e0e0cb47528f89820e2c94793dc9513133c98843c79512213a06cc0d92cca2eacac68d892b5637b494a8df72a1224fc47283c71be61a146f386a50d7e16e46ef57ab89823242b32c3c72f5d55867ad85c12ac1249634185c72e910526267811304d1036606c8c9102923534bc996652f5603646488ddf163e374c67d89251bee1a7c25b8f9928bd5996bd58de701820f1c6f98dd301ca2c7c6ef85d90b821a0c89089c10646242c48890f710ae2314b3295ccaf57374cbd58393163d5eae06c8c9102925e4c6a652ed82da137a0a4cdd302920e2c1c18b1f01ca33ea0a4cddf25da2c7c06c8c91078e37cca2f8de70292051c2dc9120a5db377c6e984bf01b2324406083c71be628b42e386b909a6517c13680f52eca04fcacd88571bee230497656b78d725adabd3c68309823ffe3b58f0c81b3374c7ff869f1bee377cbd38b1f01ca33ec3b580d91bcd3ffe7ff8ddf1ba633ec26097ab12222314bdbc38d17255eae1e38df30d061a9cbd54fff878e37cc6ef86831d4e3ffc58f57a7878e37cc3418fff9ba65d1c6f34583899e5e6a1e3c3c71be21ac42c18b1f0c922eacbd38dde878f1a64aa38df70d6228b41e38c9109a6517cadf826d2c322eac7ff8ded0bce3b5c95d93a110264ffa1e3d5471bee160c58f8dd32f6e2eacacf8d89078e33ec1c889251bbd5ede2c18b1f2a8e37dc7ff97bd2f6e37b2bdecdd30982474c45d92371eb6379abddc1bf04b55ee691c9308af6f3a946c44fff9ba6228c4a088c5093e160c58f8699145a117cb5189e909ba3c4c25d847719220e446a693112c021acc67d88fd022a36242598ffeaf470e0c99645838b062eac34c936b0ba6195c6eb4583aa4a33ec34c97a31bda094cad581a3096e03046ef8df71bce1a3c481876b0afa24f447185990b3616d42788582af47567c6c497a32b4d5ed63599417021e09aabd9c70f25495ec60858018af5f19546f9554b8f9e1f2c37c4f0d893e552c26d43c7878e1a3c6ef43c788a61e94259849f11f624ec49e89411152238c4628ddf09ba13641bf8477097e0f1c6a6828305ce0cc41978de70ece03040728f0d163d51fe24e80c928fe5c8206cc67f0d321a7c6f98df71bbe16e4352849f01b118061738600af5b0b9c8ec83970c030dcc93d8601065d5eae35f85b91bcd5ea60bd886d10553abe3088eaf0c195e9e34c86c91bce5e9c67d93bd103e37dabd3d59f1b124afcbd18decaf4b1acc47e57a3903e37dc6e9950908a6250446297a11922134cadf863f1be15e8624f89e8af3f48dc913579d89321a4cafa579b8d664c4400c826caf33117c24f9790a4b721b449b882b24b6))) (q (ReplayFast.packedGroup 6 0x48dc436922704120912203c499080d288624c8a2093372b0ca9144eb8932266a274c4e909d52cc611a95ec89fb010427e46f18a861bc2548c1e72c7d08fe023823e9517528cb814a7b8d2a53ea53cc4b12a1d29ae29e946294b31c2cb9e4a3d893a213a51ac48b235928be06c8c169457158ca2343bf89420efa14fc275053d1fdeb0c87f6944f1facacc43f988e20fe2203c43b080d288625e8e9694373db45dc4a11adb25c5a507c4892e0d282624c937493ff1264af049f1889a35e24f5c4a91dbd278e35c942693c312d4b1649d98d6a552c40c49cb89825aa24e1c821261926f69d797b128bd26de95b95aa936317ac3074997876607649b44995903e5e5a4c9c68f2cad26368b191490b1645d23b6c5d326a90d0e7c2960f20e20d0c83043ff81820fee34891c48503346c15a82cb1fd1030e4aa8a3f13960a04a5180c3071604662688a0c81870a0494a80c129460fec24d80c313260a02061c281252a0304a5184bb2a8e049453a85c12ac2030c4d881192c650fee25d84db1176230491b885709a629d425d876d1eb613444db4281934e09fc4c689bd099e0a0411a8495096a01ac0928017004a03a424b89cb07fe09f43438997132a40c4123886d117a242426e84db13820fec51349958d0e03244ca89eb212a12f43529300937b269c51f89cb137a26944ea49bd947e272c1ff80cb1386145624e84c10d4e5e3426d812b0a29263651f8a0d097e272c4de954707fe28344ec898d2a66270a4ecc1252c8e09fc14086a701f24a3c767906320ee125c24a8119073d272eaa386ed0dee1b9437985e0937b049453c40c3a52a049437986e501862efc3bc49b9893a5cea3b6c5c10ed9030eab980c2933b284426e4997932e278cadd8a34932b265406489e09323128c42743e387c611a24aec45d1d1125462648436901f1274b5a43ff86fe5f6208cc95d101e0dfc13e801f004a2084268880d099a04644ea83ff147a28245158951069a03e4223808d1da2418450d8403068d0ffe4aa899107fe28fa4c8c5c114e90ffebc683ff13224a54060899c87ff5e34353827d069a03e44c396c320c203041ff9295132926764aa8a0d130f5f7c07c926a92eb03e4b61495d8dda1204372827d04fe09ec4ae833702a21d24787495d89a60e5c25d837f085e269c51f849d09b622ec91b8a0d13aa4c2453a495b843a18da4acc49d0d220912217c6f30dca545c3ba43db8956110c26c402993722a444d383db12b200a413e828112b65dd4217827b145a127425e92872f524b2a4add7cf04fa0a04bba842f890210ba014c95913722a444d386e5002e00a437b89f092b30f6c4dc8a91134e0a0413d898714b2117c4ad895907d605ec24e827d0502136445d88bd246e21b4122865b14f6285c4ec930b2612245c517966b141d25664d38a9113720f6c4c3845f12b612b44ac89fe885f1f4c217495b930e1b9400b80290dee1ef40d98a212e66060c8ce90b692b326e44c3845f1522296453589a687b710e44dc8a91134e1b9400b80290dee0f6c3de81b32e66256c4ce898687b7269c54889b9087212744ac83db130e257426089e92d464b2c45e89750f3a582a1edca9107b61f1435789bd0d2a179cb2d87bf25d65df4a7d49bd887226e454889a70dca005c01486f7050209ec0da87bb07e6272c4ceca5908922a2a4acc3db0f8a5fac4d38a91137210e411a86ed0dca09fc37b828109a6285c59883cf1ef60f744e589ff2e6626744ac43db937a26e454889a70dca005c01486f713e2269c54889b9137a343425d83db13963ce493e4d0d88721274140827b09b24b2c45e879d10da20ac0bd973312b6272c1f949bd87b610e44dc8a91134e1b9400b80290dee261c52c8449137a2a2c3de81b32e65296626084bd13b22cc451749bd930e10e4357849d09b2112445e8a8b10da179c31b81bf137a07cc4ec89170cb6296412289db8f3a34324dec6af0872261c2248a8b0bce18dc34a827f003e00a40fb8235142e134c33e83cf07ba5c521edc43913722a444d3849d002e00a44ed8987200605ec0d983db0fa6285c51789bd13b20704a758917117a196c84150038872261c8018a8b0dca1bdcb9987bd07ba261c24e87d3142e28bc4de89d90382245c3568a7aa007112425e87d3145d276e4dc8a91134e1b9400b80290dee276c4f8c7bd03665ccc4ad49db88721274140827b0fa6272c50b89bd09b24b2c45e879d10da5dfc1f949cb87b60f74b998981230a2a124dcca91134e276c21c89b908c6272c4f897bf0f3a296624e92cb154127c654889db134e26e423189cb0872127437286f70f76400c545869309b222f4436824502f650644f8897314b1400e37286f70f762a444ed89a71372118c4e58439093a1a3426c88bd10da09140bd94192fde269c54889db137210e423196a3139712ecadf89bc937310e437286f70f7a400c8ce849d13722a2c96584bb098256fc4e549b9893a26e451093511b3621b423b92729373127496595f909761304adf89b8a0071abc34a94fb2e66086ca8c92eb0f7d276e80186e50dee1ef437689da9423114c2238a10ac1721b4ba5500384fa2a44b0584812df656fc4de89a70dda1b9413d8aa120060dfcbeb50038d26127426d97a91a512a468018aa1134e5acc22e8693093a2a444fc970512aa5f844ea84c10d56245c96581bf039a) (q (ReplayFast.packedGroup 6 0x440402193b721a609947ea8075008e5db410f85310aca02848ad806d020641d42d1851b11ae4a8c9d3886282070494000914d1e0205148be90430b42040a132c03529124404161907527ca0992161d16701d20996165912a81d304bc000914d0a960d848be85a70072162c426919a806b00d47ea913d01d2456c042861c81d300d47ea913d0e661444074972525ea4ac4156907521a656f410582290c722e445ba8101178503a601a8fd5015b44f4042cf39059e0b54880912b00a646c49ed835d07a6495a01ac27d00ea011c97a833b006a185c0b6823f0a6215b42b2802d024a04348b3915b015a41d403485a32802146a01ac07525ea1cccaf884c91e7246d4880913d21a64e4421880350a6215b42b2916722b601b4042907527ca0b248954085800245342d1851b11ae4a8c8cd8039a78245e201ac04704fa01d439995f1076600b497a8f39236a4404000914d210204341da80390a2214d431c8d9f050a3442000c0351faa09948b8800127ea445a000c00104ca45c401a8fd50ad602148ad829b00de1cac30b90d3218e03a489583e52ebe41d43a9917d069a5d642d4821f0a4244f446e83fd111d03a6000826522e20ad48809489057a44f2042c0351faa18f42af80e922e100d6000826522e200d48809489227a3ce402a808521a651e413ac2c3222d0216000826522e200d48809489227a085c0438f39037e08a41619117153e01ec04282d5225509ce3f3917e806b1ff41329171059e44f401a93b721a60834165912b27ca14fc3f242658002182c13a418d85b249bc89540e980021f7c13a403f85a63f52000c00122e23b440009171007e3f54169910100ae298c13a403f800245c4855804b10664404380883d11aa456c39187e9227a099446b88db10b6220c433850d007e434c10e942f108d00fe01f827302ce01b41048621283e436c1fb80ad08d6119c04f83b9050e063417a80c5047603a4821450d9066440441e88d522b600048b887e9227a099446d886711ae216c3f1917f0e3642ac01f804b2372143486990c70c7217cc0b3806d0412507c6ff81910576101a132c00122e21c8c025826522563bf486991b921ba15a40a5916714d641d246ac83311aa440246cd2c9222d235600091710abe4b24423c2bb222d20f60258265225600048b885310a82154c8ad916700ee055c0524833800245c4768874d815609d21bbced122e109d63f1917e84cb00048b882652202015c3f187e922fe298c89e426580020b348b84039a592456a019c2d922e1000601c912b0002456c31e8fd5290a249a000c039225600048b385670b9a4b847ea82cb22010006132907500d200e48958711215604c42d180010e5a1d342888f390a6215ac7ea8033057e084c88b8091107a4ca428d90c700fe4edca46913d05924402000c0392256099483a8131215645f413a85310ad62d1c7ea800104264fda13ac265007216d489590750262168c8c99075225645f41a2911706ee0ad457e910102c215ac970403984ca41d438890ab10663f5431e804b0ad64c8c8ad917d09c601a439385a90ea6523c8c581572086445c0528039015e09d403990d3218e059c86b4753a0ea18f48ad87110ad64c8c8be91670a76504c46c89210ea6410c095897123260d323a9d17d20ea51042e29179069a1d4a419c265215600cc10988330fcb41d438887e5291e159c99193d7208645f48ad8543289d1f9683a808722ce5a1c2aa87e500ba024441e932928ba4fdc88b93b322f920ce85582130066099483a805d010e20cc869808100fe456c88b8543108e459cb4393d528b9211e388948f0ace4c8c821944f22f920ce85582130066099404381bf04460214880853f0ffb0ae488b453fa0ea0174043873301064e4c8ad90c722ce5a1c2a185a3278e0242042c011010e41d4ba19043024e51c40428639218e1ccc55b939302b509968558265002201e4038807d00f6434c7ea915b222e081401987fd22020afc89591b127b63b3c2a1836311aa221a132cf3910664404972915b291a445c02b90ab0b9a3f5401982130a8629648958b832e8646c49ed917920860bd4190831506c620fc41e88472652221c8638eb522ce04d429f858f22fa035c1b280ad0246099487a4eb58ace1d3a1b1c0611e720b0c048913d024a0d8a52cc833220217347ea8f39291a249e15f911690c722448bf48338ffa445c9f2912b232615ac1658fd48ffb0ad489583e505723f523f2d2e522b50f96038814b20a10f7602580770abe02920e7c1cf0fc645fc75a94d707ca0f5489e851705b63f520e7c3e9299245fc1ef87e5227904268a686ff09c214c479c87e90fc6460c89e917f0156440413980430576445c599917d1dbe41d4493856325425034766916721a60fdc3fe83dd0212169c032877d0406087c2f990ab0a3a24bc0b388c9119a234c321883310c623cc0e785ce924f1d0476f9075166645f48a6853122b615bca09815711ae0e8c951888305ea231c52c90ab0772249a76fc14b06be0e82768c7e922793b3e03c807d218d3a5e347857d0ccd35e625b97089a3709ac13486692e61343600a801103f9081e0b38401040e074a60bc237269656a21dac4c909060ecc1da934b2f592efe26482e706e60a9425a8bbf269608dc9ef4bbf896a132417395a925e25eb2548c6b515212ee624e88bb117a) (ReplayFast.packedGroup 6 0x10488b82c700b901060198001000e45c4020910105a601760848fd48083016c000914d000e45c437f8f39008249bc8be9477009e410cbab8591119a24649f482f5039d016e00383768083001c8b88001229a3ce400d801100f601d404190751faa456c16d913d28ea016c191831520865914020975680b751d41488295079a1b7436f92d9055a0bcc49640358e320c945c18293002600441ec83cd286a4b6437382f3125a0aaa019c001229a00d47ea805b22fe00cc951805d22f25d5c821800722e20b6c169913d02ca440202ec05b22fe001c8b88001229a00d47ea80332546362c2f980392305016e01a8fd50002453401992a31d6500e63fc84f6806700d47ea800722e200048a68f3911ae00cc89582db058e0b4c3a1913d222e4404964915b14aa016c8be818d0072006c008953928ea526c496405b9e72504c2d0907522ce0d7c0a7807b287651da01cc00722e20d841639116806700d47ea8007006500d601a9117000e45c402d910105a244f4bb690ab059a44ac599917d0072456c3918001229a231c46493291dfa504c8699075043a4bfa02dc03922b600d488b800722e20004024805b22560b5c89e80ab23725db48638613215218e471d405bad920124000914d0b8a243c0ab904320ea5d6c8b3403991b200d601a9101000e45c4162874d227900d600382bb22e1001e000914d000e445c01a8fd5284600e488082b52256016c855804700ba087c486907500be4f84054975900ee05448b3915b208651749d5816880bf001c88b803922020ad489580351faa016c855804700ba087c4869075284600048a6856d0aca459c8ad945d0b46235c49592a322f205a482181512715017601c9101000e017488b405b800e445c01c910100b6017615b913c80b7001c88b803922020ad48959423006a3f54000914d2d5a2324994874f0ada15948b3915b28ba221c9a490750c32431c2d08071029608748be90dd17ea59f40fc83650026105c1338f7480831e0c8be4039808242aca448038808300d47ea804102fa459a020d4810e5a45f401a8fd52126456ca118007222e00048a685a12692235c95180e9209100e689e83e904e500d6000914d0a9e001c88b8035057252948804035807200d48954039800e249a01ac007222e00d489e803929120ae48804039800e445c000914d007245e438190ab295a2324994806105724404ba19043006e084c46988430122049c83a813522ce51ec8ad88871d9e049402093db00263d1c08d4041ae86410c003911700c200048a68037042602440939075024a0d8c1d14039806a44f4003911700c200048a6803705720afc880912b29125d3c19290ab07c2084c8bf91a711a6210c8828090806b09d4003c0071faa01048808035059e44f201ac041220200e40038fd5006a42ac9db805b1122434c467917f02ce21741e140418082001c7ea8f3900ba44ac099812d208641d4027946680bb01040038fd527ca5d0c83a81272085010601c80071faa00048a680352156010402f907500ba018c46988430a9e0242031c00700b63f5202fc05f0072001c7ea8001229a00d4855804128f6456c29c806300d9017e8b38007010a017c89e8fd5059e501c8804085a2ce3f5409c968727ca44aa02fc0071faa4edc869805f000245342a58039006a42ac020806d812220fc95191a710c500e60038fd5006a42ac1088205227a4edc86940078002453401a90ab00823ce48da807522024bd419d80392086001c83a80af02fa459c2c6812b00da44ac599917d010a035c18391790bf214c42b2897122b502162c6870b1096212448d88cd0ede05a48bc85310bf101b683a904322ce00048a6858d0602247442488cd0a8e05a2003c039208600048a68f39236a440438580750e6600d485593e51e0244ac8be800722ce15b49f791790b22508448d88d1122613f48bf4007860200048a68137000e040a01cc001229a3ce48da91010e1601d497a87332be213241fb803521560114056803927ca3c041b381451196425c84080a122b614c40ec90d300da0212056c56d149100e683a807522ce00e40568103a81e456a056d0d300ca00048a68f39236a440438587332be20fdc01a90ab0a2214cc042d0c7125d00e60228001229a3ce48da91010e161cccaf88075006a42ac9db913d296a456c2998ebb11920b24994912b28262ccc8be40358e6609f40008f39006a186401c80851faa01d4af880470b3e4bd426490c702da086411f8ead084200b4368923d05da19c43348673092a02fc12586e307ce4c4a042c03922ce00048a68f39010e00dc2a5808521a6017c056910129122a7c1f4913d00f645fc10596870e0e024441f92a309f203a62c5858d22f202c482140ad8072459c04387331e720b3c89e82cb22564f9483a80e9055a1054207839b28360e82042d3b7227a1ccc04292b0807300d439980391faa040c2b080ac820700e47ea80350c3214b439980ada18e4edc05692b0807300d430c856d0b3e185c8634035806a5224880803902063f542b6976c820700048a68043276e434c02f805b119e234c47c8843112245fc2a7820d0bf6024432c81250d76176202dc001229a2244759917e807300048a68035291244048b381032e4a4bd430e907500b601d48ad85a31faa14e428d88d7254646ac01c4103a2ce00048a680352912)))) (q (q (ReplayFast.packedGroup 6 0x39c269837690bb127422894331d7921367908f2527ae3cba246c48d090e0dba41ec4d106dd1d4e3a985d30d6221743df8a870c7e1944549973f13051f26426826c8ea721743a98a410b6a1f24533883d135229dc269945f27622a2c4268aa3277a27ea433c1c51411213634c84b324620ff426f48338a02574a3b7c1f30fa659a23a9c7532a5e2a8a3a9c75310ba51644d4475390ba219c520884d0ede1d4c4198886911f0dc421b4833846a134cadf8a8711461e8cafc918512823e4c4b38961118a3c4ca758832910f273445195f9230a25044dd895f118a53ac4df8883875a118c762476f8ede21763a989d68edf1acc3b787bf10b91dbe4268a4111061dbc52f488394822134433823511063e5451e886d10ea22f44a08f1329d6228c9388a2913e6281c92c8a18910718fc52d48678d661efa3b7c76f1079218e1c5932c90bb1d4c42e945913a218fc4e6485d934618fc4cf485b888e5a8a426c753128e1acc3df894d0ca218fc4a2973f129d212e481876b108f24f4471859a908712dc1b7483d89c2139451e869114c1005e1cb80168ea7551c3a9483392c649644b4481591ee16523fec23109ce1394333887f04bd1fb60d797328fcb1a6436347d188be5a8a3e4c5d312ad1d4e3a98a408edf29dc53385bb12ad1d4e3b78aa30ea61e323dec8f511391eae04f82228f1b127c3f5823109ce139447a88bb126a27a43f395748f071f4c31c4777813e089a3b7c6ad14ed1d4e3478a668e9b1fac27384e5116e24fcaba88fb0f3a2a4cbdf8a1e8e8713341b7473f8d6e5462396c72d01fa03e465f472d9ad603ec63847298e762bfa383c80b06f90c6e18d8f4a8e030a4c13846ff8caa2ec237cc31b01d91bde0468b588de7114c92742f989ca139c45a42e584ee0be417246ed888e11342208b9a8dcb127c7859574826b0d9ca3580be8237046c09a46e383260d9a28ec06f0a6a1ca49d5851c8da31acc0f7826c8d9f1fbc1dc87a50efa44ea31dd293048d185e15c82cf23a1178668691b88b8b0dd40a5837c8b3f188c30f90e08b070bb405f453f8966095229cc2e706f91486244927e8a1b13441cb929089fb438430f90e488630514b06442f8e2a1d6c0934017802e2efa213c017182d108600b89d8882b005c4de43fd802e5d921f4c0172f690f9e00b977687cb005caa543d3802e5a321e1c0172e010ed600b858286ef005cbcd436f802e26521b6c017131d0d9e00b89228033005c00c4363802e54c21aec01720190d3600b9460863b005c54c4301802e5132179c0171bc90b4600b8b768587005ca2441ef802e07ba15ec017282d0ac600b93e2855b005c5e54293802e3bca148c0170fa109fe00b93a084fb005c95c427b802e4aea13ac017269509ce00b930484cf005c76c4265802e3362105c0170da1073e00b836e837b005c31d418d802e24120b4c0172459059600b81bc824f005c37c402d802e00b208cc05714c5005e8e5827b04fa005c9934109850a3a4a050c2bd05923f62035c78d0f5500a634c9398804b052ca2f401fa36e007c8ea82b92049007e16982bb1fe1005e00b86e50dee1bb4379801f0212178200fca75147e0dfc352801f134e12743438025141a12fc98085b914c9009600f8a3f00d60dfc1cb8169004a1304a2f89d4804b049c532401f802e528c08c806b14ea005ca5184b7142e275425d869f147e0dfc984923711762e4c75389f8802f059451f806b0dda1b9413e801704fe007c13d802500520284a92874913020e6cbc484d12a1611b20bed7b9260d05a6035827d04f6052c0b44109903e1d240844169a3963c3a0b2c6ed0dca1d2441081088143551c03586f30dca1bdc014959f014205943de8777233a5d448bb41658d3256ac0aa936a814310bc050413592fa40da096c44f1d11028613f827b01ca0282093c9a72d1e27e208dc6eb12fa576a084c27d04f6440c8b982bb2231040e5258fe5232a0b1c8de40e98d0a2702061c45d2e7101ee25693f280d7030c550806b093e28fa035c0c3154225541bf80e9153628fc014869900d6137c0bd8a650d1e3c2450e959f1d4a2604542845f19ae228a035c02915421fac37986e50dee09ec25784b3143a5f543de877700d627e479a90ff22ee28b417e899d097a01ea074ca3f01862a84342895506fe03a426d88c311ca270453a40e98d7612fc2608a0d283a2752056c4532aa502862598336810b1a14786407b874e4cba03ac4cf2c9901b6337849480c752ac030c0530c25017ea068c2e80bb54e4aca881480b70a24a374041884e108424a403f8fb60002019c7ed0f91001e03280af1e9100060039171000245342a68032806b26ac1364033808245e401a80331fa900d602d9117000e45c479c82d905b60b4c895913d006a4402019c033000e45c4000803f22020b34084912a807f01048bc805b222e01d401f917d000e45c479c822d01621c6402496ed2256410c14b91a90d9e0c7416b873f227a456cb0e892d1d563d841b6907480b7001c8b882c705760b047ea9101045a44aa01fc00722e20174895803f222e0b1c15d8fd5045a440201fc05d2256001c8b88f3900b600d4599803f2201017600391711e720b6416082cd05ae3f5488b9101227a012436782b08083001c8b8804122560b6416682d71faa440489e80ab22fe001c3f19170808300cc000800722e2) (q (ReplayFast.packedGroup 6 0x100626083832c5e4c2217cc69310d624d42ea89dc83a717a470d418f9156227c25e8387053a5622002c4e509c6063c46a864303a629c400280f511d216e452f4005a8be00120e9c00509a656fc46a8655130504ae39d8954800b275c09587eb000a2a8a095c18f000a04ac24e84ab148904ae0c788d50d0e1a9c27284e7045e0be448488b7127e001409589dd14da5dbc53e412b831e235434386a709ca139c117866710ea091c17c89090d7e00142c78a6d1466063c46a86870d4e1e32004c6b5001100ce35a85e70d36200440387b30013120424384212bba206a002ca410982257c019812b11aa1a9c0c78687045e139c2728655000a21e491b88b5117613643f4884c800b2354353818f0d0e001435f895f0d6a130401985e70d36489c0df93a52a321f4c00483b9280622f4436824502f6183c3948fb9001b119c11340098bce1a6c0c788d50d0e0024a7588bd10da09140bd86110f6e287a004c69b142649944b44005898200cc2f9895f0c32063c46a8687001a002400289071212244491b886d118a489c12294032e8a074c0c84207946a0df2095c8d5031e127425186550d3625ac9328a148067063c095896d006504ae2608960806725844af88d50d4e063c34384e30066245c3fe8efb1e4a18c43f080008067258446a86a7031e1a1c11784e109ce138c27281bf006604ac21c8967044a08a40bd824510d623d479087291e4904ae46a86a7031e1a1c11784e709c613948e284d9117622f4461923711ea21b447282611e4a091435f873b02f604ac20a894d0446024c04f92d68067258446a86a7031e1a1c11784e709ca00043f084d9117622f447a886d048a13847908001037e25844af861911aa1a9c0c7868702f600cc26c88bb118648dc47286bf04c2471409588d5082a25341118099013e1422019c0090dae10041038869006525b624e896092cf105446a4961931e23524afca930c8623524a6c8d50c9a25324aad2b30a5e251603e8f449257243491e4927893a073435589168f9b13343e6881c920313048e247558bda1d5247bc4bf2bfd23760c1845924b9222626096a2909702dc016474d90421c220c7c74d031e2a722d9d2cf0b65211e35b827f04e1063e0c789a890631264ba2473f8d7a1d220c7c18f0c9a2a1a369c9451d8e24acbb946bd8e1e1c346bc419b84a61204adf418f831e066c35e956f0c862a5235ec19b0da63b0c28086bd03ca076c01685e70d3a08cc35a867d016e56aa369c19b0ca63b0c9ca871b0346294c9f897728d7b3b0c0d186b5274a546439482228b373d1439f807d01760a4c08e419b8caa3a9434e82331312259cacd92950ca6190c4b6897b0bce1ad40cd867d12d6257c05b892709321a9c260827b1eaa245a0c7c4e109ca1a140c784150d3a3a9432a89670b3623ec9ff84df127a030425988e312c223dc4b7459b882a3a9434287eb09ce13944b386530c8623ec4b6897b126a066c4af823115f5105632a8954850f134c20a418f8d0a1384272884b0c9a166c752958d0182063c49e88e311ba16520c7c64d0b363a940d084af0d7a5ef4514958d1096080c3428233031e527c1f88a370872127c94388c314de2394bc2418f8772138400680050da6427c8a5818f106222243ed87e7229e240c000912f13e60a1c406831b21e51af6326859b2b1a030475284af109613843ce89811e3a1af4bf28a368d7b1a143f584e109ce139449a893d11ea238c35e85948b37211c3ce884b0d0a1fbc27084e50efa4afc12995ab092e03043f9893d11c6166c480876b13d9211e42586850fd6139c2728643108e28644bb88fb0f4a5cfc49f8f35139a1a9c45b4847a57e56ac9ca80c1147627d43b58846930301449ad484b909626024c7c64d146d26063268a5a92ef190c4bb484b9482094c24b81a30d0a1fac27384e5109608c435384c10ffa23d40df88bb2da60892425d5ab0182094c24092bf0d0a2604adf884a9303190c52f426984a656ac241848101c2036c13449778c9a29fa4b8c43b0dc9258e0d091bf2b1a0d9c0f281ad8126088a0cdc6b70bce066c0d689571dae09fc01685250e7d255e35b85e70d3a08cc135975d285a09fa4aac64d12ed253e2599512928f1a7491d494580aa1f7caac8d78925f122c05f492b9ede35e2493c45308be259a491c27f2cd1248634f85e70f6e06bc308491d9042206248dc5ef03d606648574919893e5d12423c4e109ca211cb2b45bf83b2078c1b342698b7e243415e82689227243468d490f921a517a425c4e109ca26cc42589c4921b043c085802c920b043cade43f987f2102247bc76b0b3523762dc8a6e91b709ec9ff48d9896e1a7cacb977300aa182c28787171af123563a68a9c91a74ec494a959b07fa517a3a6c74d1481213627084e310991d363a68a6691a3517ca5789e2919324dc436882b13b6491a3a9c6af27491d363a6936d0b6a1d4c52784e109ca551c551868f0cae260cacf8a1f11f624f447185930b2a1dac060923113f51d363a98a4f0c8e1d32448c5270a521b74008850a8e9b1d4c4d488c9103e2a8c468898314ee2244348822f15261d34b9f86ad13ad234632b8a4e919354dc448ca870ea62242463c50b14f5227631a873b07e90ed6259923101be137c07383b49123193c52748658f4a114c347955283a721940e948878d3212cc91880df09be) (ReplayFast.packedGroup 6 0x8cc5bb85e7124219f494a86b50d761764529949d29e22e0e376846922652dde549869f0d6a08cc0cc8b75145a594a5bac771292e35e257fc38b17290f5e3268e5883332a4c0cc8a5315fd0666acd81992bae4a5411982e709a2495c1eb8d792c721dcc5a3d1e511952bfe57f86bb0bb2047c59fc72d20d52bfe4698a928ebf1d7c54ec0bb0b012a6e9868a9d0ddb2a6c22cc6ed08b12bee4e08adf0d7e28562e38a1495bf1a9c55bc64d19712ad61c58a4e956327e44fd86a70d7e241c91b97df0c9a354a551ca0110352a86281805895371bb454d4a9f83ea07b40164a9da61a11a489f4a938d76294c5494a9b88be114c5cc4a999e02296a22ccba308b235f254ad37d1b321e8c6c84a9390423da2543c45d070e1372542c655156129fe4d9929494fb193458e4a778c9a2cfa2facadf15aa17d45694a6b94d63b0a53ac64d16522d4cbf48b10943f12cc0d091bf143d29c633592c494df26ccac64a6d8c9a2ca24a3d5d326e6251a535d53b2729299e56f8ad711462b8a532c64d15bd298632686551569297e2478ee294b70eb421b4a598d0a1a045a94a5587aa5932529c5c10b8e3942527c64d1ae5292e23583f09493497c05f4701899e1c02522cf4f275a1832520cfc10cf928fe2918126947719b405f4a37a59252bc9484a33934e35e2516c0230bde5352514c911118a5ca24fac1e513e9287e12b89b381be26ca50ec64d1c21286e0f2863500ee088a50cc4992b861afa50bc3b32c9928563268e4c942701dcb134a0d8916586492f4a078d6e133c91e826d03d60a4a4fdc5c10b8e38124fcc64d193117d621d87a90dc9164e2be85f50b2527d60ed802c93e75f0c5a049ed83b6064c11249eb8c9a33124f1d25f0929277601683e72b45276e2dc8b2693b310fcbf349d79316546c1f849d58db252cc6bc86e12ad127465e48e77179d25461538950805703ec01549cd88be3e5ca8a49ab9356551c09d49c588ee366a4dfc0fb2d8526f62678a8a82e705cc1b949bb8c9a34b231dc49d0c7525d61c589749367039c01649ab935639fa494c857125126ae4d58e2318921a1c5aa8e6f138224244368a3d1cbd26ae09d8e2311a62d546658e6f1cbe1a0cba347958f2a05d42f849a78ee61dc4093479b8f36430a4cfc7a7030e597a4cec4472f5d26561d384411b350f0624f83c113d110a621487971ef100d60eb8193006904ee09d8b550726388a4bbc4a3048d04ee09d8e8092db268c1b1486980e608021aac04b04550b96be0934c82770d5409d886905c9257e0608e9290d32d544348e23093e332c260897690d3388ca81836312be1a4c6f88869097a25b4a998d291e1a069c4ca879d0ece3df4309495f9cbe540c73793bd12be12f460983b519ed257e624959f076a257c676496d8d2654cc69487a31ca91456279859485cb14545aa8e23093e35d462484bf0d2651fc26d8f0d133a34d445d88bd0ece48dc436896d2dca0304172495f90ca347228ac13b06aa1ac4acf8b55133e0e7c28a82532b56120495b811f12be418a28ac77d0a2a44a24cfc3550276567c95f877d0a2a0e8489445158f4a1e8c6db435596aa388c4d383551992130424f851509b50d564d38e23133e04ec5aa8355188e02349418dbc86ab02346de86b9093e490c1b18e6d1bde268c25e843b1a66397426a957106a9269e4d58e23134e2d524d5c99f104255024d4d7e91b55269e66593332f1526963528e6e91ab12fc46a49a389665a124cfc8211e0526769418dbe932b4a0c6d5498f8c9a39e24c4c9c1257a225a4c1c6850d7e4a7c481498190da48d243bc8772611257e4af8c6d01fa32ea3c4ca470f123372450c315064212523c4c713185511ce37486ef0f1104ee09d8e8087f30fe412d87c510fa48dc8c388a111761dfc23943f9898211140e0825b10fa21ec91b88a1115e22ec1fc413b82762f424b3c0cb12cd04ee09d8e2310d22d524b5c1fd143605b4966413b9c4604ec4b5497b82f200b24b5cb55093e39bc66584c112d525de26d88bb246e25b24b7c6ad026d25b67378f5b199504ee3fe813b1c460ed45aa8393046a0b9c62486932ca225b425e845f09ba22f44368a3d1b5601ec6ed496daa66397a1dac69907690b9625683a1066a0ba4b5b4005800a0b92003c005000d003e002800e853f001414f4823800a208a413c005104d25ae7ad845f2f1d25a628086128277388c5aa87fd027621a672f8f951a6904ee5aa896910d2127c4b58c491cbe332c6ba868f01f20e2c22f80ad09b65a8c6df88bb118239e47a1923710ae030412d820d027525ae26084bf18d925a65aa8e5f11ee35d2434c9691892397c6ba868f0716117c05696a310d236fa4b4c4bf097a2ff46a486eb89661e3208dc11b0dd50f1e35680fb078d0b8e1c282e313d5259e917885092c3083486a495f81f203ec6b349558ade1cec7b1494da94220a496648d5897a3522434cea51cf12136278859488e711cc1a948019f12575228ac8bb246e3d6c7364137888a3dda094c9a50a2a04a409b96a08ffb035473f40ad8f4a02b23d9c4cf151209b40eb82928f1b1a64a5f84df009a1b5e26586d101664c42333d6172b1a02cc15e45d590f221ec41688af0679139e25a836e89c7578c985417382e6138a272c46d0865138e03f81fc89c31cd45008f5f075a3e9a210c8bb126a136420ac7e72fc9))) (q (ReplayFast.packedGroup 6 0x1a94bb7897196b61e944b8876f16352bee0068165159523a655b85e7046a1adc34d867d0af612d4564800d02ca517c59c80f52c0614444f988e8959300345a54ab7801a579a3a3c64d159116c658a800d82ca00343a38afb156e38542d886871382241c484923710da2644aec8c95175e225c5488dca8b631a942e08bdd01f616c43418c1c956f2bec2f38747001a08d435b8b190b822adc34389c1121221b449b89912bb22ebcb01851124e2383c34d867d0af650144744b19801a3852585c6a50b8230845ee868101f616c64e083271076241c26281bf0d6a4a9c2d88c0c95f71d1c0068a1d156e1a1c4e0890910da2c6255bc165001a309a3a3cd97001b294c00645c987161d1a006c165001a1724343812915f62adc58589c11212244443688c5147a57644188b7115223222585c6870252114c32a8b731522322c25e97af19592ade3438129156e270448888c508a6573257dc687025231ec4e0890910da28f463c45c98b922c2c24c845315f622ec461923711ca2704341948b17c12c2e24c845317c61a9c4f488c311ca1afc3418c3495f727a45f447058c9a30f22e4cc0917b65d1c3418c06801b2c2c343800d13822444462890910da28f42e48705106257642f396e5018224dc3b78ba508a649c4b949603272e13746f084bf0e761f2c1bf84b51786358a382d4eb2b9636022e4cb0b001a172434389c112222314418890910da4d44aec8afb03c2241c95386a50d6e517c07a85b11bd917265858687001a2704484886d1222231448392a70d4a127435b945f01ea53ac2e481e10b6236222e4d5cb1b0a1c145cc45b18fa653c42d88638801b1adc11a85c902ca517c59184b5163a179c3b7869b0cfa2ce405d81e12c06149413e800d2ba52c7658e8b0b2b962cd43268de2966b114c25e89952f5e3932591c6bb163a2c2c3438b230ede114c59a8de9097a5ebc7294b35a4e21e9449f89711bb220e44c84b2393862c8c73589951bd12c8eafc87a512e2378a58ecb0b0d0e19346d9876f1b4e360c06584bd088e4712585cb350bce2c8c58586a50d6e08d40b2945f0ede03d458e84b50d3619f42bd8b392c0614442d688ed106e2314485883113821a0c6074b39a8be1adc2f382350cfa02ec3b784d327623dd40f58eaf294e2c1a58ec6bb02ca2cd43b785e716462c2c3528b391042517c07a8b1d01e616c4b014b3991da20dc462890b106203a460c4b3596162c8c0b28c430d02270448888c51062572c5174b2382ca302a585c165187d2beeae58ba68b631dfc28885b08b93172459185c9167205942e4972b16161a9c26086bf12222314b948afa96171724585865315b12c2e2e48b0b166a2ca62f38c1296171aec2ed8b82955f572c5574afb8ca62c2a2e4c16516522bec2e085c91bf6328c5ef8c2c95f72bec0b28c0519721a9c60d86870d7e241c484923710da336475e86531bf62eb444b8a911b91336665c86a702ca2bec6028c1b0d0e1afc48392371b1e03ec44b883b1afa06fc35a963e9837194c60d4c0582ca32e45ef84c10ca630b46028f5b199348e4b944cb99652194c6544afb9652059457d85c10b9237ec7188ca3185a1a040944bdf8d0e04a257dc165165237f461b8afb0d4e5d1c26086bf12222314094972918112bee5ef8afb121221b451e8caf0c9632825efcbe50c962f7a56fc9c115be1afa636c6850d0e30a2623c6870d023082617c0f91aa1305e31b863303ca5112609c89d28bd2f3ea498332913b078435b889d272d2ca635d85db16525cfc5c1d5cb170501d617380749653170485a8e369647194c5914b1dab9611a4376913e96332644b93818b1c0d2b762808574950b012ca254a7582d2202250fcb29159253ac58e44038d4e1afc19689072f3e2c621fbc3f708064ab48864729846e35a22fac04b00aa088a29fc0550375059625986b50a7e05942f3869d1ade3b0c0d18a9114d6095c06f89f5274a18d43948525044e287c23341658a7e17d498687d302ca1aec4108a75166929fe24f842094df1a9c3528adc8beb1aec29f85f50bb22a1453f8a6f143e00442928097179715dc2b88bc98e22143a537d1bf0d6a19ac31a852514dd2efe50093c505d60cd253fd1bf03ca29ba2fac53f0d6a1aec54285f516ea29d43e587cf07ca269c35e8d79031a1c742ec869f096608cc2bc8a2d012e26cc7704a75977e1ad4a4186370bde29fa2fac53f2e7e059452c8a750be92c1e17393ca95ab2c645838ad516ef1304b944a8582ca2cd22facad70bea2b8a490d2e10e223afa29fc6bb124208cc35a85e70d3a19f40b28ea50a7e1764a4e94f10dda11a454297c522652d3636e850e956b2d342dc8b428cbb1f2c32e83b728a20f92490c16514c1197636e86e10dbe0edc98d45abaca6208454d43278d4e5a7a0ccc6391e8e52bc7a241658d6a2a4c5bb8bbf02ca179c6b789211d86068c548863514d600362af800c82cb2a4c0cc8b7516ee2efcb9f869f0d6a08cc94a8a2d1366059431c94830a2201dc6fe822914a61ad421c846729e21dfc1c984dd1176230c95388e515f6197432d86810d0616ac726416584661ad434f8b7501be16045168a530d76176425995970fa61f3c1f296750c5e059435e856f101a37f4193964d05ce047c55a872d21092f0e4d3927a977f07940ed8a7e97232074b268739266d2dde549869f0d6a) (q (ReplayFast.packedGroup 6 0x2e3625f84c118d12e2e25f84c118e12e160028aee96ff02fc01641ab835619547dc4b7d9d1e34025bdce0d12f316e470a4349869220b20d5cbad0caa2e544bc81ab0d065a840808bc4810b12fc04241ab83562db632a8b7895fb0ba41758580956f111c26e49799aae06ac32a897894774c2470a49e18d4a1a9c64b4979975e2ec45b686830bcb131c0b24061a5c201821eac98312061dac33194d285e725e426c41ab975a0bcc5e183d50bca2df451d89e119b635b47ca890315fa25040d588c52b962adc5ed49e18d061a94bb7890712224a9c462886116f6260c4f04b7b99c2353c24d95b094772dec5c68a3b172d2df61798bc307aa179432a84bf16fa2e145e3808587061dac0424b7d8d061a94bb7890712224a9c462886110062dfc5c588311e262df40d58aaa85e72f0c1ea82f30bc92f6e8e98d3f151a35124c0c4ad130127865468cd48bcb1d8434186a52ede241c95388611222231430c89e10bca2f6c5f0d4eb1a992f6e6018a8d17f517965af85e5172d278634186a52ede24444628be1097e117c26c849f093a313a401c4bf07062e4a1eac3d50ec319545e243d597b62eb21bdd3b50f961f3c07984d3046a12d455789e1134e200c1bd869b0ec2525ca2883d5066d301624d974497c31a0c352976f120e4a9c4308911118a2e9a5edcbc311a61a94341976f1222231448392a710c219545d3cbab29d62daa179c2350d760bca59fcba7164d2abe07180dd155d218635b94f1224e1dfc59f42f385e600122f2c7eb045e15f435286830c9a5dbc483890911ea21b449b8851105623ec92380d102d606443cf88610bc9246e21d83a72ce1197624d97a285e74ec40f586b709a606acae584b3104219720d5c6b7123606ac07080db121a09fc13541ab8d6e246c0d5891304fe24341794b3f81ea2cfa0d5c4af0356093a5e1c655176d2efe2808058870b355c1c28d08975b19545e04ba79c2e3814ac98d0093b7276c5924a3b8d4a260a179d23d091628ecbae42f18afe0bc214cc2f32ee504ce0998fc4809f0a64029804f2ee5287e50f8998930324dc4c04ba5843a3c3a02ec6b5261a01725ccc61d286e106c31c4b838096143a4c0d51d13012dceb3a89e296e34b8474383308cbb206432e881a967f1a94a884b398e2a0fca59ac62d1331280610e821b00b227d21bdca0106f5295e3ff877129a90ce601883390ece295a591c7a7198d1e0e0f38782954b179c5524b1d8d6a53c258cc5770ae21c4499a4adf8e224f0a051c5e715f62b7c0514b0b85d202fa57dc04b008e183a56fc07300ee546256ac33514c21dd2564d2c929b210ca423c023002a590c4234ab19a0e2ac416295fc956343e415b910e9553012cb8c41ff83fe3edc10a8fc483ab1b740ea4a938cf2287a445c237111529f6a67833294c30cd438c832e947f01ccb0a4a1fac761252508c02d136602fa4b8c4a5094630a2420c5590a9a404a3aac57d02022102006c1eb076d0016002800d1659100e3268e1c82cb0404193400d801a1aec00289fb1ed100360b2800d0d761d520b2c00502ca2cb21a2c6b703c21c020b2c345000a00340b289fb186e3eac4418a4d143a2b7c4fc8b0b121203ec193886d08de13144278dca868b001459686bb104200341a284030eaf1a6c9324403868a5cfc0028165186e2ac21a2c6bb001a1d540028faa839307246178c96839303ec07e8c66830315bc0258576800b001450841298d6a1dc43b991e507ca4be2002c129080629bc0b2972b001a12b41a289f30d7e2444462890910da241c91b86bb1042134417385d91e5259341d293f31e563c9c19d87550e8e287c5328a7714fa1274b7292292f1a17dc0c084c1244e5a840e488b1015e034447a87570009100e006973f02521aec3aa8a6087ef4e749894345825225c451f8129001a059435d87552e7e0fdc40585d913e6047c8b1874714ca41acbc6834516050fde51f800d0d76220cb9f875502ca04a4b9580010bb227cc5328a7d080606fc1fb8638947f2a4c094800d0d7625c43aac5e710421edc2f1869b0d6a1dc43b9860d0c220f94a6686330eaa28fa549c12914c1284609489718d7617644f991688e5f1cec39785769247141c38d8a10827f179c3198081274904a6094800d027e2a4c3db85e30ee21dcc35a83e525f21d54156413f8d7604fc08f8a530bb22cfa09fc6b7046a04a42f3800d28be04fc2f1869b0ee21dcc5ea867d07ca02ec491413f8d760594a2f800d095a20849da80f30f9e2f549a983a1177d04a609f89710d0e04a424e800d15522424488886d118a28f49148caf030a5d145b8888319112aa634381292f922b7a09fc9711552170434389c1121221b491496e501822b24006817b0d760b9c11a84ad28be2c1c07a8117022a016c197837f06ca03cc09f8820959325c424e86871552270448888c50b92572cba28d4c956f12f425f8d46955f09fc9d84aa98c9a39a24b8c16512171934621413f922223144858857095a137409f8439018252e2474c5c7187516c63298c32801b0034596800d156e16c424c88e915f625c4484891110da2314aec883115aa114c4f48a91155125c600681652e562b24352976f168123a657d88e915f616c45648ab70bce0594006972b1632241c4848911254e21b446295d91062517c55780f52c0614444b88b1b8d4a15f42dc85ac9633) (ReplayFast.packedGroup 6 0x14521b7c4b106dd346e2608231074e289a688c8d30e99341e34a861099ef58f4bd04bdb8956496a5ebd351089e50ca5e0c0d31f223a3a4bfc68f12fd13863478ffe86f7134c07993b5046a58948f2837b09c12eae1cb927a8187030c5e94ba7852220725cdc3ad07e5030eaa380c2972b1a44b724b8980021f6c3ee916e96f3527c19b4881ac4222025b2c4b50ee61c3c4044b5da41a153c8104b39a5ae0fd4b554acf88da2b3c2354a1785ce132450b4a87934240422c3c5790e6215c2061c0c317ad0ffe53e848f1671030e5e980c31781003e0b3800e82d712b41cb91a106da22f421c97a081872edc061868f16ca05ac2c383ff172a2e244bfc383097e3ffa2c3d52507fe2e545bc8b6b097e161ca2b8ba08b0f2e6c45e8a8687ff53a45bc416b818605ac260868f17121dac0e5c38d1e1905ae26082310d1e127c3f5952507fe25fc5b58b952ef62a1c45d88bd246e21b449b8245048e2d74a7c8587179a23245e886ab11ea097c130816b0396003a1ffc4c10d1e0e5c5b5977b174249641b695a908720ffa5b2cbb701861ac45d58b652a4a2f6c5bc84d329d22e54988826d01ea06fc5d3818f11752f6e0618b652a4a2dac5d584bd174e111c45e89272d462f444648bcc96cb2f6c49f8941107223145b240c381862f0257fc1bf0fa61d4a3e4c23309662c1a061cab91f2a2e243e48bab099a030c5bc8aff172a23dc3758b6a95ff08d41da925916d62e8492a8a3c81873e545c4868f093e1304bbd8ba1075a33dc92b8b9515fe23dc9478d2901862dac355879d179a06bcb998bd099ef08cc19c8b6b06fe54ca66dc8c52f411f267ca8b890d62336c5bc84d319ee2e5447b87c916d533de25e8f9517120ed44ce8b6a99b712f4347849f088e5d14b5186e511762f343ce87a5246e2e847768bd12e665ebc0d78b6a8f931f249884a4b936648c23fec325149519160b486bb0c8a1ff21a8c4cd103a0d4421b4cd9883e4ec25cdc3ad16c612b45cd4cd585da00b2663c4510932135265cd2390cb92df65be8c1e8623226c1884ca387162d6a645c38d18c505ce26981731e8930f619893a91011185634d87670ff21854aa44c0f895a0d3a602c16913552f16237884e978716e4737461589e218525d6d6cf1cf917962dc85e481ab05a406a4b81875a1edc5c083f2973724dc4368f10970306c40ce81ef16db24347a24b63895a0d3c17484cd075a08d4a28828b05120a440f78f4715323d125b0c73510012a9e1768ace95372bac7478ac093f7240c69a4861a34238a20a4c1131882052217cc8bb05f22e4a0b4c169175906ae34d95e5006505a632a81ab13f606ac32a816915362f0c5e286a51732241c48892a7118a218455c8391172612f45d54a9b8356303a2d5c5dd11e9061e22684a1074e061ca6d42ef8ebe0bbc2c041ab82d21adc01381aa82d305a45b640b7816e26620b4c65502d227ec00281ab0d4e1a0c35d86bf1212244443688c515362a9caeb9295046612dc34f80ed2e1e0bb405b89990bce16ac5678b6482d319547dc81ab02d22a6c5b08b6305321a0c35386bf12222314484886d16cb2edc5c48c05178d0a6634f84b70466134435a87d3163a4fcc3c282ed06d228b452d81f506ce0a625b1cfb90d061a9c35f8911118a2edc260972917412d8634186a70d7e2e044844a9b8d061a9c64541698d0619547dc86a70d7e244446281ab09a21ad435d82e715362d1c09484b5187a2a4ca8b8ca30f0a1e1c405816917362d945b1883116c12e6e376932b17462e6c4ca8bb282d31a6c0b48eaf2749328e35a92f92abe14343e78f9e974f2e9c5db4a9b83561aec4108a9a970321b45c04c8b8d7e242449b8bda97032e247478b6a96bb2f5cb2b8bb695570e4424d8924954f2444462890910da2aac7478aa713962d92555caab16ba2f7c5c04c8998c61dac6694acf89924d1a55dcabb01a62b3a634c4b301ca0e5c93d877509660b9c0728a6085df0bbc1ba4c67821a04440164baf893a319c5d789e910d6083cbcf4c67a45212745d7821513d12d1e26886b52b4220643e5878705ce0e5c25a8129134e58d23d7d4eb192104a625a84d1072e0b9c9e881290cde00c4ad4876701c648cc40488cb05161ebc156412989a20e5c1738129250248cc071828b168d2a6e26886b5072e0b9c79d912d1536568425693d123ca29841458275220658dc1658fd6987b13241cb82e7261a2c744108787096a005c0888427160e4bc41d9828c97c72f8c660897318b530ce236913f185f11549c24c2d82be058402280f098531e94ad64c1b8b7230fa60cce4126a236921eac68307a9303e00286551711301e06696f491d71a944758b989807334c4818c6297f719545ca4b8f9d4a2e3a3b1c7630b012f6e5c4890317ad2f1e5178e8f19f50a3613a89a7066a0ccc175925f051a049a3b1c763092920ce34d883297731a945cc49fb8b8e2ae24edc9fb13b5284692f8a10933f117c4cf418f8886063a493c4c5124d178610e85e097631fac74b4baf8d0e2ee25ccc6832edd0e161c9838494a72e64ae748dd894623724f9ca5313e5297e2568a5e8da3132c3684971893225c25cbc005135510c603884308673049419c434788760d1a513c453144d2e1e24d8b868eb3127496543d38eb20f4a48bc4c1122d274e10c89d287b712f41ed436d895a0db2168c4b705a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c4898017175211ac105911b02e60a6425a81f5226e0cac15483f7064605541f891330ff6162cacb912e87ef40d46998591191d0cae10183f71c4a430c7d481c1063f30542248dea83eb005c0b9816b04060a643fc832503ea0fc41fb90c283eb005c0b581c11be5005e0b98299002e07d2161c4b50f6e178c1f6876700620caa00bc397002e496408884268417082c71242a988ee30e2105c3871aed07d60b581f5261a5a2a0fac16b040613340b983ad053212d433a87d909260ba448d87b70bc60b0c18f832b12660fcc4d381b1033a00b41548a5b03ea3ab41058158923705ac0b984cd0532244c33a87d909260ba417583ad12365a2c35a87d31722296c0fa81ed04ea281a48dc29915fa0ba4249816b040605cc25a831f06561ffc3fc968b07e62664b858011008e3d423ecc4cd02d6080c14c807b00621d9c8cf962b1e3119d60b58203053258ac1bf891302e6312c33a83190bc639ec4e68e248ceb0a640b984cd02d601ec33786751e3209e47968e4912361edc2f18f3705861f64000491b80f619d4266866f04f23cb411b84b5060e1f4c00087d91e6e1fe41f0833702aa0544acb82750a4a15ca23bce0b171a2982183c203060d05ce48d81731c16244c612869102d6080c5cf8d95198e37441d38913184a0a641cb82e702d612d42688ebd1e7e192443582831c4252641978aaf193505ce48d8913198e05ac1018b9f02e6370c48d84d105320e5c173847702263d141b981bf053627fa23bc3a7097a246c268816b04062e7c14c839705ce474c61e9499117505ce14c839705ce05ac10184b51b0e30546ee8691119611dc7d48f3f046a044c03a828302e62abc1974cc7851a0a625bcd6d916f132e657e867c987b32cc4658be6923738947318d771b8612fc0b588cb12352f5e3568e7094c3112472b4a118a2a537c5ca49d183c6076413a499b80fe08a24b7d5c1237e243218ec2bd0cd619a4136826b0912043c486831d02f1246e6258913aa2e0a6244ac51704411f3608695d0832f0ecc0cb952c8f7b1f5421b42998532389232fc7b52e25139602980471d7d0f262309138878b202c9a782ac877f476ca619196860f19244e84241897a126c26a8241117904de25e813685330a647314241845e060c1d3824085f750443e64241914e21b41228241078a0f2432f830705f60efa1b4c49506d210da14cc4e51be612f469c8299199e05ac1018ba911a63a2462544e5853205ac69c8ccf11a6312c3de8113224e5a2a14cc16b0532130469c8df3093625bc73842f788e23aa214cc2f7098205ac69c8e711b86126c22f84d924c63a2445d8e7f189648dc14c93091aed0bde0b5820307721394234849908a2130411889130d22060c75e8f1b10d648dc44a82f71be5244e272849902d6114426084d9117648dc517929b1ce1225696a930b19f11396260816b119622540b584510406244c58e87d309320ee469c8c4b1ce2013c3568917037e1394236978289cb0d84272404f896e1a7cabb804e922705ac2758e7e91971a44afa489582d635dc44a83831a7122562609221198d0a9e453882d05c20a9a1bcc489091e0ec41bc463b99724c222dbc39705ce266a1e5c463079505ae0b58e6282930e5c173814883bb0394486891303ba28421e0c6910c750d4624e8bd685ef1a44069972110de22a441c843b074e0f1417b8e8c82d705ac71241cb896a0b9c198927b09a24f4414588cb0f0e1e148f2866f06b9063e0f3835082d7030c0c781cb07825e4c6678e830d1e16dc1cb82e7133605ac62543c18782285c66743c1912a37cc741868f1236312c1e08d76912b35dc9578895199d0526a7284cf029116de2db8d491895285e410847e92375a4c2598ac301ca39ec48d8dc2912b208444a83c1189522569868e7f2d2618fc73d45b789662b0c63487c901ca1bbca59824e8397063c9b08d390b6e5e4c66784c11d061a3c0e545b79a7235dc0c78e8326c20e0c25f868f1e191436049802c88ff1ae4269847e879727941d6924d034212bc44a938c831f0f2ca8b8c4b031e5e4c6678e710d5a0a346f9845d14c1063e6bb95171896030c2868ccf28be4ec495780f5037e37cc223849d031e22ec1c3932c8a1b545c6968c4a854f12d461e428d89a20e5c17384b5002e04442138a1725e20a3415387870a190d261a491c08797030c2db9793199e34e41e58d4518950f2e34f924d2ade370c73d84530f4e34e41c6869f249a370cacd817b2f26333c2608d390936135c45e88a72cce0f2a2dbcd771ce234e42008ccf0d72517c9d8924301ea06fc6f98447031e16da6a7c0f52f76088a6a6c195034a00b26a4ce83072e1174bbd8cf7095a370a0b5c4c102d6515c6e143c19ce23a0c3489309246e22ec43c89372cae05f499583c10ece0dfc21c8d651b85351e0df80f50c6e202caaf4a61872e0b9c26084b5093a13641fd891716ca22f406081bf1cfe21b493d8a610d6a04a43b88dc307ca4d449d28e7a9a5b1304738849d1aee4c2491b88bb070e34b26a2c4c112b906ae2f381aa9a7f111c7444d3387e21fe47724b65888e249a13ccbb516ca1d2213bc27704f222c23decd772cca38922efc5df0f79281e19988fd851200b2409c5e70d2a1acc47e8a89022a281c13d881311b534b622e84d69a3b1d7c7a3468986fe058a2dbc8bb0cb91456344857d0b6e) (q (ReplayFast.packedGroup 6 0x25a40b44085810a21cc5618644810b261c4d28e231d0234d40428e5e934b5674322c64517a1261e4b1816890e72b0c0b442e387a2246c60289ab000a0e0435d82e31e821d5c439800507020e7c4f3811f20c619340808b4490e700145708c9d18c633145f4868110e50b8e1e8891b180a26ac0028381073e1aec17189870ef620848f4900b01f24224b71935f1e86279a4c3c1a1000a0e043ab9773018227cc26386a7000a261cb7f832702022c9c44189a493ff15dc56f857093cf1a9c9ee92371176100c4e589d78c9a34ba4d2c6bf2602244424d88c5156e2ba2171c3d1123630140d089ab000a0e041cf86bb12d21dec4108ae523d242cc80582e31e864e54974879d211203f459f96bd19810b8e57296a513f24c1c25f8d29117a17fc44c8c5d05c632ba4bdd7c915c125a63ab89ea9237246c6a14933875a12bc0d0958d112b16fc44a491b87a22fec48d8c710d4e1a1410189331416355c60084c1093e1056210864d246e489c130800f10da21d445e8941082a5e82007c065001e0912499c9330fde1aec41089e515861dec8bd864d2d9d24ce63889331aae30045ef8b029267190c329864d135635cc6ae884b8d6a179c8df823312c61a747a195a5000a22e433e85011095246e48d86431ae91be623183ad096208cc0d0977327e60fac62680b50df1246e6bd8bfb0eae293a489c37f2fc511fe6a6822a87a311fc1e889328fe333c46d789031b8d00d635c84d3046a268c25980352486586468f8a0d16e6093c24a8f47282252ca3ccc799076d1c06add8d8e88ff1fc41e8c47f01aa0f44380412b825651a47a343d1a762517c08582bd0132134c35c961903ae56fc1e8827505125b44b5c850112350f469d8945f02160af426986b92c323534adf823512f6244c2588495134a0f44b5c896912352696269945f2762042c15e86b92c32353404c822a92f7517c35c84d31eba3bc49158f4692df1ae426993d31e8e2ed49fe494fa362291a48dc6432de511fe23f891b12675cfc3218dbe923711fc3f8c655174107764a78ea71346064c33681dc88ff1c0423f891b0fe21ff4b9f864317f91fc648d86450fe22d7a48dcbfb24a25cfc48d86431ac22ee46b3491b922223145f049138d76285a23fc70101aa5cfc3fe847f0d47190c624447f81aa1ae4269961928be042c6a693b1057a075c23f86bb142e5cfc25f8687093a244c13a82891a6610e426c88c311ca190c3518e5f17861afa489c0d52762517c08582bd01321ae426996191a9a5cfc25f849d0d0e08ac21c91c509b20e6c06088c302c623942da86a30d7d243eb518e688d471a8c4d2485d870634ba420c4d3224e2c743e981f315311ffe24e868707823c342c793008ffb4934ac680e101b60c723fdc96f034a25bc0f0809904451fc63268b8e8e031c04321973f13551f66321813a8f37190c4d5473997aa4d7a380c6431809175632a8b668683190c5cb425b846207042ea825b06820cfcac0432b846a134c07993b528be0cac9d846758d262172250c3a7094222f433a88a72c610bfe34987eb05f249b417f91c486171284abe830a86a313041a846758fd622ec45e88b1126e1fc2300c099043e25ea1dfc3bf232e1d0486c94c11fdd16269fd932289cb0764ab644778d16177a185ceb906150c7e18f8fe323760b1c8c843f7802a0044100437b829e517a1a7c4b909290cae778930e863f0c7c15d82d31fe50c7e8eb82b9204d0bee79685891d210b0e161884116b90b0e2a385530aaa4052154cfcf0426429a0b5c16b0406005c4108c32853342441068fb6852340842a0901883eb015428541ef810207e20d8c01300222d220b9c01313cd04a604d80950059044e0b69344807756447b0815a802f0a6425a8173002e08d401d82e7072e473c08984cf00ea3e24300837327a2038c13a873900fe269c38088810cd25c4a035c0e31ea500ee01d812902e500ee0b582032c560a6400b951702e6082c0d881ef08d624548e0803b0f6e05ac101962b041607bc23581b1002e134c14c9517122a470401d817305860ebc0fa8289121d00ee101962b00d60a7401d41f582d6080c00b81ef036211ac35c84d3053205cc25a89d707da3ebc44592012c3209d20f7c1b1002e1ae4269823502e60a6425a83ad069e2d8ca2882e903ea0fcc3fc87b506660a440718b9103de296a0fac29902e6005c5b181b103ea0ccc071828683eb0a6425a8173002e2d8c1a782e917021ae411a93b12b960bec52b81e90be106c600b816b04060a640b981f505521edc2f187fd03620a1a154c017060e07d448a816b040611ac9d886b909a60a64a8b823502e60aa43fd8279063e0c5452a431f840634cc2729312860f051ca2f42a9802e4ec4269823502e60a641548289062a59341d7890e8553005c35c84d302d6080c14c951702e612d4ac583ed07e206d40718a5f0ffe09e427241f5802e4ec414c817302d612d41a78b6303e60ba45c0830682530a641bd801680d735545ff8d711a96112201dcdd11a960c7a00bc173002e00ec0b58203053204a45d4846b055100ee0b58203002e2ea4235913f02d6080c00b8ba908d60aa40b983b905320bd43f7820b223607d42f987b70bc644ec3b88773064a0ca41f290f1206a000401d806a83eb244c0b58203002e2ea40fa8c9b17ce330c7d48448855307ec3cd41f582d6) (ReplayFast.packedGroup 6 0x18f6342868717f1170606a8c6d0c8604ecab5870487c3018c3ff8bd918ca18f448489c118b50d1607480f700c603542e083e113f2387c1a246ff9cd20ec4add84c518211b6e3268a608b831b6cb6f80e90dfe0d161a284c50b811bfeb5c888301a91b6e03189ea8cbf1754b91463d90da0a3c42843e1834212bc1d684630a2d0f36149851681d303a4752806301d20f341f09695122629641c6974914ee5e9c55a43e181aa299432186530276212c56c43cd81d23a941e69697072613041d883e112d2126c50a974887c30e4c50a978a879b03a4752806307c103a607b80d5079a03a43cd91bf0cbe06a432f84c10d4e5cacb66863d2e92136c32988bb117a48dc49b826101ea1b6c5668abd12062b1236dc86d01de179cb9596e50e960f9c55a82ed017e19b45ed463d8c7a0e3455e463d89821a9cb66838d08ba2be45c286532dee245c3ac86b515da22f40df879d0fc6546478386132f9a18f48af465f92262a3c53b43cdad9a03a4260839309b622ec91b948b2d9a24945ef8c3481d3018c06a969d0ffe1e6c1e681a92ad6321c26e88bd118621b447280e8879b11741e645d58f3a480a147cc072d8a316207bc0d50f360a3c3ab85d514da197c06a80f708c61e6c14787570baa0d14262959d188e0ec437f45d58cbe1a9c06a879b051e1d5cace80f7087213042ea89130936136448b88bd037e21b4111817b24521d1a2eac0d50f360a3c3ab959d186e03543cd828f2b3a197c5ef97470ba9197e06a879b051e1d5cace80f70872018c36d83cc851f035407b84630872018c14781a1249a3a94111867f037e0f8432f88010689197e3538917093e126c4b443e1a44a5a944fc87611f2a2992147c79b01aa03dc2318439051e1a9c1f081a9044606fc32f894b000b0014592494b81aa06a411181bf18da1c143c7880193b60cb23c7cc0d2b763732382ccf51312340232fd6cd122d0f8614780d501ee118c21c96df07c20d142628a6d0b830ec450e43e1adbe1a9cb6696f7122e22f40df886d044605ec91487472e8e1c12147c063051e327c62a8bdd12e63252147c0d500c603dc21c87ff079a06a411181bf2d3a118c26e828f117a21b4074ca0b26ba03a45f18cac879b5c6c4fc87612e0a29921d8c5c101f60c9a1a2c64d1b9d0a3e48888c5120e48dcb7e40f780c603542688229045606540d2828f09620e8c14980f70d6a07943c48ae5258e5152149c3ad105e06646a640f7840203dc03f894e851f1aec41083a31fae44fc16a912c833308e455340f7a712337403f820127b200549554063af2603540318f650d72133cb40945f022a03dc6a684b1129612c408a8f65099e0dc428b83a328de0ec402487b507e103de35d93c901aa018c7b286b9099e5a0408a8d4d01ee0784420834515d21f3c025804929b257c45758e992f660e8c37a40f780c63d9406a81151a9a1aec9e486b9099e5a0407b8f81296e0fc44c5878f15f903de95780d480c7035435d80632b3a12bcb9f945f10422002031d45f00c6035423f83a3099e08d435d8115022e35343cd81e1068a03bc2ec89f301ee3d1c0cc93970f0e1e141b585ed024e3d2c55040f7868a1d5c08b81151a9a2c9c1b887cb0f9e03dc02c90f7051e227428396d90cd6197a147c7cf0a0626847fe4063a8be035459f8115022e3534147947d0526018c3cd85e701de2efc44e406387c2018a147cb3f0d764f247d084cf046a208455f83a306d63d2c8028a872e9903de267823507b20f3414780f6967f035423fd45f022a045c23f4b27875a077c231882f1e8a08ac08a8d4c95fb1f5c1d194fe92970eb44a54af385da35321a2d1bf06892bae0d2822715d25b041f84ae9813a089a54dca9b16492a1e1c783930c9a340a51ac4d1055a0d6c7c449a189a2202c3e58a348de307140e18c9089db2a1c4d086f109d928d651a907895cb33541cc4ae3a2420b348af4ab7894e1a1c1224801899e08d407993b506d61e1c40043b1891e0ec4156837486e30dc4a7a8f9e93df0e5c17384ad13dd0206040812a9533190c0424a8f8e8e25cc3268b5294c3194c6874221a37e0684ac680db01c20d9c4fa80930441296e007825e94ab4cf46af4a4fa9f232ba286c0990a1928361fe822894172b8c6328beb2b763302503c64d1a49279e32686531c5926be60f89731a0100160028ac1165e25cc57549a5835255aa4b4c64d1a61244e3268af28fff1a143438bea8ec3193462e46db8d0e1a045f246459dde489a20acc1b18750b8e24e89b92f1a136c0bd84e91176027c91b89af044d05a680586da810b0b8c48d80850c8a1a9c26381691c4631245478687175e12743b084151d011d865d78bd1093a1a9c32686531cf239140d48a79013e37c42239543122d05a648d864505c602140b48969134a127426386a713ce1d8473a86531c6e220c04f8e511bce1ffc223891293cf127434384c72612040491b96a10b72108473249a5898e313c24f8421130f48dc9848c3e92d3246c2638e290d0a05965bd81651c2905a6322891b05c602144b48655175e19344c3875702d1261e7348bcd261248dc44188bb29d637b232ac6550c9a2dac3ab8c428bab1c143ab85d492d319543268bb70eae387237fc6ff0eae2872322c3d119960f4448d82e3010a1aec3228821193a2fa49868c9129d6230c4728873996a2ee465f464587a2))) (q (ReplayFast.packedGroup 6 0x1e01086a7000e024434380f71a1103fe7478e0c8123001c6134021848e3274003c2a3000e0084343809119be34842f28d2a81230a8c003802101221004b328e50812335ac6b188eb1d1d00866008bf7044e200a003c2a309821a9c0488125000a0cec010849d01fe33c44fb8d210c8634d45488cfb087620c448b83fb1176230c0e380d1246e23941308bb9000d03fe260864301fe05fc16e8a91025a397a0bfc4d1093a13043538231087620c40bf89171d1222f473281bf1cbe21b42f386b52452546431b817b0ca61cec3e287cb154a38bc20384ff053606f410340ff800a36bc37f80fe85bb377c6f388eb178d00860028bf7181630ec0108bb9187d0a8e1238c6317d232d4747886d121221ca113c9871175024604884028313113cbc1417f893a0e9c17f40ff977236d2048c9d70cbe242c380864d1cd21304664838d0d4e130413080ff244e01940df84011506127409282032f1a26e426d85bd02f606240bf88c11c7e209c449809f107e2234113809108720a1416f82dd0e4a1f8c51082a28e0b1d3c37a4701800a19346dc46ff8982001448888c517260e346784021922223140104681977232d232fc24713d519563268c7c8317062c681935119c5062e7478ab71c0e062c6c645e9848e2fa21e6c4471b110d3e0dd823726ed0cae280861329ae0162123c4d30d720f34123832b136e0cac26986b9079a091c11a80050cbe517c0f08a910bce18d44238bd52cd201f42cd9675023a266405c869b069d0cae35c8247000a1aec195956f03361a740d1924306c656ac02886130c1e17a496f93c886570cac12386550d0214041b146a596fa3812340c24728be197c2f3889c8cbf0f343cd4655848e0f34a2f8115022e09f4552879a8657001425c86bb10420caa31ed5b90d0e2c3458480d32b6e2e522ead0eb0c4248622e0d0b9060642c2261c57d18510f3632192af048e0f346f882470c865e4c1e883cd04d211042e084c3189234d47118e891cbd17061238643079a5e4c6ba45b1aaae22ea1edc5b502c10f36ae0810f021609f40f087ab16510f2e7478dae85ff10ec17f42b1899e08d4acd869f056212dc7cd82ed13aa125217cc70119c5091eb9f83b08323388c0b3c63f1c3903a60d49288819f0fdcb8e92d301e1018e0d2809d045500161dc8a99000a0354074806313ca2fa406a80e9019e269400280630689033e0028063190e32440678167000a018c25e8e891969059e06780d501d200140318c5b032226940b341918d4a1274b4c8c53250e230c4728b9918b1059e3218c5e819f00140318c9c818b24d449f923710721a02007c86d04ed001606a80e913ca033c53c81911f7a03a406a80cf08c600140d480c513ca13040078a7902ce0644bdb88bb246e489c0df8777117a24dc32f85b0832303a41dc80d513ca003c06280cf14f2118c0b396cd0be6080c0c885d505f106463218e8082cf2fdc31e96cd09821a9c1dc80d5035217cc10192030f3a059c3f985d50e0a24d20b3c6431a6d033e06284c1001e0ee406a80e913ca17cc10180cf2d9a059cbdb88bb117a48dc4368191145e3bb4624419185f237dc5b28e8082cf03141dc80d501d2279406796cd0982003c2f982030c7a34f41e692270baa059c3218bf282cf130435382770841033e00780d501d206a434d87b70bc6134430986110e2e19c42f482ad103a3e9c3bc40c581aa03a44f286a7018a29e463680cf01d203540628a791a12242449b86551c51031600780d501d227940b386870189059e3218c22818b0354074800f0b82279435380c5019f2dec35f40c5920e48dc0628c0d1dda308a062c90910da241c91b86a70be60ee406a8203094e091c12280cf018a0f2c130825f00ca059c0c888591046288c0e68a38801f0ee406a80e913ca17cc1018757134a1bfcb66800f07b6175417c838d2f4e30ea17cc68509821a9c17c870584ee5e7a2eac0d5035221b443a88bd12825bdcbf284390ba90f6e2608c4f12ba3992007d6cd09821a9c2f9863d079a489c1308d3d17ee33ec4fb800f24d20f6a37fc3b901aa03a44f2875718da1a9c2f982031a1238a42548655126a24fc91b88391ba6309c262868184be09de91b87eb0462098413b800e8cab240c70645c18c8634121e6d23711765b342108bf929d633f21e5c4c51ba503a606a80e9000a17041e684030796018c32a8c871916137232ac8bd126e300c65a43e1a472272a1e5c0d501d212bc11986bb09a2100c1e6882107c200149268963079619a440c95a11f0228d41c6912c87c30f141f08a0712c65d1c48943d789360e4449283d68b83118c49943e18d0a1a0469843cd81aa5674074c0e913ad0f1632189ba81d3018c07489ea868b190c66540f79c1a3a3c436890912f21afa074c90b01aa100c260864d0c8639e44418ded1a7e3962002c0d501ee001425880e903524c542f187b72dda0fcc1d186130e2e0f145f78a0e81d3579c06a80052b3a035407b8005096203a41a283b10caa193469786870dfd0ec6321898e868b03dc04380630ec25c6c1c780c92b8a21c442b897b028503a61d68463079900160028ea50761001607483450c86001409d43b1abce0d161a28ea5068a03a41f085c101aa06a43ec956b18da1e3c26283b11c2e26bc70245c187c203a40318bdd2b76325a1f0c0d5068a06a407485c107c1) (q (ReplayFast.packedGroup 6 0x3e00788bc8b735fa43218e411522391a2d6c6530c8632a4b9f8e448b57202c60b45879b2e53ac6c4447b9c1a38546e98e1d2af61a6c30a9678868b00140a4930d06891056484893724e238a2201c57d0b590eee2ce8830867f114cb4d42f388c60db20eec0872a85071e00282f3257e100c179800501ca3a9c33f92bf2a2e16dc561826703ba0eec260841508f6071c73a8e69067e1ea42da86891a5111ee6b58d7b1ae628c45dc44159ac6399472c8e5110ee54221ddc91b06f336bc0e38db483bb0bcc00280e50966093c0bd8ea70cfe545c56181dd19063c2466942f385e6309a19fc6850fd61304353823109325a84ba486bf067e2424488882d126e2314aba83bb13d10bce23d8be906f20bcc3418c3a85e71304353849908a6105417943799876161c1bc8c4f0d0a1a9c60d86bf1222117466d4379981630ec1bc891b038e30fa2c3c00505fe2fa21bcc00503970e5c26883d727a2072c63387670ee60de4018925688f75cfc351429388c60a4a214d4a116f110862478880880f129c5e044018d1655421f0c6ad2a0904d600d813485bf126416f437186e256421ebc0e313dd01d611a807487ab246c6a04085877202120bbc1770f310f4624e97e2878b1a744a343b1891e10a2185c237145904d6011813485ff05241e842dd8ae2438c2bc42a387ce490401642478b0e062e3a4857881ef532486c822a816f283411540078f4e39f2002c0f71a12001c119800505461a7405b86a703161a0c16e80cd0b8e1afc48488e10c860bfc4d540b7800e0a8c0d1869d000a03dc1198247192a2b5c06685c70c86194c1ea89ab1926327c2f380b685ff179c76184f10b2a15ec4cc42dd800a03dc59642a381ee100a002c0f7000e1aec002956f05461dec410817f22f50a8e32186531c120a8c6fc42278e8a0a14113400581ee001435d82dd0efa2a54410918085bb03dc0038407080237f20c5c0f71c1905fe3b58e2881ef0c2c07b82dd0d4e062c341817f05fe1304514417f8d0603dc16e818b02fd0c2e07b82dd0982062c0028aef19ce5ca445d92371eb6346217fcbb90d7e171c578417f800a2b9cba38ce881ef0b740c58007000a0bfc18583b101ee0f5cbf4896881ef0ec43418005271e1a9c1f088c311ca1afc2e183c501ee05fa1f0cb77076300149c784c119e619342108ceb246e489c0df85b90c8633b2185cce72fd2348a17fc007031655bc1e284010db503de04f81a32512088c21c80f685bb062c16e40b7aee620cc05b42a383463b0c2dc93ff0a02036c4fa418b87620a8c341818b000a0bfc26086a707c10bfe5558b148547062c1d882ff000e091c0028c830d062b841c880cd0b8e114c26e88bd1186238447286bf13d6198c4268ec283170ec4003800503160c2c35384c108f616f448197a70546260c49a837f0b6a48dc13080f50b5605822dec49b08a627a446188e5177239d223dc47b1b8d16ae0af80930dc511ee1c697a686170ec423d85ab120624ec454876b08a61e941c68285061516e60d185e704a64ffc11282230906036c04986008b57091c0c58cd288f7062c1d882ff048e001464289031282231435d97b7097612f463a86b50fa624720c5c00707621a0c17f80052ade062c200847b0c9a16ac2e185b91c6116ae26086a7143111ee32686531b39062e00382ff2ade091c0c58401ab364a5437180932ade23642d543b185fe001c1238005076232d435384c10b7a11ec9ca879d08021a1469483912fd22c32200cdb11686114c1c884012d8516f617f800707ae11ee0028247076232d423d864d2fd2396a23dc64d1b510f5e0d18ec327fe014406d8a6b13ea1eaa1d8c2ff000e08cc34f85bd08f616f41d883d714ed16f600382ff2ade566c94a86e3012623644f385aba90614942ba87cf0e7d11ee0d185e71d865dcc02880b7816e03b21d8c24719690bfe24d8007048e00141d881a305fe101c32189ab27fe030423d86a7054637042298917037e1eacb78447b999a5bbc481893d11c63b0465d42a389820a8a1b3c4bf18e50bfe1238005080e190c17f8cb0835b065c0d193ff0b7e06b41b34407800e55bc1d8440181f6394a17fc9a91cc10be65a8928f1ae50b7e25e972e8547240c3b589351daa48dc21c8644844f1d3c87c418b9952192c66240ff8c86364a003c2df0d0e08bc113800701ea091c00289e105462dec19386bf107611ec262890712124a9c43686a5031603fc67f8cf50afa2c6c54888b50c4a341216fc227184d0b761238c62844f089c00382a30d4e03d42608261246e22ec43c86872d42001416e972919ce16e467442dd90da130400297290795065e0ec8196844f17a4353800701ea1304130923711760014b948c0a800f091c003822713b6278416f86870d7e24244368a9b2b660b744c88cfe85bf03bc5608bed17ba307c60e80cd2929089e1238007000a089c17f84c117be0be412382ff17be1a9c16f84c10d4e1a1c1f0c9f314310bfe34382ff051e5b944368909138232fa17fca6f2f8e56dc9ae4227800a17a411388e905fe30d46048bf109320e4449242ff8d762212113cac7044e2af217ccb3d15e241fc74442df800a2b9c58685b90c790b7600282f8853716ac5ed42279596081e1f0948a838f1a0c2f241bd98f22ee463d417fafd2345a07bc1bf122d024670686870bca3852010ca3b1aad) (ReplayFast.packedGroup 6 0x9342c0949d0dbe4a4497c852118560a5c20c80711d7d050e00281431b8510160028d3887ab0014741426384c651cc20243d1894a135caa9866109410ac61c8876b019a2e1c48141438b8e001401a814312da0ac47138b59279234ec95793b10f8a0e446fa81bf14110bde0028cce8287101c002814319a2389c260849908a6577c7394143879a55bc00280850c7e330a042c0050932114cb274035810a00d40a1959f1a85050e01a8619028600d4acf808505ee0f441ea849f08f6320a1eac0352b3e02146cb43d1806a0214acf82d11b8d0bde01a959f010a2c5201ac005010a00d41ea8ea50b3900d617b945f276200d4ac686670e7100d600282f707a20214589803519de564c6d643d1800a021417b88d30d72134c9908dc485ef021431f85bd000a17a400285e505ee0f44046c00501190f46ace8b5885ef00145898d87190210f43e382f707a116f600285bd0c7e02142f4c5e9011a18560028ea5169d17a60028d95000a127c589847b190116f604285bc8bcb0014713959d1b2916f60028dc3000a1be437b4515800a370a239c34b04da02b62408f98810b186404281430b8e02b46bd88d3010902b604280ad0c32050e9d881d709a6517c34c86b304664adc7ba95ab017619f4ac384730be102b605680850286001424c83b9255e234c9d88df5087a06fc3e388ff115e22fc43142f9800a34420a1c085000a234c71340ad810a02b44698b04815b050c05680852a06234c9d88b21194606fc2d882de828702144698b2e815b001404288d316b102162de8085028617946388393097e02b43478cb483bb18fc66241438bca16f426086ab0a2a1a6404284a505f2068cad5936b072603042da84db1176230491b885704be07740a142f98b7a1aac04284a50c7e0be22f2cae10b7a02142e492bf070213043f7900b1d45172631f8b508b8f00143f788210b871c245ab45bd9aae327459680f9010a1fbc0b392bf2b560e041cf877b25d2421c684876b1c19167631f8d708a2b101c00280850fde1d32251c0051be5101e0028b5687a30e2c25f8f732775021604284071af502162038cd309460f4424c8407194602149dd923711765342251c40716b511ee355928e880f0ee420382d1082b00146bb4407880e0ee4168c81f05a1101e00283d1199e001424c86ab251e2d5a168d2952ade3a6cab987150d3e08cc35895c9292e1f041689319293a461a1e8ce292a8e0f360028e248777120413643b185ce12b4598805b065d0de61bf91a086cf28f46d7434589321722149ca9f0c6d0666256846303320a4c1d68ab3105e23f21a0c39118c503565a883911a5d02162608366800b02141a0800501a90cfe1d88520865b17642bc4327a45e25da17fc07303f10bce5a88995163d09469c394c904a10b8e87682bf1f7d0a363af867c825b0e34096828508f2101a141c63f179909de15e826a838f537c28a41bd8b4a14a40b2c07d02b105260ec907c810b021406a40ff8ece5522042c1490d4e071c0028085072e1a1c07f8165037a12b45bd86bf10c224220dec0ff037a05940a481c71c521a9c3438b7b0d7e24244888937118a49c42c341bd82ca021400280ff0292071c1718d970d0e1a9c5bd84150d7d05960a481c7000a02141cb8277013e130422e83d081ff071c0a48005010a0b9c34384b509a2072c146816516f606f46be80ff098a0cb435a8b471526351c19341bd838e052434386a7010a00141cb82e702ca2dec35f890911c2229c436828d039612d4251864d12ee5c9c060817b2b520cbc5d58b07050605dc23d4165800a02141468277072e072c0a481c7013e13042de83cd07a10526002808502920b9c1cb8277013e05940de8c7707ae13449e8864d18ce0b8c64c8c412dcd06f60b28005010a05241cb81c705e606f432a84ad05c60bfca7588bd2342334a17fc64d191906f60e38165000a02140a4828d039606f2179c165000a02140a482e7072e09dc04f81c709a20bcc0de83d703524f446338c41044506f663a94eb0b3a06f2179c00502922a44171864318fd0b8e1cb82f282cb05940028085029232720b2c08505c61aec4108345000a05240b242e3800a02140a4828d02cb32fc64883bb0d0102465488466810b024448d81650c8602141bc41658122001417f8643010a320a048c5c30b8e09dc0e3864d094602441bf81651c3a0cfc0808e6882cb131c0e3868702ca131c0e384a307720cfc321978d05c604042338a911786393a048c1c7013e16f404845c784ee170c0e3809f0b8e19346b985c30772190c6ab837f038e1304bc682e308ce2a445e18d608b8f355c2dec4c10b79170e32185c3193a071c32185c318e219341dc8687097e5ca445e88c310da2394b93817b198a09dc944868108ce2a4465d45c3877209dca2f973f255e042c087898f04fa119c94445bd88a60f422d6c467045513a615e843484ef194c2d684e904ed16e6405863684ef16f42dc8e030d4e071c3438203093a1304725864d14fe031491b9247244e1f9c13b9269265516e62de8e03038e1934251800509a20b9c1cb84c108a60cfc2dc83d101ea57ca274c6530b5a16f43538005038e1a1c14681cb09d21afc48888c51afe4cac70145bd800a0524654433f8d4e130419f45ad8ca616b432180851b4516b63298e030b5a071c353868716ee230c47284e90d7d)))) (q (q (ReplayFast.packedGroup 6 0x30c223bd6a3001d0cb66df8005065a370a007c4c10d2612749958917001e22ea196c6b104a61efc2e986471b45094e31f8db88313174c9b54109800a551c00b40ad806a26acae080ad2b7d03b601a89ab2e7e094c0768109006a26ac196869903110cb601a89ab02121a649cc80ed065a10f412984670e9e1df43a8443d963a28ac3c1425381da0cb4084803513561abc34c86c92732050c04e856d0ac615a412990d90ef61df4390878308ce27b44ee82790833202c17883e4878b11dc63e87a31909047e3278cc481db00d44d58109078a042407681432cfe00d44d586af26be4b3434c811f09a208cc20c843d03ca079c10d929d133218b440e90470f11106608480ed028659fc01a89ab0d5e4d7c966832d0d324e64129877d046610640f2821b253a2cd413c4419821203b40a1803513561a647cc8483023e08a420c846688ef1e9459144418fc6448a20cc4d1163a1f4c44743bf8d5a26fa125c64f1c3903b6084803513561a649cc85d7006a26ac076843d03ce119c01a89ab01da10f40f381e502121abc34c9399065a094c0a186c90456067c4fa824b297e120424283a307320e0423b424b8efa08cc12592fb016a106450f84d107020e7cac184410fce1f6c1df86171fed11068ee87e123d510f60848699006a26ac9cc8561045218e4209c7d308cd03b608480ed006a26ac1e2c699082503b61968109006a26ac35786992732094c0764279887a1102129c1a30bce3b0c1e2855b0c6503b6196877d006a26ac07681e708ce1d42076c109006a26ac34c82792732088c114819f01da52fc242825308cd11de81584a084a71f4c129831316fd03b61148223033e050c12580ed016a11dc23344a18efa1dec99f900b23cd11de11981090d3208a40a184cd125a09441d1837307023f6a220ce9d23fa1f84911443d8f3a1f6c74e87e723fd104e2eb9398865b0b44084c413104200d44d5956f02121af494a869f02860cb47c68d78865b1ad411994970f8248fc98c41098212104a0c4c5e715f629aa084c821000a566c0c4821f087255bc19686d3252a03040a1803513565cfc21e8e011a26368459b8ca71c7a272c3d388bd1132229c084443d8bb60b0a20cc80d0fa654321e8c7dd00010cb6acd956f0312087c46c832c8313050c02783d107460f340c48419223506260028b1303122bd220cc0051eb104260028d131b422cdc1c88108882700142e143d1800a598422b8d9486831ad42dc42ada43a14d490942798326076c1114265a9661f220a1c1430d3200d44d58265003a006c4d1939904a6175c23389dc84a71f4ca4185d68287050c15884068287101c15183cd028600d44d582330d6a55bc5ba82791af21dcc1294279800a25b4b3082f7000a08cc2598b070f261a7c15187f90d6a0b9c5ba87c106161c74a538421066e1f4c1bf89b309ba520c45d92372916399c3278e3484a70f9497c82ad252a17b406f8a568287050c15880050966094c0a18b1316022cac5a78b59097e114c1c39266828700146bb8005080e0f341c5803513561ad4b9f9295018209e421e84dd028623046598929197909e6002959b03264a544d9869f006a26ac3e984cd290609e472483a122450a8e0028708828700141c580f917ae5b0a01ac143006a567c15182b1800a1d32151c63f0c29050eace8034828322ec91b80d5a91636d201ac03502861a642eb936a806b05040a180d505a21dec5128341006a0a8cad588b9269a2c546e383d120de03ec6da4035828600d4a818363033e02742d642a382860b4406a82b105450f466288c7b277a31e2158c2d10efa28943bd917707a218fc3f38ceb056236a21e8c63f1b750d065848d991b1a363c9de8ce28283050c01a86190d3212cc26f923104661ac4583814102ee5614ad74141846612cc58384d10d62099400e92bf24620b9c34c814125e2104c2f895ae85472c5c5878ad3161a2c4424f857d08ed074e35987b28283099491889a301be007415140d58282050c34c82d101aa4afc9b581d30942110422987a5094a10641a080d9097a0f4463144a595c21e9406c924b115a24dc80593248883128406a81430d324dac0e98141193a2cb406c83a70882492ca9f88ad01f624dc47d868f1c0912860a182d10282035434c936b03a6106466941d3828656ac95f81a305a200d430c8a892f4a0d8c2eb939f0256014456e861303a6569206ac14305a205042ce8167006a08ec22987a50c7e172425080d5145e34bc25e83d089430ed42524419ad8e03620a0c1432a061a6425084190282171c95f83a304a216f46318d210d1e5dea2e3c141083212840a182d10efa00d4a818453094a171c1c897d28b8f318c4448d2e894b1e942298699046612cc58384df074a05ec31f965f2a42229434792371c9a522c6574141883212840b392bf1a120e3c14281411c1911de35582310fd611da20cc4a50942050c1688699006a186420c83a304a234f42dec3912cc5167631f8e7c88331ac42648699046612cc173826524624afc58392f1003a0a940f185f10cfa527494892f90a421064b3644a582860b4471444a18286540c57084a1165a129457b84c108a61e94ba697b7050a499c45e8b511132229c4af95aa894b050c1688b5a8943050c358803509921a6430c823309660b9c1329231257e268c58384df25e2006c00e82a50be2) (q (ReplayFast.packedGroup 6 0x101c3498b2d2ef60354255886d126e21443fa94f7060a2d4457b88c913022d5421c92630d56003a35dc4070d262cb4bbd84c10956254c7d184db16a222ec45e88c9246e21b45aa8f0524c61aac52d46a78216517a352c14d28bd1a8eae08c13029e19ac9aa469da8be042c9d881d70a1a2344a7486a10d161d3c1cd869c8d43517c08593b103ae143446886b30f7e0dec3a7869d9ff6150c2ac91e28d174ec40eb945f02161434a7484e911a2540c3a784ed00aa248c2d6419f87d21acc34c86e3033e2434bae4689adb22f3a332c6b32fb9031634985f30ce21a8430880c52ac913960a280b6868f070416f834711761994b5744a7abe2266c9ec440182f61002211c237132e108c272430f894e55e41874687a13a3f145fa92608d0b337c3b58d628d07322465a468197ee53cc61d42059dce3a441028ef88cb7196ca9346618b2616ec2c341a1875a56340d08ac3095e2252300c3cd0d020234203451588be0f32279d113058e3f42246c3a1087b005c410433d895a125487a805b01c60cf21e5c2f70b3a192c2518b6507990d9e071971e869b12b4b03433d89063fd213dc21d0c01098624f954c84a71054984859283570ae40d59112838f152c33041ab842e083489c93b7219d066e310915281ab145406a833c806703546e3803311a6320a0a0c203047657aa06ac0d5174203fc3248dbe81ff03545d080331906365c07f8db92b965a0c6c440ff8a2a365c0198c830ede362425e80d508d2179c11a869513322e8422f84d30d664ec4a2f961903d602ec0168afb03fe015413d8a7b18161e743ac40d58066320c06a973f1b7d03561298033190614540cd8e8a8067050406a40098bce1a5c357848d006606ac33e875b00120f941a691870e6e514a06ac0ff162a365c1688c0b01aa21e4436836681ab03fc58a80d51b2d03fe6cb82d101fe2e840e38dbf05a2302c24e9262838f2e8460585152afe36e40db90ac81ff071c6788d9705a2302c1188515065a1abcabf8db90d961b246d7868d1b6a16d42e986970d5a15f46d18dc709e61fac50880c1087a25642fb8bb111ea21fc46f80ff1b6a1ab46cb82d1065a130498482611a8603d41e5443d9b6a1ab42da8d9705a20cb4260886b10e248dc471930904c255246a180f50ece0f2e1cb843c838f365c1688c0b0a2a0f2c5d0832d2afe36e43658daf1b6a174c0698e8f038e368a1e5c2d11816145410183cb1b7e55fc6dc81b71b5e0614069902d2f0e36bc6dc8da329425e021e5cd9709820b4460589b510f221b41e54005800a31ba340c0052cc1082e002820a82d700140b54017800a005a061c0050185199e0028f308cc700147244661800a277a32fc00526c1196600292a88b9700142e54655800a19622e8c0050ba1173e00285ce8ca700146ea464d800a390a325c0051cfd19160028d948b7f00145e94593800a39c22c3c0051cc50fe60028e7a85a300146e1954705a103e622281c109820e2c07c83f885a300146e18d971b8e127c26086b105a22e840a0845f24c627a4b518dbf117636e498692370b7e362458a88971b690b460028dc30d620b440a0859329ce161a0cdc19b0c8a09a4325419b8336192e0a08c8283372c54326819b1b2e192c605464d935600d46058d97162a192e0028dc32a06362425e899d1b5d19160028dc30d2a0504641876d16520cb46cb4593800a17246e14587800a371c6e186991d4e33c46dc830d126a24f447185870c7e36fa2c3c0051b8e1a2c3f582311b864e642da8db51b5e289435685928283161c0a08d970c8a001440f8dc28b0f00146cb8dc3181612743258db90b0e2e8422f926313d236fc45e88c9103e371a2c3c0050c9636e46cb8c0b0282370c196881f1522161c6e3464b800a365c60581410982370c40f8dc70b0e302c6cb96a32ac6461421c817b17420e741964645800a370c35884c11b8e1a647538cf10b7e36e41c68fa28b7f00146e186991d4e371c3258d890b7e2e8422f86452f4116fead581a30f7e16fc0a982228c9700146e186991d4e371c24f97450c8b22f449b87f0828300146cb8dc3162a207c6e3864508be0504bd04645800a365c6e1881f1b8e2e8407686451815161e0028d970982370c6c4858716ca111c45e8dbf2d4623246dc464589821174b51800f0d5a36d2321c5f50a110cfe19f92f88c7b25847eb463781660514ada462585ce592c93d45c98d32493407642938fa60a4a21ec5c905ce056421e95f28c2f24bc4fa45b38f9e52ea12ec5b304b91856615856726fd17a638694428bcb1274a1995148bb71344a584133a23604cc81a45c9890246622e3c0051f8a430c114820d0185170e34c8eda8b7b5e4c0028017142d098e0e692371156098a2cec00518951296aa384b8867b551c6e3432d865a04242528e81000a39fc3f58453093231241179271126a250445588c52656332ca8194e9276237c446a8d75037e0e9ca77833d05bd12960028109094a3a0c25281090d6218fc73e87bf0ac3174c3238e4a894b0cb408484a50ac216742dcd793142d1676002845324e22504462932b199d158625292710c7e24d445585612a0616746f693b10f8e59722cec6b32a060fa43df945f0216053413e85ac8ac3114c252927112822314995863f198a1a549b585d30c8e32a2252c00518961286250863f18851286be885d30c8e) (ReplayFast.packedGroup 6 0x46fc04c809328de027c180815102ae2b0c1168463043a09ec0e7866b26d60f2a116c02b0132024ca37809f060205440ab84ad07d608b4970811a877b0ba406e80bf0afe2b52185c0930132054c0a68a490a190bce6138269189109ce62187a3189d03161e6881f1c5100ae7068009805609cc61d80090186089c063858705e6047465a830b1ac61344421845f1cca0314bd0430b8012030c22f8227018e161c1398c3b05e6047465a89750d5a394208ec5e70d5e134c40993112c323b5c08e42f385e6377c00480c308be396498686590de65a8c06a84c1108232d2179ce5904e630ec00480c3044e031c2c396831cca12dc32c883d18c2358c07c8cb484e709cc01580090186161c32c957f0ca23962139c02b0012030c2c3845f230a396446488bd2f422a3465a876f1bbd089e2c382270ba609ca113c587044e5f4472c42738012030c32b8e2e83ef1a54358944525ae2c7437387cf06163d1c0fb8752844f002432880c28057397c2ef8009844e09cc7328e0d1bbe12f42c3802b01aa567c00484472d463962139d5470b0d089e01580d51c1a220c72f845d0b0e00ac06a959f1876080ca8184cd196a0dbc26086ab08ee3992062c8bb246e522c728402b8772383406a85870056031461d86992a4a34841348e5f2732174c7178251044d00ae1798e5f0b0e0ef4a818cb50d56130406385c91876515c73282732a5e34842da8e5101920e4401543bd85e6397c2c385c9001218fc72c42f38b0e172461d82f3196a540c6ef8009132a3962179c2f308a6031c24c84c109aa22ec91b8f5b1ca10bce2c380c70b9230ec1c8838b1a42358c26895bf09ce32d43698e64818b035411d832d018a12ec26095bf196903162c394572a8e3992004ce0d1bbe30ec06280d5097a515c32c84bd28ae39942c38e8b196a5b1c0048e5e818b377c7068447097a30ec2c380c505e63a2c98a8cb51cca1d645b2879d2f7e26aa179ce511c1a12742239287117a21b445d9237018a031c0d485870d2a12f4179948b1c5e32d411a86b326aa0e4c32c84d30c2a1d6493688511dd611043ce8767018234849a08f3d0ea1031622385870d2a12f424e80c505e64a1c71788bb0ba619949cc9237196a3bb472f40c583520ee42c38695093a080c745931529ce32d40628e6485e7111c24e9287117a19642c388c90c8e397a175c6b109160b9c1758aa32961047e08f8ca883bb0774665429b8d261fac11788bb053622f2134c64901860a0c20382f30b3a09a417b42f3880e0a0c34a82f304d255bcb498ea52b5632fc669936b196a318c06a80c10b6a130a179c283080e2fa4a748665180230c41c386a085070bcc32383bd0c920a0a1dec3bd0c7e38fa1dec1dd040612841de8619065a1aac2e9809f2a5e4dac337867f16ca158432081bf044608a40bd84632ac637da320c49d0982245c12f843910f25fc411545619bda396473e846312e608a40318d2f03c6076492f807a83bb18642b085df03ba0fa4359863f09a64ec4a2f812b03ae042c486850d0c8238fc2e995c70aee140c6154641a9d235cc298869d0d1621722efc6490185158600b82f707f216e432085be894318fc25044af8b720bda250c4a1198a0fe4a2c85d30c8e38fa250c23b080f19241dec3bd2a8e0fee1de83fb189e1a642b0936a87f70ef425083bd07ca035422980c307f606b451787c72ce50feea9280d50c7e130469796cf071a3a8a1f2d59f01850ef635582310b3a16fc00b83d50fd6127c188924d13ca19fc2c383f90bbe15f42c94311802e208406a829f05e718fc1fc429f802e0f5424f84c104625a4c0d195ab0b0e197c3bd8405217603044818a27127a11f41de831083875e8462740d1802e0f52063c407018e551c5ad40c783862b84a2f84d3276206fc1798b1f16820f9406a84af16aa1f1c31f8b511d4a2b2c3478b2d088e12f424f81c315c208d494386e512e60fec93688bb0f421e7c57b80d1018e1da4455840b08120e941d49257053e2c0a257cb2d088e12f424f8407250e5a8c45e8b5111923a9456543e596821a3c0df8b2d03862b8411a840707ca23ec5a889350d2a22acaaa88ff16aa1f142f38d1d13310f960e18ae10c7e27645aa81e115710bce0e18ae12762077cae586f71571070e2578b55165a13041f28ab903860ee420380ed1596515c5ad881f261a002417944af880e1ac459684c107ca2ae40e180351596515c5ad86972a890f9637b83e5165906e62f385ef03710f9620383e516b6070c22886bf163e1bcc5a887d30ea606fc25746bf838611441f28b5b0d770704257c7a50cb50f96aa384068387035420381c31572567c5968acb0d76101c06a8b2d0db61ac434b881f096220f440387b70f6a1d0c5818b51163e18fc2238b550d8a16d41f28af70c762d2a1f2c407103e1ac43b88b4107ca1d545a541c38db61e7406a86bf159612bc596845f0386196c5ad87b70ca22d4232dc49f2f42245c32d88bc8387117c2608407037e07040e18b1f16aa1f4c3a1875316b65a8c5a846bf8db603543288b510f6e1afc5ad46f78c922d5235dc6bb16b51b6e596840701aa1b8c36d8b5a8dc71a5c40246db89820354203849f0d762b2cacf8ab908be498cb5186db16a9170e25794bf0b86517c1fe93b08db71fb45a846d38982515a35fcb2d0d771aec45e86bd88ba4caa35dc6bb06fe))) (q (ReplayFast.packedGroup 6 0x8c2c0418f8ba64b840aa815702260774a928053072e07dca2585090a161a54388871b031e1b24abf867103f618447578a5f095a18541f6418f8a161c6c90f85090d2a512c97086c104d6063cb9981fa831f07fc0c7925284d718143e1857f2fd907de008805509de4e740ff841f03ee248c23641f783ee596a089c053046a1acc0898155029e174c988826b04de4b84245818f099610a4a258695002634342f3957f14ae50a2089c11304ee1acc11a80530d4e11ac23686d1099612b41d6805528a20fcc2c0871b2a5e073c7af86072d4d044ea2f80532a4a07740a586b30f7e07fc08993b084ef1c7c02b86cd26a9092e89a91310cce419203dc46b00f611b2122c59f23e9077602980c2839f13345d341b19e022ccc0ad418f890252420c5d1f123ee163482d405b80b62282074c299042608247dd40619cb62564622405980b219443248e1880b3016425f84c10ca231aa02cc49f09ae22f4436882b05e5014e0308053039e0e5c02c85d32e7e0fa4a81896f025615da02cc06100a6174ca928059039e0e5c1bf80e9180231c46ab8d73093a2e2c346824481d30164074818b03220184a9280e90316014c02c81cf072e0dfc5c586b105e612742e986c72a8e19fc26d88bb117a48dc436822d198a3e8c669418b895a018402985d30d9601640e783970d5e4e648df866b0cde1a5c0c781e504ea056c0b9925f036208ac0c5849514be075497193c50ae218c440e418b895a2034319852303160cdc27b97108363086c0d886330a460774244824b0317527c145818a849712b419b84f707e507762568f71103a0cdc90f9442836320343188f710aee0d349e1418fa73219bc33591bf0d5e12b4365822324ee18d41f581a50a4a20344f140e980a601842e995250362119c074832d03ce1f4c1f540e980b2014c03095250362119c21c80d50ba60dfc70e8c27193a131c0749271253218fc9b5893508fa0e9471186690fa6227c0c741b180c2014c2e9952500b2073c1cb822b045205b4b4881bb04ea06c2029c05900a6092c701405380b209dc0298091850639e2029c05900a6073c030892304ee07741f485290e9e13b404841dd85ba01641cb81cf00c209dc015837f17160aac0ee42dd84ee0184a9282f284ef014c030952500b2073c1cb837f0ff600ac491827705ba193c61842dd8ff600ac13b8b8b023e0aae24e84db117a21b44ac817b0456088c21c81bf122e1ab4aa38fa31ce909de5c58e3f1ae6310c1e08a81093a1a4430e84db2a8e220c45e8e7d1bda24dc3fa829d0b224422029c0612a4a01641cb832d01aa1a8c24c8b8b00a633146b9844f129239a2029c39706fe073c02c80612a4a0cb435182dd0c3a144401580d504ee2e2c3a7805327320b0c34b8509105217d411581e708720aac933835119a5014e5c580d5093216d4029843909ae22ec45e92a710da4d445f48c01187e1ab4080840280a708ac114816d0376014c75f42dd865a1d3c06a827709da142441485f50cb208aa155cc4f180228bcb378c4284ef38fc65483511861091626d88bb117a48dc436822d89825b9412280c102f6353c0ad409185063912030c39706fe005c2dc830080b301640d4816b034601841968e230d625f743238e0280c3016403081a90121018602c81a902d61a540d181a7039e0e5c1148061065a4e6c2f381e503ce174c155874f148a3afa030c05903520e5c03040e9aa8e38a2030c16b0d2a4dac2e9814f0e9e018470180d51aae385464e874508ae04048464059839e088c074869504ee19b41cb837f00b22c2c085830080b303a434a8059045a0e5c217427781d21a5402c822d039e0e5c1bf80dd05d2088a074c059045a073c1cb837f01d2037411182bd06021ac4bee40e980b2062413b8059045a073c1cb816b01d2088c231836705ba5c5430885eb085e006c585810b040110be1bf82e9857a0c0216ec01702d620841cb80e908c6560c25681cf0f62298c16e84e902b6159c08142dd8036008c1748201066e24340ea82dc86cf05ac02c80e9039e088c2568017045a179c4fa861104720ba453183370d6a50a216ec42f017d09deae9860f0ce219dc02c97dd045a073c1cb837f05ba053c585827706010b7616e815a845b073c1cb80130022038c280836702d61a542e984c280b308b4aa3805889874d545a44059845a158402c806186f64d5202cc1cf045a158426180e3072e161c02c8f4f00c2183c3c8968880b3088c11580590c06184432c928d0c2d19660f384668c2f0fdc20d8f0e8c07179c30183f70e9e185620f8b888b0f0044111822b002a12b414484630e9e080415586af0bce15fc19b94291e5a3c541638e908aff124c65c422d802e08b22b0c69b0d2a08b2261c109098608b63a7822c89871ac4bb381cf0f7e1d3c0a78155044619dc0ba8b0b005a01fc26181cf044605d43df8155029e19dc585802d03c616b2261c22b2d623c3a0e7c3cb039e055ca9744a1865a2a52203c66d1c650fae538939880830104ac141cf8796055c0e7936a855b0abc5584267823600aa0e7c09f02ae05440a583cb0d961ac43df8267013219b42848b0b07d61694156814b039d0ab63a7832d0efa2a54701874505590fae33585ab13ea290c3368a710c2e20721e5c09f0e9e005c04f822c86030bdc06883cd082a05f42c9422d9042198c8b941cf8a1a) (q (ReplayFast.packedGroup 6 0x40c2df4027a55e1ae40878027018d043e2df82f9021d05ae7b38348815f05ac04680c7002e02ba0b5c08d018e034406b85bf0342167495782f71106192c35583cd07720a0c2f9845d001d04069d882f701a2035400b83cd08a20402087c59d011a03540c181250406035c22a80890d0d040eae586490c95035e1e6843901ae031c04680d50932040c17b84c113d222ec91b810e8207040c9d841138982043e7ad85928207035c21c81bf020616fc0f3846303be26ac06a82f709321aac48b4103837e035c0638439011a035424c810303e6038c17b41038c9226aa071c9170d5a164a06bc0e305ee005c06b81030b7e2084986864b06220cb2081c0e305ee034400b84390203127cbc889c30c95035e07182f701a2127c00b8463104216fc93180d681c74ec400b841f279102be1ea83cd093e208428a913f015e0bdcbc880d7a61a192a057ccd9276901ee2be85bb0b2901ae049827a800f1e9400340678016027c272816080cb52a487c91a321e10186264952880b7000c1cd40598b1a4b6c4a185d080a7231c53d80552e65010610a9130801b07cc006403b819603345fb4025895a000c035828907fe0cba010d2c71e022072005c09f0ba6058a002c0050aaa154c29d901a800b0a442ac85432429000e0028235000605ac1cb945f09a6042c087805b001500160018053072e0dfc06183cd01a2116c002849f09aa22ec91b825305ed002e012830706f61234079921f03624cd408140038006010400583972a4a07741bf874f0d625f74a978461007638a464e80211c3a2954613403b80762fa461f8c0102fa313a01dcb8b093a135445d88bd246e21b4a8a8cc51ae64c2473440038076000c04a8151008254bc1cb805300b2099c18c832500ce075403d82ac800700ec020805303ba0164001877f00ca118403040658076052c0a880412a5e014c0ee8059024a380c22d802b02360c6403381d500f614ac125913280c301842358b1d0b4a5d82030d133226a1524897403b80061dfc02086b100a60e5c030818f0076056c2669605103901061cb805303ba000c3bf81570ba61d3c358806100825bac9c440418d62018418a832100ca247c02084610b8d019623689fd00f60f7c10240619e1e3374192831508da11ac03d828b0cf6073a005c37b0d6608d41cb805300b2000c3bf945f09a600949d88f4700f22094005874f1e1e1e2418a8f4b08d9002e9d88f470a5e00942b840038d6201640ee8053072e0494089800300c20404057916d00ca035c38990fd1d6e038c4668fd1001623cc0a590230b95035e7998c2b091601ec1e440af8b6a54bc029839705ea049490f93351e5a510c8b5858b031e06c481e803d2eae233442480d7015e41b40a58f0f03ee3372080d149228a487c99a40618a6201848a4858922890186298854b0a66002c90f806126463f32030d323288e454a005d16d1fa2424c8ab4003822607741cb82f5020206ac0d98549024a054403090410006002c82641b39e6616d41cb8fd109e6038c16d90fd22720c8c18a8321125a00ea0d5c5b503560e5c90f952f288600ac4be858b06463f3c16990fa83570e5c90f952f00b205440d9802a831f014c0a8831706464e2417d807a8203044c02c80531e3e45240808fc71666442415d82c521e607dc89741018b6a04043a08059010e15e2080c5b52a5e01641cb81ab0202063c7e34101872e487c2da8151029600940d9810120cd06ae2ab853d1f8e511c8a0411380b20e5c08991492286487c0ab85d326463f1c8a2818f9e3e0b4c16d82c721e644bc13b9108822701641cb8113243e063ca9781d10a6206ac99a915e83a30e5c90f81d12646457a0e8c1ab0aa214dc7e5944722a106ae1cb921f05ea04940d5903b036200f488681b303a2233442480d7015e41ac0a582c71f9506cea21811a835705441918fcb05a643da0c7c02b0226174c1bd8397243e055c0aa814f035615340c782d305b60b1c0d9902f1d6240c481a8277862a0c8449695388367174c2c28ca91aba0f8471b418f872e487c991814f02aa055c7d98fb5020216440c78fce83574c8c7e6903d20da153c99181010b2245ac0c7c325155a3c3a089c39722c6055c0aa814f0ba60dec7e8904120e2044c2a8874f22d9044e080859122ea0c9487e82b905a6444c2fc916c8203356471581011941038e0d582d322d901962c5858d22ea0ca48204061829605440ab812522c641048388061007a163405790cf01ae019442288490daa208a030c12502a2052c039904120e200f42c680af01ae21144249329119a4b6c8b6909325ea444c8ab853328b90166358818f0f7e527c07180532a4a06dc256860b268a05bc1f6843902260e5c02a86c70d9a487c34b817b03ba0dfc2358b1d00b238a426e88bd10da194403040e3831e014c1cb80e303661ac42e6846d1e9e012c36387bf0d9a142455886dd012a0aba135c66b235d06ce0d984ad01c605440c7840702962c2c13583f107de4b841d7812884d7012c9b841b381c6063c025805308d609ac9b881b284d75f44a4f40e38226063c0ee81ff072e014c13597d108d6527c07181b302b605ccb8c426b88da07fa0fbc31500f5038e07183232e3206ce2568b9a831f174c970815502ae0774a928053031e03a402a8829299a181428586950dbe18f4360857f066e121c256867d0366) (ReplayFast.packedGroup 6 0x41622e800d1bae13249e881991776375c92c82331862041499588bb246e00c43b389b50892044c2f18e3e822722f46eb9259046630c47228e3f1192392a082cdd724b208cc618849d00621d9c337867909924f440cc82e7181e2dbc22d84d9089222f465285e319561a4c5ed4103851e2aec56d410181d2030a07ec6730d9103e622d84550c89035e260812501f230c406b800d081a172440f80c31c96117c347977b2d4634a4bcc82d11c7e1e743f689aa81af049415185c90186117c6ae812512ea035c35589aa81f31274260951f11ee356a071c62122b1035e98680f91bad0346a9280cdab3e050a05ec6af04d6017a057c50b2ea61422042c0850d6a106c03f8a530b664f62046c77d17110216a18841b2b064b1c03f8105276e02342bb8085000202bc32687c70ca502be2689566811b106c10e976b2ef207ecbc98bf4810b4edc20d85310bc20012033c1bb0445001e00380d480c301f46a694fc80bb174c033405b87ae13440e593d118ce47643c28c6900ba313c01581cb09a20f5c9e88c6723b21e1463482e700060dcc25683bd00b60184006805d187e01fc7a28083184e1a3c2be87eb0d6228bc5f482310d5a021445b85dd0c6a0bca042c49f127e0bcc3f9813704e61e74bdf80c280bb01740e58e7500ba0f5c26893d118ce0b9c0018373039612b41de805b00fe3d140308de71c2a32fc2218cf680bb0f5c26893d118ce0b9c0018373039612b41de805b00fe0184b1b91d90c4a03043c3805d005615f4042876706620a2c3a491e5231a11ac1ca40858d26214443888e307b6166202ec1cb1cca072c714849d09a20b9c00183d727a2319c25683bd00b601848ec862501822e5443688bd2e8a37da02dc4270679013e9d8807928bd005ebc98914801f02f424a400d802e105400680c72f26003406380d100b60f3404284a3001e16fc21f86bb05ed003602d83cd010a128c25e800f0b7e474c45d9237001a044c17b400d879a003c2df805b010a128c25e91d3117a229c45d88ab024a126421f83a7077208d40068405072209042ce82b1009e1a7c23489f1030e1ae432583f90bce00ac2ec86610cfa03347c18f7f21ee4164458955d05fa47da006c3cd001e16fc02d8085094612f48e988bb1156003432581c52aa900361588017082a1adc2d983cd0546003c2df805b010a128c25e91d3117a229c0928499087e0e9c1dc805d08d216744cf83f90bb219840068a3323f21f2c3ed91fa801b3dfc7c1869f00ea12d41dc87f90f5a1b64a5382a7001a095c00e87811d09017625e843f0011005e1e6805d002e0bda02ec05b0932021425184bd001e16fc21f83a7068e0e2c12d80c70fd6034200bc017079a02341c580c701a2021425184bd001e16fc02d843f2f3a0172046c017010a128c1e684bd001e16fc02d843f011a031c068867500b902361e68017015e164c269823506760214251805b074e0ee400785bf024a0a8c07e8847068a22ec45e889f114e02347a388210f9e1f2cb3a899f096a269c1fc94510d3629d2046c33b010a128c25e805b0772003c2df877f28220d4c1db82e12c9a12541ea84b3011902be02d80850946003c2df864b0f8e219a046c6750b39005e1e680850946016c00785bf080a10fc32e88bb113e22f41e680850946016c00785bf080a0e0c1a382f709a61ae424c84bd087e0e9c1dc80171dfe4dea00bc33b122a1dfc07984691042005c1cf8f6b02d5016e06a808d018e005c00785bf010a128c1e684452b1e0214235800f801e035c063400f879a003c06a80850946016c0718a4d05ee131406880af28ae1672057c00f01aa016c0718a4d05ee034404284a30b6e101468d8226801f0214251805b01c6293417b84c501a202bc21c83cd2d4602bc1e683b900b6038c52682f70b261ab4068843904060fe400789e50b39038e00b80850946192c1e68103095d0176071859c80b710f420a805d010a128c105829d00b6473202ec101002e05f4325882100b905f61e68101010a245417b8103094504060808085015e128cbc982f7098a034421c8203079a119c2c983b90d5a258c23b859c82035e4c17b864b010a128c08183cc815f02bc0be84150202063c042940d06c20d7c1e684a30886419489c91310b52164a080c1010796031a0c7c101018e05f420a84d1002e291c66e87131042205a0bec101018e16f417b8101018e02bc0018405010a128c1e684470c76164a081c447124e09a2057c0af0203049406bc08d01da0f34300859d010a128c25e8009af5e0022057c0c7002e02bc1e6808509462084a1240af81a2035c2ce8693015e03541e6849f010a128c25e81012e8a49b48e288bd060a2604202410188ba0f3206bc0af01aa005c1e68203047608843fe864b07f60bda057c3cd01a2127c3f58085094612f41d3843b01ae16740718405015e24d449d89411152231416f865d082a1344bc982f7046222c41708ed304c61e743d4864b272a0fe2071c0d1010a128c07296930966093c20083f881af0f341dc80d104761a4c196973f2ef60bda057c0d11206089a042c0af01aa040c17b83cd01ae021406340d7815e03541e6849902060bdc06b85bf020211440df80e281af05f42ce810305ee02bc06a80d701a2005c1e6882108a60a7c367417d81a2040c17b83cd098202bca2b80d4821f1a3c0154103a55e))))) (q (q (q (ReplayFast.packedGroup 6 0x66ca1f821f0ade0c4cbe680ab12620ca431082bb217d0ca615d910a8627118c04f89ab027a087409b83c50efa038a157c13d001a087410f874f013e15942b5856d04d629744d590c727a64fe423195030c26551c14ac3c501c7038c868413d827a1d3c14a813d001a087c157826b06310c26358800c855f0c4c09e82950096003410f809302a6055c534850b25c20c5436e86770bd6143418482af264d0c4e09e85d6852b0a5409e874e852b02bc09e85a5065d02be09e800d043e02bc10e800d027a0ca4188874f0d5e0cbca6c92c90a560c4c36e8729066a02640ab830b052a4c9a19ac13d0e9e0cbc29592c92d9609ec19a432f865e454c1539144868b0b4c1509142867b07cc8af433ba29e0b4c8b9433584b64c9a057c04b015d0cbe15682d322810ca63358a7129b229720a1c5630abe15944aa413d813e031c0358439010e0ca409e843900d60ca41c9849d0982050a194cc2707260efc61f413d8056385406580fb0b7604f44298855246e21b4192cbc51eb50c8634a95d30d5e46242af826b0c690c6602583150a110c5e18b82ab054e483a18bd20b03e6485a18ac6952ecd0c46357826b14860faa07ec66d01f90c26633858284c71abc131951880d700342e4821f0d32137c24192cd02a6036c135806a860f087c10e800d02f21acc13684cf17aa0d2a182d053208a0aec82a41798d6609b4244834b01320534486826b02f1066e0cd90ca860314c42e542fd8a62195217bc5310ba10bd629885ce85df14c427a42e98a6213ea170c53109f10b7e298851e85bb14c428c42db8a62146a004c54f00110b4e2a6800885a3152400442c78aaa0022162c64700110b0e2a280088563150c00442ad8a820022155c53b00110a9e29a80088547156400442a18aa6002214fc74500110a4e35a8292853b3b7407640598a9201620e3d4a10d1100de01b81c68533080c617419f8326067a148c4830841005e9578016851f04942e4428b83960d72144c62d0f290a0e371800c84f71ad42d9427786de003213ac1cb2e2509ce2648368817702ec17742698b4a5cb40ef42638d2a1d4c2f397330e76183c96b80112a7507ce2a38008836b05cc0f981b484b70e6c00183a084af1d8c33e408b81160022081c77b02061a0c81f42538d9a4e62127c3fd03fd092e1c983891aad09061c38d7283f301ccafd938103f1089e11581ff0185088603c925e8203088c080420b8cf219dc317862b086d0816aae8581017605620fbc00304ea319c0af41f38046007409141df858615e400441dd80121d3c1614091812238720e8c58f28d9073e2c5802a83971a5c00640a5809201dca6c85a521261abc0e584ad014a029c0af91bf005a0c2c92f83bd0cee0cd44ad87f904f1072e29586dd152d071628980088367113460641b188c211742258ba2811f023c00440058aee001400441ab8316415c2c59058834315cc4c28008833313b4004418f8cae00220c3d3d1033100260048e0281ff55fc00640d7819654aa019c5e72851002606b8187186203fc004800d081a35740158ca9097e134c54585c31c96219401940d7831e002406b802a831f03fc063418781fe031c015817d947a21b445e970c8287135445e886d147a00aa07fc0ff026f551c00640ff81fe00247258d5d1a2a25fc015412d88be179207fc00d2a4a30c400180ff0012357472584bf0d2634a43a7844081ff00241c38d5c801300241c6800d09a204b44218e4b01fe130400484e1005504b66188009001a04dc2688e4b00560dbc09680d4826f04dc2da80090d2600ac71b876b1d1e034ca704137805600241c680ff098200240828b93117a24dc4818e4a820b54bc00640ff9952003400494e901fe04146188e4b05ea49e400685c301da2e7426e88bd126e228c5dd8e3f023a4922082c0ff001a002417a94e924f2126c0638e4b01924a0c3498eeb1f260354a3f970510e21e743d184790872117c44d8e3f06120a845dd40ff801a002417a94e924f2061a004cd15026e002400684d109ce03fc6188ca91c96003409285c91776117cbd088bb246e522c71b40ff801232a400684d109ce04dc09284c101fe26ac0828e4b28ae368a082c4c1093a12b40828879246e22ec26d83791c9504162608eed020903fe00684d109ce03fc0be88bb117a063c91b88c92916050a0bec4c1093a27a426d94eb087205f20c7c00d117622f491b89372916050c4518e30828713442738e3881ff03fc45e886d126e050c4e392471831050e0a180ff96ee03fc7254143801a22ec45e92371192522c71c4137826e050c68a417d86fe0db46eb4143801a5494063413789a200343588009186204dc40f84e706de315c6728b77117a21b49a894e71a1d04de09b88bd001232a435e8c30826f30c424e8009001a21b40a18b3b1a2e32ac02d8da51c724d443568e4102fa2ef409b845109d6375c48b8aff1c8d05f602d800318621274268800d0d62539c19687bf1522179c2d58d7f2abe1f3448b8111029a09f4aa1414380121a4c0638d151952016cbbd8da280130034a7480c7046a0cec0be8c311a2a063c0a18c311bae12f42238008831f133c00694e90d66063ca8195bf1bae09b44d58831037e16c20c7c00d099e139c725954f1775061e40f954082fb00341da8d1482d71e342328fc48287345406a92591ab9044e1d083b50745) (q (ReplayFast.packedGroup 6 0x1fc07b800d00061a641f2825103b61d3c75f41db801a062634c818881ef003411481d1044e05b4100807f00f2000c067815b0ba61d3c66e40bd801a030c001825b017a076c2e981570e9e03dc13d84a71d7d076e12d800d0d5e4e6c014826b080e13440f28229044e07fc0ed824d0e9e30ac388815b0ae20d9431892f883cb0034203814b02a2027c04c858313ea0c4205ec0c304b600348df80bd029605440ab850d080e160a05ed1bf04b600343578229044e07940d28d4d18ce0bb405e85d302aa160c33b80fd00be16ac268837c817b096c00682290d5e02f4268878883ff08a411381df02da14fa096c12d1a5d0746bc9825a8357063c061418b831607440d541c98dbe16020c1c055050d05fe00181399a1205fc0154133893a126c5fb4131855a3f22095c3211f99045e8a780091fad0456a508a6902c503e60a2824e81d70cec361834504c502de334866b26ae18ca040c081128a04aa045c42b04f1022630f911e80f703e4b6a4037827200da03ac6072d7d009e0d08393004e092c1da8c270726009c125837f00f60224714869700ea12d405b40898ece0e4c12582350116496401580d5132221c40998e1480f7022403d40b785222022044d185017604c203dc393079a0e4c125808b017608d404481a1076a01ec5d98c210d26496469382ea80f7022cae5824b01121a543f586b3072608d409289ab01d61aa405b822f0d2600ac06596230afa21ac438887511ea238c4a085dd00f6491c33e84f10f3a5cda075c3931c2902260d083931c52092c1da82e70726022c05d8235024a12d492c8131016e2b3c23080d50112060c34340278496009c04540b783420ed4613408b801a092c0d082e706fe022c05b86b304e102de0e2846b038a022c18081b120c9022e0e2846b049606840e280c3024a0dfc04580b7051e045c08a83b1086207fc9a940b78116003412581a105ce0714061812506fe0ed4af493392686413c0c681c50361022e0e28125069a022cb3f93392686413c2e3408b838a0d3404580b7001a068412583b5022e0454075413391c6035a075c0c3024a0dfc07581330ada59ec0e49134826704cc0ffc04d03fd03ae092904f01d604ca0e4c2cd21e1061e2ea86230c3e439a098c393176d02de09881a1016e134417381c5024a0dfcaf981872c6e413c21894ff06e259ecafb833308ca4f3c37a40b7838a0494098943d28be07240e2846b036202dc8454131838a06c42358352816f07140d8846b026202da147c12505ca0c4a0e2c0bb04960ca4006828f024a0dfc17284d1066902de8e381c50b6a02dc19e41c5827206c47e2413182620d440e285b506910d46194813120ca022c04b80bb024a4d321a4c37f2c35071621890648117071423581c50186022c1a883491f890d4e89981391f8909c62678c4104e10d460e281b0869b0e4c22c4349824a071405443478726327219ec37f0ec90cd607782e72f950ca605d800d051e0c4e1bf81a104960e4c70a8c9d184e374c01584c5112e547c43c849711c249ec3b380d6838b0ca418981c50176049493a93168653071418996ba86430b4c7e34313824a175a0e9c74f0331071609281d3001a0a3c05d934d00fa0714187c74f065d074e006828f024a074c502837f04960b9c26895f2860f40a4156901e83a7074c05d83018726385407d8c9c83930e4c0e441d3801a0a3c7da812506fe068412581d300120a8c3a7908e83a70b9c5b897c109020e6201ac0351355071602893528177092c05d800c83430e4c1c78d088177074c00a8a89022a133cadf97a52a061acc11a837f06e204ac0d083e7017607145da8c2b25e61b842818f810ae2176c361867d0be209f430941c5899e56fc0d08a89022a074c00a83e72f4a04ac09289ab15ba18fc15741a1af4a133cadf812b024a26ac3a781c50e9e5e9426795bf2a0604ac544811503a604941bf82e706020ec4afb80510bae0682180c74f08ce0cbc02a8354838b0e3c695829f038a454a17ec28f00190bae1c98d90855f0e4c70e4295919e23e417e428980d2168c14482da851b4cec17a4289a6760c02131c33d228909164648bf6827b00ac6628be90d06531c09e421dae3a056a0cdc4fd0c4209120c6cfc5041a430a0c3cef72be504be7df812f20bd038e35c80e2830b13240c3417999a6313c260968e828712ac2548bf6827b06141874121948e538c9c44103a8ca341c39a818c81c74ec407993b528be0a24146408d903e569a035c00d043a087c035808d069605e41839438811b01ac157813d001a087410f94dd214a023413182c519950236a6e8cc50bfe17f48b78121228901ae04b809f055e04f4035800d043a087c07183210872551c9d88c9d0206118c3e9808c820732445f484bd093a53ac45e893714ce5ebc5278cb681c7027c157813d001a08744d580e30002431c2b1954727621ac43df808d08c61f1c64840e3843a4ec40a1943f0576025c04f809d055e04f4035800d043a066c7c08fa708ce551c3ba810301c6202c4068295091e497c1739341263e2b44952844122510aee11c823707cd0a5625684951e9a3cf412d86370a41038e25686b12a8e26ac53994e7254a038c175829509a22b4412d8440852b2d8440d410381de040a0cdc19b08c6027c4d5813d001a08742b4954726d64dcc34a829483370874157809f1356) (ReplayFast.packedGroup 6 0x3f3a010c14b001a48c4010929501861dec805846d053244da0a7c3a302d1052e0069231004203f4061802702930e8c9424021801a549406181492b961194010414980064b3434c86b32eba042ca5f848106ee011c0b185d300aa06f40e941478862054c137834b13a6137a010c4d30d664ec4a2f80210532234c34c877b0006094496681830056062c2e98704827b1a64359847281fb03f4039823f2c1a4b3207ec6b3069609b403884812c2902f6443800c814b0ac415682a71f86448c2e6911c811b174c00640498a561b742d2815300ee000c02494b7052e029c05291bf01fa0c2a03ac68519c101b68718570803f023434c8ea70006388c69a8e8100561dec3b5838d2249000e09e80bd00060744036801f00ea0dfc6248ccb09823a3401540038006007c0368d3480eb04f405e837f027a137445e893700ea007c03680031d0227ec015413d803e01b4711410d8dba072400d92d6803f003400f939b027a043200fc01f02230444006413d801a1abc3f285d3028d014e2f386af00a61b740e4801b25ae18d431987d3258104b649b8903048904462e9818e821b000c00681470ba600ac0868d09184e54bc4b98e28821b00340a385d3003e0744088800306fe04b45f48c430982043434b9398825b00ac348812d08f21304631952f027904b6746812c828f063c00f41178ca23872088c461003d04367d185e5189d02fe40f930c817b117c00f40938f6e0a0a03ac08d001901b6324801e80830104850401f800600340618075017a024c036801f0ba6055c0a7825b017e0cb4086811702864b2408841438332512c1384117850e0032088d50128b652f411e410d802214a40cc8e95021a0b14682410d81aa0a7c14291b305623f7a05fc1e7044602fc008805503324b2496b94450faa08f205fc1e704461324033819925922a440dd969107661ef496b4067952220a200fc06d01260034001801f02a2077c02880f1004602fc0f3939b00cd02fe00f8093000601b40a881df00a203c405a80052e3a051c12d84c928d250c41be401f84b6003420380930006007c0ad806b094a02fa00fc06d0126000c0a5835f06ca077c002810d003e17d42878b1d0499007e001806d03be3a54002800d0126079c196821d17de0a1c00f410d822204340a5800d00064e6c0cb827d11220cac63340bf8992056c2c184230a1901b604980f700da000cb8e8151028e0034365825b09921d3c05f95c703ce2c7440583ea817f1d3c2ae871100a22c649dc8fb101e101b607b825b0e9e027c0ad810d06ca044458e95c700da1c4401681970a1d01b600680f704b6024c3a7809f02b604441ac84c92b8e01542089547000612e403680be81ef53140064093801a1a6404980bf801a53149b54093812600340d68189001a1a64119894d03be06640aa814f259252fc12d8483090212141be944528b6006c357820b2ea9024e006814b02a2055c04c8093297e03dc203802d090a02fa05ec075018602f4049815702a2052c006800304d6101c08b850d1a9a052208bc463075a02fc2c1848b090a145c10c8938817b030c03a8463001a0f941148227248a06fc0f381e3017a045ca18926f1a9a06940bd8003000a3e3439982f10516076c0c98bc92b8d045e08b800c817b118c006822903ce491405e81178ba65be4a5e81d2817b118c006822903c6089c6a681a503b21b2c12d84c918ce0bb438392ee80eb02f4006807507ca119a069c25b08ce134497c89ff015f1494297822315e60f3a03ac37f0006074405e8439001a091c03a85d301864e6433f8697015e034c015811704c212f4bd540d3818602f41238075001a174c9cc8697015e000c33f86af2fba074471487eb02861fd449a893d127e238c41c802b184e3424069802b1c3a309c70a8c9d1e2e092208bc1791a7901d60069547048e02f4061800300ea02bc3bd800d0d5e09ac9cd806b04b61d3c0ee827104f620a450d92d6815f00349cc867f08720744001837f02fe1a0c340813309ba22ec45e923710da02bc1164075801a000c0a7815502ae091c05e874f08ce096c35780c3022e1b0c268807506c20a3c02f407589a21d3c061824f0cee19e42f68583051e0d6c40583cf1e96088c500807517110a3e2f386790cee2074825862d0c860cba127c5ab0a420df4242849305da095a08bc74f29da19ac02f8f0f2956045a02fc6af281a017c52e4247817a00340618003048e093c0ab825b051e52ac44884670e9e0bec787836106ae0a4418382b122b90a4636084d1103a0f3c963822284e309c47e782c322a90a3e127815708ce1d3c197852d297a46347874287aa8e05fa138d0250562486a127c1d100d6093c131850903b9098ebe8800c848f02f400680c30006174c04f82470dba098c10e857084c7091c36e800d0ba6027c0018711043a0012123c1d1001a174c04f824f26de091a12fd36b0019093e009801107ee088c6a68466849b1b7410ed2b328560872100d36f001907fe40f800c832720a40c941e5805639d43b58d2a83b70744001837f02fe1a0c34081330982136c45d88bd246e21b4b24825e801f003c33e419383264074153901683270024158920881ef064c96640bd818602f407b809f0e9e096c049815702a2052c006826b080e160c0ed8529065d076e534827d063103de0618229017a0744113816d0402))) (q (ReplayFast.packedGroup 6 0xccc10d89d129fa119a03ac0030092055c00b81c700cf0c240fd4017834610e400b80490ef609c40ab80750d06019c0d18681045e4b840018d0b027200ac0f2932713d21304356805f118a3a242ee8bb11a7901d6ae0814903c217d200bc0490ef609c421c815725c2000c0d68463027207940e69793002e3f6cb6d838d00e90736340802b0d221a0c26086ad1d12190469a81cd19f506b6024877b04e20cb409c41a38092055c0d0822d034606b42d6409984f60aac04c427ba3de0a9c8f9404986120122029c1370ef50036029800c84df2944006401f803e0032135d303001904b6096800c80bf017c006410382060032132c31500190986a32800c84af172400641f983f2003212acd07001900a6014800c80bb017400642538fda0032128c3eb0019047608e800c849f1f94006424d84a60032124c26b0019091e203800c848b1994006400b8016003211fd4ed001908f62ed800c845b2534006421d89ce003210bc7430019082e41e800c840b1d4c00641fba9ce00320f7c9ad0019078ebdf800c83b70fa400641d3ab4e00320e8d65b001906f653d800c83775ccc00641b99d1600320d0d59f0019067e9cc800c833752fc0064199aa4a00320cbd2cd0019064ea2c800c831b4e6c006418ba6aa00320c4c7bf0019060e357800c82ff1a5400641798d6600320bbc6cb001905ae364800c822b1b1c00640eb8d860032052c6c10019027e34c800c813307cc8f6404980d6027c04c8049014a05ac89840a58092027c00180a5061e447c2e682d722a5029604f8003014a0ab418785cd25c20b2487c4049a126003404f8099000601243df86c7022a03aa024c00d00063b2c9648049264d05ae15682a7225e4a2c89a4167844a01ac1114165801a080c9c1822705fe13bc2f58314826b00342e9800302ae050cb6c94cd28820054074822702b213bc09a934282b704240ea40df8eb60812066c0032c2501fe00684d300fe56fc06186511c3a19940c7407f801a388c03f800d0d2a059a041c0fd2b8d01fe3b682c480ef003402683fd02da07e49cd93990d324c4a038c00d22c245ac8a382d102f609ac2b782090bfa1f74a3290cd000218c43248e78808f003434c84b309be003403884b305ce011c264888b1495011e038804727b21ba41324071801a54940668165008e0a94376846500fe020c03884b3046626ac03b819a80e30034259869909be00340239525019a01c4008808300fe06e452e4047801a549406680c3001a549406680df08d21bb402384b3076a08cc3588b07031a05dc0fd96770c364b0a03bd585160d01c600684b305ce1a642688255111626ca023c00d01be549406684b302b6011cb0a807100ee0034a9280cd01be119400695251356033425982332b4e1ac4583833f0dda202c0cd416980ee51a2023c00d01be056ca9280cd0d321abc0b28047037218d4509939882cb0034259953482b70034a9280cd09660ed434c92ed2c11037e00684b30d32037c26f41578aea0662073c0430e160ba206fc00d01be039c91840df801a549406680c308da12cc1da869904aa037c0ad832302ae28fc0b69363153e0ff40f78165084a1f220b2c00d05ce13241be85f309661a6412a80df2a4a0334061829908da08cc9b592fd02ca1b043048169220e0ae487841699fba3fa4804900f0a3a401a0b2d4b10019055e0069525019a11b42648699086610b40b281570a41059600684b30d32095414c9525019a11b4218818c82b70034259869904aa037c17384c906ea0dcc00c843302af202c40886c882ab1cdc0a7d2d7000601dc0b2407380e60562050c0a121de053cbed40a185020b54050415183aa4f3a0a7c2b7059e3f9a0a6cfe1057e463a0a5c0112515052635b810b121a09fc3134147a3860ae47fc40fd8006012c07e4135883e596a076c087042e0632068c717170502fe0d080c680cf0034986806703ce1abc36180bf01a201ac564839d2a32297402388830cee0d3c14e94a1061d034605f930d00ce1b0c0f3822908c61d3c0768a9101a2088c3578a5d033219dc2fa834e81a3079c111822908c602fc0768a912d22052205fca9103ce03441118829017d034698680670d861abc0f3806b1106053404c8ac9073a297433b85ef069e04d428640bf83ce019c3a7930d00061b0c05f822904460664231814702925a4403e80d104a205643c58743000e0c7a0a4d4451639051e20e948680cf1e0c0f3806700d62b22033c1e70446019c0ee413d9052142c0e48608824304847ce82a31d3d048616382a11d4102fe548800d110602fc3be411386822c7207ec05102c50396269827681c3131477a40db897e11444a4408f811e3efc7e682cd1f8502b61738a3706e501ee1f88aa9044d003e00782568043008400680d10d661a64056819f259a137c07080db057a0eea010c00d0b86030c0108125004e01ec072846502260a6488d40e58186008403d812501fa009c375814880f70be4010c021018603940908003028e01ea090c0e50042048407395d7029d0486006869900421b5c05e88b9027a4d7c4b5826f12ae4d8c26f40e5818e052c043802101ca03849c3800d0dae119407086d72f2604820a5c021029600340a3c0e5270e0384bc986990dae051c23281208297030c00680fd029612cc375816b08b611620a5c00d01fa0e044de877b2016) (q (ReplayFast.packedGroup 6 0xc7205ad51f17ed02be5a6942a815b1edc0bd81ba805300a42da8104806b02b40154029805600d4014407f8ca239a201ac02b015a39d403f8c3f0956031c4278875128221ac91b8035197e16d405a96e9027606344518e6880ff00d401580ad018e39d465f868f016a127c26080af0276117cbbd97a100fe035445e92d104a502be01580ad006a32fc05a97991ce900d62da8193018e02d401580ad02fa30fa014c0c3015a16d40148c3f018e05f405a4029805200d2056c5bb018d02a63788df10382332a052c00302b900c6265803104d9028e0bf819d1361023e1d1853904b5023668e945e80e7163c015405f812200840a082f280ab177c665402fa1460844899401d85c2233447982f680371c4410040178012175a006c00d0012098c05140158012097a008c5e72e1500363a78009015e077a004c01d00220024046801701ee0154061802f009629a4352850b0e360c2400a8233032e1924304800d003d0056046801d005e29a4008804b0a161b7c36e86a5002e03dc02a80c30006005400492e10666580400d8c62805f0024001815900223c0407b808d003a4b84787401d81ba005c008401580220234001801502b64f14268823d003a50543bd8ec903960f0c24280ff295e5d0200ec08d0022056c9e284d1000604242f494430e2e03fc96480ac802f00240468154802303dc06f801701520154061808d25c2000c008804b011d0046004800301ee037c00b80a9002200bc04692e10a161424a2586df02fe0cccb00801d18c605e4bc98cdf00be2a749f3890c80bf017c1a1401d8006023406f92e10012512c19996011a56342428586df0a1203dc00b80a900220154061801b033609ac46d8481092e03543e680db19bd006e68484c100562fdc09988cb01aa0a2c22f92631a7a4cac69a812d1179004602a80c3011a4b84004800300221424a2583330036179c3028197003a0594b0084391a1234d463181332f210076008801d00062db4486807280370234008850902fe006c285871b00061844970810d014a04f479682ad1e4504368b9912d059a440a06fc0170152037607b80fe81530024046814e802f02a439e808d25921b7407b801701be03fc28381f50a16074402580dc81ff023419740dfa9ea02a2066c18302fe4b9a054c0f7000602a40248106815f01240d540a98222030a004c0f70011017e15993a28013017c0a9808d0011017e046800300be054c0578153011a523c001805f1f9a0ac48a9405fa7e21b7c91f86dd28824b84a5092d71122060c07f85e704de08cc243849306625c7202ac08d002d014e0e58806807307e448682fe8063132c0f4892a802b1d3c02980390062005405481de80a700e401885d700be015413440398062056c3a7801500062ce402f4031802a098cb6c4015814a1d9c3a780cd002a175c001815b002e00c406f852704de179c3148039171100560668053021a014c11a80cd014a5b64a66944b044e040400a80110bae000c0ad979301be4f1413785e70b2e07f2086c74f02ae175c0ad83f50a4e4b5c0f88f4481bb13bc08040538bae030c066874f014a1d9c001815b01be04d4018826f0a4e18a496b862b027e04045b4819900a503362eb8a8502b614ac187400982560a8c0049144815f0a8c09840138026052c96e4013814622442f3818302fe048433e810d0a1607d4008801281474bdc2838a690a121b7424880048143060c0bf80a280bf0284150805e8143028415581f3240d028690682a72429017e15682d3240900fe06e87312902220c3a780dd0a4a1cc49ec973f033e19bc3a780dd0aca1574292873100aa1d2497986fb00be000c12d83a3148e134417384ad066e02bc9a6803f01423f4c15c9114814343dc09780c680bf05dc02a8619040602844b2805f29fa03348778147008617ec14a82e8819b02fc7f680cd02720b8c16582b5039e3faa09cc14d05960ad47f840dd830609243198adf01ba04e49ac806b028715c40ee4139830609243198177237e015420c874f07ce15c206ec183034a092431a821901ba15c43a740dd8e220932069d5dd05e1004e0bf82650242004c52040b981ae237c473923710ea0c9205ac02b018e16ec70a4033830600ca04cc4bd10b5022e2f38260806705fc019407f8b7638544878e7480ab067c0e58151031a01fc02a817703be087c10c8251277e1d4203fc07f02ee063401c407f80fe01ac112819f031a03440e58151011615bc04c87e7062d022e318827880ff067c0e5818d044608ac0f3807f293e1c5c04580050c62119c0bb818d0072510cb6b8e12811701fc0c687172db209240c1855d281501fe0cf81cb02a2077a02ac05525c5017e10d8183049218d4292819f039619bc12881a5032a0f7c406805f079e497c3bd4075801602cc0b0405f8436060c12486350a4a3534231805f032a06940cf81cb0cde094410f8341101a034c1e780af24be02e405a81611f1e0e0480590012c224722028c00326810096184881c802f04dc0248157002e089c11481f50fbe1b74490808b094d005e0d1804902ae4b840028003002e071c0bf8075014a0374018814304e217d40d3850500a250a4a2181d510be1dd40ac8a7d004a179c3ae8481065a0dd403f817281bb000c0e3817f25c21d9c19993f101ba1c6c0e4813902ce1814304857f090e2dc209cc0030ece) (ReplayFast.packedGroup 6 0x1fa011c003001200340208565012a012c015800b018600740af824902ee0c2412784610046010c4058341000201dc02e81cf2639010e004800d012a0104025801d0016263458e85a708d64192011c1690045010600580090186010418481890c92037a020c00b018601840018009003a057c0068249024a18644e4804300ee01042d18069051a0b6a030c01d20d2000c004815f049205dc00580c300c22724021807720ca085482e4061807a1684838880b00023e1c3ed940920e500f63248e6e803b002c004814501860034092801d007a00ac08d855f005e0184032872300e2168417a88ef2652192416e4071a2ea163c8204065a2aa163c81c4061805e006478082c12062163c888403d801240f48af807322d500760048145001a15ac13340198012003400181252242449400c912300c215ac2b2911d0b161c0c0329063028a40cc01e801c80cb002c0618003223e0024890800d024a19241444061800600240b081631f860154030821307fa426a00cc003001a002c004874100ca05840b18fc301663eb406180610426006484d40658006449437e8009224200340058125012a019488f804b223a162c06182f711e24a8c32882ee80cb000c8928009224204943339063028a01cc819405f9f9e162c7e3405d80e2429a022c00900060194042932680634ec4018800b018601d4bc9800d048a0024a2f810b008a026c0d8846b04fe4c4c040896f0ade017402f4045a8be134c00680a503965e4c1228009000601140b180810c620ff40f58aaf1c26025c90f94110f7602940e5877b0016030c0068245055242a45d64031801a002448280312b96026c04140af8012000c0b080f902c50296004818a80eb00240c940458012050c006824501fa2f2a008c0111391010e004800b033e02dc235402f801201148648055005e083c0214045805e015400480a500ea01148994075801a026c005800900ea09140c9931280eb05b4006809b012a002c004960926ce060c12787d3015d011600482152145010e0049132805f0034004802f030215bc00482010e3e43dc004800315c500be0058009005e43dc38993c3266a01d4235402f814a00bc022800d0ad6015400480030086194428e82b523c1010e067804500aa1944037800d0e560b7c46b92a30ad6002402180e72421010e037800d0e560b7c46b92a30ad6002400193c30df60ad48f0804305d1033e3248054805f00bc004910c805f0034052809500aa00bc02b800b0012000ca1f89cf010a103c8da873325ea18e40c390f7279e11b4774807504e64fb4067820921be43a41818d34819f002400185c11a69029601780091f95015e0068009047208dc0948e9e805f033c00490c9001200bc04380050286015c005846a80af021c20b8009010a1c440018fed1e9e015ca448119295603fc33c817501b63d2c11080a481ff095428740db86363e92017c00b0186033c00490c9010e0024001816102c60ff401740cf841a015600580c2808b00248a840398e2e0802011c0230016030c001800902be030401582f308c2097c348945f1f1605fc0c88b8b2389008e004800b0186000c0b0815f018201146168023007200ac005800905e6118412f869102fe0644480805480d7127403540bf8012000c890911d0b1a40ca053d15f228a163481e40a38c624faa04fc3090cf9022631792b480f727a42609296806305e4018407586125b7201cc03916d901b61208e1c80d712ac714404b87ba157c025800b014d018e0728cc480c30834860405da93e01ea024c049020a01ac88d404980160124890856d0bad01260058028807f0224000400b809200240018161001a002c01f800503be3eb4031809f00ea092409b949f2e32018402e82932862128418f405d80c2119c02e4061801a000c00580490012058401f800503be3eb4031809f00ea03c4b8c949f1ede0182031c00904c500fe0048263007e0024024800d00c6059c001800b009a05848718bca807f018c004805d04a200fc20940638012017403181e7007e119a031c06d026e018a036c0490012000c0b0800d0016028c05f82751ede01b205fc05d0146118c0d0800d0006002c024800902c20ff412f80db02a20fdc06794fd14062f2a051c0490012000c0b0807900ba003403a846703b200b407e806c80c7018c9bc870f002a1eea04bc00901fa2432047c6ef2c81018e3709364802b05fc00a8063035203fc0bf8183047e078c0cf85e7011646fc3ab8a1b0f7214042ad802d20f608e4019841880c7031c0bf8309022a03fc03184cd075a118c92282bb0ada0144bb1824b24b202fa031c17f0612045407f81a9038a023c922822500c6025c8c4856d014621a41b1825b2ec504163f49122811f05fc184816b034206a44d581c5087201ac1118109000220349e992c7101604dc014802b020a04346138e29020e259c07a808e821b06a4015806b044610e40d084dd097a22ec45e9533246e24dc6278eed13262e940838be90d0208d47b8410582fe0412084c17f026e00ac3e381059bce37dc5178dd30d5215f414d95cc81ff00342eb826280bb000c02e800c803f007c4d540f78ca2331206fc6511cf1004e0ef8013000902be008907a813f002404f819f015d016681a91352266016489740dd800603449718f6f02e6057206dc0030016012403a81db0106)))) (q (q (ReplayFast.packedGroup 6 0x12c4074009801200ac039886d117a026a004c009001719240444009800600ac64e823502fe179c04f857b0006002443788a910e2238c0228691193a00a4ae58e151ba6165405484f10ece022c0de817b0f3a4f3446e8e290bc60352004c06900fa019471480ad01a9000e005802d0006130424e80770055000e005802d000600ac004801b0ece1dfc01a800b005a15f435680391c3a0044062403980160114348802d0afa1ab4118803900ae019423a85fd0bee205201cc00b10ea2504a7b80c4806b00d403b849700a601aa01ac4bb008500be16280888037002c01680490d5a0214036846f11da21fc030400b803600b401780c3184e02ac5fb8095246e22ec5bb80d5095a00d45178217110606140058086806b006c0168c2701562fdc04a923711762ddc06a84ad0d5a111c48c80a3189e082c600402f803600b40178c01261248dc45d8137189e017c613402f89a2006c0168c270156025422f8bf7246e087445d81c2803f004c061401b8036004c0618649003d006e0098233005a012435682310c32030c01785f3019a15ec001802b00364cc451784c52616070443e887b246e21fc41a8837115e22ec28885af031e074439387c509c6102c20480d500de11c41d583a901260b7c94388d71c5222cc5d8401b805a01243e98b1d040a07443bf81bf0a22006a017c1d3006a1f4c0008013018619443ed8e1d005e043c01c40358026030c01686ad145e4c2c91b88bb0ca2387454680348073117cb7097a0806b07fc73e402f816639f2016ce15005a00f43f78039005500b60168c3f0026030c119803d1c2a130424f845f2f321f444f480891cd222f447080cd0af600d4023802f035e3d0c02d808b00520304347884c806b004c0618e15098200f43e88e6908be127c4f488bb246e5e6404485e70fde096403f803500f603840df811301b1016e26096a31c9a376412981c10f3a196a01ec1371ce900b611d802d1c2a00f4015403584b235ac03f805b01c2021c9868de6805b3854260802b00f201d4016837f088e114c04b8de724b20352016c0811ad500160e885e702fe00142928127006a00b2008c691008a08bc3f5806910d621c443a88f511c625042ee8595248e13c43ce8010816712dc10b40358612034a004c0b90011000e001803481630abc00440af868e0022013c0270011003e184800e807700ec00440ab840e0022054c0d70011029e184857e814b000c08e40a392ea0022050c327001102761c2800881375c3400440978672002204ad48b001102461c980088113000c4d54087800604ea042c3c70011020e001859a810323dc004407f8e5a002203ec991001101e6a99800880ef547c0044075af5e0022039ca3d001101c6001970e80db57bc0044069ac460022032c243001101867ad800880bf3c4c004405d9f2a002202dd3bb0011016618487f680af213c004405586125772026c0c90011012e1c88008809303ec004404581960022021c3091035010600180ee80170024627800b180100f600484c1007a34ac61f83912d1d00f600481330982081c05a402f846600ba01cc0091cea3e546954037801202ec04e804906c6096a014c0030051007600484b705fa07bc0ff820b042e117c00e40318612517c269808d24562a72017d259008d001600185230e620284002402389a6087200ec0032ae64a54acd965907c6477a00dc6ad04b90066b2980138006095a008c17f0c1900360dd81bd0a02156c3e180108017127c23d40098006031a002c0030bae004a001c0030016002406183090312194404840038012060c127818d000a00c40058003003600340b08019036a0402006c005001a0024124801d0e1a15949e1907a803b006c002815b2e6a00240c6803101ba060c127800b0006049401593270162057c05f80a7036a01b416b90a90156016200dc005001200340cf81cb2996063400d801901a200741e985e90e32011200ec00d000a006c00c815b012a00240cf81cb0ef6026c0fb81ed2be20b9c26885c4803700240cf81cb000a1dec00580c302ee000c538880b003604049c1803d2c5211aa00dc009031a00140cf81cb0ef6002c0c1824f00b606da00cc003001205840b180b3006210d41fe8019033e063411381cb1ede02140ef85e92ee21dea00cc009000605840188079001a002c27780392b8d001600e80190012015401780e9003608340768023000a522416590bc804700bc02a801b041a006401190cd006e4314006855d05b2432a00dc003001200740b18055005e03a40268161016600c40058fbb041e3f1400d807d024600b40b780410306063412780f1036e0f7c774404180fa00c4a1592b512a202a200dc01d00aa00bc001800902c603a4026801b028500be00e8009005e03f4020801b80360012017c01d00aa02bc01782130046017c0154041803a0154057802f0426002c01880a3000200342ae87dd1f9900be0018009003a05840b1808507fa00647db82bf2131008e0018009003a058c0b08fcb00aa083410990c907fa428a00ec009048e00340058003010e025400e815f004600bc02b856522be030c02091330086432410490a32ed24ad4044818d0396541c3f1916480870024006802f0aca457c018800b01460f42020c00b0012083c10a90c900ee428a01ec085287e29c2011c00b0186008c01e8009031a) (q (ReplayFast.packedGroup 4 0x2410180050d0244dc101846a8043002422f81b2803b019c00c401b8006327409b802b0006334c0048be908be01743478c630036035402387a501222e2caa9401b800600245f48cd30d1e117c00c801b145e1b943ce82530015006e001801900122fa47a181af19a6017463184b30d1e08cc22f83ad001e137445e89372aea1e741f9955b099a0c6a00cc00301ee008400d800917ee00640048c271886313c22f804b19ae0c3200dc01b0032002405e82351886313c3e886f3013212fc06a8a2f24b2300200dc009017a309a00cc01b0032039401180910039008e0018c9c80370064072800300122fa200cc0030012006c5f482330396080c94a959b00325954038817116ea160404f401b846a072c0ff80e2801f000c01380ae800b134c256823502fe179c3b78033019a029c0078f89075e006c016850109fe008c002402d8bce098436c81bc804708d4066850109fe020c20c827e803708d426984ad02fe003c07993b5293a015452f8102801300b422f801b00d6002432880b109ba22f443680570055006e001801b006a008c64e40358036002422f803901aa00d40018023198900e600480392f2a12ec13b40398006018a00dc003001200b400d80d50962018c4e6820b0139006e22f801b1a5e00d64e29794805b002408b401b809a) (ReplayFast.packedGroup 3 0x114348863f10ea02844a085b524e2098c73e4013801a00440078c27141228ba008c009255e000a006c0130011001611a800380063274002801f00062fa409b8003001a004466294f7127e20e4039802a8023000c006800900560044039808910da2a4445e87ae8023000c0148cbf005615f43548010801b000c669400b80160634017400b8006047c00282c501125cfc06140098186001600c801b000a0294005400580360064002876f0015001600c801b02fe080c00284d328be016454e8fa70119001600e8019031e006c101800504c608d406681ff001a517c0478a9c800b006c11a8019003a07fc0198021031e))) (q (ReplayFast.packedGroup 2 0x125400580072251002e008800500060024006800f28be411c8f2847f07b2010401d933506090006002800300124ec40eb80010026035400a9587001603ac018809e80170024001800f00220014269800b006e1cbc3eb879700520144890401380060034007802b28be03d49d881bf026e02244b8801300ae) (q (ReplayFast.packedGroup 1 0x13ca348089007e0d9412d4001802200240018005001e517c09b84d3005600040bb81b900864ed48d287351f023e9c00b87d71eae00dc3cb953d06d6) (ReplayFast.packedGroup 0 0x4001973f00110006001800f00021f14a2f84d3004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38187 : (runProg 6 (evenMask 217) (s38187,get4 s38187 0) p38187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h60 h64 h80 h84 h96 h102 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3205 u125 125),Z6824,(R u1 Z4 1)⟩,⟨Z564,Z4382,Z7730,Z564⟩,⟨Z1370,(R (R Z5111 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2156,(R Z5712 u96 96),Z2156,Z2156⟩⟩,⟨⟨(R u65 Z129 65),Z3488,Z7089,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),Z5242,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z320,Z3739,(R (R Z7409 u16 16) u80 80),Z320⟩,⟨Z1107,Z4821,Z1107,Z1107⟩,⟨Z1753,(R (R Z5456 u96 96) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z6239,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z466,(R (R Z4106 u56 56) u120 120),(R (R (R Z7487 u16 16) u64 64) u80 80),Z466⟩,⟨(R u20 Z1202 20),(R Z4955 u96 96),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5589 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2810 u56 56),Z6502,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3316 u96 96) u120 120) u124 124),Z6857,(R u65 Z27 65)⟩,⟨(R Z612 u80 80),Z4462,(R Z7817 u64 64),(R Z612 u80 80)⟩,⟨Z1400,(R Z5141 u96 96),Z1400,Z1400⟩,⟨(R u44 Z2198 44),(R Z5738 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨(R Z188 u84 84),Z3540,(R (R Z7193 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z954,(R (R Z4714 u56 56) u120 120),Z954,Z954⟩,⟨(R u29 Z1505 29),(R Z5268 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6006,Z2382,Z2382⟩⟩,⟨⟨(R Z351 u103 103),Z3821,(R (R Z7426 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1132,Z4847,Z1132,Z1132⟩,⟨Z1791,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1791,Z1791⟩,⟨Z2574,(R (R Z6311 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z497,Z4164,Z7512,Z497⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R Z4987 u56 56) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z1983,Z5612,Z1983,Z1983⟩,⟨(R u60 Z2957 60),Z6614,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R (R Z6942 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z692 u16 16),(R (R (R Z4539 u56 56) u96 96) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1417 60),Z5173,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2246 44),Z5772,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨Z247,Z3617,(R (R Z7295 u16 16) u80 80),Z247⟩,⟨(R u20 Z996 20),(R Z4757 u96 96),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1556 29),(R Z5290 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,Z6070,Z2469,Z2469⟩⟩,⟨⟨(R Z378 u16 16),Z3879,(R (R Z7444 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1154,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1154,Z1154⟩,⟨(R u44 Z1826 44),Z5516,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z6358,Z2628,Z2628⟩⟩,⟨⟨Z518,Z4208,Z7567,Z518⟩,⟨Z1323,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1323,Z1323⟩,⟨Z2039,Z5641,Z2039,Z2039⟩,⟨(R Z2996 u124 124),(R (R Z6780 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3420,(R (R Z7069 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z748 u16 16),(R Z4600 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5217,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2301 45),(R Z5805 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z284,Z3672,Z7344,Z284⟩,⟨Z1042,(R (R Z4780 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5429,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6146,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4063,(R (R Z7463 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1181,Z4908,Z1181,Z1181⟩,⟨Z1850,(R Z5553 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6430,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z545,Z4322,Z7644,Z545⟩,⟨Z1348,(R Z5064 u102 102),Z1348,Z1348⟩,⟨(R u45 Z2095 45),(R Z5678 u102 102),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6801,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3209 u125 125),Z6830,(R u1 Z11 1)⟩,⟨(R u44 Z569 44),Z4402,Z7736,(R u44 Z569 44)⟩,⟨Z1383,(R Z5119 u103 103),Z1383,Z1383⟩,⟨Z2180,(R (R Z5719 u96 96) u102 102),Z2180,Z2180⟩⟩,⟨⟨(R u20 Z158 20),Z3495,(R Z7117 u64 64),(R u20 Z158 20)⟩,⟨Z926,(R (R Z4660 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1489 93),(R Z5249 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z5954,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z325,Z3759,(R (R Z7413 u16 16) u80 80),Z325⟩,⟨Z1116,(R Z4827 u96 96),Z1116,Z1116⟩,⟨(R Z1760 u102 102),(R (R (R Z5460 u56 56) u96 96) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2531 49),Z6254,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z476,Z4115,Z7491,Z476⟩,⟨(R u20 Z1207 20),(R (R Z4962 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1935,(R (R Z5594 u56 56) u120 120),Z1935,Z1935⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6530 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R Z6873 u64 64),(R u65 Z31 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4487,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1404,(R Z5146 u96 96),Z1404,Z1404⟩,⟨Z2229,(R (R (R Z5748 u56 56) u96 96) u120 120),Z2229,Z2229⟩⟩,⟨⟨(R Z192 u84 84),Z3566,(R (R Z7199 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z982,Z4734,Z982,Z982⟩,⟨(R u29 Z1509 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z6022,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z356,Z3850,(R (R Z7431 u16 16) u80 80),Z356⟩,⟨Z1137,(R Z4852 u96 96),Z1137,Z1137⟩,⟨(R Z1813 u103 103),(R Z5483 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z501,(R (R Z4175 u56 56) u120 120),Z7525,Z501⟩,⟨(R u29 Z1266 29),Z4997,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1996,(R Z5618 u102 102),Z1996,Z1996⟩,⟨Z2965,Z6658,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z6949,(R u65 Z64 65)⟩,⟨Z696,(R Z4553 u102 102),Z696,Z696⟩,⟨(R u20 Z1421 20),(R (R Z5179 u56 56) u120 120),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z5779 u56 56) u120 120),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z261,Z3632,(R (R Z7299 u16 16) u80 80),Z261⟩,⟨(R u20 Z1000 20),Z4761,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6090,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z383,(R Z4016 u102 102),(R (R Z7449 u16 16) u80 80),Z383⟩,⟨Z1161,(R Z4878 u103 103),Z1161,Z1161⟩,⟨Z1830,Z5526,Z1830,Z1830⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6367,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z529,(R Z4224 u103 103),Z7573,Z529⟩,⟨Z1330,Z5036,Z1330,Z1330⟩,⟨Z2048,(R Z5653 u96 96),Z2048,Z2048⟩,⟨(R Z3025 u63 63),(R (R Z6784 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3430,(R (R Z7073 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z771 u80 80),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5226 u102 102),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2313 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z294,Z3680,Z7372,Z294⟩,⟨(R u93 Z1076 93),Z4801,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6178,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4075,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z414 1)⟩,⟨Z1187,Z4916,Z1187,Z1187⟩,⟨Z1857,(R Z5561 u103 103),Z1857,Z1857⟩,⟨Z2742,Z6450,Z2742,Z2742⟩⟩,⟨⟨Z550,(R Z4336 u102 102),(R Z7681 u64 64),Z550⟩,⟨Z1353,(R (R Z5069 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R Z5685 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6807,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3254 127),Z6839,(R u65 Z19 65)⟩,⟨Z579,Z4422,Z7746,Z579⟩,⟨Z1389,Z5131,Z1389,Z1389⟩,⟨(R Z2185 u108 108),(R (R Z5725 u96 96) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z163,Z3508,(R (R Z7173 u16 16) u80 80),Z163⟩,⟨(R Z930 u84 84),(R (R Z4678 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1494 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z332,Z3764,(R (R Z7418 u16 16) u80 80),Z332⟩,⟨Z1120,Z4831,Z1120,Z1120⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6282,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z483,Z4134,Z7498,Z483⟩,⟨Z1215,Z4973,Z1215,Z1215⟩,⟨Z1943,(R Z5601 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2927 113),Z6550,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R (R Z6933 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4508,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1409,(R (R Z5153 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2235,(R Z5761 u103 103),Z2235,Z2235⟩⟩,⟨⟨(R u1 Z201 1),Z3589,Z7230,(R u1 Z201 1)⟩,⟨(R Z986 u84 84),(R Z4742 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1533 93),(R Z5279 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6042 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z363,Z3866,(R (R Z7435 u16 16) u80 80),Z363⟩,⟨Z1143,(R Z4859 u102 102),Z1143,Z1143⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z505,Z4194,Z7529,Z505⟩,⟨(R u93 Z1287 93),(R (R Z5004 u96 96) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2002,(R Z5623 u102 102),Z2002,Z2002⟩,⟨Z2982,Z6690,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,Z6957,(R u65 Z68 65)⟩,⟨(R Z719 u80 80),(R (R Z4576 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,Z5209,Z1425,Z1425⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R (R (R Z5792 u56 56) u102 102) u103 103) u120 120),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨Z265,Z3639,(R (R Z7304 u16 16) u80 80),Z265⟩,⟨(R u20 Z1004 20),Z4770,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5305,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2491 49),(R (R Z6111 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z391,Z4030,(R (R Z7453 u16 16) u80 80),Z391⟩,⟨Z1170,(R (R Z4885 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1834,(R (R Z5534 u96 96) u103 103),Z1834,Z1834⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6390,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z534,Z4231,Z7586,Z534⟩,⟨Z1337,(R (R Z5043 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2056 u56 56),(R Z5658 u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u127 Z3043 127),(R (R Z6789 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R (R Z7078 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z776,(R Z4627 u103 103),Z776,Z776⟩,⟨(R u29 Z1469 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3690,(R (R Z7400 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R u93 Z1088 93),(R Z4805 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,(R (R Z5439 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6198,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4088 u102 102),(R (R Z7477 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1193,(R Z4928 u102 102),Z1193,Z1193⟩,⟨(R Z1866 u108 108),Z5567,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,Z6462,Z2769,Z2769⟩⟩,⟨⟨Z556,Z4342,Z7692,Z556⟩,⟨Z1357,(R Z5094 u103 103),Z1357,Z1357⟩,⟨Z2133,(R (R Z5694 u56 56) u120 120),Z2133,Z2133⟩,⟨(R Z3180 u64 64),Z6813,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3260 u125 125) 127),Z6848,(R u65 Z23 65)⟩,⟨Z593,Z4443,Z7774,Z593⟩,⟨Z1393,Z5136,Z1393,Z1393⟩,⟨Z2189,(R Z5732 u96 96),Z2189,Z2189⟩⟩,⟨⟨Z178,Z3528,(R (R Z7189 u16 16) u80 80),Z178⟩,⟨Z934,(R (R Z4693 u56 56) u120 120),Z934,Z934⟩,⟨(R u29 Z1501 29),(R Z5261 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5986,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z347,Z3813,(R (R (R Z7422 u16 16) u64 64) u80 80),Z347⟩,⟨Z1125,(R Z4838 u96 96),Z1125,Z1125⟩,⟨Z1786,(R (R Z5473 u102 102) u103 103),Z1786,Z1786⟩,⟨(R u113 Z2555 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z491,Z4152,Z7502,Z491⟩,⟨(R (R Z1248 u84 84) u96 96),Z4979,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1948,(R Z5606 u96 96),Z1948,Z1948⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,(R (R Z6937 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4529 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,(R Z5160 u102 102),Z1413,Z1413⟩,⟨(R Z2239 u108 108),(R Z5766 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7267,(R u65 Z232 65)⟩,⟨(R u20 Z992 20),(R (R Z4747 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1552 u96 96),(R Z5285 u103 103),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6055,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z372,Z3875,(R (R Z7440 u16 16) u80 80),Z372⟩,⟨Z1147,(R (R Z4864 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1822,(R (R Z5499 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z509,Z4202,Z7553,Z509⟩,⟨Z1307,Z5016,Z1307,Z1307⟩,⟨Z2032,(R (R Z5634 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2992,Z6756,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z87,Z3412,Z6984,Z87⟩,⟨Z724,(R Z4594 u102 102),Z724,Z724⟩,⟨(R u60 Z1429 60),(R Z5213 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2264 44),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨Z273,Z3645,Z7310,Z273⟩,⟨(R u20 Z1008 20),Z4774,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5422 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),Z6126,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4042,(R (R Z7458 u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1177,Z4896,Z1177,Z1177⟩,⟨(R u44 Z1838 44),(R Z5542 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2708 113),Z6410,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z4246,(R Z7622 u64 64),Z541⟩,⟨Z1344,Z5058,Z1344,Z1344⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z5672 u102 102) u103 103),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u60 Z3054 60),Z6793,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,Z7082,(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1474 29),(R Z5238 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z308,Z3729,(R (R Z7405 u16 16) u80 80),Z308⟩,⟨Z1098,Z4811,Z1098,Z1098⟩,⟨Z1735,Z5449,Z1735,Z1735⟩,⟨(R u113 Z2521 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z455,Z4096,(R (R Z7481 u16 16) u80 80),Z455⟩,⟨Z1198,(R (R Z4933 u56 56) u120 120),Z1198,Z1198⟩,⟨(R Z1870 u108 108),Z5579,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6486,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z560,(R (R Z4354 u56 56) u120 120),Z7709,Z560⟩,⟨Z1362,Z5100,Z1362,Z1362⟩,⟨Z2145,(R (R Z5708 u96 96) u102 102),Z2145,Z2145⟩,⟨Z3195,Z6819,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3206 u125 125),Z6826,(R u1 Z5 1)⟩,⟨Z565,(R Z4386 u102 102),(R Z7732 u64 64),Z565⟩,⟨Z1380,Z5113,Z1380,Z1380⟩,⟨Z2170,(R (R (R Z5713 u56 56) u96 96) u120 120),Z2170,Z2170⟩⟩,⟨⟨(R u65 Z130 65),Z3489,Z7091,(R u65 Z130 65)⟩,⟨Z883,(R (R Z4657 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1485 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z321,Z3741,(R (R (R Z7410 u16 16) u64 64) u80 80),Z321⟩,⟨Z1108,(R (R Z4822 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1754,(R Z5457 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z471,(R (R Z4107 u56 56) u120 120),(R (R (R Z7488 u16 16) u64 64) u80 80),Z471⟩,⟨Z1203,(R Z4957 u102 102),Z1203,Z1203⟩,⟨Z1925,(R Z5590 u103 103),Z1925,Z1925⟩,⟨(R (R Z2812 u56 56) u63 63),Z6503,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,(R Z6862 u64 64),(R u65 Z28 65)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z4469 u96 96),Z7840,(R (R Z613 u80 80) u108 108)⟩,⟨Z1401,(R Z5142 u96 96),Z1401,Z1401⟩,⟨(R u44 Z2199 44),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z189,Z3551,(R (R Z7194 u16 16) u80 80),Z189⟩,⟨Z962,(R (R Z4715 u56 56) u120 120),Z962,Z962⟩,⟨(R u29 Z1506 29),(R Z5269 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z6010,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,(R (R Z7428 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1133,(R Z4849 u96 96),Z1133,Z1133⟩,⟨Z1799,(R Z5479 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2578 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z498,Z4167,Z7513,Z498⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R Z4991 u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z1984,(R (R Z5613 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u60 Z2958 60),Z6618,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R (R Z6944 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z693 u16 16),(R (R (R Z4540 u56 56) u96 96) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u20 Z1418 20),(R (R Z5174 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5774,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨Z251,Z3618,(R (R Z7296 u16 16) u80 80),Z251⟩,⟨(R u20 Z997 20),Z4758,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1564 29),Z5293,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2475,Z6078,Z2475,Z2475⟩⟩,⟨⟨(R Z379 u16 16),Z3881,(R (R Z7445 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1155,(R Z4874 u102 102),Z1155,Z1155⟩,⟨(R u44 Z1827 44),(R (R Z5517 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6362,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨Z519,(R Z4218 u102 102),Z7568,Z519⟩,⟨Z1327,(R Z5030 u103 103),Z1327,Z1327⟩,⟨Z2041,(R (R Z5643 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2998 u124 124),(R (R Z6781 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3422,(R (R Z7070 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z750,(R (R (R Z4605 u56 56) u102 102) u120 120),Z750,Z750⟩,⟨Z1442,(R (R Z5218 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u45 Z2303 45),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z285,Z3675,Z7345,Z285⟩,⟨(R u29 Z1044 29),Z4782,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6154,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4067,(R (R Z7464 u16 16) u80 80),(R Z405 u80 80)⟩,⟨Z1182,Z4909,Z1182,Z1182⟩,⟨Z1851,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2726 113),Z6434,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z546,(R Z4326 u96 96),Z7654,Z546⟩,⟨Z1349,(R Z5065 u103 103),Z1349,Z1349⟩,⟨(R u45 Z2096 45),(R Z5680 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6803,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3242 127),Z6831,(R u1 Z12 1)⟩,⟨Z573,(R (R Z4405 u56 56) u120 120),Z7738,Z573⟩,⟨Z1384,(R (R Z5123 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2182,(R (R Z5720 u96 96) u102 102),Z2182,Z2182⟩⟩,⟨⟨Z159,Z3496,Z7120,Z159⟩,⟨Z927,Z4666,Z927,Z927⟩,⟨(R u93 Z1490 93),(R Z5250 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z5958,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z328,Z3761,(R (R Z7414 u16 16) u80 80),Z328⟩,⟨Z1117,Z4828,Z1117,Z1117⟩,⟨(R Z1761 u102 102),(R Z5462 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z478,Z4116,Z7492,Z478⟩,⟨Z1209,Z4964,Z1209,Z1209⟩,⟨Z1936,(R Z5598 u96 96),Z1936,Z1936⟩,⟨Z2893,Z6534,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R (R Z6886 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4494,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1406,(R Z5148 u102 102),Z1406,Z1406⟩,⟨Z2230,(R (R Z5753 u102 102) u103 103),Z2230,Z2230⟩⟩,⟨⟨(R Z193 u84 84),Z3572,(R (R Z7200 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R Z983 u84 84),Z4736,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1510 29),Z5275,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R Z6026 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z357,Z3854,(R (R Z7432 u16 16) u80 80),Z357⟩,⟨Z1139,(R Z4854 u96 96),Z1139,Z1139⟩,⟨(R Z1814 u103 103),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6319 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z502,(R (R Z4176 u56 56) u120 120),Z7526,Z502⟩,⟨(R u29 Z1267 29),(R (R Z4998 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1998,(R Z5619 u102 102),Z1998,Z1998⟩,⟨Z2971,Z6666,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,Z6950,(R u65 Z65 65)⟩,⟨Z714,(R Z4556 u102 102),Z714,Z714⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5183 u56 56) u120 120),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u44 Z2253 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z262,Z3633,(R (R Z7301 u16 16) u80 80),Z262⟩,⟨(R u20 Z1001 20),(R (R Z4764 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1591 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6102,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z385,(R Z4020 u103 103),(R (R Z7450 u16 16) u80 80),Z385⟩,⟨Z1165,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1165,Z1165⟩,⟨Z1831,Z5527,Z1831,Z1831⟩,⟨(R (R Z2677 u84 84) u120 120),Z6378,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z530,Z4226,Z7575,Z530⟩,⟨Z1333,Z5037,Z1333,Z1333⟩,⟨Z2052,(R (R Z5654 u96 96) u102 102),Z2052,Z2052⟩,⟨(R u127 Z3037 127),(R (R Z6785 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3451,(R (R Z7074 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z772 u80 80),(R Z4614 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z5228,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2314 109),(R Z5821 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3684,Z7375,(R Z295 u102 102)⟩,⟨(R u93 Z1077 93),(R Z4802 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6182,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4079 u96 96),(R (R Z7474 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1190,(R (R Z4917 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1860,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1860,Z1860⟩,⟨Z2754,Z6451,Z2754,Z2754⟩⟩,⟨⟨Z551,(R Z4338 u103 103),Z7685,Z551⟩,⟨Z1354,Z5071,Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z5688,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6808,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3255 127),Z6840,(R u65 Z20 65)⟩,⟨(R u44 Z580 44),Z4423,Z7756,(R u44 Z580 44)⟩,⟨Z1390,Z5132,Z1390,Z1390⟩,⟨(R Z2186 u108 108),(R (R Z5727 u96 96) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z172,Z3512,Z7174,Z172⟩,⟨(R Z931 u84 84),(R (R Z4679 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1496 93),(R Z5258 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5974,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z334,Z3765,(R (R Z7419 u16 16) u80 80),Z334⟩,⟨Z1121,Z4833,Z1121,Z1121⟩,⟨Z1770,Z5468,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z486,Z4138,Z7499,Z486⟩,⟨(R u20 Z1218 20),Z4974,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1945,(R Z5602 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2928 113),Z6554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R (R Z6934 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4519 u96 96) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1410,Z5155,Z1410,Z1410⟩,⟨(R Z2236 u108 108),(R Z5762 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R Z7237 u64 64),(R u65 Z221 65)⟩,⟨Z988,(R Z4743 u103 103),Z988,Z988⟩,⟨(R u93 Z1534 93),(R Z5280 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6046,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z365,Z3868,(R (R Z7436 u16 16) u80 80),Z365⟩,⟨Z1144,(R Z4860 u103 103),Z1144,Z1144⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,Z4195,Z7533,Z506⟩,⟨(R u93 Z1292 93),(R Z5005 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2003,(R Z5625 u103 103),Z2003,Z2003⟩,⟨Z2989,(R (R Z6716 u16 16) u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z6959,(R u65 Z69 65)⟩,⟨(R Z720 u80 80),Z4583,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1426 60),Z5210,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z5794 u102 102) u103 103),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z267,Z3641,(R (R Z7305 u16 16) u80 80),Z267⟩,⟨(R u20 Z1005 20),Z4771,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5308 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2493 49),Z6114,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z392,(R (R Z4033 u56 56) u120 120),(R (R Z7455 u16 16) u80 80),Z392⟩,⟨Z1172,Z4887,Z1172,Z1172⟩,⟨(R u44 Z1835 44),(R Z5535 u96 96),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),Z6394,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z536,Z4232,(R Z7611 u64 64),Z536⟩,⟨Z1341,(R (R Z5047 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2074,(R (R (R Z5659 u56 56) u96 96) u120 120),Z2074,Z2074⟩,⟨(R u127 Z3044 127),(R (R Z6790 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R (R Z7079 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),Z5233,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z5830 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z299 u102 102),Z3691,(R (R Z7401 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1091,Z4806,Z1091,Z1091⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6202,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4092 u103 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1195,(R Z4929 u103 103),Z1195,Z1195⟩,⟨Z1867,(R (R Z5568 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2778,Z6470,Z2778,Z2778⟩⟩,⟨⟨Z557,Z4343,Z7697,Z557⟩,⟨Z1358,Z5096,Z1358,Z1358⟩,⟨Z2136,(R (R Z5698 u56 56) u120 120),Z2136,Z2136⟩,⟨(R Z3181 u64 64),Z6815,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3261 u125 125) 127),Z6850,(R u65 Z24 65)⟩,⟨Z594,Z4450,Z7782,Z594⟩,⟨Z1394,(R Z5138 u96 96),Z1394,Z1394⟩,⟨(R u44 Z2191 44),(R Z5733 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩,⟨⟨Z180,Z3531,(R (R Z7190 u16 16) u80 80),Z180⟩,⟨Z936,(R (R Z4694 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1502 29),(R Z5263 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z5990,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3816,(R (R Z7423 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1127,(R Z4840 u102 102),Z1127,Z1127⟩,⟨Z1787,(R Z5474 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2556 113),(R (R Z6307 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z492,(R Z4156 u102 102),Z7506,Z492⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z4980 u96 96),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z1949,(R Z5608 u102 102),Z1949,Z1949⟩,⟨(R Z2942 u125 125),Z6590,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,(R (R Z6938 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z671,(R Z4531 u96 96),Z671,Z671⟩,⟨Z1414,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1414,Z1414⟩,⟨(R Z2240 u108 108),Z5768,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R Z7286 u64 64),(R u65 Z233 65)⟩,⟨(R u20 Z993 20),Z4751,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1553,(R Z5286 u103 103),Z1553,Z1553⟩,⟨Z2435,Z6058,Z2435,Z2435⟩⟩,⟨⟨(R Z374 u16 16),Z3876,(R (R Z7441 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1148,Z4866,Z1148,Z1148⟩,⟨(R u44 Z1823 44),Z5501,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2615 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z4203,Z7554,Z510⟩,⟨Z1311,(R (R Z5017 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2034,Z5636,Z2034,Z2034⟩,⟨(R Z2993 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3413,Z6987,Z88⟩,⟨(R Z745 u16 16),(R Z4595 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u20 Z1430 20),(R Z5214 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2297 45),(R Z5800 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z275,Z3647,Z7317,Z275⟩,⟨(R u20 Z1009 20),(R Z4775 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5423 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6130,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4050,(R (R Z7459 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1178,(R (R Z4899 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1845,(R Z5543 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2713 113),Z6414,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z4248,Z7637,Z542⟩,⟨Z1345,Z5060,Z1345,Z1345⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5674 u102 102),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6794,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7083,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4642 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1476 29),(R Z5239 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z309,Z3733,(R (R Z7406 u16 16) u80 80),Z309⟩,⟨Z1101,(R Z4815 u96 96),Z1101,Z1101⟩,⟨Z1736,(R (R Z5450 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2522,(R (R Z6235 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z459,Z4099,(R (R (R Z7482 u16 16) u64 64) u80 80),Z459⟩,⟨Z1199,Z4952,Z1199,Z1199⟩,⟨Z1871,(R (R Z5582 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2784 u102 102) u120 120),Z6494,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z561,(R (R Z4355 u56 56) u120 120),Z7710,Z561⟩,⟨Z1365,Z5103,Z1365,Z1365⟩,⟨(R u44 Z2150 44),(R (R Z5709 u96 96) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3196,Z6820,Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3207 u125 125),(R Z6828 u64 64),(R u1 Z7 1)⟩,⟨Z567,(R Z4390 u103 103),Z7733,Z567⟩,⟨Z1381,Z5117,Z1381,Z1381⟩,⟨Z2171,(R (R (R Z5717 u96 96) u102 102) u103 103),Z2171,Z2171⟩⟩,⟨⟨Z139,Z3491,Z7110,Z139⟩,⟨(R u20 Z894 20),(R (R Z4658 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1486 93),Z5245,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z5875,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z322,Z3756,(R (R Z7411 u16 16) u80 80),Z322⟩,⟨Z1111,Z4824,Z1111,Z1111⟩,⟨Z1758,(R Z5458 u96 96),Z1758,Z1758⟩,⟨(R u49 Z2529 49),Z6246,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z472,(R (R Z4108 u56 56) u120 120),Z7489,Z472⟩,⟨Z1204,(R Z4958 u103 103),Z1204,Z1204⟩,⟨Z1931,Z5591,Z1931,Z1931⟩,⟨(R u127 Z2828 127),Z6510,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3318,Z6869,(R u65 Z29 65)⟩,⟨(R (R Z614 u80 80) u108 108),Z4476,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1402,(R Z5143 u96 96),Z1402,Z1402⟩,⟨Z2204,(R (R (R Z5743 u56 56) u96 96) u120 120),Z2204,Z2204⟩⟩,⟨⟨(R Z190 u84 84),Z3563,(R (R Z7196 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z979,(R (R Z4716 u56 56) u120 120),Z979,Z979⟩,⟨(R u29 Z1507 29),Z5270,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),Z6014,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z353,Z3830,(R (R Z7429 u16 16) u80 80),Z353⟩,⟨Z1134,(R (R Z4850 u96 96) u102 102),Z1134,Z1134⟩,⟨Z1800,(R Z5481 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z499,Z4168,Z7516,Z499⟩,⟨Z1254,(R Z4993 u102 102),Z1254,Z1254⟩,⟨Z1986,Z5615,Z1986,Z1986⟩,⟨(R u60 Z2959 60),Z6622,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,Z6947,(R u65 Z62 65)⟩,⟨(R Z694 u16 16),(R Z4547 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1419,Z5176,Z1419,Z1419⟩,⟨(R u44 Z2249 44),(R (R Z5775 u56 56) u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨Z255,Z3619,(R (R Z7297 u16 16) u80 80),Z255⟩,⟨(R u20 Z998 20),(R Z4759 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 Z1565 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u108 108),Z6082,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z380,Z3975,(R (R Z7447 u16 16) u80 80),Z380⟩,⟨Z1158,(R Z4876 u103 103),Z1158,Z1158⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6365,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z522,(R Z4219 u102 102),Z7570,Z522⟩,⟨Z1328,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1328,Z1328⟩,⟨Z2043,Z5645,Z2043,Z2043⟩,⟨Z2999,(R (R Z6782 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3424,(R (R Z7071 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z767,(R (R (R Z4606 u56 56) u102 102) u120 120),Z767,Z767⟩,⟨(R (R Z1460 u84 84) u96 96),Z5220,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2304 45),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z287,Z3677,Z7351,Z287⟩,⟨Z1065,Z4799,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5433,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6170,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z4070,(R (R Z7465 u16 16) u80 80),Z406⟩,⟨Z1184,(R Z4910 u96 96),Z1184,Z1184⟩,⟨Z1854,(R Z5559 u103 103),Z1854,Z1854⟩,⟨(R Z2731 u125 125),Z6442,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z547,(R Z4333 u102 102),Z7662,Z547⟩,⟨Z1351,Z5066,Z1351,Z1351⟩,⟨Z2107,(R Z5682 u103 103),Z2107,Z2107⟩,⟨(R u60 Z3067 60),(R Z6805 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3244 127),Z6833,(R u1 Z16 1)⟩,⟨(R u44 Z574 44),(R (R Z4406 u56 56) u120 120),Z7742,(R u44 Z574 44)⟩,⟨Z1385,(R Z5127 u96 96),Z1385,Z1385⟩,⟨(R Z2183 u108 108),(R (R (R (R Z5721 u56 56) u96 96) u102 102) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u20 Z160 20),Z3500,Z7122,(R u20 Z160 20)⟩,⟨Z928,Z4668,Z928,Z928⟩,⟨(R u93 Z1491 93),Z5251,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z5962,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z329,Z3762,(R (R Z7415 u16 16) u80 80),Z329⟩,⟨Z1118,(R Z4829 u102 102),Z1118,Z1118⟩,⟨Z1762,(R Z5464 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z6270,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z480,Z4122,Z7495,Z480⟩,⟨(R u20 Z1212 20),(R Z4971 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1937,(R (R Z5599 u96 96) u102 102),Z1937,Z1937⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,(R (R Z6902 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z618,(R (R Z4498 u56 56) u120 120),Z618,Z618⟩,⟨Z1407,(R Z5149 u103 103),Z1407,Z1407⟩,⟨Z2231,(R Z5754 u102 102),Z2231,Z2231⟩⟩,⟨⟨Z194,Z3574,(R (R (R Z7201 u16 16) u64 64) u80 80),Z194⟩,⟨(R Z984 u84 84),Z4737,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1531 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),Z6030,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z359,Z3857,(R (R (R Z7433 u16 16) u64 64) u80 80),Z359⟩,⟨Z1140,(R (R (R Z4855 u56 56) u96 96) u120 120),Z1140,Z1140⟩,⟨Z1815,Z5488,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z503,Z4182,Z7527,Z503⟩,⟨(R u93 Z1281 93),(R Z5002 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,(R Z5620 u102 102),Z1999,Z1999⟩,⟨Z2978,(R Z6670 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,Z6954,(R u65 Z66 65)⟩,⟨Z715,(R Z4560 u103 103),Z715,Z715⟩,⟨(R u60 Z1423 60),Z5185,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z5789 u102 102) u103 103),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨Z263,Z3635,(R (R Z7302 u16 16) u80 80),Z263⟩,⟨(R u20 Z1002 20),Z4766,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5301,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6106,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z386,Z4023,(R (R Z7451 u16 16) u80 80),Z386⟩,⟨Z1167,(R Z4881 u103 103),Z1167,Z1167⟩,⟨(R u44 Z1832 44),(R (R Z5528 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6382,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z531,Z4227,(R Z7577 u64 64),Z531⟩,⟨Z1335,(R (R Z5038 u56 56) u120 120),Z1335,Z1335⟩,⟨(R Z2053 u56 56),(R (R Z5655 u96 96) u103 103),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u127 Z3038 127),(R (R Z6787 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,(R (R Z7076 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z773 u80 80),(R Z4615 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z5229,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5823 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z296 u102 102),Z3688,(R (R Z7398 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R u93 Z1082 93),Z4803,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6186,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4083,(R (R Z7475 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1191,(R Z4926 u96 96),Z1191,Z1191⟩,⟨Z1863,(R Z5564 u103 103),Z1863,Z1863⟩,⟨(R Z2756 u56 56),Z6454,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z554,(R Z4339 u103 103),Z7688,Z554⟩,⟨Z1355,(R Z5091 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6810,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3258 u125 125) 127),Z6842,(R u65 Z21 65)⟩,⟨(R u44 Z581 44),(R Z4427 u96 96),Z7770,(R u44 Z581 44)⟩,⟨Z1391,Z5133,Z1391,Z1391⟩,⟨Z2187,(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),Z2187,Z2187⟩⟩,⟨⟨Z174,Z3521,Z7180,Z174⟩,⟨(R Z932 u84 84),Z4687,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5259 u96 96) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z340,Z3773,(R (R Z7420 u16 16) u80 80),Z340⟩,⟨Z1122,(R (R Z4834 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1782,(R (R Z5469 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z488,Z4142,(R Z7500 u64 64),Z488⟩,⟨(R Z1225 u56 56),(R (R Z4975 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1946,(R Z5603 u96 96),Z1946,Z1946⟩,⟨(R u113 Z2933 113),Z6570,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R (R Z6935 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4522 u96 96) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1411,(R (R Z5157 u102 102) u103 103),Z1411,Z1411⟩,⟨(R Z2237 u108 108),(R Z5763 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,Z7240,(R u65 Z226 65)⟩,⟨(R u20 Z990 20),Z4744,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1535 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6050,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z366,Z3873,(R (R Z7438 u16 16) u80 80),Z366⟩,⟨Z1145,Z4861,Z1145,Z1145⟩,⟨(R u44 Z1820 44),(R (R Z5495 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2612 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z507,Z4196,Z7537,Z507⟩,⟨(R u93 Z1293 93),(R Z5007 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R (R (R Z5628 u56 56) u103 103) u120 120),Z2030,Z2030⟩,⟨Z2990,(R (R Z6733 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,Z6976,(R u65 Z70 65)⟩,⟨(R Z721 u80 80),(R (R Z4590 u102 102) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u20 Z1427 20),(R Z5211 u96 96),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z5796 u102 102),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z269,Z3642,(R (R (R Z7306 u16 16) u64 64) u80 80),Z269⟩,⟨(R u20 Z1006 20),Z4772,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1627 u16 16),Z5419,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2494 49),Z6118,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z395,(R (R Z4034 u56 56) u120 120),(R (R Z7456 u16 16) u80 80),Z395⟩,⟨Z1173,(R (R Z4890 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u44 Z1836 44),(R Z5537 u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2694 49),Z6402,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z537,(R (R Z4238 u56 56) u120 120),Z7618,Z537⟩,⟨Z1342,Z5049,Z1342,Z1342⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5667,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z3045,(R (R Z6791 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R (R Z7080 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1472 29),Z5235,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z300,Z3699,(R (R Z7402 u16 16) u80 80),Z300⟩,⟨Z1095,Z4808,Z1095,Z1095⟩,⟨Z1733,(R Z5443 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2518 113),Z6210,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4094,(R (R Z7479 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1196,Z4931,Z1196,Z1196⟩,⟨(R Z1868 u108 108),(R (R Z5573 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6474,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z558,Z4347,Z7703,Z558⟩,⟨Z1359,Z5097,Z1359,Z1359⟩,⟨(R u44 Z2138 44),Z5700,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3182 u64 64),(R Z6817 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3263 u125 125) 127),Z6851,(R u65 Z25 65)⟩,⟨Z599,(R (R Z4454 u56 56) u120 120),Z7784,Z599⟩,⟨Z1395,(R (R Z5139 u96 96) u102 102),Z1395,Z1395⟩,⟨(R u44 Z2194 44),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨Z182,Z3533,(R (R Z7191 u16 16) u80 80),Z182⟩,⟨(R u20 Z941 20),(R (R Z4695 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1503 29),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z5994,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3817,(R (R Z7424 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1128,Z4842,Z1128,Z1128⟩,⟨Z1788,(R Z5475 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2557 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z495,Z4162,Z7509,Z495⟩,⟨(R (R Z1250 u84 84) u120 120),Z4981,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1950,Z5610,Z1950,Z1950⟩,⟨Z2946,Z6606,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R (R Z6940 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z688,(R Z4534 u96 96),Z688,Z688⟩,⟨(R u20 Z1415 20),(R Z5165 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,Z5769,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z239 65),Z3615,(R (R Z7293 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u20 Z994 20),Z4753,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1554 29),(R Z5287 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 Z2440 44),Z6062,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R Z375 u16 16),Z3877,(R (R Z7442 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1149,(R (R Z4868 u102 102) u103 103),Z1149,Z1149⟩,⟨Z1824,(R (R Z5504 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z511,Z4206,(R Z7556 u64 64),Z511⟩,⟨Z1315,Z5019,Z1315,Z1315⟩,⟨Z2035,Z5638,Z2035,Z2035⟩,⟨(R Z2994 u124 124),Z6771,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R (R Z7038 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z746 u16 16),(R Z4596 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5215,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2299 45),(R Z5802 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z276,Z3651,Z7318,Z276⟩,⟨(R u20 Z1010 20),(R Z4776 u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5426,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6134,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z402,Z4054,(R (R (R Z7460 u16 16) u64 64) u80 80),Z402⟩,⟨Z1179,Z4906,Z1179,Z1179⟩,⟨Z1847,(R (R Z5547 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z6418,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z543,Z4314,Z7640,Z543⟩,⟨Z1346,(R Z5062 u96 96),Z1346,Z1346⟩,⟨Z2083,(R Z5675 u102 102),Z2083,Z2083⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6795,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,Z7084,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4643 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1477 29),Z5240,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5848 u56 56) u120 120),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z310,Z3735,(R (R Z7407 u16 16) u80 80),Z310⟩,⟨Z1102,(R Z4818 u103 103),Z1102,Z1102⟩,⟨Z1737,Z5452,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6237,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z460,Z4100,(R (R Z7484 u16 16) u80 80),Z460⟩,⟨Z1200,Z4953,Z1200,Z1200⟩,⟨(R u45 Z1873 45),(R Z5587 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6498,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z562,(R (R Z4356 u56 56) u120 120),Z7720,Z562⟩,⟨Z1368,Z5109,Z1368,Z1368⟩,⟨(R u44 Z2151 44),(R Z5710 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3197,Z6821,Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3208 u125 125),Z6829,(R u1 Z8 1)⟩,⟨Z568,Z4395,Z7735,Z568⟩,⟨Z1382,(R Z5118 u102 102),Z1382,Z1382⟩,⟨Z2179,(R (R Z5718 u96 96) u102 102),Z2179,Z2179⟩⟩,⟨⟨Z141,Z3493,Z7113,Z141⟩,⟨Z908,(R (R Z4659 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1487 93),(R Z5247 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z5919,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z323,Z3758,(R (R Z7412 u16 16) u80 80),Z323⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨(R Z1759 u102 102),(R Z5459 u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2530 49),Z6250,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z475,Z4114,Z7490,Z475⟩,⟨(R u20 Z1206 20),Z4961,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1934,Z5593,Z1934,Z1934⟩,⟨(R u127 Z2831 127),Z6518,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,Z6871,(R u65 Z30 65)⟩,⟨(R Z615 u108 108),(R Z4482 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1403,(R (R (R Z5144 u56 56) u96 96) u120 120),Z1403,Z1403⟩,⟨Z2209,(R Z5745 u96 96),Z2209,Z2209⟩⟩,⟨⟨(R Z191 u84 84),Z3564,(R (R Z7197 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z980,Z4733,Z980,Z980⟩,⟨(R u29 Z1508 29),Z5272,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6018,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z354,Z3847,(R (R Z7430 u16 16) u80 80),Z354⟩,⟨Z1135,(R (R Z4851 u96 96) u103 103),Z1135,Z1135⟩,⟨(R Z1812 u103 103),(R Z5482 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z6317 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z500,(R (R Z4174 u56 56) u120 120),Z7522,Z500⟩,⟨(R u29 Z1255 29),Z4995,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,(R (R Z5617 u102 102) u103 103),Z1987,Z1987⟩,⟨(R u60 Z2962 60),Z6654,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,Z6948,(R u65 Z63 65)⟩,⟨(R Z695 u16 16),(R Z4548 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1420 60),Z5178,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5777,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨Z256,Z3620,(R (R Z7298 u16 16) u80 80),Z256⟩,⟨(R u20 Z999 20),(R Z4760 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u29 Z1567 29),Z5296,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6086,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z382,Z3983,(R (R Z7448 u16 16) u80 80),Z382⟩,⟨Z1160,(R Z4877 u103 103),Z1160,Z1160⟩,⟨(R u44 Z1829 44),(R Z5524 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6366,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z524,(R Z4220 u102 102),Z7572,Z524⟩,⟨Z1329,(R Z5034 u103 103),Z1329,Z1329⟩,⟨Z2045,(R (R Z5648 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u60 Z3009 60),(R (R Z6783 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,(R (R Z7072 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z768,(R (R (R Z4607 u56 56) u102 102) u120 120),Z768,Z768⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5224 u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2312 45),(R Z5818 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z290,Z3679,Z7362,Z290⟩,⟨(R u93 Z1070 93),Z4800,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4071,(R (R Z7466 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1186,(R Z4913 u103 103),Z1186,Z1186⟩,⟨Z1856,(R Z5560 u103 103),Z1856,Z1856⟩,⟨Z2734,Z6449,Z2734,Z2734⟩⟩,⟨⟨Z548,(R Z4334 u102 102),Z7679,Z548⟩,⟨Z1352,Z5068,Z1352,Z1352⟩,⟨(R u109 Z2110 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6806,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3246 127),Z6837,(R u1 Z18 1)⟩,⟨(R u44 Z575 44),Z4414,Z7745,(R u44 Z575 44)⟩,⟨Z1388,(R Z5129 u102 102),Z1388,Z1388⟩,⟨(R Z2184 u108 108),(R (R Z5723 u96 96) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u20 Z161 20),Z3506,Z7131,(R u20 Z161 20)⟩,⟨Z929,(R (R Z4677 u56 56) u120 120),Z929,Z929⟩,⟨(R u93 Z1493 93),Z5253,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z5966,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z331,Z3763,(R (R Z7417 u16 16) u80 80),Z331⟩,⟨Z1119,(R Z4830 u103 103),Z1119,Z1119⟩,⟨(R Z1763 u102 102),Z5466,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2550 113),Z6278,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z481,Z4124,Z7496,Z481⟩,⟨(R u20 Z1213 20),Z4972,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1940,(R (R Z5600 u96 96) u103 103),Z1940,Z1940⟩,⟨(R u113 Z2921 113),Z6546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R (R Z6932 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z628 29) 45),Z4506,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1408,Z5152,Z1408,Z1408⟩,⟨Z2232,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2232,Z2232⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z7206,(R u1 Z195 1)⟩,⟨(R Z985 u84 84),Z4739,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5278 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6034,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z360,Z3861,(R (R Z7434 u16 16) u80 80),Z360⟩,⟨Z1142,(R Z4857 u96 96),Z1142,Z1142⟩,⟨(R Z1817 u103 103),(R (R Z5490 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6327 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z4184,Z7528,Z504⟩,⟨(R u93 Z1286 93),(R (R Z5003 u96 96) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,(R (R (R Z5621 u56 56) u102 102) u120 120),Z2001,Z2001⟩,⟨Z2979,Z6674,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,Z6955,(R u65 Z67 65)⟩,⟨(R Z718 u80 80),(R (R Z4575 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u20 Z1424 20),(R (R Z5188 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z5790 u102 102) u103 103),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨Z264,Z3637,(R (R Z7303 u16 16) u80 80),Z264⟩,⟨(R u20 Z1003 20),Z4769,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1593 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z389,Z4027,(R (R (R Z7452 u16 16) u64 64) u80 80),Z389⟩,⟨Z1169,Z4884,Z1169,Z1169⟩,⟨(R u44 Z1833 44),Z5530,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6386,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z533,Z4228,Z7582,Z533⟩,⟨Z1336,Z5042,Z1336,Z1336⟩,⟨(R Z2055 u56 56),(R Z5656 u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3042 127),(R (R Z6788 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3454,(R (R Z7077 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z774 u80 80),(R Z4623 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1468 29),Z5230,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z297 u102 102),Z3689,(R (R Z7399 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R u93 Z1083 93),(R Z4804 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6190,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4087 u102 102),(R (R Z7476 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1192,Z4927,Z1192,Z1192⟩,⟨(R Z1865 u108 108),Z5566,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2757 u56 56),Z6458,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z555,(R Z4340 u103 103),Z7689,Z555⟩,⟨Z1356,(R Z5093 u102 102),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5693,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,Z6812,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R Z3259 u125 125) 127),Z6843,(R u65 Z22 65)⟩,⟨(R u44 Z585 44),Z4442,Z7773,(R u44 Z585 44)⟩,⟨Z1392,(R (R Z5134 u56 56) u120 120),Z1392,Z1392⟩,⟨(R Z2188 u108 108),(R (R Z5730 u96 96) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z176,Z3527,(R (R Z7188 u16 16) u80 80),Z176⟩,⟨(R Z933 u84 84),Z4688,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1500,(R (R Z5260 u96 96) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z5982,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z343,Z3810,(R (R Z7421 u16 16) u80 80),Z343⟩,⟨Z1124,Z4836,Z1124,Z1124⟩,⟨Z1783,Z5471,Z1783,Z1783⟩,⟨(R u113 Z2554 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z489,(R Z4146 u96 96),Z7501,Z489⟩,⟨Z1230,Z4977,Z1230,Z1230⟩,⟨Z1947,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1947,Z1947⟩,⟨(R u113 Z2934 113),Z6578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,(R (R Z6936 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4527 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,(R Z5158 u102 102),Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z7245,(R u65 Z227 65)⟩,⟨(R u20 Z991 20),Z4745,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1536 93),(R Z5283 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6054,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z369,Z3874,(R (R Z7439 u16 16) u80 80),Z369⟩,⟨Z1146,Z4863,Z1146,Z1146⟩,⟨Z1821,Z5497,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z508,Z4198,Z7552,Z508⟩,⟨Z1304,(R (R (R Z5008 u56 56) u96 96) u120 120),Z1304,Z1304⟩,⟨Z2031,Z5632,Z2031,Z2031⟩,⟨Z2991,(R (R Z6749 u16 16) u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z6982,(R u65 Z71 65)⟩,⟨Z722,(R (R Z4592 u102 102) u103 103),Z722,Z722⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5212,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z5797 u102 102),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z270,Z3644,Z7307,Z270⟩,⟨(R u20 Z1007 20),(R Z4773 u96 96),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1628 u64 64),(R Z5420 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2497 49),Z6122,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z398,(R (R Z4035 u56 56) u120 120),(R (R Z7457 u16 16) u80 80),Z398⟩,⟨Z1175,(R (R Z4894 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1837,(R (R (R Z5538 u56 56) u96 96) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2700 49),Z6406,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z539,(R (R Z4239 u56 56) u120 120),Z7620,Z539⟩,⟨Z1343,(R (R Z5052 u56 56) u120 120),Z1343,Z1343⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z5668 u56 56) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R Z3049 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1473 29),(R Z5236 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z5838,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z302,Z3706,(R (R Z7403 u16 16) u80 80),Z302⟩,⟨Z1096,(R (R Z4809 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1734,Z5448,Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z6218,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4095,(R (R Z7480 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1197,Z4932,Z1197,Z1197⟩,⟨(R Z1869 u108 108),(R (R Z5577 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2782 u120 120),Z6478,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z559,(R (R Z4353 u56 56) u120 120),Z7707,Z559⟩,⟨Z1360,(R (R Z5098 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u44 Z2140 44),(R (R Z5703 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3183,Z6818,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3293 127),(R Z6855 u64 64),(R u65 Z26 65)⟩,⟨Z605,(R (R Z4455 u56 56) u120 120),(R Z7807 u64 64),Z605⟩,⟨Z1396,(R (R Z5140 u96 96) u103 103),Z1396,Z1396⟩,⟨(R u44 Z2197 44),(R Z5736 u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z185,Z3536,(R (R Z7192 u16 16) u80 80),Z185⟩,⟨Z953,(R (R Z4696 u56 56) u120 120),Z953,Z953⟩,⟨(R u29 Z1504 29),(R Z5266 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z5998,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z350 u103 103),Z3818,(R (R Z7425 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1131,(R (R Z4845 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1789,(R Z5476 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z496,Z4163,(R Z7511 u64 64),Z496⟩,⟨(R (R Z1251 u96 96) u120 120),Z4986,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z1981,Z5611,Z1981,Z1981⟩,⟨(R u60 Z2947 60),Z6610,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R (R Z6941 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z689,(R (R (R Z4538 u56 56) u96 96) u120 120),Z689,Z689⟩,⟨Z1416,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1416,Z1416⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z5770 u56 56) u120 120),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨Z244,Z3616,(R (R Z7294 u16 16) u80 80),Z244⟩,⟨(R u20 Z995 20),Z4754,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1555 29),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6066,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z3878,(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z377 u16 16)⟩,⟨Z1151,(R Z4869 u102 102),Z1151,Z1151⟩,⟨Z1825,Z5509,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6354,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z4207,Z7562,Z512⟩,⟨Z1316,(R Z5024 u102 102),Z1316,Z1316⟩,⟨Z2037,(R (R Z5639 u56 56) u120 120),Z2037,Z2037⟩,⟨(R Z2995 u124 124),(R (R Z6779 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3418,(R (R Z7068 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z747 u16 16),(R Z4599 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1432 60),Z5216,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2300 45),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z281,Z3671,Z7335,Z281⟩,⟨(R u20 Z1015 20),Z4777,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5427 u56 56) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6138,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4055,(R (R Z7462 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1180,Z4907,Z1180,Z1180⟩,⟨Z1848,(R Z5552 u102 102),Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z544,Z4316,(R Z7642 u64 64),Z544⟩,⟨Z1347,Z5063,Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3061 60),Z6800,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z7086,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1483 29),Z5241,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R (R Z5853 u56 56) u120 120),Z2329,Z2329⟩⟩,⟨⟨Z315,Z3738,(R (R Z7408 u16 16) u80 80),Z315⟩,⟨Z1105,Z4819,Z1105,Z1105⟩,⟨Z1752,(R (R Z5455 u96 96) u102 102),Z1752,Z1752⟩,⟨(R u49 Z2525 49),Z6238,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z465,(R (R Z4105 u56 56) u120 120),(R (R Z7486 u16 16) u80 80),Z465⟩,⟨Z1201,Z4954,Z1201,Z1201⟩,⟨(R u109 Z1917 109),Z5588,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z6501,Z2787,Z2787⟩⟩,⟨⟨Z563,Z4362,Z7721,Z563⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨(R u44 Z2152 44),(R Z5711 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3198,Z6823,Z3198,Z3198⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38187 ok38187)
