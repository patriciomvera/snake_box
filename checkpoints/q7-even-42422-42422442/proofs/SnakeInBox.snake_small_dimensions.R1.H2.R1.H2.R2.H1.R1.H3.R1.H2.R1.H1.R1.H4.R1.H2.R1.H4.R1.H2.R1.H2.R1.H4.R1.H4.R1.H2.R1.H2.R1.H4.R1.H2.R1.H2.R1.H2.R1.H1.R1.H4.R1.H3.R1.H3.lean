import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s27573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150548910053085855760) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 1130493675819008012) (lf 15772016811) (lf 15772016811)) (node (lf 8389402717) (lf 7674593210272011567118) (lf 8389402717) (lf 8389402717)) (lf 141304224719085)) (node (node (lf 1122313) (lf 1135039058096914544) (lf 1122313) (lf 1122313)) (node (lf 1098981675319574676) (lf 1130534358420930582) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443613413) (lf 1153035863883120662) (lf 16443613413) (lf 16443613413)) (lf 3260711)) (node (node (lf 14026940553) (lf 8855446056262632734764) (lf 14026940553) (lf 14026940553)) (node (lf 4899528773) (lf 1130534361507938372) (lf 4899528773) (lf 4899528773)) (node (lf 132507057873069) (lf 9003083055948826001446) (lf 132507057873069) (lf 132507057873069)) (lf 3309943)) (node (node (lf 1351843) (lf 131954281152584) (lf 1351843) (lf 1351843)) (node (lf 14430150867) (lf 7305658325498614562824) (lf 14430150867) (lf 14430150867)) (lf 112434676557187076642734132) (lf 954870335466537012))) (node (node (node (lf 1204363) (lf 105564660285484) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 698139315632504846) (lf 11745419407) (lf 11745419407)) (node (lf 1827031) (lf 9076861011850404134926) (lf 1827031) (lf 1827031)) (lf 141303956250817)) (node (node (lf 1138699) (lf 8855247895680004816936) (lf 1138699) (lf 1138699)) (node (lf 1405189058262892584) (lf 1130531060825522212) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6912794663) (lf 1107975676205924388) (lf 6912794663) (lf 6912794663)) (lf 3162439)) (node (node (lf 117110136283283) (lf 116559910174792) (lf 117110136283283) (lf 117110136283283)) (node (lf 5436416009) (lf 1130531063778312272) (lf 5436416009) (lf 5436416009)) (node (lf 7584211051) (lf 140751447654456) (lf 7584211051) (lf 7584211051)) (lf 79169669586960)) (node (node (lf 8412526040113757855906) (lf 1117009263874179144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 134704470204565) (lf 9002893888271801679880) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513108) (lf 116561319460936))) (node (node (node (lf 9463472261) (lf 954862087652933684) (lf 9463472261) (lf 9463472261)) (node (lf 12953428137) (lf 140754333843470) (lf 12953428137) (lf 12953428137)) (node (lf 843843) (lf 891794094777892884) (lf 843843) (lf 843843)) (lf 3178761)) (node (node (lf 148435076464646) (lf 7896161319033439420456) (lf 148435076464646) (lf 148435076464646)) (node (lf 16980091061) (lf 1130531060959739942) (lf 16980091061) (lf 16980091061)) (node (lf 57731139051561) (lf 1153035864822644772) (lf 57731139051561) (lf 57731139051561)) (lf 3375457)) (node (node (lf 14429708439) (lf 1116991671688036404) (lf 14429708439) (lf 14429708439)) (node (lf 129757137633420) (lf 1108015261108060268) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192107241) (lf 1153049061109858372) (lf 132507192107241) (lf 132507192107241)) (lf 138551552622716)) (node (node (lf 127005875298439) (lf 698139315229851656) (lf 127005875298439) (lf 127005875298439)) (node (lf 135804116066455) (lf 1153055654153191432) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383) (lf 1080950781652107280))) (node (node (node (lf 2617368583) (lf 123155906297928) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 1130537656821645332) (lf 16308953267) (lf 16308953267)) (node (lf 8929278100447367282850) (lf 1153011674626949142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211543)) (node (node (lf 1225023080250834952) (lf 1008906383632629804) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11953940565910645915652) (lf 138004547862584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 7674728331454972461094) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260781)) (node (node (lf 1269899) (lf 116560447045704) (lf 1269899) (lf 1269899)) (node (lf 1712209) (lf 9002677715489687502856) (lf 1712209) (lf 1712209)) (node (lf 17248952529) (lf 1153055658313941062) (lf 17248952529) (lf 17248952529)) (lf 94568939323436)) (node (node (lf 57728185999369) (lf 1044920334828765192) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120967241) (lf 6051207674188580175886) (lf 8120967241) (lf 8120967241)) (lf 8121131065) (lf 7822230214356251344912)))) (node (node (node (node (lf 286727) (lf 9298167898639304491024) (lf 286727) (lf 286727)) (node (lf 164933992292364) (lf 137998104985612) (lf 164933992292364) (lf 164933992292364)) (node (lf 1024093) (lf 9076545759876487626766) (lf 1024093) (lf 1024093)) (lf 9445872513900345131196)) (node (node (lf 40133315338245) (lf 7822194198753371848744) (lf 40133315338245) (lf 40133315338245)) (node (lf 100617327796375) (lf 140754333909014) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547813) (lf 7231871364596804927524) (lf 16443547813) (lf 16443547813)) (lf 3178809)) (node (node (lf 1543675923) (lf 12886393006) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874311) (lf 140754334285892) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091621) (lf 891820483057057848) (lf 139104396091621) (lf 139104396091621)) (lf 3391869)) (node (node (lf 1351717) (lf 1080980471687282772) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 9076545756577952743432) (lf 14430134419) (lf 14430134419)) (lf 139104664576181) (lf 1116991671687995444))) (node (node (node (lf 7158066364012550996100) (lf 1008900885134966828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 747682759824424974) (lf 131403384938639) (lf 131403384938639)) (node (lf 1585320401457348688) (lf 7305649324896429572116) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1157563659344150720)) (node (node (lf 11476787339) (lf 1008906383364194344) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 1130537657895387172) (lf 2056381) (lf 2056381)) (node (lf 15638257831) (lf 1153029267752779812) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 117110136283269) (lf 954863188640956468) (lf 117110136283269) (lf 117110136283269)) (node (lf 14832771269) (lf 140751448268880) (lf 14832771269) (lf 14832771269)) (node (lf 16175194343) (lf 1108016358136594488) (lf 16175194343) (lf 16175194343)) (lf 1134996725959720976)) (node (node (lf 1368103) (lf 1117024657037197384) (lf 1368103) (lf 1368103)) (node (lf 1098995421161226388) (lf 9002902895471056437256) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9298262528114529304756) (lf 131954482479176))) (node (node (node (lf 10000375941) (lf 12215107656) (lf 10000375941) (lf 10000375941)) (node (lf 16174653585) (lf 747682760227078164) (lf 16174653585) (lf 16174653585)) (node (lf 1925349) (lf 1107966880112902164) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 11745222795) (lf 9298122875837170237480) (lf 11745222795) (lf 11745222795)) (node (lf 1597507) (lf 1130537658029604902) (lf 1597507) (lf 1597507)) (node (lf 108807456308923179341512744) (lf 1153052357497307172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795)) (node (node (lf 100615985488019) (lf 9150539922645040398388) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040845521) (lf 1130538762373087342) (lf 16040845521) (lf 16040845521)) (node (lf 16175194345) (lf 1153055658179723332) (lf 16175194345) (lf 16175194345)) (lf 810740302842593320)) (node (node (lf 8486322021408760414342) (lf 738675560167014408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1108003719927611542) (lf 1153012773467504652) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9150697582724241866934) (lf 756683907067609104))) (node (node (node (lf 4765048839) (lf 963886879093735508) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 738675561106538518) (lf 64325255864357) (lf 64325255864357)) (node (lf 7047258181) (lf 936831191234314262) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 9731956873) (lf 963875884916981804) (lf 9731956873) (lf 9731956873)) (node (lf 1026937276495052932) (lf 135250333057080) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 7674737338654227218470) (lf 7449976939) (lf 7449976939)) (lf 3309935)) (node (node (lf 10671546511) (lf 138550679928904) (lf 10671546511) (lf 10671546511)) (node (lf 62128917192721) (lf 1153003977105915912) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 1153055658985029712) (lf 16443662547) (lf 16443662547)) (lf 12215238819)) (node (node (lf 11342766217) (lf 1071941932593037320) (lf 11342766217) (lf 11342766217)) (node (lf 1558297154291384394) (lf 7305586271203111387150) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 141303956300009) (lf 1135007171320184848)))) (node (node (node (node (lf 1138821) (lf 105564391850024) (lf 1138821) (lf 1138821)) (node (lf 11611185293) (lf 1130531059214909452) (lf 11611185293) (lf 11611185293)) (node (lf 1810645) (lf 7305793436785970806798) (lf 1810645) (lf 1810645)) (lf 974959)) (node (node (lf 79791760605864921497911300) (lf 100067236446248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135252212596902) (lf 137999715598372) (lf 135252212596902) (lf 135252212596902)) (node (lf 7986815079) (lf 8781397866791225835556) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 14161207443) (lf 136351657083000) (lf 14161207443) (lf 14161207443)) (node (lf 57729259986953) (lf 1062958374113345606) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091565) (lf 936857579513495608) (lf 139104396091565) (lf 139104396091565)) (lf 3383707)) (node (node (lf 88255274414891845003001860) (lf 1080981571198910550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7852433477) (lf 1044909887320424456) (lf 7852433477) (lf 7852433477)) (lf 139104933028021) (lf 131953610063939))) (node (node (node (lf 2483101701) (lf 12886327454) (lf 2483101701) (lf 2483101701)) (node (lf 11745468561) (lf 891797947900542990) (lf 11745468561) (lf 11745468561)) (node (lf 17248821469) (lf 1153011674492731412) (lf 17248821469) (lf 17248821469)) (lf 3219847)) (node (node (lf 3020038157) (lf 105564391145512) (lf 3020038157) (lf 3020038157)) (node (lf 1400987) (lf 91269867438118) (lf 1400987) (lf 1400987)) (node (lf 16577781959) (lf 9002902910864219226148) (lf 16577781959) (lf 16577781959)) (lf 3293521)) (node (node (lf 1252047976952643590) (lf 963875885453852724) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 15906513037) (lf 1130534363923857512) (lf 15906513037) (lf 15906513037)) (node (lf 16040911023) (lf 140753998102584) (lf 16040911023) (lf 16040911023)) (lf 12886237342)) (node (node (lf 10847144904496058220550) (lf 9150548947436481200212) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7986667591) (lf 9076734907762302648328) (lf 7986667591) (lf 7986667591)) (lf 8121147479) (lf 1008922877850550356))) (node (node (node (lf 13221666949) (lf 116561118740564) (lf 13221666949) (lf 13221666949)) (node (lf 1080959579624636560) (lf 1130511268542185492) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1925351) (lf 8560181044298291658772) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 11745353871) (lf 9298239969427482083368) (lf 11745353871) (lf 11745353871)) (node (lf 1614019) (lf 107762541953080) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 891803990382542886) (lf 136905372803303) (lf 136905372803303)) (lf 3211625)) (node (node (lf 7896026205551422750854) (lf 9150593965840568942644) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14966907023) (lf 140754334679156) (lf 14966907023) (lf 14966907023)) (node (lf 141303419347177) (lf 1153035867104346182) (lf 141303419347177) (lf 141303419347177)) (lf 107213658587176)) (node (node (lf 22542605918217) (lf 85221278416904) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167561) (lf 1153030365653811212) (lf 5839167561) (lf 5839167561)) (lf 66528440393833) (lf 7822194185559232315408))) (node (node (node (lf 13355786375) (lf 1135023664934125652) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573477) (lf 137998776074262) (lf 134702322573477) (lf 134702322573477)) (node (lf 7315693605) (lf 1153029266813255702) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 14026940559) (lf 954857684640268332) (lf 14026940559) (lf 14026940559)) (node (lf 12027736542807803314182) (lf 891820488761327684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1126030764565946538) (lf 8560226090190170095654) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3195253)) (node (node (lf 1581215) (lf 1080987068085960800) (lf 1581215) (lf 1581215)) (node (lf 1974481) (lf 7305649318299359805448) (lf 1974481) (lf 1974481)) (node (lf 68727329415253) (lf 9076870070726705397868) (lf 68727329415253) (lf 68727329415253)) (lf 116561320198228)) (node (node (lf 15637749925) (lf 1107970729612066824) (lf 15637749925) (lf 15637749925)) (node (lf 1810587) (lf 9002686725987477143566) (lf 1810587) (lf 1810587)) (lf 140754200477928) (lf 1008911879311720464)))) (node (node (node (node (lf 1138823) (lf 1080956280149770280) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1107970729880502284) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510338135) (lf 8781541969884674048014) (lf 6510338135) (lf 6510338135)) (lf 141304224686305)) (node (node (lf 11342520455) (lf 819754099502645288) (lf 11342520455) (lf 11342520455)) (node (lf 171527639564328) (lf 1130512369127571492) (lf 171527639564328) (lf 171527639564328)) (node (lf 7449927751) (lf 891802890870915108) (lf 7449927751) (lf 7449927751)) (lf 3227973)) (node (node (lf 5704687637) (lf 123158188638304) (lf 5704687637) (lf 5704687637)) (node (lf 7047028805) (lf 1130538759688732742) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 1107994367903711288) (lf 15906676909) (lf 15906676909)) (lf 95668451541008)) (node (node (lf 99517145063557) (lf 1135030264285593696) (lf 99517145063557) (lf 99517145063557)) (node (lf 134704470319301) (lf 140746615619592) (lf 134704470319301) (lf 134704470319301)) (lf 139104664461525) (lf 123158390112352))) (node (node (node (lf 4630618117) (lf 131953073569904) (lf 4630618117) (lf 4630618117)) (node (lf 16174669993) (lf 1130531059349127182) (lf 16174669993) (lf 16174669993)) (node (lf 942181) (lf 7674593213570546450452) (lf 942181) (lf 942181)) (lf 3326211)) (node (node (lf 11610988677) (lf 963862685005971496) (lf 11610988677) (lf 11610988677)) (node (lf 12953559221) (lf 1130512369261789222) (lf 12953559221) (lf 12953559221)) (node (lf 1908841) (lf 8707800041680603316260) (lf 1908841) (lf 1908841)) (lf 3293529)) (node (node (lf 12282159251) (lf 954862082686779444) (lf 12282159251) (lf 12282159251)) (node (lf 129757137731780) (lf 1071986464089030764) (lf 129757137731780) (lf 129757137731780)) (node (lf 62129856946257) (lf 9076689904751377694788) (lf 62129856946257) (lf 62129856946257)) (lf 131952335372400)) (node (node (lf 127005875314855) (lf 698134917183275016) (lf 127005875314855) (lf 127005875314855)) (node (lf 135804116164807) (lf 1153051256106614792) (lf 135804116164807) (lf 135804116164807)) (lf 136905775538359) (lf 86871082860560))) (node (node (node (lf 1543577607) (lf 136352328040568) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 1130531059751780372) (lf 12282405043) (lf 12282405043)) (node (lf 1925315) (lf 9076861015148939018260) (lf 1925315) (lf 1925315)) (lf 3195157)) (node (node (lf 44531361898509) (lf 8264952087519248678956) (lf 44531361898509) (lf 44531361898509)) (node (lf 11953940565910847266882) (lf 138002668585016) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132506789388457) (lf 1098969576328593446) (lf 132506789388457) (lf 132506789388457)) (lf 3342697)) (node (node (lf 1220745) (lf 117660630564950) (lf 1220745) (lf 1220745)) (node (lf 122059750949006) (lf 6124985639985762959368) (lf 122059750949006) (lf 122059750949006)) (node (lf 16175177937) (lf 9076861042636729712710) (lf 16175177937) (lf 16175177937)) (lf 1116985077504344104)) (node (node (lf 57727112241161) (lf 891797947497889800) (lf 57727112241161) (lf 57727112241161)) (node (lf 8120885321) (lf 1153055654421626892) (lf 8120885321) (lf 8120885321)) (lf 66528440295481) (lf 100067236249616))) (node (node (node (lf 11208417415) (lf 1080987066475348064) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460757) (lf 1044920335768289302) (lf 134702859460757) (lf 134702859460757)) (node (lf 15906709733) (lf 9002902903167637831702) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 1187981) (lf 7896161321232462676012) (lf 1187981) (lf 1187981)) (node (lf 14430036103) (lf 1044942876092203076) (lf 14430036103) (lf 14430036103)) (node (lf 13429734148749317144620) (lf 1153035864956862502) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162487)) (node (node (lf 1843393) (lf 1135043457754038392) (lf 1843393) (lf 1843393)) (node (lf 16175079633) (lf 9076536749378697986056) (lf 16175079633) (lf 16175079633)) (lf 68727329169461) (lf 138551552753788)) (node (node (lf 11745468587) (lf 698136016963354636) (lf 11745468587) (lf 11745468587)) (node (lf 2056403) (lf 1153011674090078222) (lf 2056403) (lf 2056403)) (lf 2056427) (lf 963849490866438160))))) (node (node (node (node (node (lf 90117) (lf 9298122862643030704144) (lf 90117) (lf 90117)) (node (lf 15771984011) (lf 747682759690207244) (lf 15771984011) (lf 15771984011)) (node (lf 794717) (lf 8560036925811680657422) (lf 794717) (lf 794717)) (lf 141304224653501)) (node (node (lf 22541129293831) (lf 1135043456143425656) (lf 22541129293831) (lf 22541129293831)) (node (lf 1098977826827436180) (lf 1130537656955863062) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15906676933) (lf 9076861016248450646038) (lf 15906676933) (lf 15906676933)) (lf 3309863)) (node (node (lf 14026940553) (lf 9150593961442522431532) (lf 14026940553) (lf 14026940553)) (node (lf 57729259987013) (lf 1130537660042870852) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 9076870032243798425638) (lf 16980484331) (lf 16980484331)) (lf 3342711)) (node (node (lf 1368227) (lf 136352327729224) (lf 1368227) (lf 1368227)) (node (lf 16309199059) (lf 8560036922513145774088) (lf 16309199059) (lf 16309199059)) (lf 139104933028083) (lf 1008913530995081268))) (node (node (node (lf 1335435) (lf 94568603779116) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 698140415144149006) (lf 16040452263) (lf 16040452263)) (node (lf 14967038111) (lf 6125057704176870785044) (lf 14967038111) (lf 14967038111)) (lf 141303956119745)) (node (node (lf 1006739467) (lf 9297969753449839362088) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 1062939682415673380) (lf 1548467) (lf 1548467)) (node (lf 16040927463) (lf 140748494667812) (lf 16040927463) (lf 16040927463)) (lf 3211591)) (node (node (lf 12147925125) (lf 117659421818952) (lf 12147925125) (lf 12147925125)) (node (lf 57729796874249) (lf 1062963871671484496) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648379043718709350) (lf 140753058463800) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 107212047974416)) (node (node (lf 8412490009117514285188) (lf 1080981565829988424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1098999269653364932) (lf 1153029265873731592) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298276040563618513076) (lf 117660831105096))) (node (node (node (lf 10000343173) (lf 1116991674238566452) (lf 10000343173) (lf 10000343173)) (node (lf 16174653609) (lf 1130485979774369812) (lf 16174653609) (lf 16174653609)) (node (lf 843811) (lf 1062930883168108564) (lf 843811) (lf 843811)) (lf 3211529)) (node (node (lf 9731956875) (lf 8855392010868080934952) (lf 9731956875) (lf 9731956875)) (node (lf 16980091053) (lf 1062940781927301158) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642281) (lf 1153049058962374692) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 12282159239) (lf 1135006070465953844) (lf 12282159239) (lf 12282159239)) (node (lf 14966988999) (lf 1130538762238869612) (lf 14966988999) (lf 14966988999)) (node (lf 141303419363565) (lf 9076861041537218084932) (lf 141303419363565) (lf 141303419363565)) (lf 774711505823563816)) (node (node (lf 6715398561535624495238) (lf 1130484879457419272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1108007568553951430) (lf 8559955859918876213260) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1117028513516142806) (lf 1116979578671136784))) (node (node (node (lf 4764852231) (lf 131951999451208) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 1130538756333289492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876069) (lf 7305658333195195957270) (lf 1876069) (lf 1876069)) (lf 3277079)) (node (node (lf 79724190736521) (lf 1116992774689718316) (lf 79724190736521) (lf 79724190736521)) (node (lf 15369674949) (lf 130852286480440) (lf 15369674949) (lf 15369674949)) (node (lf 1117020816129425576) (lf 8781532975879558823974) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162479)) (node (node (lf 19059671060) (lf 117659958689864) (lf 19059671060) (lf 19059671060)) (node (lf 62128917192777) (lf 9076464691784659927048) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 9076843033735778336848) (lf 1990771) (lf 1990771)) (lf 1080958479508570156)) (node (node (lf 11342766245) (lf 1130531058946473992) (lf 11342766245) (lf 11342766245)) (node (lf 1549304248285167688) (lf 6124994650483552600078) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 8121032761) (lf 100065222393872)))) (node (node (node (node (lf 548871) (lf 774711505488019496) (lf 548871) (lf 548871)) (node (lf 11611234469) (lf 1130512367516958732) (lf 11611234469) (lf 11611234469)) (node (lf 15101305045) (lf 891790796243009550) (lf 15101305045) (lf 15101305045)) (lf 9445872513900345000124)) (node (node (lf 40134926016521) (lf 7895981175048344272936) (lf 40134926016521) (lf 40134926016521)) (node (lf 135801968418983) (lf 747687708499165220) (lf 135801968418983) (lf 135801968418983)) (node (lf 15369543845) (lf 7305658340891777351716) (lf 15369543845) (lf 15369543845)) (lf 3211577)) (node (node (lf 10134659219) (lf 117659959410774) (lf 10134659219) (lf 10134659219)) (node (lf 44535120453641) (lf 936857584546742342) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 1098986069003108408) (lf 16175177957) (lf 16175177957)) (lf 3416479)) (node (node (lf 29140078370853) (lf 1117009268706312276) (lf 29140078370853) (lf 29140078370853)) (node (lf 16309182611) (lf 1153012773199069192) (lf 16309182611) (lf 16309182611)) (lf 134706483601589) (lf 12215148616))) (node (node (node (lf 1089541) (lf 1116987276192055340) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 1130494775464869902) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101321425) (lf 7674584206371291693076) (lf 15101321425) (lf 15101321425)) (lf 1157563658807279808)) (node (node (lf 765696608578928779) (lf 1080963977402253352) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1466539) (lf 1130538757407031332) (lf 1466539) (lf 1466539)) (node (lf 16577847527) (lf 7674737337554715590692) (lf 16577847527) (lf 16577847527)) (lf 3342663)) (node (node (lf 954862087049461892) (lf 1116992775226589236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15906513093) (lf 140754334384208) (lf 15906513093) (lf 15906513093)) (node (lf 132507192058031) (lf 140753461166136) (lf 132507192058031) (lf 132507192058031)) (lf 1135014318145765392)) (node (node (lf 1324080283297005574) (lf 1135039055815114824) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 9003002017000365523092) (lf 9076689871766028861448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040562678857908) (lf 138549404860488))) (node (node (node (lf 11074117765) (lf 123157517418592) (lf 11074117765) (lf 11074117765)) (node (lf 16174817449) (lf 1130494775867523092) (lf 16174817449) (lf 16174817449)) (node (lf 1990885) (lf 140747420925972) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 96217938911367) (lf 8855446054063609479208) (lf 96217938911367) (lf 96217938911367)) (node (lf 565315) (lf 1130538757541249062) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 9076897052742051069988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195235)) (node (node (lf 118208171532435) (lf 9298113875234985246772) (lf 118208171532435) (lf 118208171532435)) (node (lf 14966988943) (lf 140754334629998) (lf 14966988943) (lf 14966988943)) (node (lf 141303419363537) (lf 8560226107782356140102) (lf 141303419363537) (lf 141303419363537)) (lf 100066833752104)) (node (node (lf 8486322024707295297670) (lf 1130493675550572552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1108007568553853078) (lf 1107962482066391052) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1117028512710705334) (lf 8264898028930557345808))) (node (node (node (lf 9597689991) (lf 1008922875367522388) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 1130493676490096662) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047258149) (lf 1107967979624529942) (lf 7047258149) (lf 7047258149)) (lf 3473693)) (node (node (lf 9731956873) (lf 1008911881190768684) (lf 9731956873) (lf 9731956873)) (node (lf 1630279) (lf 138005219033144) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9002902911963730853926) (lf 7315742795) (lf 7315742795)) (lf 3457393)) (node (node (lf 14966579351) (lf 1080980471016194132) (lf 14966579351) (lf 14966579351)) (node (lf 1513271052884049936) (lf 6125057697579801018376) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577880275) (lf 9076861061328427384936) (lf 16577880275) (lf 16577880275)) (lf 12215238723)) (node (node (lf 15637749927) (lf 1130534357481406472) (lf 15637749927) (lf 15637749927)) (node (lf 1827037) (lf 7674521152677973508110) (lf 1827037) (lf 1827037)) (lf 141303956283625) (lf 105562780532752)))) (node (node (node (node (lf 1204357) (lf 92369580523560) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 1062934733606715404) (lf 15906218149) (lf 15906218149)) (node (lf 16980353237) (lf 1153029266276384782) (lf 16980353237) (lf 16980353237)) (lf 141304224751857)) (node (node (lf 9740205152082650513412) (lf 95668786495528) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135252212596886) (lf 882795697320525860) (lf 135252212596886) (lf 135252212596886)) (node (lf 7047274567) (lf 9002758795676143108132) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 12886327368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5436416069) (lf 1130533262130511942) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 1044943972181000248) (lf 16175177901) (lf 16175177901)) (lf 89620802043920)) (node (node (lf 88255274414894044026257412) (lf 1117010368217940054) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5704818709) (lf 1071931485487300616) (lf 5704818709) (lf 5704818709)) (lf 136905641205973) (lf 13087801416))) (node (node (node (lf 4630585349) (lf 11678236744) (lf 4630585349) (lf 4630585349)) (node (lf 16174669997) (lf 1130512367651176462) (lf 16174669997) (lf 16174669997)) (node (lf 17248821457) (lf 747678905762365460) (lf 17248821457) (lf 17248821457)) (lf 3260675)) (node (node (lf 9887652990688889487364) (lf 1008911880922333224) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2056363) (lf 137999849816102) (lf 2056363) (lf 2056363)) (node (lf 16577781927) (lf 9076689887159191650340) (lf 16577781927) (lf 16577781927)) (lf 3178841)) (node (node (lf 152837887811590) (lf 1008911881727639604) (lf 152837887811590) (lf 152837887811590)) (node (lf 15906611397) (lf 1130537662458789992) (lf 15906611397) (lf 15906611397)) (node (lf 1080995317913796782) (lf 7674737355146901635140) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10940039240)) (node (node (lf 1324114368157466630) (lf 8855446079352376918102) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5839052823) (lf 1153035862943596552) (lf 5839052823) (lf 5839052823)) (lf 7986896983) (lf 1008923977362178134))) (node (node (node (lf 13221798021) (lf 117660630368342) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475363537040) (lf 1130512368053829652) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1990887) (lf 8781541973183208931348) (lf 1990887) (lf 1990887)) (lf 3260687)) (node (node (lf 6420178585566483398790) (lf 9298275998224501112872) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1630403) (lf 138001863180344) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 936839987327336486) (lf 132506789404841) (lf 132506789404841)) (lf 3228009)) (node (node (lf 1237141) (lf 9298167918430513791028) (lf 1237141) (lf 1237141)) (node (lf 16040648847) (lf 140753998405750) (lf 16040648847) (lf 16040648847)) (node (lf 132507057856721) (lf 8781695123058330501190) (lf 132507057856721) (lf 132507057856721)) (lf 1080956277062172707)) (node (node (lf 57727112241189) (lf 137997836550152) (lf 57727112241189) (lf 57727112241189)) (node (lf 8120885333) (lf 1153049057351761932) (lf 8120885333) (lf 8120885333)) (lf 8121147509) (lf 7895981161854204739600))) (node (node (node (lf 10134610055) (lf 1080981568917209174) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573461) (lf 1130511268676403222) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852564549) (lf 7674737329858134196246) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 9731940489) (lf 963864884029227052) (lf 9731940489) (lf 9731940489)) (node (lf 98531217821732469624815622) (lf 1130512371275055172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 8781587019075087368230) (lf 1941613) (lf 1941613)) (lf 3277173)) (node (node (lf 1843359) (lf 1135030263614505056) (lf 1843359) (lf 1843359)) (node (lf 1712273) (lf 7674584199774221926408) (lf 1712273) (lf 1712273)) (node (lf 68727597867093) (lf 9076897092324469669996) (lf 68727597867093) (lf 68727597867093)) (lf 131953073610864)) (node (node (lf 128104447385737) (lf 1130538755527983112) (lf 128104447385737) (lf 128104447385737)) (node (lf 1827027) (lf 6125057700878335901710) (lf 1827027) (lf 1827027)) (lf 140754200461544) (lf 1116998270368808976)))) (node (node (node (node (lf 1204359) (lf 1116985077168799784) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1130538755796418572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 794719) (lf 9002902898769591320590) (lf 794719) (lf 794719)) (lf 141304224686273)) (node (node (lf 9731907717) (lf 810740296735686696) (lf 9731907717) (lf 9731907717)) (node (lf 171531867463732) (lf 936838892849070116) (lf 171531867463732) (lf 171531867463732)) (node (lf 7449927719) (lf 936838887815708708) (lf 7449927719) (lf 7449927719)) (lf 3260741)) (node (node (lf 10182981059645083369476) (lf 131954281660528) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4899512329) (lf 140750777180230) (lf 4899512329) (lf 4899512329)) (node (lf 16980484269) (lf 140750776483896) (lf 16980484269) (lf 16980484269)) (lf 810737552788455440)) (node (node (lf 125906229469349) (lf 1117024661869101168) (lf 125906229469349) (lf 125906229469349)) (node (lf 117112149942421) (lf 7305793433487435923464) (lf 117112149942421) (lf 117112149942421)) (lf 139104664461493) (lf 131954281570416))) (node (node (node (lf 2483200005) (lf 136351120081016) (lf 2483200005) (lf 2483200005)) (node (lf 12953444497) (lf 1062934733740933134) (lf 12953444497) (lf 12953444497)) (node (lf 827459) (lf 9002758786880050085908) (lf 827459) (lf 827459)) (lf 3350935)) (node (node (lf 774698310208405636) (lf 1080956277062434856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953559213) (lf 936839992360697894) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642341) (lf 8781587017975575740452) (lf 66528037642341) (lf 66528037642341)) (lf 3342681)) (node (node (lf 14429642899) (lf 963869282075738164) (lf 14429642899) (lf 14429642899)) (node (lf 120960239304844) (lf 1130534364192292972) (lf 120960239304844) (lf 120960239304844)) (node (lf 62129856913489) (lf 1153030369411907652) (lf 62129856913489) (lf 62129856913489)) (lf 131954482856048)) (node (node (lf 127004935774343) (lf 1130480481410842632) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211661586583) (lf 9076870015751124008968) (lf 118211661586583) (lf 118211661586583)) (lf 136905775440087) (lf 954849992085504016))) (node (node (node (lf 2617319431) (lf 138551351296124) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 1062934734143586324) (lf 12148170899) (lf 12148170899)) (node (lf 1925283) (lf 1153055654958497812) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 44531361898505) (lf 105565331488812) (lf 44531361898505) (lf 44531361898505)) (node (lf 11953868501719538221060) (lf 127553751547960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835899561) (lf 1107976775717552166) (lf 136904835899561) (lf 136904835899561)) (lf 3178861)) (node (node (lf 10067542152) (lf 123158188703840) (lf 10067542152) (lf 10067542152)) (node (lf 130855843971214) (lf 666607515399782408) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419314385) (lf 1153051260267364422) (lf 141303419314385) (lf 141303419314385)) (lf 95669055676460)) (node (node (lf 31338833158153) (lf 1130512367248523272) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510256201) (lf 5534689832924518449166) (lf 6510256201) (lf 6510256201)) (lf 8121147449) (lf 105564794388496))) (node (node (node (lf 13355901063) (lf 1117015863494377568) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 1130531059885998102) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443580645) (lf 1153030366324899862) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 14026940557) (lf 9150539918246993887276) (lf 14026940557) (lf 14026940557)) (node (lf 15503777927) (lf 1130531062973005892) (lf 15503777927) (lf 15503777927)) (node (lf 13429788191944845590572) (lf 1153049059096592422) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211639)) (node (node (lf 123158188507280) (lf 116561118134344) (lf 123158188507280) (lf 123158188507280)) (node (lf 15101206673) (lf 1153011673687425032) (lf 15101206673) (lf 15101206673)) (lf 112434676557187077582389332) (lf 100067639058484)) (node (node (lf 11611234443) (lf 698139315498287116) (lf 11611234443) (lf 11611234443)) (node (lf 1728667) (lf 747675607227482126) (lf 1728667) (lf 1728667)) (lf 2072701) (lf 1116971880478736400))))) (node (node (node (node (node (lf 155653) (lf 8855446040869469945872) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1130494775330652172) (lf 1417261) (lf 1417261)) (node (lf 8389369941) (lf 8781397854696597929998) (lf 8389369941) (lf 8389369941)) (lf 141304224522429)) (node (node (lf 40133315338247) (lf 6641602578033813061672) (lf 40133315338247) (lf 40133315338247)) (node (lf 9002857884217955877012) (lf 1130538756467507222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15906676901) (lf 9076897045045469675542) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 1712273) (lf 105565197287476) (lf 1712273) (lf 1712273)) (node (lf 40136939708425) (lf 1130538759554515012) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 9076897053841562697766) (lf 139104127639725) (lf 139104127639725)) (lf 3187075)) (node (node (lf 1400995) (lf 138551351017544) (lf 1400995) (lf 1400995)) (node (lf 14295916691) (lf 8781397851398063046664) (lf 14295916691) (lf 14295916691)) (lf 136905641320661) (lf 1080962877555081268))) (node (node (node (lf 1597579) (lf 954857689606422572) (lf 1597579) (lf 1597579)) (node (lf 16040452239) (lf 1130485979371716622) (lf 16040452239) (lf 16040452239)) (node (lf 1826975) (lf 738671706507608084) (lf 1826975) (lf 1826975)) (lf 1157563659344281824)) (node (node (lf 9597722763) (lf 100066833006632) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 1130533259848810532) (lf 1548459) (lf 1548459)) (node (lf 16577798375) (lf 7305793448880598712356) (lf 16577798375) (lf 16577798375)) (lf 3227975)) (node (node (lf 14295408773) (lf 105565331554356) (lf 14295408773) (lf 14295408773)) (node (lf 7047028745) (lf 1130533262801600592) (lf 7047028745) (lf 7047028745)) (node (lf 16175194347) (lf 1108015258624950328) (lf 16175194347) (lf 16175194347)) (lf 1008895936393117712)) (node (node (lf 8412526037914533249156) (lf 1117010363385823304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 990909030104334484) (lf 7674737322161552801800) (lf 990909030104334484) (lf 990909030104334484)) (lf 9298276040563618382004) (lf 123158389325896))) (node (node (node (lf 11074084997) (lf 1135006072748081204) (lf 11074084997) (lf 11074084997)) (node (lf 12953428113) (lf 738675560972320788) (lf 12953428113) (lf 12953428113)) (node (lf 106994141370981130044981282) (lf 1071938082557067284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260681)) (node (node (lf 96217938911371) (lf 9298113868637915480104) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581245) (lf 1130533259983028262) (lf 1581245) (lf 1581245)) (node (lf 108807751488355205487820872) (lf 9076861023945032040484) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473761)) (node (node (lf 14429642887) (lf 8265096207105371308084) (lf 14429642887) (lf 14429642887)) (node (lf 16040730823) (lf 140754334613612) (lf 16040730823) (lf 16040730823)) (node (lf 141303419363561) (lf 1153051260133146692) (lf 141303419363561) (lf 141303419363561)) (lf 95668787241000)) (node (node (lf 8486322024707362447522) (lf 698140414741495816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 999917328870719638) (lf 7674584201973245181964) (lf 999917328870719638) (lf 999917328870719638)) (lf 1117028513516142774) (lf 1134993977180651536))) (node (node (node (lf 2617434119) (lf 136350046027848) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 140747891441684) (lf 1482805) (lf 1482805)) (node (lf 7315726437) (lf 7674593214670058078230) (lf 7315726437) (lf 7315726437)) (lf 3293463)) (node (node (lf 9731956877) (lf 105564659580972) (lf 9731956877) (lf 9731956877)) (node (lf 14295801989) (lf 138004682096696) (lf 14295801989) (lf 14295801989)) (node (lf 1117024664621465768) (lf 9002893904764476096550) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211631)) (node (node (lf 19059671052) (lf 131953610063944) (lf 19059671052) (lf 19059671052)) (node (lf 53331750363153) (lf 6124994647185017716744) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 1153049061915164752) (lf 7986913395) (lf 7986913395)) (lf 1135001675037114412)) (node (node (lf 92919941079177) (lf 1062934733338279944) (lf 92919941079177) (lf 92919941079177)) (node (lf 1549304248956272712) (lf 675618013189423118) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 141303956300021) (lf 963870385479794704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668787200040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234445) (lf 936833944040112140) (lf 11611234445) (lf 11611234445)) (node (lf 1843421) (lf 1107963581578018830) (lf 1843421) (lf 1843421)) (lf 9445872513899808129212)) (node (node (lf 9740061023700435124228) (lf 8264916056523206393896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968320663) (lf 1130494776941264932) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 7674593222366639472676) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 14161191059) (lf 123157517549664) (lf 14161191059) (lf 14161191059)) (node (lf 7047028807) (lf 1130517868967493702) (lf 7047028807) (lf 7047028807)) (node (lf 132507057823917) (lf 1107993268392067128) (lf 132507057823917) (lf 132507057823917)) (lf 3506557)) (node (node (lf 88255274414894044227608610) (lf 1135023667215827028) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8929188018558074372242) (lf 882780298319167496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104933028069) (lf 12214403139))) (node (node (node (lf 872488965) (lf 98967724736564) (lf 872488965) (lf 872488965)) (node (lf 11745468585) (lf 85221681070094) (lf 11745468585) (lf 11745468585)) (node (lf 17248821471) (lf 9002749779680795328532) (lf 17248821471) (lf 17248821471)) (lf 1157561459784024256)) (node (node (lf 1155085) (lf 1116992774421282856) (lf 1155085) (lf 1155085)) (node (lf 1466523) (lf 140748495478820) (lf 1466523) (lf 1466523)) (node (lf 16040911047) (lf 8560181053094384680996) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 1237015) (lf 105565196451892) (lf 1237015) (lf 1237015)) (node (lf 14027366541) (lf 1062977065811017832) (lf 14027366541) (lf 14027366541)) (node (lf 16175194287) (lf 1108019656671526968) (lf 16175194287) (lf 16175194287)) (lf 107213927727148)) (node (node (lf 1324114368224616482) (lf 1135043453861691464) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1098999269653250196) (lf 1153030365385375752) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2023543) (lf 138551552344136))) (node (node (node (lf 13221601413) (lf 131953610440816) (lf 13221601413) (lf 13221601413)) (node (lf 16174620817) (lf 85222083723284) (lf 16174620817) (lf 16174620817)) (node (lf 1876163) (lf 7305793440084505690132) (lf 1876163) (lf 1876163)) (lf 3326221)) (node (node (lf 10671480967) (lf 9298167911833444024360) (lf 10671480967) (lf 10671480967)) (node (lf 581699) (lf 140748629696550) (lf 581699) (lf 581699)) (node (lf 108807751488355205487591464) (lf 1153055656032239652) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342691)) (node (node (lf 118209782145171) (lf 8265105214304626065460) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040730767) (lf 1130538762775740532) (lf 16040730767) (lf 16040730767)) (node (lf 17248952559) (lf 8781587036667273412678) (lf 17248952559) (lf 17248952559)) (lf 105564391890984)) (node (node (lf 1384489) (lf 747682759421771784) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 140746884055052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1112522164304265398) (lf 864785696119160848))) (node (node (node (lf 10134560903) (lf 1080980469405581396) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 1130494776001740822) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852630117) (lf 140747555143702) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 1187983) (lf 1116998272247857196) (lf 1187983) (lf 1187983)) (node (lf 12027736550504451858498) (lf 17181139000) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 9076689888258703278118) (lf 16040960235) (lf 16040960235)) (lf 3482023)) (node (node (lf 999886538786652302) (lf 1135023666544738388) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12396716473473078722576) (lf 738665109437841416) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9224480056519836713138) (lf 1153052362060709992) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 12886327459)) (node (node (lf 128104447402121) (lf 1098963530357309448) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810643) (lf 8559964868217642598414) (lf 1810643) (lf 1810643)) (lf 140754200477940) (lf 954868683783176208)))) (node (node (node (node (lf 1335429) (lf 954855490583167016) (lf 1335429) (lf 1335429)) (node (lf 12684992653) (lf 1130533258238197772) (lf 12684992653) (lf 12684992653)) (node (lf 2072797) (lf 7674737325460087685134) (lf 2072797) (lf 2072797)) (lf 141304224751841)) (node (node (lf 9740205152083120300038) (lf 954858789789138984) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 135252212498582) (lf 1130511269615927332) (lf 135252212498582) (lf 135252212498582)) (node (lf 7047274535) (lf 9076545771971115532324) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 1220629) (lf 116561118871636) (lf 1220629) (lf 1220629)) (node (lf 57729796874309) (lf 1130534361642156102) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484325) (lf 1071965570347876408) (lf 16980484325) (lf 16980484325)) (lf 107212988088336)) (node (node (lf 99517413531813) (lf 1135024766727454806) (lf 99517413531813) (lf 99517413531813)) (node (lf 7852433429) (lf 1098953083654176776) (lf 7852433429) (lf 7852433429)) (lf 136905641205941) (lf 116561320345684))) (node (node (node (lf 1409392645) (lf 117659422408790) (lf 1409392645) (lf 1409392645)) (node (lf 12953444521) (lf 936833944174329870) (lf 12953444521) (lf 12953444521)) (node (lf 1153045214564942032) (lf 7231871355800711905300) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3285391)) (node (node (lf 11610988683) (lf 1080969474960392232) (lf 11610988683) (lf 11610988683)) (node (lf 2056347) (lf 882796796832153638) (lf 2056347) (lf 2056347)) (node (lf 15503777959) (lf 1153030367264423972) (lf 15503777959) (lf 15503777959)) (lf 3211609)) (node (node (lf 1252047976952643590) (lf 1116998272784728116) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14832672909) (lf 1130538761970434152) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 8560181070686570725444) (lf 1974385) (lf 1974385)) (lf 13087522888)) (node (node (lf 100617059377319) (lf 9298239994716249522262) (lf 100617059377319) (lf 100617059377319)) (node (lf 7986667543) (lf 1153049057083326472) (lf 7986667543) (lf 7986667543)) (lf 13798705064518622167126) (lf 95668115996688))) (node (node (node (lf 1105927) (lf 123158188507232) (lf 1105927) (lf 1105927)) (node (lf 1080969475363504272) (lf 1130517865612050452) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1892547) (lf 9002902902068126203924) (lf 1892547) (lf 1892547)) (lf 3408145)) (node (node (lf 1187857) (lf 105564794617900) (lf 1187857) (lf 1187857)) (node (lf 1728707) (lf 108862053597240) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 1044926379994841126) (lf 136904835915945) (lf 136904835915945)) (lf 3260777)) (node (node (lf 10134659209) (lf 12886392904) (lf 10134659209) (lf 10134659209)) (node (lf 16040845455) (lf 140754334695542) (lf 16040845455) (lf 16040845455)) (node (lf 16175177961) (lf 9076843028238220197958) (lf 16175177961) (lf 16175177961)) (lf 1080956280485314600)) (node (node (lf 31338833174537) (lf 882790748243132424) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510272585) (lf 9076861010750892507148) (lf 6510272585) (lf 6510272585)) (lf 66528440393785) (lf 8264916043329066860560))) (node (node (node (lf 11208351879) (lf 1117010365936238678) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 1130512368188047382) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852564517) (lf 8560181045397803286550) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 9731940489) (lf 1080958476085690412) (lf 9731940489) (lf 9731940489)) (node (lf 12027736550504384708614) (lf 936856485035114564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478765) (lf 9002947947960004640806) (lf 68726792478765) (lf 68726792478765)) (lf 3309941)) (node (node (lf 1581201) (lf 1117024661198012528) (lf 1581201) (lf 1581201)) (node (lf 16175079633) (lf 8560027915313891016712) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867061) (lf 1153055660864077932) (lf 68727597867061) (lf 68727597867061)) (lf 131954482987120)) (node (node (lf 15637749897) (lf 140747891343368) (lf 15637749897) (lf 15637749897)) (node (lf 2056415) (lf 7305649321597894688782) (lf 2056415) (lf 2056415)) (lf 2072827) (lf 1135012668878323728)))) (node (node (node (node (lf 1335431) (lf 1134999475678314536) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 140747891376140) (lf 11745452199) (lf 11745452199)) (node (lf 15101321431) (lf 9076689875064563744782) (lf 15101321431) (lf 15101321431)) (lf 141304224555201)) (node (node (lf 11342585993) (lf 7822230227550390878248) (lf 11342585993) (lf 11342585993)) (node (lf 1405189058262892584) (lf 1130517866685792292) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 7986798663) (lf 1044925280483213348) (lf 7986798663) (lf 7986798663)) (lf 3293509)) (node (node (lf 12147925139) (lf 136352328171640) (lf 12147925139) (lf 12147925139)) (node (lf 57729259970569) (lf 140754334302278) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167084) (lf 1044949469739221048) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 105564056190992)) (node (node (lf 125906229502117) (lf 1135043458425127032) (lf 125906229502117) (lf 125906229502117)) (node (lf 134705007206597) (lf 7674728314962298044424) (lf 134705007206597) (lf 134705007206597)) (lf 139104664330421) (lf 138551351337084))) (node (node (node (lf 4630683653) (lf 138550143336572) (lf 4630683653) (lf 4630683653)) (node (lf 16174817455) (lf 1130533258372415502) (lf 16174817455) (lf 16174817455)) (node (lf 827427) (lf 9076545763175022510100) (lf 827427) (lf 827427)) (lf 3482023)) (node (node (lf 1171471) (lf 1116985074618269736) (lf 1171471) (lf 1171471)) (node (lf 16980123837) (lf 1130517866820010022) (lf 16980123837) (lf 16980123837)) (node (lf 62129454227529) (lf 9002947946860493013028) (lf 62129454227529) (lf 62129454227529)) (lf 3359067)) (node (node (lf 10671546503) (lf 1008905279020531764) (lf 10671546503) (lf 10671546503)) (node (lf 129756332327052) (lf 1099008061853302892) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129722695761) (lf 8560226106682844512324) (lf 62129722695761) (lf 62129722695761)) (lf 136352529367160)) (node (node (lf 100617059360903) (lf 698136016694919176) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804653068487) (lf 1153052355618258952) (lf 135804653068487) (lf 135804653068487)) (lf 136905775440055) (lf 963857191340261392))) (node (node (node (lf 4764803079) (lf 116558836432968) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 1130533258775068692) (lf 16308936883) (lf 16308936883)) (node (lf 1990851) (lf 7305649325995941199894) (lf 1990851) (lf 1990851)) (lf 3293461)) (node (node (lf 44531361882121) (lf 100067101442092) (lf 44531361882121) (lf 44531361882121)) (node (lf 11953940559313576148996) (lf 138004279394360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465828) (lf 140748628885542) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195245)) (node (node (lf 1302683) (lf 131954281726064) (lf 1302683) (lf 1302683)) (node (lf 130856783577230) (lf 7231790284410349322248) (lf 130856783577230) (lf 130856783577230)) (node (lf 17248952553) (lf 9076870049835984470086) (lf 17248952553) (lf 17248952553)) (lf 100067102187564)) (node (node (lf 57728185999397) (lf 936833943771676680) (lf 57728185999397) (lf 57728185999397)) (node (lf 8120967253) (lf 6124985643284297842702) (lf 8120967253) (lf 8120967253)) (lf 8121131113) (lf 954858788178526224))) (node (node (node (lf 13356032135) (lf 1135030262003892320) (lf 13356032135) (lf 13356032135)) (node (lf 846776247694688404) (lf 1062934734277804054) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15638241477) (lf 8560226081394077073430) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 14026940557) (lf 8265105209906579554348) (lf 14026940557) (lf 14026940557)) (node (lf 1035945575395639430) (lf 1062957274601717828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 9076861025044543668262) (lf 139104396091627) (lf 139104396091627)) (lf 3252619)) (node (node (lf 303139) (lf 117660629778504) (lf 303139) (lf 303139)) (node (lf 16174948497) (lf 747672308692598792) (lf 16174948497) (lf 16174948497)) (lf 112434676557187077582258228) (lf 105565197197364)) (node (node (lf 15772000427) (lf 1130484879725854732) (lf 15772000427) (lf 15772000427)) (node (lf 1126021967398977690) (lf 7231871352502177021966) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 208915598835804) (lf 1134986279256653840))))) (node (node (node (node (node (lf 155655) (lf 9150593946049359642640) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 85221546852364) (lf 59926403915789) (lf 59926403915789)) (node (lf 761941) (lf 9002758783581515202574) (lf 761941) (lf 761941)) (lf 9445872513900345131228)) (node (node (lf 22541129293829) (lf 774711499716657192) (lf 22541129293829) (lf 22541129293829)) (node (lf 1098981675319459988) (lf 140747891458070) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443547845) (lf 747687701855387684) (lf 16443547845) (lf 16443547845)) (lf 3457325)) (node (node (lf 1204243) (lf 98967724032052) (lf 1204243) (lf 1204243)) (node (lf 5436416071) (lf 140750642962500) (lf 5436416071) (lf 5436416071)) (node (lf 15906726061) (lf 1153055656166457382) (lf 15906726061) (lf 15906726061)) (lf 3219847)) (node (node (lf 1466531) (lf 963886881375436884) (lf 1466531) (lf 1466531)) (node (lf 16309215443) (lf 9002758780282980319240) (lf 16309215443) (lf 16309215443)) (lf 136905641320629) (lf 1116991674574110772))) (node (node (node (lf 1335443) (lf 963864888861179948) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 738675560569667598) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843297) (lf 7231862348601457147924) (lf 1843297) (lf 1843297)) (lf 1157563659344281792)) (node (node (lf 11476770955) (lf 963870387090407464) (lf 11476770955) (lf 11476770955)) (node (lf 1548443) (lf 1130534359360454692) (lf 1548443) (lf 1548443)) (node (lf 15638257863) (lf 7674728330355460833316) (lf 15638257863) (lf 15638257863)) (lf 3260743)) (node (node (lf 14295670933) (lf 100067638313012) (lf 14295670933) (lf 14295670933)) (node (lf 1486246156182241290) (lf 1130537660848177232) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192090799) (lf 140753326932024) (lf 132507192090799) (lf 132507192090799)) (lf 1008913528579162128)) (node (node (lf 8412526040113556504708) (lf 1135024762163740744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1098999269653364884) (lf 8560181037701221892104) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9150688575524852891828) (lf 131952334995528))) (node (node (node (lf 13221568645) (lf 12886392990) (lf 13221568645) (lf 13221568645)) (node (lf 16174817453) (lf 1130493676355878932) (lf 16174817453) (lf 16174817453)) (node (lf 1892581) (lf 1098959680723943444) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 10671480971) (lf 8855401018067335692328) (lf 10671480971) (lf 10671480971)) (node (lf 2105537) (lf 1130534359494672422) (lf 2105537) (lf 2105537)) (node (lf 108807751488355205487820840) (lf 1153051257985663012) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490145)) (node (node (lf 14429905047) (lf 8855392017465150701620) (lf 14429905047) (lf 14429905047)) (node (lf 14027382927) (lf 1130537662861443182) (lf 14027382927) (lf 14027382927)) (node (lf 132507192074449) (lf 1153052359644790852) (lf 132507192074449) (lf 132507192074449)) (lf 107214062026792)) (node (node (lf 8486285992611741450374) (lf 1130485978969063432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1108007568553951382) (lf 1153011673955860492) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1117028513516011702) (lf 783718703803203600))) (node (node (node (lf 4764917767) (lf 138549069316168) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 140754333892628) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852597349) (lf 891795194289520662) (lf 7852597349) (lf 7852597349)) (lf 3326231)) (node (node (lf 9731956877) (lf 954868685662224428) (lf 9731956877) (lf 9731956877)) (node (lf 15369543813) (lf 138005084799032) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621449384) (lf 1153029267886997542) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3285391)) (node (node (lf 156136825323532) (lf 136351656640584) (lf 156136825323532) (lf 156136825323532)) (node (lf 62127843385361) (lf 7305586267904576503816) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 9076861048134287851600) (lf 16577896691) (lf 16577896691)) (lf 107214464729140)) (node (node (lf 128104447402149) (lf 1130533257969762312) (lf 128104447402149) (lf 128104447402149)) (node (lf 1549304248956256328) (lf 7231799294908138962958) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 136905775554793) (lf 1080963975791640592)))) (node (node (node (node (lf 1106053) (lf 100066833711144) (lf 1106053) (lf 1106053)) (node (lf 12684992677) (lf 1044920335097200652) (lf 12684992677) (lf 12684992677)) (node (lf 16980386013) (lf 140747018272782) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 9740205138888510980100) (lf 9150359772062875484200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617260679318) (lf 90170355810340) (lf 100617260679318) (lf 100617260679318)) (node (lf 7449944167) (lf 8560036937906308562980) (lf 7449944167) (lf 7449944167)) (lf 3309881)) (node (node (lf 12013723795) (lf 131953610571888) (lf 12013723795) (lf 12013723795)) (node (lf 4899528713) (lf 1130531063107223622) (lf 4899528713) (lf 4899528713)) (node (lf 16980517101) (lf 140750642249784) (lf 16980517101) (lf 16980517101)) (lf 3539325)) (node (node (lf 88255274378863047984037892) (lf 1008923977160851542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1744981) (lf 891787497708126216) (lf 1744981) (lf 1744981)) (lf 139104933028053) (lf 116561320263764))) (node (node (node (lf 1409359877) (lf 12215238814) (lf 1409359877) (lf 1409359877)) (node (lf 12953444525) (lf 882790748645785614) (lf 12953444525) (lf 12953444525)) (node (lf 15101305041) (lf 9076536755975767752724) (lf 15101305041) (lf 15101305041)) (lf 3195139)) (node (node (lf 1140957195) (lf 1135007172930797608) (lf 1140957195) (lf 1140957195)) (node (lf 2056371) (lf 140754334023716) (lf 2056371) (lf 2056371)) (node (lf 16040911015) (lf 8781541981979301953572) (lf 16040911015) (lf 16040911015)) (lf 3244369)) (node (node (lf 1252047976952643590) (lf 954868686199095348) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14832771213) (lf 1130533264412213352) (lf 14832771213) (lf 14832771213)) (node (lf 16040943791) (lf 140753863868472) (lf 16040943791) (lf 16040943791)) (lf 98966986539060)) (node (node (lf 10847144904496058220550) (lf 8855401042256591503444) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1761367) (lf 8560226073697495678984) (lf 1761367) (lf 1761367)) (lf 8121147507) (lf 963886881576763476))) (node (node (node (lf 11074183301) (lf 12886196296) (lf 11074183301) (lf 11074183301)) (node (lf 864786797510852752) (lf 137998641856532) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1876131) (lf 7674737328758622568468) (lf 1876131) (lf 1876131)) (lf 3162383)) (node (node (lf 11745222791) (lf 9150666016837537234984) (lf 11745222791) (lf 11745222791)) (node (lf 614467) (lf 140754334040102) (lf 614467) (lf 614467)) (node (lf 108807751488355205353373736) (lf 882796790993584166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178857)) (node (node (lf 118209782210711) (lf 8855446060660679245876) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040845511) (lf 140753864188020) (lf 16040845511) (lf 16040845511)) (node (lf 16175194321) (lf 9076734941847163109446) (lf 16175194321) (lf 16175194321)) (lf 92369916067880)) (node (node (lf 31338833174565) (lf 1130494775062216712) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510272597) (lf 1153029266142167052) (lf 6510272597) (lf 6510272597)) (lf 2039929) (lf 774698305577123856))) (node (node (node (lf 11208302727) (lf 1117009266424610900) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 85222217941014) (lf 99517816152213) (lf 99517816152213)) (node (lf 7315693637) (lf 7674728322658879438870) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 14026940559) (lf 1135012670757371948) (lf 14026940559) (lf 14026940559)) (node (lf 12027664485213765386246) (lf 17181925432) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943787) (lf 1153030367398641702) (lf 16040943787) (lf 16040943787)) (lf 3178869)) (node (node (lf 1302673) (lf 1080981570527821910) (lf 1302673) (lf 1302673)) (node (lf 1843409) (lf 7231862342004387381256) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 1153056760107286632) (lf 2007157) (lf 2007157)) (lf 13087653960)) (node (node (lf 11342749833) (lf 1130537656016338952) (lf 11342749833) (lf 11342749833)) (node (lf 2056413) (lf 8781325797102559870990) (lf 2056413) (lf 2056413)) (lf 136905708437736) (lf 963875883037933584)))) (node (node (node (node (lf 1597573) (lf 1008898686111711272) (lf 1597573) (lf 1597573)) (node (lf 15906218125) (lf 1130537656284774412) (lf 15906218125) (lf 15906218125)) (node (lf 1826911) (lf 8560181040999756775438) (lf 1826911) (lf 1826911)) (lf 141304224751809)) (node (node (lf 9740205152083120300036) (lf 963865989043896360) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 66524279119913) (lf 891802896575283236) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986864231) (lf 1153012775078117412) (lf 7986864231) (lf 7986864231)) (lf 3195205)) (node (node (lf 5704425491) (lf 117660630499414) (lf 5704425491) (lf 5704425491)) (node (lf 44535120437257) (lf 1130537660177088582) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590573) (lf 1098987168514752568) (lf 139104127590573) (lf 139104127590573)) (lf 756694357259911184)) (node (node (lf 125905692598437) (lf 1080987068757049440) (lf 125905692598437) (lf 125905692598437)) (node (lf 64327135043605) (lf 1107960283043135496) (lf 64327135043605) (lf 64327135043605)) (lf 136905641074869) (lf 123158188548192))) (node (node (node (lf 2483134469) (lf 123156980547680) (lf 2483134469) (lf 2483134469)) (node (lf 11745435793) (lf 1044920335231418382) (lf 11745435793) (lf 11745435793)) (node (lf 843877) (lf 7305658332095684329492) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 11611021453) (lf 954855485617012776) (lf 11611021453) (lf 11611021453)) (node (lf 1126003272882405530) (lf 1130511269750145062) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 9076870068535266164902) (lf 8560226089090658467876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277145)) (node (node (lf 10671546515) (lf 1135012671294242868) (lf 10671546515) (lf 10671546515)) (node (lf 15906414733) (lf 140754334580840) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 8781541999571487998020) (lf 62129856946281) (lf 62129856946281)) (lf 116561320067156)) (node (node (lf 100616656707719) (lf 9298240000213807661152) (lf 100616656707719) (lf 100616656707719)) (node (lf 65426780905495) (lf 9076861008551869251592) (lf 65426780905495) (lf 65426780905495)) (lf 136905775538391) (lf 105563720646672))) (node (node (node (lf 1006706695) (lf 131954281529456) (lf 1006706695) (lf 1006706695)) (node (lf 1080969475229286544) (lf 1044920335634071572) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1892515) (lf 9076689878363098628116) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 9346855575561) (lf 810742495758942252) (lf 9346855575561) (lf 9346855575561)) (node (lf 1613893) (lf 138001997414456) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 1071947978161717286) (lf 136905372803301) (lf 136905372803301)) (lf 3309929)) (node (node (lf 1237129) (lf 116561118937172) (lf 1237129) (lf 1237129)) (node (lf 130856783577286) (lf 1152998479547695112) (lf 130856783577286) (lf 130856783577286)) (node (lf 17248952557) (lf 1153049061244076102) (lf 17248952557) (lf 17248952557)) (lf 1080956277062393896)) (node (node (lf 57728185999399) (lf 1130511267736879112) (lf 57728185999399) (lf 57728185999399)) (node (lf 8120967255) (lf 1153051256375050252) (lf 8120967255) (lf 8120967255)) (lf 8121147497) (lf 810743600102408208))) (node (node (node (lf 13355835527) (lf 1135024764445753430) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460773) (lf 1130517865746268182) (lf 134702859460773) (lf 134702859460773)) (node (lf 6778560549) (lf 8781541974282720559126) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 114908697043081) (lf 1116987273641525292) (lf 114908697043081) (lf 114908697043081)) (node (lf 15503909063) (lf 1130517868833275972) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930605) (lf 9076734924254977064998) (lf 68727060930605) (lf 68727060930605)) (lf 3342709)) (node (node (lf 1843345) (lf 1135039059707527280) (lf 1843345) (lf 1843345)) (node (lf 16174948497) (lf 9002749773083725561864) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 1153056760375722092) (lf 66528305913909) (lf 66528305913909)) (lf 138550143377532)) (node (node (lf 1044928033423917192) (lf 140754333794312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1826971) (lf 7674584203072756809742) (lf 1826971) (lf 1826971)) (lf 2056435) (lf 954842291477479440)))) (node (node (node (node (lf 1597575) (lf 95669055635500) (lf 1597575) (lf 1597575)) (node (lf 11745452175) (lf 140754333827084) (lf 11745452175) (lf 11745452175)) (node (lf 1843423) (lf 1153049057485979662) (lf 1843423) (lf 1843423)) (lf 141303956250849)) (node (node (lf 756683911430455428) (lf 8264952085320225423400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 171531867463720) (lf 1044925283906158628) (lf 171531867463720) (lf 171531867463720)) (node (lf 7986798631) (lf 1098968476816965668) (lf 7986798631) (lf 7986798631)) (lf 3342661)) (node (node (lf 14295408787) (lf 138551351427196) (lf 14295408787) (lf 14295408787)) (node (lf 7047094345) (lf 1044949473161969744) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 1107999865461932088) (lf 1957999) (lf 1957999)) (lf 89619861930000)) (node (node (lf 6641602578041397330052) (lf 1080980466318344264) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510330671253) (lf 8560172030501967134728) (lf 121510330671253) (lf 121510330671253)) (lf 134705544077493) (lf 138551552901244))) (node (node (node (lf 4630814725) (lf 98966650290228) (lf 4630814725) (lf 4630814725)) (node (lf 16174669969) (lf 140747891392526) (lf 16174669969) (lf 16174669969)) (node (lf 942183) (lf 882786895388934164) (lf 942183) (lf 942183)) (lf 3514795)) (node (node (lf 1215980696489771014) (lf 1134999473396187176) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12685058221) (lf 1044926383417786406) (lf 12685058221) (lf 12685058221)) (node (lf 66527500738633) (lf 9076734923155465437220) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)) (node (node (lf 12282224791) (lf 1080962874132201524) (lf 12282224791) (lf 12282224791)) (node (lf 129757137731724) (lf 1130537662727225452) (lf 129757137731724) (lf 129757137731724)) (node (lf 1657386792527921232) (lf 1153035866970128452) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 138549405139068)) (node (node (lf 127005875364007) (lf 1130481580922486792) (lf 127005875364007) (lf 127005875364007)) (node (lf 122609976533143) (lf 9076897037348888281096) (lf 122609976533143) (lf 122609976533143)) (lf 136905775308983) (lf 1008893187614048272))) (node (node (node (lf 1543626759) (lf 117658348077128) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 1130534358286712852) (lf 12282388627) (lf 12282388627)) (node (lf 1990819) (lf 7674584207470803320854) (lf 1990819) (lf 1990819)) (lf 3162391)) (node (node (lf 1224988445433233416) (lf 954863188104085548) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97926681115941660810297348) (lf 129752774836280) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150666052579048063144) (lf 7305793449980110340134) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244397)) (node (node (lf 1269907) (lf 138551351492732) (lf 1269907) (lf 1269907)) (node (lf 130856783495310) (lf 7305577260705321746440) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175145169) (lf 9076897071433748742214) (lf 16175145169) (lf 16175145169)) (lf 105564660326444)) (node (node (lf 57727112224777) (lf 1130517864806744072) (lf 57727112224777) (lf 57727112224777)) (node (lf 8120868937) (lf 7305577264003856629774) (lf 8120868937) (lf 8120868937)) (lf 66528306077753) (lf 810727102596153360))) (node (node (node (lf 7305658333200028598407) (lf 1117024659587399792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098981675319574692) (lf 1130533258909286422) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15638241445) (lf 8781587010278994346006) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 1187977) (lf 9150548925446248644652) (lf 1187977) (lf 1187977)) (node (lf 44535120453701) (lf 1130533261996294212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 1153051258119880742) (lf 16175177963) (lf 16175177963)) (lf 3277175)) (node (node (lf 319523) (lf 123158187999304) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 7231871349203642138632) (lf 1728595) (lf 1728595)) (lf 112434528969722038816768052) (lf 98966985834548)) (node (node (lf 11745452171) (lf 738675560435449868) (lf 11745452171) (lf 11745452171)) (node (lf 6510321749) (lf 7305658328797149446158) (lf 6510321749) (lf 6510321749)) (lf 208915598770268) (lf 9150539902853831098384))))))
set_option maxRecDepth 524288 in
private def p27573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12345f9410f84ee017402b82271816015c02e815317be060c02a810f182e37c425481c8821f12e402e8057146628c40c18083010a01540a98bdf1be20d2c6f781c9115a373c5fa8453096617bc087827104c530160c1805d00ae01540a98bdf1816176c6f88dbf1839300e02e8057146628c4041808502a62f7c6e6834b1bde304415b8bf51be6082c0d14bf380ba015c02a8abb182e020c04281e317ea302c515c46b0d1b132c36a86358c6a1a3414f4679858a017402b8a331462020c04280d502a62f7c1a58c170abe095c6c3820f17ea1966133889a8697020c042805d00ae37346f78c1117ea37cc2458d62844f09dc041808501aa017402a81690152089c11080d3069a0d2c008802102c2054c0a8828d05122aec32c8d5d1aa62c5468a85d90cf1196602a8abb14562c6456b8a53161e176c32c4a2b80aa2aec15b86791456175c2ed8d129577060c25481eb038d19660c18dcd1bde2bcc54c848b03c637f40d2838f04ca196233cc0d50012000415b82c51bca2aec5f98c010cf235746a98caf18a6347c68a46799456355c33c8d1a9803078c107824e8cf3125c2f88009000219e465a846b09961b44318867303220994134826718aa313424385690732169a5f9c2c51b4d28ae68c8c571456355255dc55f03d60952515c1831b9a37bc69c8cb30916078c6b1422784ee020c042805d01aa08841a683af0306054c0a38c511a6d02a6054822701a528a62da843909950eee23d84de84ef378c16980dd0106021402d805700aa28a46008cd304ee176c67b83c109620bf213bc16919a6054c61c82d301aa02b402a83bb04ee28ac678427786a633cc55e8abb00aa37bc6e68c8d19c20604029848b17e6034c6fb821f04ee043c6b182b697e70d4c6798dcd19c237bc646848b00a60d44169802117e60ba45fec411067d2fce245805303022af455d8213034e099432c838f072a0ccc67a8d9b07f909de245805303022af455d8055043e03241168df7034e043c13282b70cb209dc1ca8cf4877705a4669815318722af455d82d301aa01541d783bf0776051c6568ce1114a0ff46f68961072a33d424382e900221034069823502f528a66f1805b00ae01541a38bfb1452176c2f18c0918062f761e08c069453378c02b805b068e2fec0a98bdd05a6020c04280551bbe0d146028c07180628a46f78dcd17e62ff40c0805309160bf445e8dfd034a12c42cb85ee980f0b4c515c4a705f928a602b805b068a30141a18bfb145228ac0408c0303ee37345fe8053091637f4194838f07fa19641cc826b180d377e6f1805700b60d1c0a98bdd010a0ebc1df8cad1bbe2ff26fcc259052137966fc83fc84ef121c029820f04ee069a6b1c20f0345347e2488de49a3b358c68e85d71a3d358e2f185db1ac5380e6ec868a8d6f18d435b83e28cb3001c00086590539378e25a80551bc636dc16980551bfd378e02a8de3096a38061698dff828e0bf26f1c4b500aa060c0e4822d010a02c446e4dc18dce1a325edc2d300b2015c02a8183096a36dc0e48dc105fa0d1c1a28343144a288c5f7821d03d6078c0558bed17c22f9419483fd071200a40288de304ce2f6a6fec2d105d137ee1fe82c51bf310bc0bd4df785a2060402980289beb0e041fe4d37830601540e584a9095e12cc0e1816901a60d2c0a98011004205441e183811bea34dc69a8c4d1a12078c6f78ca49beb115422382e89be7020c042805d00ae014c0288bf51bde2f7a6f8c083010a017402b81eb03c6305c5fa8def84ce378a32cc11b0cb21a2a6f1c0090002123c2f1846b1bc537b61c7839d1b4209ac67a4ddf945228ac6ef4deb88220ff26d0c0070002368232cc7070cb11b8e38286e29bd30ae40bd46f58c6e1bd26f3c36f02f5379623582671bc7132c0c88de19bb21b426efc3bb06520ff26eec6bf0d392f8e1a38be29bb733bc1638da7886605ea656c3931b4d314602a80070002072c0e184b30952078c6ed8d1318a2355465683930bb6099c6d0c11b1b420f8a6edc009000211a433c8d5d195e314c68a85d904ce0e4c1f181910d6a376638386728cf319e468c85d71b3d375e1d783e28cf3178c6cf463b8c7619e26eac1eb0391374e0b080aa9ba303540bd4dcd872637326e7c21d056d3736005800108d2123c2f184cb1b3a0b7a6e5c3e31b460b7a6e4c6e70d6d371e13589489b8b2fac1108c649b8710341b7833a9b8308845f34dbf896607226dec0ab005136ee08f8125005136e620883a49b5b36b42144db7830612d40e54d9f891e367a29fc46908de14fa32dc6e70cb51b7e37e86de9b43368432c4db58bea18326d9c7070d2d36c625a81c89b5f19a43614dad8cda1b0a6d5c69d0d7e19da6d4c4150681369e005800105b636961f18da38d2e368638386b49b3f002c000846905ba132c6cec6970e0e1b426cdc56907193666276851c9b2f129426e44e7888e1712272c4e5088e139a31fc63f0e19365625585c48dd704a417283ac8c7b18f43754d93830a061c15b4d918cf61c1434a4d8f8bea0b0c28d860e8e1710242ba85fc8cd31c2c3344d8d85aa0ff238fc7230e3e00a26c5c1150ade0e9a6c4c40909ee17fa6c3c2591b0b07e415f82b69b0710240b14d81881217f26bfc48705d135f63388d7b8e0a19ea085c10b005135e61c083a68e1306640fb466d8e161c2231fc63f0cd9) (q (ReplayFast.packedGroup 6 0x11ec0bf84a70362126c65d8e018a8a13726eacdd519352f7e1c88395194e2f7c6154dd59c023752717c2d305f938062538e2f020f041c7008c5e97df2fbc34b4e3384ca04aa083c059012a190c32486470c821c1c34886bf0e0a1a5c35d868f0cbe0a7413281069c6316fc17e4ded806636c2083c0590102041c65382cb1bd9041e09684a705a60bf41d7815b07c604c4028838f020e04aa2e5c03305be36c41c78cbd08f6172a717c5cf0bc2330465e847b1c5538b623d85a69c47388c65b4e2b895207ac2ae84de9bab12a40c18dd49c5305fc5facbf50129389e0bf84a103613066655805d197e306470d41af8d5237c40d74e239956388c646805d012a389632486910d563052711ccab00ba0254710c6491c3f1a443558e1d9c3632fc254818305de317c1468dd49c370b3424e83b105e538662f48cc085df0b341d982ee9c2f088c55d4e1580a2056a709c265053938460f08c9a9a6f34dc3424e0f8bbe09ac706c63119d1382e24a85e319d22fb46f14e099b3e024a703c7050c82024a702c15318bd37ee10a820d056d37ce6d986a29be31afc3414def8e0e1a5c16e4ded80660b726f2c337194d378e23284ca9bbf372c2654ddb899637366088dcb94561b3a6e2c02f02a630aa6d8c2cb08e60e4416f4d9f8c921a443558c109b370b341774d7f859a1a9c17743cb85a62f8a1e4c3c907e60f2a6b1c381078d35762b3848708c135560ac8c2a9aa70e4c16f4d4f85a235fa6a6c059026200140494d398066024a69bc6910db2131a68fc031005a2f12097c2cd05e604bc14386a69a2b12741db82f29a27319c02e8d118dae024c67bc6bf0c8d33d6258807105f933ce02f80a3001919760be865c99e3168412e85a499d305fc63b4ce182fe075c0d88bed0999334e33f8caf8dfa194263fc17f03aa31f60d78c7b97e6024a22fc45f08a6088403a81c698ef125403281b098eb05fc08481b1026231ce34082878dce198a094c19902520a0e14382a3050531a603e8db08b57050421183c68b4b16ac22585a48d0f1bb4343498d8aea15dc4c64c678926132a632c5e51981317624581a698af0e6c1fe4c55814a02ea629c6910db1063e0be8037040e063a628c0a501a5172e2b385a68b8f171c22985ca989f060c25981ca989b17142e1828d078930e61c1856c983b1a8c378c7070de107ee0c281fb0051306e6088c1997d202525f5c05d17d5305e00e8460982b1284608c2cd05e1302e2ee85e31a59302611280eb04a93016166806905e5300e33a86f38dce1bca600c259056d2ffe0c184af08c12fd60d88bf39af619025f8c41f06b119ce3398bef8e0e190a5f6cd7b0d9d1ac635f86b097d70b34178809117d31a84382864097cf0c8c18489da97cb2b9c1338a6097c7011c1744be188c217dc2b583fc97bf01441744bdb82fa36ac0c94a3385960b72518c2cd05d928ae38286a094470fc419d468d82fa063a2b4c5f70ad119e61658469062a0b722b4c56907f91976133846b0076064231bc4690632132a318c29d0c1b19ec382868887771674305439d8282108c0b6434b8bea104c2c7860e84ef105430641e7801a18c4317400b801600046e540a988fe079c270408588d6063a004c0dd00b2017402b8009015231cc5f48085069a31da042c00900b202a402e805500b6318c02b8be904422aec63a80850bc6319a042c00900b202a402e805500b6318c02b8be904422aec63a848f01ba31cc06a808518f602ae163856104a9021600480590152017402a805b18c6015c5f48221157631d4041808503c631745158c668153002406e8083010a016402d805700aa02a45f58c651b8a060c25a8abb038e31f40f18c5f18d2178c055835318fd043e31b865c815731f4247846b0d1a31a2054c00900b2016c02b8be30152002402c8057068e0d145f740a98012016402b805501522aec08783470155043e02a8183096a02a40e381e315760024041808500b2015c1a38bed17c22f942478a2a8153002402c805700aa088405485cf021e06d4055855f09c9043e25a8183039207ac055cbed0bc62f92054c221015206d4004805700b2288c512821d096a060c1698083010a0354056808100aa0d0c055816d02b6043c13b802917da0144092855f17ce22dc270839108f62fc213bc00900ae01641108a2302da02b410e80ab144a060c041808501aa0154087802900a2367c5f3410f84be04346fd8dce815312d40c1800901060214056805900ae01545ed81c903d6367c5f6400981ba020c04280d500b6017402b80550012000413b810f182a33a40b48221030602a40698abb0042352c1a58d4d095e072c0e3828d03c634446a78cab0922176423584cb0da218c4339819104ce054c627434b80aa2aec6a58b0d1616147c1ab842102a2054c1448c4f1a220adc6f782c5180232aa087c27700b6017402b810f17fe03540b48dda84c70e641ce83fc844f109c0bd410f84ee017402b80550306089c0878c19044612bc55d81cb038e305c1468c0b183a12442ec8bf2821f09dc02e8057044e043c1468c0b183a098c2e785d90baa305c60d855f095207ac1dd426384ee089c02e8057021e0a3460e849718160a240c1805504c62aec5f98c17038e111c601426380ae01746058289146628c40c181b50cf2373a087c277044e3014113818304ee015408781cb0386) (ReplayFast.packedGroup 6 0x2f7e64684a708c607ac7228e5717bd184621e84370361085664d8cab010e10e421b8611042a32fa308ce190c212f7e6bf8cb88c2318445ef8e4e9aff11bc6534bdf9956184402e8e228c2332ac308808708c62f7c002802f1856375c6468d7f1c09375e2548e4697bf01740498e070c92387c646461183d63882178ce1b1be239c210ac05d1c360ec42ed81338d521afc38085b4810f04cc0438083039a085406a8c9b03aa32342548e691c2e37945e282f119560b4c30883bf85fa0efc1ae46118266326c0ea8c8d1c2e32ec06a82151cd22f140e68083010e0bc46558e31197e125c2e78c5f076a390c2b285b50df61be438387050d2e1acc6eb42f18952060c0e48e1719762aec10e8e1d0d461a8438387050d2e1acc1788611197d0bc62e78a9d1536179c145828d183632f46fd8c5f058a36c412b83b3194e135c1f182d117bd04ce2e48c9b1c6e32ac68f82150126191c35f86831c9632fc7388c8d042a38dc6558d1f0126392c65f86410e0a197c25382d305e2060c0e481331bfe317a099c3b50265392e32486910d76190c38386971a3e173c2f38cbd1baf375c6d88e4a9c6f388410a805d0b9e387435486bf0d1e0a7a178c2150b9e136c0f58c8d02fe016c1788cab1a3e024c32486470d221afc35d86830362127c65f8e2d8bce375c65e4d1f9cda347a178c1eb191a016c10a8e19197e39c434286910d562fd210ac2f1042a2f147348e4e9c4b13a427c421585e20854727469d821204c210ac2f1010e020c0e680d5153a2a6c0c184a9038e072470b821d1976388c72b8ca71c4a1a741448215056d1a7665f849718be32fc1da8c9b0526176c12c82611c6e1a7434b86bf0e0e1c0435a85b507c615947164e37859636c416f8e2d997a0e3c7164e258952060c0e681c7043a072454e8a9b1836085610a82c5041a095a711ce17197612a40e68cab1c46387424c8e2519710bc617885c980b6015c7338c8c85e30bc465f8e37191a172468f8e729ceb083427245c99c6e32342e48cab05e232fc7368e7398f639c624f8e6f82fe06c271bc5c9195639a45e28e371cdb129c1698a9d153600ac019802f194e30ac23e82e9066a0bf41cd8e2a9c6f172471b8caa9cd70b4c23e804d05d20cd4014838507f939a606b8e679bca2fda71bc09303d6395c6538def859637bc3214de584422aea2e4ce370b9200cc6f28d1e9ccb115422b80289c6f01741788cbf197238dc6468e6318be371465c805d1c6e37546464e63859a34547138df19be21aa22e4c2f1197e01742e48e1a9c6f0bc465f849d00ba07ac70b8e1d1976389635484e90d7e1ba4291853509c9172e02d80928883016404942f185e232347128cab08820b4c2528a9d153600cc68f8ca705fa0ee41de833507f9110664d805b0126190c32387070d7e1a5c341868f1c6e016c0bf84a503620a74220849b04ca32ec2e58549194e398623e84dc9cb30ee41fe4e2585e23886646805b1c4a016c7104e2b88420ff2710c093000a35fc6e28c5e9aff016c1d981310cc61b9c6bf4e0780b6375660a85c99c0e1a82178c4a5153a2a6c0c182f1195607ac0e381c91cae0a2c1468ca718be0b2c01980590126190c38386970b9636c416f8cbd071e11ec2b385a10582373a178c183094a01740f581c9051a317c1788093000a0ecc09886630dce1a9c70e42f180ba3882083c4991821025665b81070b92025464d81d5191a12a472c82f11955172604a8e4f1c56025621e84370b92025465c8dd50952118c0f584e09cbf330465385eb08e632f204ac09508da390a5fac05d1c351726646805b17e9025621b8095191a016c71440958b92129c04a84631c8b07ac2aa84de98370a2c15b4c1984ca0a622e4ccab00ba10dc60d4095887a10dc65c846f194e172472b809500b607ac6464095812a191c35f868303d606c464645c9995617242528c188b93017465c846d197a025c32486910d56386c65f8567087610dc32486470d221afc355868305e6389c1d783b30b923232083ccb71c8a041a72ec6910e05396e19b8d1e8d971c1c36584449c4711e40e68e229ca7060c0e44e459c8a393a37ac6f50d3939167228e531cb3129c0c181cd038e08845fb80571cb6329c23e8e589cb700cc04786430e0e1a5c6d88e429cb3129c10684e09c63129c16981cd1936075464681831c620722729ce45094e073472b8ca7006638ac646805b041a137c23d8e53197938ae72284a71c55395e2538e5588fa138a715c183039a071c1108bf700ae38ac23e847b194e32f40198e539b6239465f7808e9c5738ac6604e4f991a075464d42f180ba0b340e681d5191a060c1784e4d800602fa722ce451935392e23e8ca69c931a8c60a4e4789be08362ae8cc0814f012407c80a7041a02ea722ccab00ba0b340e681d5191a060c25482f1838e385c1108cbb17ee126417886518d421a9438286fd0c82194405f8003011d375e25382d305fa2f7c6eb4e43997a39062f58cc097bf0e3c5ef4e3f82fe016c24f81b0812f025400080969c770b2c01982de9c47137c6eac551198117262e4828d18bd041e65b8e231baa323464d805b012a191c35f86831c76041a71ec3c105f938ee0bf81b11c73127c70c8cbe820f041c02d80950c8e1afc3418e3712cd041e02d80950c8e1afc3418e37094e041a71bc05b0b9e178471accc1197a))) (q (q (ReplayFast.packedGroup 6 0xecc64689230442375a333c5d90cce1c0e248870285bf0b2c16f4dfb82fe12540d84dd784460d6a0d7c17f035e041a6e6c0d70121371e32486910d56020c514c49318211c0e36c87031451199e34886490cce35326e2c4670bba319a6dec02f0125347e064802899e737140494cb789263732629c64918a61322656cc530c912fbe5f780928d2f0ef472c45c98d0a111434886cc86a30d441fe42e985a601ec71e41c99c9a0232041ccb70b92129c1698cad191a020c03882fd075e07242e78cf308c611f423d84db194e32f4165839105d232fc2b28d1f093e16d437d87070d2e0b8268fc02b0072027c07a8bc499e7172465b84a7010633040fa855d09c131d60328c748f1b10441d342e98f1a0722106c1f518d1072664d82e9197a178465b8083041a11f40e4420d8b9232dc253820d01050ba62e48cb7094e020c23d820d83ea138a041ccad191a326c2e482d3010632dc5b9805b03aa33cc007807b18be083465f849f076a0c6c3fc8c75194e32f4615847d07420ba2106ccb71c320832679cb73195a323464d8cb70b92129c1698083153a2a6c17e83af084233cc65e87f9197e0f041dc831b194e11f40ad805105d20e7c1fe4cf3996e3904106cb73196e1724041831b194e083433047f983aa016c24f85d50ff132b62e48cb700fa385c2e48cb7094e0b4c03e82fd08420d7465b85c900fa37920e4c159039131a62a484e08b9331a46568b7300de32340368c5f195612840bf8055059a0ecc2e44cad99560c3c0414c7d84d6175437c46dd8e0e1b72634ccab010632dc187830116e6329c02381f501fe027a2e4c5c903651e3670c8cb68e0311cc1cb857e8df307543188e708cf702fc327c7050c9d172634286910d560bd204dcc751aa9020e65b8083013601f4646807717ee01c45b98055001e006464d85c91c7219ea35ac4db08c119ee2e781d502fe06c414fc67b0e0a1a2414f45c9991a326c0ea85c9093632ec2a48661194e00cc04986430c8e1c1c35f86970d0636c471a4661894e39822e4c1d502fe129c71481b101aa035c33d8bc50e0a19040498033194e11f472b84dd048602ea04dc083013632da221c109087b0e4c01e811a813732ac04d806f191a12840368c5f059a0154221409587660252099c56502650eb632486910d56366a04dcb731956015404d8079191a054c64d81d5185600bc6ea4095859a025204ec2c104f9026e62f8b73193632ac166805501360ecc04e8c8d012b075404a409d9956317c1d98e751c320f244b181bd1245026e62f82cd00aa07341d981eb191a02562508dfb1c4d020e65b808316e6026c04a809c81870b2c35a409582ae129c16982fd075e317c0fa8c9b01aa027c0238043194e30ac1658095195a173c271847b018502760418b73196e027404d4095812a173c33041c9994e30ac1c98c9b197a0a0c1d48dc6813b027465540958cc20254231846f1a3e32e204ec09d0b91030e6158c9b197a0a0c2f086f8813b326c06a8067087a027c0238043194e30ac04e85cf0766198204ec0d5087a027c0218c2b008e329c03383b31bae198204dc08316e632dc0e484a705a60bf438083c1197e02741d685cf08420ebc0aa8147027630ac5ef8c8d093e1f8c3c5878d0d6a026c653802908fa030c270854906b92f7e0c18c688e0302741d684a702b20b4c17e8bdf0e0203fc3f14bdf85a60bf461584211536060c63485bf05260f1c155825f07022f7c04f87f7008e0e4c6534bdf813603cc0748dbc813b0eb425382d305fa055c0f68701013a1f8a3fcce710aca16d472e86848e0316fc14a43ad83ea2f7a0e4c08316e632dc63e815703910ea61d483ed07591ad61c9803d07c61ad435c87070d7e1a5c38082df087216d2178c06905e11986084839302620f8c33386910d75072662f8cab039232342508067059a110e1d982f30d4e1b9c3318131021235520e4c4a903da060c0e48c5f19560ecc31787f90886317a317c5bf0791110e03382cd02b203cc0748c2b178a2fdc1d98109006a04c433086630e0e1b9c31786a719e6110c1794c7d996e020c63e8b729bf737c41794d1f8bb6330465f85511a3d31f663e85c89baf17842ed8cc1197a32fc2ae847b1a3f129426f4c7d995610f45efcc9b01fe027c3e487fb0fc6010c14b87df0fd6096415c827c887b019c16681cd03da32340bf84a1087a06c25eec6970e0e01a472446f984d625022e4c15718bd10f634286910d560efe1d982f2842b0104079809e812b00f41c9810905be04c434a80878e0a197a041ccb7012a085468f8087086e326c0418bc5001239a463f8c8c8107326c2e485cf042a129c1698087087a073404181d5191a060c7188de51c2e31a437c83bf18bd1be665f8439086e04b41da82930b6a096412f86f90e061c1434886b30cce0f8c098838f021230ac024812a887b085468f8087087a10dc5ee8c8d00b631f25eec5c9042a347c0438463087210dc0c18bdf18be2f7404980571bae2fda5eecbdd197e173c25382d3087210dc32486910e0616d41d782fc9baf2a7454d80a506a239ac72f4bdf8b9e347c02c80930c921a443818bdf197e35fe1da85b497bf192434886bb0b9e38b22e4c215010e17240ea8bde8b93172404382151afe317c5ee8cbf1a3e024c32386bf0d0639c45ef4d7f810e085468f80590126191c35f86830c22) (ReplayFast.packedGroup 6 0x38de25981c684c309842384e3584021182718c3f306b938b66ce84ce9c530fdc1ac4e27892611a46ed4e238c960daa710cd9d0989387e25184790a82137a70ec47909bd04be2508109025d38661d9869c85b700f41c982da9c2737243534e119c360ec435383e59b920f92707c06517d91b661da86d898cb11a46324e0b9c0a133a333cc110a76199a702c6cf1be328ac3474de588ca14f42644da39b460b626efc40d0671371623485e3036136fe23385df099536de01c86789b1f11cc16f4d5d884a05b26aac03d1b61326e1c98c9a9aa707b4037809e9a2b104419d4d1383d201bc5e244cf899e10dc2664c7780de31da21dc17f17da075c0d8867d0876079a688c483067d33d61d08d4e8e0f17643834ce180e2301a65ec159074d32e654b8a9907f90036143800c995711e42a084e0994f36746464c9b991a11a401e86d11b660b7a646c469099131fe2568e2e98fb1a3c62fcdf1153531762f985670be131365fa868e98730fcc1ac4c15847e13825fbc0bf19a639ba5fac6ab185639ba5e2c223153b12bc0e349238cb60032088cd8d02211c462598c4c825f019c0974707892a3382382c05b18fd1bfe1888d128dfb075471442dd85960b7237cc495124506be24c81ae8ddb016c37c46eb83ae382a373c30d1b890836251820c8d9b016c63e461180ca1842364c4791c891b1e1688d5c8d7f01a473146bd859a3452042c17d01090eee2fa83ba8157041405546b988221baa0c6c17d0319064e0be8192832305f40c842d985960b6216dc2cb05b50b8616582e0836705fc0d941ab82fe06aa179c2cd05e506b60bf81ac85eb0b3417a4693863232e2337c6930cdd1a4636486c68c731a4431c464d8d221932324c6910c911abe35f86b88d531afc35446578dda195a1f4c71107d11ab637386fe8c971bf435746338e0e192a193c705064d1116366844487d31af41f443278d5a0c9a006c633001918e631c800c820f018c0834a9b80d2389a3acc2d319e91c0e1878bf48d43060462e44718bee30e20c7c471031d1a3e0348c14873b05741ce42778bea09da32ec1dd0cb902a625480a88227057c089456d8bee15b20e3c183038d07160c181c4834f06040d341a5830206920d0c1810341068e0c081a28387060c0e144f18bf213c2305c5f50c1518262fa86088c0f17d4303438d85aa0e320cfc181033d05b60ae816c8c1f17d4307468580f21c0a174c4b105d1199603a8de48cc701f46db4653882a363a323c2ab05210bb624982cd1bbe0bb209bc137005109ce18c8bc4812b18b42c7862a810702540ab8082836312540bf87590361026e13982b68107025404d8c5f0106019c02f8cab17ee12d417ec06f030607a411081c6810702546aa8a9d012a2a6c3508685013612d403782d305fa10840418319194e32fc65e8c8d17ee011c64d85e3075e317c34e826b0cc6199437386bf0ca61a3c32381cd053932fe24382630795191e04a806f013e03540798646991b020c04d809500de1a1418c8ca7008e03a463bc1e9013d0f9e6d88da307cd31ce29b84c48db301940bf869d18e631da0e5c3190395026e04a8c5f191a01943508083092a326c0eb809b05a632fc04a468598be1a8416980950106326c2f18d11191a05fc24a81d718ee1a1434886bb0db218dc2658ca708c60f2c1c783e3197f0ebc1da8cf5197d344604a86a100e20b4c0c184b503d2071c111822105fa3306210835c9977028c05f4cb9807a072a632c4910eb233a2615c6910d092fb60eb8dfa8d4302540ac86a085bb00e416e4be397da1322350ccab0106326c2f1830d1856124c166809518ca317c1d982f30d421c1435983e3071e0e541c98cbd194e121c1688be298cb055c04a4bc5807a18dc6ce81ca96e7075c707492383ae1764738875997da132a381c183051a36fa333cdcb0991197e0f386a2812b020c5b98e110129191e05f80a3178913be2128356812b2dcc04183250129072e16584691aa5025604a83af16e6020c64d85e3197213bc02a805b00b2015c6468c5f17ee060c25a83c1044232fc0e5814f0e061a44324809701aa00246288bc489df34440a98c9b1972020c2f1809516e612e462f8667197e13bc03e81f7117a16fc45244ef812a020c64d85e319722dcc62f8667197e1d6425883b9077a34441698a9d1536191c32f8437091e12542678cbb191a14d411181cb0b7e14cc2778c1b07fa330416286050c4d197e0418c651246329a323cb7318be02541d786cf0dae1c1435f865f0c8e35323acc0830972060c0fb87590b7e1d2a688cc9b19722dcc04185e3012a0ebc6158dbd0c921a440ad83c10e0632fa65ccb730106178c04a83af19560b34249805d05e6319435486a1194e1afc38286d70c82378c0498e5b19710efe16683be812b38140a9809498cb00cc6888636812b2dcc04a8c8d00b6020c24a8c9b0bc630ac6de86470d7e1a0c7388c65197d04462b483fd02220e32702cb731936020c2f18c5f00b20254646829f1bf537fe10b82568ccf0ed43334095812a375e03e8dc785a612d417e4cf3821a0ff2632c6470d7e1a3c32486910db2020c2658de308c6119c65c8cbd0ace33042f286011c26168a62bc39f18ad248e04184cb1bc6118c2338cb9197a159c1d08d5d0a0631942d0409596e6326c655805d012a317c6e38cf2812b2dcc655805d012a)) (q (ReplayFast.packedGroup 6 0x305660a87c883933a546b88131176e016c24d8e6b1842036c737867f0d0632bc67b81c89cd735c424d8e951d6e04c45db805b1a4a1d3c7358c4d1ab139ae0528131176e2d0c5a08077180e10847358d4300661c1275bc13106422eda75ac131176e00ac01881a319893ac623e8d429d3f126c02d80db1d37024474ccbf31cdd37be6f780929d2b04c45db8e951d3e35ac74c8eb117aa012c74d4eb39a8604c418d8bb69d633a7c6b5802b1d463a7667e81311d3a2eda757c6a918213aae1a38c209d4704c45db86651d5519ee05180d7011e19ec3204e9f82623a8c5db4e959ae204c45db8e9517aa3a7c7528e999d32331423f81cd1d5b04c45db830f064235646b384a71ce53a660988e99176d3a86098830f176d3a7e0988bb7005a3a846ac8e9f1d57308402b80d7011e19043278131176e035c0518057017d3aa610280b29d3f04c45db8ea91d3e35aa754c077039a04c45db81d919fa0884753c4b5038d3a860988bb71d1e30847508ea59ad63a8e0f08d249d4304c45db8e9f8cca33f474ec1d51a493a3e01680d71d1d3a3624c805d005a03747468c109d2b04c45db8e951d37331474cc1db1a4935f60988bb706160c146be4e8f80ae3a3a74bc55d1aed3a566928e93839a04c45db81e11ad63a461088e7c9d1f041c746cbe9011d3a2e01e826703213a260328e6e9d0f12240d24e8584b20a4a741c3eb078d3a060938d789cff04ec0894e7d88fe068a73dcdd90da2132273cc3811c5539b601f84771c06099c34f863b0321380e1c982de9c03099c32e82a19c060a826becd6717db0cb46a146a587660c1c17944438946380221dc48b034904c65f68c2102b2316421d8cfd00de07a409886a5020639a404f8d43008a01046628bd502fa028c1808d5917be371c0a38c831a4a017c13384428d4b359c6be8131887633f46898d7117da30840988d5900c6041c3528caf1cda2f540518e791ace036405f4e79887633f403781e9020639a46a1815918b239b45ea803517da30846898d710262356408386a31b660e4c0e582df1ad6118c2548e738abe1382736c43b19fa08560f4806f0429393e24581a2826310ec67e81e900de04c410a8bd4826310ec67e81e917be01bc0ac8c5917da308405180351c9e040c6e3809f075e011c02281471a86331464182cb02fa017c006c109001a04c2727c43b19fa344c5f6806f1982371a21dc0ff087518e610881a28877055c21d8d6b1c9e18e40ac8c59190639b46ac8071094e39a4717809f1a8610840228393078e33141c088b7039e3492736c15918b218e45f68c2100c2128472cc3bf07661a9c143869c8877396421d4e4b877e0ecc35bc6b70d4d197e08480a3006a0b3432f83be88771254727863917da3084030815918b2392c66280451a4a178c1398d430916068c1088bd5014600d40ab8c83021210ea725c46b1c9612546ec86d11cc3397c2654e4f8c72056462c81cd03ea07bc6b58d25198a125432e8de11c9d18e66be8d6702062fb4610806102b2316431c8d6b061a125418c8d591a8601c4023809f039a07bc6928cc50cba39763388e4d9af639ba31ccd7d1ace040c5f68c2100c205fc0ac8c5903ea157c31c8d430602356403884a7013e1384022804108f633145ea8d7304da028c7308443807a0b2c0848923088518e66be8d670abe07d40818bed184201840bf815918b211f4734832d09c201c40368bd5091a356464180a3006a0b3408483b30c721aac17a4d7d97da0d8418f8307062635ac6ac8d4300e2301c23e820d1981302e21083c2981301c404f4bed97da0734075806b013e01146628d2503ba073c6b5866519f92fb673981f51ad62fb46a18c09062a0c0c73c4c0997da350c73981ef198a07d46b58d2503d233f46058e4d0086359c62c865d0ce237c47364bed808e39cc0f78cc503ea35ac6048bd5006e11ac69281e919fa397462c8cf502aa35cc641826900ca06446be8bec9cbb39cc69281f51ad607bc6628e5d0cba37643688e4f063e0c3473cce6d1acd39ce075806b02b231647348d43007a39e40228cc508ee349413381910cea196c2218e609cd3011c04f4c0b81d601ac6058d6b03ea027a72ec48d092a0bf467e4c0b81d601ac04f81e903de331467e8d251816316432e86771bba1a4a605c155190601946e24c09808239746b38c091ce639ec0f481ef19fa331424a8c0b1a860c547344c0b863e11ac24a8d2509921b4436a8dd91b82197462c8cf51ae6302c134829c9cf7010473cc0eb1cef01ac04f4e73814a01040758e73198a39d610880ba9cbb0104075806b1cba073404f4e7383ba349272ec0eb00d6010472e809e9cdb0d1c6ac4e69807e11ac733c4c91cc71b446d98a329cc3055c6414e5f8bc6349272ec1e919fa0d1c6ac8e5b861a31f2604c53b1ae2344c67e8c091cb3075c6924c0980d614ec6b882251a2633f41a98d5906121a3c35486d7092a038c62885351c9e05c46044e4f83de349466285e308d6132a726c045008601046628c5917aa36dc34f863b1c9719746924e49892a0764737480780b607646de48019002201c1e787fe9c8f0cec722c3eb06ad388e24983091822388c352422984522a720a4c0290292034a653cca71b6d384e7098a30877f019c1df4e438b061182061c5db018539062b28db10b6a1ab434d4e3d858e05ea71cc25904f9) (ReplayFast.packedGroup 6 0x4360018223095e07340e3807d001e04c45db8ea51ab207340988bb700ae072469281db198a3a4c5ea802d0cf502fe00184af184202fc6b58e1703d6152403e80791ab2320c0e4810d0c8228ac6ac8131176e308402b82ee839304c45db83051d62138205fc003184204c45db80bf021a0c8c1888d6702930d146ac410d82622edc02b84cd17aa04346628031012504360988bb703c6084402581a3091634e46a140bf8006088c2578131176e308402b8641145602fc66281e3021902fe0988bb71842015c01886431bb234947358d730cba316405f8d5900060d146b386431b6619e47508d42817f19045158131017e2eda086c1c700fa356405fc3111451000e0018c211b9a3492001c149039235ac6b88e95017e0434662846b091e000c264853b1ace334c73041499ae23a540e48d6b017e0434662800308d6123c264853b1ace04c45db805700ba2aea001c0bf00062f5474a8131176e1b5c67b800902622edc74a800317aa02fc36b8cf7099a30843678d71039235ac0868cc508d605246298d669b9b07246b5810d198a11ac05f800317aa35c42478e9502622edc2668cf70dae178c2654bed84423a42266c02d00ae3732086ceaf0c8228ac05f81c91ad635c475e84cd0a76359c5f6810d1842041c6ac44cd9d5e33dc36b80bf1ae207246b5848f1d2a397c2664bed9d5e190451581c91ad635c429d8bed1acd3af67578cf70dae02fc0e48d6b1d2a35c40988bb700ba356469285e3099e14ec0868d669d7303b475ac2c704a93abe05f800317aa3a540988bb71cc2002600480969cc302fc0988bb700062f540168e9501250436730810d1a85398667b86d71ae207246b5848f1d2a397c31b410d839235ac6b88cf70dae02fc2478e950916014c1948dfd1cc207246b58b431682119c6b983990219388e0298dfc99a71904629ca2b17db02fc6b881c91ad6123c1a38c111ab10526016848f01ba14ec6298090821b0d0c1fe40bf82622edc0e483251ad5000e0e48d6b02622edc1928d2502622edc00180571842029402d8cfd030601646418055039235ac05f8cc508d62fb46ac82d31ae2123c74a80e70442198c0a48347009a01246b38d4318b214ec6468de11d15000e0e48d6b017e331423580031ae2123c74a8131176e024c67b86d71cc102fe0018e9502622edc0868c2100ae024c08680bf18410436072804b1d7902fe0988bb700ae012c0e48d6b0c8233dc6bd86d71d82392467e400397da35640e48d6b02622edc5a18b41000200ac0018031006600bc6628d4318b2122c1968d671c463abc0868c2104223ad40f18cfd017e334c724410d814a01dc6fb810d066a0d42757c131176e036c75e8c209c4704c45db80331a860cb46b381c91ad600ac0988bb7006233140198d43005e31647118d7308ce03546b8848f1d2a14ec26486d719ee025a711c48b04f602dc0d34bed9ae207246b5848f1d2a04c45db805d1d5e03545f58bed1ace14ec7114eaf9d72013402580491a86331462c8d71039235ac0988bb700ba123c75781c91ad611a474a86771d16349275cc131176e01746b88e951d72308408386ab0c923afc0494ec19ae207246b5848f1d2a08440f181a308c6122469284cb0bbe35ca75fc2eb06b62fb60988bb700662fb275cc131176e3ae40188cc51d7b084462a4667891e199a75cc1c91ad604c45db805d1ae2123c75c4ebb88ee380a75cce951c113a860288cf49cd709a47354e8d88f617ac26e4d77826202345db41c99d2a35c40988bb71d7207245ea8d7703d633f424d8e8d1d42308405180d717ed3a860988bb71d4235641a383211acd3a366b88d7703d633f424d8131176e07245ea802d1d723a547468d671d3630841a38eba9d37126c74bc02d01ae3a6a746cd711aee07ac67e849b02622edc0e48bd5005a3ae474a80dd1d3535de0e48bd502622edc6bb8d6706420cf423e8d711d1a35642538e9709c139ae23a81909aef04c45db8e6b02622edc0e48bd5005a3ae474a8d771a8611f4739848d094e3aee7048d589aef04c45db81c917aa00b475c8e9517de35da756c649012535de6bb8cc508ee072416e8bd49d4711dc5194d779d4635dc23f81c917aa3a540988bb71d5a39cc6b380dd09c209243e44ead9d463ae474a8d71094e12a46ac81af19f93aae09382809d4711fc7564e99894e13826bbc47f02622edc0e48bd5005a35dc67e8ead1d4535de23f81a300a635c424d8d4303922f5475c8e951d3235da748c0f104a135de0988bb7005a024c0468317060a035c6b38abb9d5635620e4c131176e35dc0e4802b00623a4466241c9839235dc2af8eb91d2a35c40988bb71d7633f424d8ebd0c82024c6be8d59094e138423f8abb19893af66b8849b1d723a547264ebb9a4a07246bb855f1d2a12a427280a909c2173c662846308f635cc13482a103213ae60988bb700b6015c67e8665184139ae756831b1d6135de6b881eb19fa126c0988bb700b607c466281c91d2a2aee55d8e6e982b37c43204abb82622edc018868319ee024c18d8bec839304c45db8d67064235c40e481eb19fa126c0988bb703e233140188d2502621c145db41c99ace3a546b88131176e072467e84a90cca308402b80db1d6e025c32186411b6628ac32781071ab201f455d80bf000635dc6b98db11a8611f460a4d779d2e11ec26f85eb1aed)))) (q (q (ReplayFast.packedGroup 6 0x284c73a804d05a2039c51d82ff1546279401880db00ae3bd437e8efb15862b7c77c80911d3e190c3208d77167237646bd8b2d0a9239ac7388661167a179c5a04efb82be05840c1807d00513bd607383f706c20d6273ac36107e20ce272fc0491cbe296a37ec1cd01ce0bfc551836107ee0744561807d178a0d72073c36107e2039c37e83389cbb397434640e79de6284c07382ff15460d843aa806b13ca01d456181d116220d847798a1301ce1d5403589e505fe2a8c018807317aa29f23aac3f702c20574069822506ad1bf67798a13009a0b441b080e70dfa0bfc551815f02c2057403b80d3005239941128221046608b459c8ac304522cb40e9853b0ea91bf61f881610176013419c42ff86c2057c1f881611df60bfc1b083f706b23bcc509804b02c2039c73a42ff80ee01c44f280551de6284c1b082ff04223bfa17fca3b01b60bfc77a8ac303e22cb424a86fd15bd0bfe77c82ff00e20c1c58842ff9de6284c025818102be05846fb802905a62bf417f8b109deb0d841fb8efd00ea3bd277fc04b07e2393c19c4efd82c20d841f8815f1df737dc19c4a35844201d45e28a349df30c844f24ef783a2024277ac07d06b13bce1b083f1015a0cfa5fbc49b17ed3bc656181d916593bbe23281d9099128d61fb89f906ad283620485fe93f301f475340d993f2283406b80d913b928364dc80db141927e64de89f901ba28d2776c15d02f5248e18689d88237248c08d4eeb9db2278270fc4ed055a11e470f8bff0b720a4a774c47909c12f561d98bd49dcf0b4c1fb83f107f605640ab83a5149a0f145378ad115aa0e4c772c3b30f5d39ee2358e7a9dc7051c2df82929dc3057c0b082d1008e00a276fc2e902b53b760a3815a9db70c3c18d8af09d63013c7584ed993b20c0c4ea4ed79dae0c741918af49daf277418a89d4801300b40044ed580ba0bca769c2e507493b4624885d709953b3e06a836a9d9b0174765c1db01253b260ea80929ccb057c0b08e649d8f18ec2224ec587622f52761c31d14653b067608053008e2722760c9d5008a2a4a75fc15f02c2068c0c0844d00510eee20982c107753af61d886b71c35142e1ed83dd0ff513fe27f850b08c13ade16a82d307893ace2fc83fc9d6309ec6fd450985a20ce227ec50909fa11822cdc5890b3611822d3c453088e169a757c50f06813a962018e909d3b100c7488e979b5e10a274ac42106bd3a4e1b8835c9d2302c40b24e61862e0c545da4e099a7e2e8c1918d4099e333c413e4dfb8912069a6dac42102760f1a6d2c50f0671367e25981c49b1f0be41ac4d73857a36d26b8c075038535ae24281a2990704546414d67890a06826acc5910c1514360de828e8a03143428084609a8715e42fe4d2584b20a0267ec4831bf933d609383a682270e140894cc5881213cc2ff4cad87020f12641c56f0501318e17c8145079131662888db48ad315a42d34c2187020e8a5f4c48903412d9e23f81a096cb2fa45b3806900ce2d925b3cbe9170201945b34be980b2016c02e8c6297ab016c18784a101262fa41794bb7872600f46d282de968711fc1aac045034508a623e84e0826339ac13482a0817f00fc7358dab1b61000e5ea80bf000604c45db8b4316820d54114802b006200cc0178cc51a86316423f8c571bf908a600180bf06a635640988bb7069a359c1858bd5017e199467e8c210452000c0988bb706a637546ac4c21800602fc0988c21176d2f5605f800302622edc5ea8c2180ba30825eac0bf000630846b5849302622edc1888cad005600cc6a1802f18b200b45ea8c1102622edc6b5831109261aa436b8c83198a122c6b582291a4a36fc6b9827b0422069a656c131176e35ac18884931b3e08a40988093176d320e0988bb71ad632b46ac8311092601740188c82995b02fc1a98002801300240494c83845238222a3c54709c130861a98d5897df00cc5f78db0873f0e5c6c74229817e000c0e68e9d029301d411440bf873e02fa086c4950bc618da05fccad02622edc6108057021a350c0198cf5012219046bd86431b6602fc67e814919061844519414982a6052267ac131176e308406d8d67029232b40868d43006602fc67e8057012619046bd8153190618446b84cad9d660436086839f817e3a72086c39f17aa30840988bb7065a359c06d8eb7021a33d46568d6a99eb1904515839f17aa052402880bf19fa000c5a18b4108fa0cb46b38eb70d1e35646fe834f18ad32b63208d7b017e33f40988bb71842015c6fd439f8292014405f8cfd184204c45db839f1ad6076424a8cf51ae6119c19285dd099a32b4265439f829204c45db8e611ab20c3c05f8cfd094211f400184a3184202b402880571bfa0e7c19f854709c2073474b4e61829211f40288dfd073e000c0568345067d397e017831b1c05373602581a29afb07c42704d7780ae37320a4ce5f1ace31640988bb71a4a02fc67e81d5005e30840a486411af639820a4c131176e015c0018d770126035c5ea8d7d0291398605f8cfd02622edc0ea8c2100ae000c73784a10291397e69280bf19fa04c45db81d518b200bc610805701b60234711c6411af606aa6e6c6411af639226b8c003068a35645ee8a3299a70e3c629c48b1c452aee339819085df370414e41c9809e122413d81a4821b04c404b8bb6817f000c6108131176e02fc08685491d49) (q (ReplayFast.packedGroup 6 0x3a9c6e38221075e28b402f869c81fb003c022808103ba29a45228ec108d2178c18c8bb7075e0ecc6e38a9681f70a9c156827d14f2295c56d8a9f141e04241338af908ee295c1f883fb074a10f41c9810f0fc219dc0588192815307340af82a707e20ab41fd816101f6295c56d80a904fa2a7c0e78267157e060c0378ee100522be41d283930f0103ee0e6815f02c202a407d81dd03a62ac40c1806f1dc23b9c01440fb82be0fdc1f883fb02c229a45228a8f03ae2a2c0c1806f1dc200a41d28a9305a63adc1c98ee5197102a602280908133155423c8e988123084c6b540898bb63af2006c0fb01fa003451d807700d60222006c0fd01f6003453e806d00f602264f2830f162100360548afd01222c8c006808913ca00b432f408981222c8c081800d050a03f40548afd01222c8c044832d13ca284c01a81e6801b03f40548afd01f60244591800d01320cb450980d713ca01c40fa8b11061a2cb204cc00d01f6026400681cd025e2b0c07d805513ca388c07d805501190a1607d8071025e2c4409683f7055a0fec1e2828f07661f92006c0fb050a27940388b11059a04bc561817f01522bf402a809116460cb450980a302b2296c1d9800c850b02a457e809116460a1406b865f865a284a142c12f025a03ec05e808100fe02a457e809116460a1477884a70757157c1144285825e04b407d80bd010201fc0488b2305620a143e38397868a08aa097c0fd01522bf407d8091164601f40378b1113ca0c44596847d095207ac73940fd81222c8c08280fb01fa01d451d812f13ca02a457e8091164605741968a1301ae1ee207ec12f13ca03f40548afd01f602445918ac3072e28ec03b8073065a2c4453e8a13005a2f521cbcac3025e279407e80a915fa03ec0488b23072e29f403d8b1109420cb4509802d01ae2faa1cbc0bd158604bc07d812d00fe04bc4f280fd01522bf407d805501222c8c1968a131d360d1459c412f82ba03ec1fb83fb00e201b45888a7d078a0ecc42f40fd81522bf407d805501222c8c07e89e500d601bc038806d14762b0c5888a7d065a05640bf84a11426197c52d40fd825e03f4596412f83c22b7a07ec1cd01522bf40488b2308fa39cc2548733158502a607e80fb01522794037807100da2b0c5888a7d076604bc0f3c15914b502a656f81e715860244591839703c2076c5968aa30abe02a21cbc0fb03ce2b0c01980fd00aa024c3208a2b01f601e453e807d16220fdc1fd83b3077e0f1424988b903d62cb20f3c03301fa03ec02a8adf03ce07547648a7d0c8201ec6bd8a9b1621079e09680fd03ce06a407d8055055a2b7c14781d5114a37140f88b2c83cf03f407d8aa303a211dc0198055001e057c04986431b66376416f8e0303220e3c7198a5a81fb03f418d89e4822f11fc2af8d7c81fb03ec0388301162103ee07d80fd07e20d0207ec28501f6284c07e8b2d01222c8c158815f054e05841688df70436045c01481e7072e0d14588830d0e3e02c43b0439783060ac4115871905ff02c43ad41e7850a045c07e8b2d02c2057c6fb8aa305a200a40c18ac303a612540488b23068e2c44034830d05fd045e07d8a1302c2057c6fb8aa3050a03f459680911646011c02889e514b6077c17281e716220d1c51d832500ae035c051803702fa1334390811683cf03f459681df01f6284c01b817d050a0b34249831100ba0bfc51d80a301ae133408bc7f70c86045c0f342ff82c20574069822118222fd456140fb81222c8c07d80fd165a0244591832d15fa0bfc0158041009601244f28aa314b6077c0e5809116460cb457e869f0c761bf456f42ff81fa2cb40488b2305fe2c441a28b39091e0b4c1968afd08d2057c0b080bb1df600a41a382051586060451d8aa300c200fc0e98e5c85ff03f4596809116460cb457e846902c20bfc1cb80bb040a0844551803f1d461a7c31d868d039a077c07b89e4872f0bfc0488b23065a2bf4234802b0082012c51989e515461a7c02e81df1d590bfe0488b2306060cb457e42858122041459140fd81222c8c17f80fd13ca07d407b40fd81222c8c17f832d15fa05745fb80fd15860a141cb8b11060a204a1cbcac3050a0244591832d15fa0ac41a3834504560c6c449428583a22a8c02582111d7d03f65fb809116460bfc1968afd054e0fc415683fb095219841698efb0abe03f4025804909c22a8c52d847b167a0a141d5826d072e24e43f0808b11392fde17f81cd01222c8c1968afd0066057407e81f115462b7c37e86771bba2fdc1208de697ef0244591832d15fa11dc0b08e5f01751bf623b81610d1a3a2c1028a5b009202ea17fc0911646284c37e8b11068e0d1451d8b3901460bfc4f280d700ae35dc0e681eb17ee2b0a6bbc0911646129c2af83f1168308a41a042ff83ea040c17f46fd81222c8c1758661158601a425086fd0d1e1a8c35581051b6630ac73781cd0e66279404f8e6902b200ac0228afd14b63aec551473383aa2b7a37ec09116460c3c4f281f5020639a41808afc8cc30fdc3328e1706bd0bfe2af82b102be0a9c1f88161068237dc23e8e730436128c254822b04a103de07b80e78082027a048c3f706c2039c1ac82ff1cea3bcc509804d012205840af82d100e200a4227836101ce0fdc1ae820d063e2cb217fc16102be3bcc5098e75009a0b4404880710052057439940919de6) (ReplayFast.packedGroup 6 0x3b0448584690b661b2a0f3c1e7035608644f0831913a908660f3800d03562784195872083cf06ac4f081e713d2123c054800d02be05842fd89dd0a7602141b689ed08ce132436886d31bb2192c10c89d505a20e7c4e4857b0e3600a43b18337137202c41b5457b8a76123c26486cf1af6003c02a866713b23bec73789cc873f06ac4f080a90a76123c26486cf1af600340af81610dea37dc0f18055139a199c74489d900f6271210cc1ab13c202a429d848f08ce1324369864b0da236cc006857b194e27244dc839f1d9e0862042c1ab13c202a40068213010a39ec4e4436d93ea00344f481ab13c2277429d848f015218043c284cf0da21b4c6ec864b010a0db44ea8a2304e6270407c812e86db00344ee8337137223d405882c706da109c3154785835627842f189d0873f00ac027839e8bf700340f389e9035627843b085fa8e3700ac028819104da27022fdc1ab13c2123c054800d0da227442f18637065627522bdc03f1b6636c20f3c1ab13c202a400684ed03ce27c424889f50e3615ec2fd89ed0ba2119c26586d10ec336cc1cbc32b072d17ee054800d0902180428e820504260cac4e4876113a915ee38d89f5035627840f389f1001a13b4054857b0902180428e8213010a27246ec846b0da23b422bdc57b13b90e7e1cf89c08af706ac4f081e713e212444f685d10e3602a423384cb0da2376404286f11b6615941fd82ad0ada003427681610af627546db89b901f202ec0158a328af70b4424184610a3a00542fd8cfd071e15ea38dc1ab13c21c6c390c31f13b91c6e0d589e1068a248a33fcbe31cdd0e5e4ea83310a8600e44dc408583562784054800d040a085c10989b9139200dc04241e783562784054800d072e27d40f38223068a27344ec806912461c7a1cbc9f5072e06ac4f080a9001a079c1118225139a26f424a80611cde19fc6bd8caf0d9e1c6c44e8ed68e3706ac4f080a9001a0b1c313860113da119c2ee84ca872f0e5c1748353138a26f402f89f50b9e06ac4f080a9001a079c2f28223068a27b44e689dd063e119c0d8439793b227d40d589e1015200340f382231cb627320d6c58f0c1506ae00681ab13b206b4180830713aa0cac4ee41ad835627640d689cd00d202a438f428593e22734250806902be0ab40ae82911ce21a0c35482f5075e0edc4e281c580e605420d6c1ab001a0fdc0f58285038a0d7a0d5c00d035603f60f580fc83570ac40d58347072e00340d58479094e155426e85cf139a0d1c4de806101520d144f4849b1cde1a0435681ad00f60ba460389f1075e16d42b289f50bd627b20d6c9cd015206ac1a389bd068a27a4030849b1cde19f46ec84a7022e2724156828f020a1f64054800d06560cc44ea89b901621f1a0d5c9dd139a129c006855508f202a41f881ab00ee0d4c4f4849b013213740f885cf13922744076871b13aa1c8433d86711af606b238dc9d113920b4c38d89c104ce0a7430681ac8e3727444e4815f054e0ab40b080511d4200a44f6827f04d21c6c3c283670efd1c864e0833b025f0034024812e835727344de8061001a0fdc1ae8721139202a40d589bd13ba003433e867f195e217c4ea889d866e036465d89b890bf0c4c399472183e21c82399c03f0e651f963f28b0b06262bc23f2c301060e2bd23b0c4770ec108660b0821901751d8601f8760835f01a40d7469d8d3a14723f0c03f1d451f1e01f84770d191e0600f8c168ec328cc6d5868c8e6736cc751471f8942313233dc4771d15150e2348a3283cf13b42a18532834336b42ff40fb809603ea054c00d03ce1c7c0d080a90df9068638f81cd0122013c33d8479042606842aa873308a214742c884e48e6715547744721894613b42aa8479054e0ab40c080910426013c00b81a10a3a166c140471f839a03f20e2c4a9178a088c00f80791c3e0712380c04f01211bd602980908d3b18044fa467b8152073415382ad0dfa0a041098b6683cf079c0064285946a01d4142465f80ea072a142c0f10395079e054865f050a079c34e428593a20a144f0465f8152197c0e681890122084c027804b001e00ac0298bc50dea15645f6867b1d8226f44e889c113d2278423486930bc60c645db8695075e28ac0838dc713b119ee38080570e3e283c57c831b0cf51c7e02b832503c229345038ad10d26035c72846f58cbe07340078bc50de9197e32f89e1139a075c4e84701946e078451646fd8dfa27244e681cf13a104be0b0812e8deb0fdc51a835c8cc31bd4380465f8cbe198237ec6fd03b6075454546fd95620744547469d95b6077c54741e783c2079a330cadb03b22ac232fc1e103aa2afa142c1dd03c227220f3c9e103b62a7a0e5c16102ba0884069412f842e02ea07dc4850432068a054c15702b202a40e680fb08f20fdc07f809f00d601c4087c20d06bd03ee0e680470aaa03f407d8a6f149a2b4455880650726026477484e515aa12942e783011d7a2ba207ec55508f212a427040fb87f60fc402383a5054e0ab4022827d010207341fb828f01f629147608393013225841808cb881f70fec1f883a5039e292455a8267072624a2054c0a9008a03ec07e8adb153e073c55f40fd81fa07740eb8a8a81fb2a3c0e98ab081f7010407f8045008e00ac0e680fb01fa29bc526800f1a262b8c247804715a200ac0e583190d2a28ac04383bf15aa))) (q (q (ReplayFast.packedGroup 6 0x5ac6e6827c82d709f42448280822305ac0884a2384fe12145114d9f882a143c3074d89882a183a0ccc1230331361e1b88bfc9afb0ce40268c549aef104419c4a57884a3a4a4e6c4b10b8925c625985c491c3295c4e6487d92e2238243cc87910f92e0e0b8883695872df45b581dd17052a8e1fc83ef074927263478d1a833b067415f83d315462b0c4e482430c5935ae5ef835e9a87159433049c9954606742fa80d51a8609640bd815d0da636144e44d439546256a286c4251b19050e0a1850c895f12bc2994aa3858e2a8a688ca790a652a8e551819c989b12a426f4a9f8c362a7a561cac3033928ee08a8d82916715842a6835c8adb0e1c2db85870ad914062808a3a8f33055c1e445b987ea05b20cecd111ba205746888be3045a22cc2dc822104661e5c3cc82bf0c56350c12c81bf1b0e29e41fa85f702da11840ab819d1899350e1168bdf0442088c212835e8b7334446e885b91a22256a68fc0d1045534461178be2967b0964147457b881215ea4e4cb3d04b2071c25989c899eb031c6ae4caf87d60d7a653c55b0a8a0d6a0cec2bf03392cf603a8b3c96172c2c5c54c8388420d5a0cec19d08f609fa51fca3f13ea035c50e4c7395de2cdc0ee8aae989b2bbc59b8c3983c227da60bc4b300ea071a5f1cbe3106d2b465688bcc97ef12942e24bf580d6027c00880d2806b0e5401a4beb93ee07545674be382e224625b3c26f056d2d0e66e8b8b03b6325a59ec0791ab92ce60378e52965b0e446874b2398720f12588cd9f0cc6070c03c83c896172dec0e98bb495fb078c1154af990521d844354af182a61c82571c59714892b7e2cb8adb824e0a0a56ac08102b52b4606b8b98958716443294abf882a182a2cac59503360a0a55acc530681080610084f0956313cc13b4aa385820f4a0ccc19905052a7e287827690f320a44e2887892e327144b84a9786b62f7c1154a8b884a14b45454a9387da0d02547c6d302f52a2e0688e9294fb05043904a798bf207f415b4137827a04da537c425018e0d72066c1590505031e06680c694d327144cb40cf819e347a52dc56f022a032e2048a5702c5031606580c494af18fc6c04a4d8b420a02524c13f0e412916141889d075128ee2788460946f05040bd40c7818e00a23ecc2590fb10ac615582a5056227c2062c0c5005115b612e856c8cc319846aa4a3584ba288e13f82811427013c0d144bb881212ec4e64a0f815a19a432549f19b2638d415b49ed809639f2374c25d056d1ac635886e88ad715ac23049e980de070a4f2c0ad0c9527460fe84f08c73012c31c45b984b21b4a1cbc5b9072d27362048e90939304fc14949c59b12102431f8e908ae3118429381bf052114ae2b886ca8a4f16e42de84608a4b14942948460872f149c295846086130c0c1cb42a7864a0a9a078c30901e1270624a8eee937b016c76449b9861e3b32333c3090ccd258618a8ca683570c640d548a18606389a142c48f0509079e45081e68313119c0c4408588ea0212491c3891b69243e20a8eae821b075c0864807864a201a352c0670d490c9e02d8e48807b00f470142cf859e0c9a3b5c41f0ed5046e20f811a8d3b0b0434e45fb881a17ea07bc07101ed10162028d428453129c11448f5863637b2364c4a90d911af603386bc8e43109439048a185a63bea44ec0531c9d217e0f98b428d43014c35047d9881219a43368163190636023c2c2c1024e1674140476b86de0d723b1c40d07ed1d862038e908e4303440b6471f8b2e0e9a2e8cd110675046e20685d0806b028c01a811a8e37165c67a46d3827e0a3a34ec5910c11192e20481648bf70dbc19f45d186de10d22bdc165097719bc38785fe87ef0dd421a439f873e0d721e9c51b04ed0f2e1b8833e873f314403b8356812301140f7809086670ccc1fe4397806611a424980930dfe190c3208db314560b7c1e98ed486db00c423586fe854f11a46f685dd1c410a162328c7284333384210847d079610446fa41e788fa01f46fe8c070397104473c41ab83ae37120c4c4910ba2132a042c26d0321003600680850aae27d2078c0690ccd02160d589e10152079c246818913b203c402a8923010a376c0d589e1001a079c228844708d6119c4e489ed04261a72042c18903562784006892303ce1144223848d0396119c25d89ed010a1a720e5c18903562784078892313b2079c22a80a90432072c4ee857b13d212ac2eb89f08433015424686a31821072e0d589e10ec20032078c1e703121144223845508a60fdc07881cb17fe0d7a0e5c18913b203c44de806307ee2734714835f0312079c0d589e10152003425589f11ce219f46d9832b1dd60e5a078c9d1031227640f381ab13c202a410c81cb01e2277429d89e9095e12ac14241cb83ce39940c489d9091a06ac4f080a9039627340348e6f0e3e19f476c83031bb20144760865d138108660f38e650056062424681ab13c202a415389d51dd6086417dc6d11b66150a153c9d103ce39940d580a902be0a9c156816105ae37dc0288ec1138209f413388a103ee03b40e5421993c227547758c8c8313079c0d589e101520ab425a84b1095a27a417d8e65052206241a389dd0a7622ac0fb80530096288a0c4c4b113e212d44e682ad05220bec732817f095a27a424689e1056226f411580610ed639bc48788910a4219f40fb818905ee) (ReplayFast.packedGroup 6 0xf6c1ea88c317d2231a466cd751a4e331c6a28269007e0a84735433198060cc2464c4db0bce11e42f48b6d117e11f460d88c91199306e2f4811a91930f541ed88c9118a2fa62088c20972332d41808ca896eb0a9426d8347068635ac11585bf1bad2db615e8608953f187430545b18a1e16c24dcc2bd153d24f630b8e488b63184c2d845998a2a1664307452f927a0d6a184c05d06110db60ef836c837f00c44dc4085858606fa01dc03b01090806297820096af00c40414ae38ba639020d0c40103412b4613f8ac39d4209f2317c1470c5d2ac60938ae2949b1ebc3d183cf0f411ebe1ea83db0f5d1ac608e86b092a70fd41ae495188420f124a7c3f306bd006600c800f0175253625a8460928b109c71e493d998238ba460c6850785080e10184f08a03140445b83cf117114061ed83d5118107f623081fd0a0124ce1fa83568243004c12d81211bcd11c612e84708d630e243584903828e2cf2480c31b017d23f623d847f04fd21d623e8dfc90d321d41eb83dd10d121d643783cf10e9166e160859b0c1d236620a8338913f06040c181f690f725f41f0899286ab12141aa46b184b639fa1b5c6b106d511c62c5847084f722741d2827b07450046008800f01a521e60388045013d212e0228e76905301940d84817902e212c41481d303be2b0a425c81703c2075c561482996da07646434817902e20a40e781db158520a666a81d11721205e64e8c8f03aa2dd23ffc123023a031a300c60113260f744c3450b8a161ffc1f087f68ec301cc035815a8d0f220c1ee88708cab19544c583db130519561f083dd12f518061eb83cf1315159e14085670b0b05ac52645818b0a16022dec0b706e62ff22d8c41316ad169e0ba85a681530fc46e380a88b4f037c0b887be8ad711e46cc42978912168a012ce29004a11820e2c297038915a65688c0e852f008400d80d2841336342b583fc804b1e0401280d2837f145c2c686088317165c75540df831603540bd81bf07a6037a0dfc6551492062c06a8e4304a9062e06f83d310f1037e72180a701be24cc053889f037e18044a982bd04ee029c4a88ab1015217d420a860b031625341ec893c837f029c300895311b20af455880b1035a25143b0866b0d0e08220c5c4810ad1037e06f8e4301aa095c721818b120221e415e85f5102e240c26180a7129e2bb4691841504ee145426f84a50c16169c69881cb0b6223f20c5c817014e062c43c82bd037e328c14b817110f5037e72180d504ae037c0b8882881bf390c43c80df02e2212a06fc8170316029c15e81bf01aa094465180b101bd06fe5f48d670c11037e15e85f5155a2f1c6c9812f0b7a306c0ab81bf01be2dea2dec2bd0b7a306c0df82949c930af40d64e43839a205a2b4c4211cf215a203fc2f900fd38d62db838707852f862588be09c670d3419f4e29804600740694e2787d60d7231fc58f0ca5101608c863f0809388e04a865287a70b0c1e94be3827e35720d6c4130359205e5f1881712b5243e168812f121d358e20a8d629c3f088c6eb835e97c7205c06a817b14922f8a2dec5bd1835205e0b88be3046a205a6e3c4f31ae5358e28a858d0c0d306e20a82770c16140c28a8e4297a7129c2304b83882a143c1e54b578b1e181a57cc04102b50126020804902b521e60b88878952f11fc0d24a23843a191a43cca23170608bc43c4a23847a2e0a156c2ad1b8d253e46c8297120524360a384211ac523ae022815a880f360c651826d1b010466203811902c521f654582568cab256c486822f047a05c443c4601814e23644e2894e8b73077c691443b80a610ea2c9c6690cda360c1358d808b1311ec2d145818b2611822bec2d505a20e8a198c581087215f2053c0d5014e05ec43e82c117c6256c12c85b8833b014413e40a797c608d4053412f804a005c05d40a7833a029c0b88331025e02c4414412f97c621f4160819d04b2288c30080d50bea04bc7118171143a2d5c6e78bc9102e07545e6433190fa0b041638276825f09646d6812302a602ec147829302c207fc60d40a7858e029a05ec2c10b3a104c30740a782e2067441480b110fa0b0405e8277014e2f345f1833101f6348465180db181e23ac45440a790fa387c16080bd04ee029c45481e103aa2f4c3648bc8814f067443e82c1017a105430582770b1213cc28a8be30bea035419880fb014e061c155812f0102088445480df83aa2d0a05ec171033a20a4058819d10fa05c41608277082a182c2c4851517c60eec06f80bd15f2389c0c382ab0caa03841b0833b152e0b446e64e2796ae388e0ac8df695f306740b8887d0776037c05e82c104ee1054305858909e614545f185f501aa0cc40538187055604be0978a97002e373206fc0df0cab19543348af8825f315405d8a97004a3732053cdad014e04bc15b4e1f90fa385e16085910c2e2afa701c411068137de6f3804504f937d603c822a9ad735ac1154dd1938a23f24b9c52d1d2521f64b98be3149221f2369c4f7168916e60ae813f0da608842dc8dce94d3075c5c5497381aa05ec5f1823d033a21e2475c1d10442337243ec19d10fa23ac4cc8a6917c62a2c6e8887d97c608f44b9819d10f92c8e2108b229bcf09f40b581a29bb7121428e4dcd8a5e14c42304dc7855e072a374c5f70dd1139e2b384e70b4137161c483fc9b6b06040c3827e9b5b)) (q (ReplayFast.packedGroup 6 0x173c67081f90b7e0a6c1898083007e0cc40988d68866309142f4847908fa136c045805f03f2030467085bf05360c4c690429b9a7e0d8c6ef88a883f3030401a84db09ae040c12a81f904ad03362bf843f1d11030602f8245011611f423c847f08c6179c2f485cf0182033414d8bc116f62e6401f839104d20cc4735429b8bd2179c23f847d048a017c5d180cd863632a46a48d0f0b9e03320c9cc03032103060608bb906363512060c5cf01820c6c6878d4901ef32a4066c0310261030627b8b7b17822e8c1c887c7007e306a02fc24509b611f423f84a50bd2030402f880506360c044438b7b0b7e073c5a18bad00fa394a02fc0c106ce022c26d847d08fe118c2f384a50bd21b7c27b80cd1a9232a414d81cf19ce199410a8d130d0a2ce46098bcf1a8e31c42df805f006e33840c98d3b0ce20ecc24c8a2b05e903361b3808b0dbe13dc060824509b611f423f84630bce12942f483130602223406685bf16721f544648c9705d203dc1a284fb178e31840328cc90072126c1708d9103650336180846319c2033444a8d608dbf091426d847d08f211fc25285e91a8a222c180806f1ca6356c2df8ce08183091423e85e91a1e0c6c5cc82450bd2179c23e8d0f06020c4c26d847f08c6059c6908d1b19460d1c17480f7007e303c6368bcd05c2017c05186950c9e03021b3c367048a00d42f486df07aa26542df895e8dbf046c4cc41f983f2136c23c847f01ee0d145ba821a8d3300fc0c944fb99520e4466643678bd2358a122c03509b6135c4aa884f027e1c840b7825482cf2cb4697408b89ae00d44c085e90bce11fc26b847d006a022c12281668537343c1348ca8848b0ea44ae85bf048a0564402424587520c6c0ac888682cf135c26d80351169033623e847f19522e4418d8ce116f5022e2f484d7006a26241ed811b132d00d601a84d70bce11e42f48b6d011626ac0b389b50b7e03320b3c3d502f226da066cb6d12ed022e04585e90bce11e401a829b02ea2db40668179101103361ea88030b7e1fa2045c17909ae17a406f85e708c611fc23c847d09b6059c01a829b06ce022c0668d27173234846878ca307b60c0401f8d1b05c203dc1a28699179a34ac36f820709d213ea066c5e90bce11fc23e847916da00d426b81670536022c06f80cd16f62abc5568b9107b633842df81cb12d903362f485e708fe11f426d8479006a059c14d808b039e03343eb82691782091468340cd857209fc0668259100a2d0c1808bdf17591f5e2f485e708f22db401a817110890a6e5b6817110cd058e5d08269171904265b7830116e100d60ba81090bd2135c01a816307b61f5a084c5e90bce11fc23c847d02ce058c44b829b0202042214dc5e909ae00d40b1817905360f3c4d185bf12c9225e4028391178233340ed8d2e82c700d423e847909ae179c2f4817502c520164638ba282c720141d4811502f20a6c20081630cd21b0c44b88cb883610a244bc3611aed221e4438b7b039e2e62443cb431746375c1808bac900b267c0bc829b07aa26bc2df896a8faf05e414d47d3883a32b23e7c3f308690a6e06f880481cf0064073410981e60cf201ac5e908fe11e40b38035110e2ee4122888a806b00d42f4847f08f212942f3846309ae11f426d816702ea1f3c11785cf0fa6042444b829b19462e6401f87e103a21a7c3eb8cdc8537232c3f081db0d362f046e082690535232e5bd8ccd11ea00cc0ea869f192e1f5e32481c700aa023a084c5e90bce118c23f84d708f211f426d816709ee05d43e787d3006a08bc06682450212232466687d704d6056461848c9807e073c4648d070fa319dc1c88ddd05c104266518d2f007e0e44170869f0c76064c1368159189500d62f484d70bce118c23f847908fa136c0b384f702ea1f3c0bc822f01be1f441b183db112e1f4c446824505960c040ac81570faa0d1c07b8c0900560b8434f863b006a328c6978c4b04da064a01ac8c918c22fe464b8bc7199a30c4032817f04d6042401a48c98326073c1348d068fab2e4467781cf1a351f462f485e708c611fc26b847908fa136c0b381750f9e08bc2e787d10fa61f541c88393199a34bc62d81db02b22f023eacda307c51f4e0b3847d08fe17a46548d0f039e076c673824517451f4606f83cf01be10641b4892101be100421486c30cd228ec1d447cf89ee05e43ea84010fa21f3c1b487d311e610641e788f108220d040568e9702c91f4e2df88dc8fa313dc3ea83d507b61f4446487d311f216fc46f47d388220ea409283410032027a3e8c7d117d21f4a3eac0df0fa9232627b808b17462dec5cc8bc1112b00fc1c882691129225e44b831b118f32a40ed8d0e912f2e8c5bd8b990602073c5d689f9171522360418d3f1ad2223401f8391112b2f6c170488d810635a41348d209117349c66381cf19fd221e66381db1a4d204e6eb85bf17bd0f9e1c883e6848b136c252806f1ca616fc670847d08f219946898215195e0d020b3c5e9023617a42f3847f09ae11e423e84db1192173c46388cd09ee09140b383db0f9705c440941678b9e233427b82450f9610041178887015a225420883a9074604541c08d7706c2225c20c84291b5e059a443c341082222523e5c88711120f542088c211115091606f888d048a1f2a463c5e709ae11f426d88bb118e232a647c03f1cd6306e6d582e0918f) (ReplayFast.packedGroup 6 0x22c0478a1d0bce2f6450f8037039a173c0d480a30056014c0988bc681470d0c17480350bce12946fe832b0652315c6bc8c07003a0d14051408f806e07d40b485e9065a07142e785e7011600dc0e6808f094a00b408b813102cd07161878bd082d317a42f3808f0b9e022c01b81eb039a12945c58bad022e059c134820081df03bc0b481c4840318c454d408f97820c3c6b040378bd200dc0478051008e12941d58edf03f307e418783211aa107e65d983071759059e5bd830f1969039e5a181d5039e2dea047c037002a005c01a84a509c217a404780b3012e33842db83bd0a4a07f41ae846101d61554100801102e2093a04bc0971aa20c4c69d408f806a12947394037806a129427085e9006e023c2af80b281a70c6c69d40b381662e8c1898bb281670c8418d8d3e811f17a42528037011e02cc19080351bfa104425284e10116179c2f485cf075615546a88b2b1ad20cfc0f384cd19f22d5c04181d5026102ce01a8dfd08221294270808b0bce17a42e78bc113ee2eb40f382e917162da403283ab0132152419f8bbd099a126c5bd8269039e0a743068e6e811f017c183830f07562eca02fc301061e2e8a01bc035094a17a401b808f00be025e175830703f1023e01b8035094a17a4047809701e63022047c037006a12942f4808f012f34ec189805f03f1023e6048035006e03a425284e106ee33841de8e930a820cf201bc035094a13842f38dfd0822023c05980e7012e00dc67081591af1025e28985bc806f17a42f38d61006a129427080e71bfa0b44045885f01a600dc0e78cef00de025a01bc26908ea2f4401b838f0b9e39ac33a86f30afe158c56f8749110a13fc1038d5a81cf00d46fe84a509c2022c2f385e90b9e30246a98cef1ac22f44073885f01a600dc0e7813081cf1044252851307560cfa059c08f0bd202cc26680d28167023c05983370116179c2f485cf01ce081405b8c091ac2356c23682a081cf03cc07340b3811617a407a80b281a72abc5568219196902ce6048d5319de073c2668cb4811f023c01a832d05d6083407a8e7706b5023e01a8dfd08221294270805f011d028e208878d1af20fcc1fc8383041213c4155828f0b99025e11f8e36811f155419f408b806a12942f48aef15da059c047809701462e6410c8d1b060e022a051c4a506420a6a04bc08f02ce17a40e684a503ea2e64190830f1a42346c196832b068e2f340598d27181e00b402b808d0c8637640c78332811f17a40478b99012e055c63640a19af62a6a04bc5e915de059c576808f1732086468d80350bce34bc06982d1094a173c05084e1014601bc04b40a38b9e392c250849919ba34ac0c18b39072e38da050c1ed012f33742508e4a811f059c2f484a5014231b402c8097179a00b4051808f001203740e6829b87563482051c5e9014231b40518d1b076601641d640978bd2028463680a31a360ecc02c829b012e303c3288d9a812f0a6c2f48167065a34840508c6d0146346c1d985e71a5e00d42e780d306621acc35d8a2b0c9210fc352809719ba12640e681491a550a6e2f48167065a34840508c6d0146346c1d985e71a5e00d42e780db181e199466e843f0d4e372406983e2814717a4050808102ce2bb45778035094a38546fe80a301660cb469080db181e01dc0e58e2e816702045e6856901ba0d1c69040a38bd22bbc0b38081014231b470a81e719ba0164252829b1a420cb41958347179a349c607802d0146023c32186330166081c199c11719450a6e2f4803502ce02840408e1506c22b546fe8aed15de0a6c19b8d2718ae0d3c695849b0a7213a41b585228537059c01a85e9010202846368e151bfa129456a839b082201645768aef179a0cfc0168333011e0ef43208e2f0c9e01dc65d8c0e81a70e3c1ca8dfd00a2312a050c5e901420ba468d40a18bce17a469780a1072a13ea050c5e901a633740508df10ddd034e0f586848143059c2f385e91a5e00d425285cf182a0284355868e8143017432680a1181e034c69080db05362f342e58ca30ce307c41b345cb80623bda266c21111390a6e06d802d099a028c0e681d119463aa444e40d3865a0eac5e681cd09990286039864d05a205a414d81cd03a2328c1d580ed0302227402986f51a42081410881a51a4e2f34132846d01ba00b42bf80b30ac60284230820101a50a6e02e829a89f7054c625433187660f8a14dc1531b7a312a0b3c5e91a1e179c6978167173223d434f864900660a6c27d8d21066231b402c8093011e073406d80dd181e2f343328cdd03a2328c1b3c21113d90cc62f48d0f0bce34bc0b38b9911ea1a54515829b05d2346c1b381eb066113ee2f48d0f0bce34bc0b38b9911ea1a7c3248033053600d4252855f09c207340f585cb19b9059e14d85e90bce059c6878d2f0b9e07d42398671075e338468d83b318da1a1466e86df09f61a8a36fcce1139119c61f184731b4513ee6d982d8887f128460243678d0a0cc63478cdc853717a46878035094a0c6c1898b990117348402fc1f51ce500d62f4847d048a022c01a8d1b0602343a01ac08b0182017c122803509b611f426b847f08c6179c2f485cf17220a6c0fc810304ae08141988301007e1f1c3e88d6086633524150c2690542063214dc313060e34ea0fccd3f06023542045c0c100be091404584db08fa11e423f85e70bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0e68211142200b404680d701ba28e45908347069a12da004c3ad02ce073421c85690932002456284650a6e0c9404340098ad2126428f85d90922059c2d681cd00b638fc3418d7b19ee1b3c27886ed04ca002427d8afe801312640f881cd043212dc3508211142a00b4004808d0646035c5928347147915a62ec849102ce073429a82430ad2133c2638323063a119430885bd15ee158458445bd8b7a1a82308cabd156e0cac56245698bb21b3c36a86d71af6370467b8e3f14da016414e84fb04ca1a8455b4439875a059c0e684390ad22b1c2a68ace8ad315a4306c05b064a1c1a2dec2650dd910e62b484990b7a119421c8ac48b7b176424884c70d9e35ec04383231c7e16f456340878922176426380870b97016c37c40878dae33dc367808714da0ed46a645698bb2124429a849908722b145368ac708ca14f402c85bd09961b3c36b8a2b19ee1af427d85688b7b0c74188856986662ae224cc5f90bea126221cc05b1ce235ec367868319ee176424886ed04ca0c9437c80930012378c231802b034e084c1088a14866712b410c833282cf07c40f781cd13c6273c4e385d902ce10e42b189eb095a276c18686be887307346748d7b0d9e1a0435685d9092a131c21c8d7e8ac717e42fa85350a6e279c24cc2131bb5059e0e68ce91af61b3c24a81ef0bf217dc0c0821913ae11a46328167098e0c544ed89df05a6118424289e70a6e0ef61a289ea875b07c4157828f03de07342fb83ad077a278c4e789c713e6125470784b11af608642e286cf13ae173c31b43bd85a617e415a83f507de06041de8ac114da2b2c02c84b117c208642448ab71592158c27d43bd80b6126424684b1166a2a1470786831af633dc3678325077913ee18e8d388933016c16985f90bee060410c846108c6122424c85690b7a13ec2e645bd969a177c0d844fb80b617dc1fa83f9078e13ec2e2456989322bec5f78b328ac7190c6d988f489330c9418d8afa875b07c4157828f03de07341d68219072e2d942fb849913c6273c4f989d70b8a11a427dc5cf036112662b184fb0931158e2fb8a7b150a29d453982090b9a17141d785cf05e6372c0b344fb89f62a6c7078b0e89f717dc3408683050e33dc6a68093075e00cc2e68b04893317dc5608ab915962adc2e284690066173c37f43ad83de2d940f881cd091a0eb456089cf14da2ae418884fb0932190227dc3110012024c502802f0422292c7588ac91b7e1276367849994560efa1d6c48d03de2d940f881cd075a12ac59a89f3150a2c641888e0f0d0635ec67b86cf077b00240498dbf143600bc5a682111d62298a1d6c1ef16ca07c4157828f096e0fd41fc83c5039a12347378d7b0d9e1a046e0844703e207bc2fc85f50b8e173c1de83ad045a08e428e8499093a278c4f589e709e3119429b84c6893312340f781cd0932278c6f189e68933111c246870509320a721dec48d03de073458783bd1b7e2c742f28b16877b0c944ed43ad8b8e07342468e6f1af61b3c0f881ef075a0ef224ec1ef039a0c4414e81ed04ca1a8224cc2650056069a1dec9c714f60c446df8a890bca2a0a1d6c3b312150c16584830513ed0eae5598a7115ae1afc5754397872e275c1878af2872f0c0418d89da86d70c3456b434f86320c7c57b434395de17645aa4333868a2bda194c5d70bc62baa16cc30d06322bca150c32b167d0a6e0ab8a7a849f0554529424595ae01a455942198bf217dc0c082d109161182106c39105b108262498495157107e6589832b161907b65878afb060a278a0f3c46908ce2c0a0f2c2bd153d0716037804503ca027a0b3c4690606319a07bc39108e615fa069c3b1093a16d2066c495099502ce13586608147125433f408f89ee0682045c4e5048a129427040378116179c2f48037039a023c05180b303e607b46738d07192e11cc1c88c8e816717a404780a3006e02cc0f5831b1715017e02f80d3175902ce0f58ce68147173c2f485e7011600dc04780a3039a12940598d491a7e07d408b80f7174502ce2f4803706360c0405982e903ea2eb2059c037019a07c405940cd8bd2179c01b831b03ea2f02059c5cf0bd2022c01b8391063607340598269019a07d45b440b38bd200dc0fa8b7a81470d840fa80b2811f00dc2f4808f0146059c0e2830703f20ba40f341f983f207b467741e783ce07b4566821883cf0c845c58e1503cd07160f58cf882cf17a4047816703f207d401b41678146023c01b85e70bd207140b3820916522ab419081f313e908262f485e7011e028c0e28167006e082419081f10105082605182190bd2179c04781c502ce00dc0f88b7a819b0a7434480cd1af618420e2cd69169e0c8410c8bc082cf022c2f4808f01460ba40e28037039a00d42e7826908ea059c6fe838f053a033634586890de235ec06641c599022a1c190821916d1059e01581308147023c168808b006a179c25285e9055217dc2fc8b51165611841908307030236d44fb8b1d155e338413485bf0ef5023e1688035094a17a4196808f068e059c05182a90bee0acc2fc834508c206040c1832b04362abc1158b45040e1d6a051c167006e073404585e7094a17a42e780a3169e07140fa89f4838b00b40988117155905a6028804702b5028e047816903ce028a0b4c08f04320ba470a4167865a00dc2f4816703d62f220b3c32d0bd2) (q (ReplayFast.packedGroup 6 0x7342458afb05d22c3c0f684a11cde00cc63d416783e201840168087001207342fc85f70302065410c8afb0596059c169846108c612142448197165e2ccc0d383c10b85069e560817f0bea0abc1488b35093e38fc2ea8565185625e447184f50889059e0f8802d032a086456081ef039a2c3c0f6816701e317dc2e183af01e10656030802d03e22b040e6816709622c3c1878c7c82cf00b40f88ac100c2021c0e682af05222cd471f86811b82059c11c85db1221059e0e685f70bea126459781670baa2ccc60c829682cf17d44ba897909ee238c59b82410c4d043631281790c4d03c662f843e80c300b40f781f113c5012e2fc85f705a62f4a016c087001207bc0e6802d01e2273c4eb849508d2059c4ed804b000201844df82e913e6176408684c70ac60d4c4f5410d8da236cc0f783470cf2277a025c495039a012c0864167821a0c0c0348cb681e300b40e6819501e2017445083110926059c0d384ce82cf0c4402e8cb681e306540168087001207340788ab715e6016c24a81671c7e35ec367829906462bdc1a28b0109e20c9e57f82ef8ab2126214cc4950e0e069e6f1853509322bfa0b3caf305d22c12078c195039a11a418e80f11b661b4426784cb019a14d4247820909322b1c56283450a7a2af2078c1cd010e06540b3831d08d203c467b86d7019a069a078c1cd010e06540b380f1034f23d45644167863a11a401981cd02ce12440c4ce630995059e244831d08d217e42fb82b507ea0fbc0c0816705a611845f0848d09961b5c67b818882cf0c7423480331572033436b8cf702cd06562f1808683132b2c078c05b09f5028e2fc82b507ea0fbc5828af305a62f82016c0870bc6021c051818905de03c418881cd034e0a64016832708ca119c59f819513790c9e01686fe85df03c41d08c5285330a642328467142e0cdc59f4299839a021c051818901e2069c1888e050199069e02e8219034e00b450282111d622b2423386e70d9e28ac3818acb09562b1c333832d1579069e14c86ff0426119c7588ac881e30c4402e81cd01e2292c2f1802f1b7a0a640caccf709321b5c29a84ce81e30c4402e8219039a069c6ea8311005e065452a833705e229745318465095603c452f41a7834e0cb40ca4299958a119437f41a78622381a0cac02d005e27f20c4c0a303de021c4e781ef0432073418685e305e227cc25589eb0ac6382a051c219091a122c16881ef010e07342fc82b507ea0fbc15781810146273c4ed817f17c212b414889f313d617642b189f7031212643c889e708ca13a427886d10d9616cc17b896e8313086424681ef039a090c2ab86a113ce099427882ef0da9028e0518189162612642ab8b1c8313028c0e680870312122c16885f9056a0fd41f7818117c2065410984990d42155c1328343159e1bb45aa4195958a183400140a3839a021c0c481a7043212b41fa848b03020b441f785f9056a2f84232848d014617640ca84c7158e1b3c27486e30a45028e2328acb00b60c9405141a7839a021c0c48ab9034e0c944e041958bb234dc71f4189843214d424c818915722c4c02d84650a6e2c5425581951631062610c848b05a217e415a83f507de06045f084ad03122d2429b800283130864256818916762b1c232805b032b0c9437c418985ae14dc29d8611164a38fc1968683142a33dc0168167864a26f2043c1ef13a62acc0438ad30432062456b84a7095a2b7457281670432129c56e8195034f1b3c6bd8326832b08642538add064a06520c4c18903e22b720c4c08715a608640f789d31566016c0e68311031232dc0cac9c115c212642ab8aee8313123429a849915c214dc57284ab15d6175c65b8de2810f021c56b81f115ba07bc4e981cd0611021e2fc85f703020b4c0438add08fe2f4a043cab3001207bc4e982e915d6127c16981cd063a021c2568ae5053232340b3c5350a6e12645704087893e07bc4e9805b039a17e42fb818108c2066c0b3804b9c9a1b3a004c1ef039a0abc14781f10012274c5598add14e2016c24a804b15d606240ca8ad3034e11a42fb8c8d099614d42e784991b2a021c570429980b6069e36b8cf709f506560f789d303e22b740c4805b0bf20ad41fa83ef03020b442458be115ae32dc1fa818105a20fbc2fc82b509162f8456b81ef13a607c456e8189092a07342fb85f50dce2b9c0d3819504260a5c57085cf1bc5069e1fa818105a20fbc2fc82b509162f8456b8eb1149e00bc5ea4189863a0c445698ad709620862025c1ef0012274c559805b14e207c456e81cd19d21a0c6bd8cf70d9e012c192818915ce3ac46de8a4e809707c40048add156607345388ce91af61b3c24a81ef13a6084c0258ae1064637920b3c5f70bea11a418e84cb0312173c14b8ae6809707c40048add156607345388ce90cfa36cc0f789d3042608445708a0900960c942328ab314e233a46bd86cf0b5a12541d584c90666021e29b8ae4809700b42328ec2801307c40f781cd0bf217dc0c083ad0b5a059c0048ac100b638fc33e868319ee0d3457d82cb0066024c04681ed062e0b4c590829904ca012c0d38197010e11820d3c49f02fe37ec0d38b3308c612142b28b2f0d9613a41a28b308097012c50880d7068e28e214cce3f0d02370414c434d839a07c45608e3f0d0633dc2d68219010e1a8413280dd8bb61bb2043c1f11582) (ReplayFast.packedGroup 6 0x29641c988b6800b043c0488009000a001c57d89e300ba067c0d181c914b20e4c0ad8ebd15ba2cd40ea86851581068e0cf810f000e2bec00289e3006602440048b33072223d434a869b0d3e28ac6e486490e060cc459a8a7b0d0a2b044de8adc833f043c00385cf00722ccc2f08adc800f001417585f707ea0fe400385cf0bba175c01c89ef169a07643888ac8807312241d04007892600140488009000e275c0ec8ab709820bbc5808aff050a1b3c5158703077e2c143428a72800f001c249800513a60bbc0ec8445156600e457382a70a6a14dc09ac48515c900e600483ef0071001e249810f000a024400483ef03c2075c2f189cf05de001c01cc4890c720d02003c9d707de0fe41d189ef0722392c4d089c70d0a17ba002c10f012200240228005091207241d081a30b9e04d40cf8469000e293c0eb8a4b05de344c1088a5d14be27f414280391cc5067e0048091021e00140e48489074204d424985cf15a60c9c0eb8ab71a262c0414286cf14560efc5398685032e2c12003c0910012043c0228005039212241d08e8704ca04d4349869514561a6c32d843d000e28a209ac5cf15f629641c9815714f60ecc7258437176d04b61d88da1011100160878091000a2bec599829b15ba178423983b3176e056452c4005800a0244249812d077e2a0c0048ae703ae178c564868505de344c59f8135168d04b604886a90dae2b9c0eb85e315920bbc6898b3f050a2d1a002c005033e0a1c0488493077e1aa436b83f905d60fd409683c50bba17dc157828f0b9a12ac17e81d715ca0a141778ae085fb2adc1c88e4a850f00140ab8a6d03ae29c20cfc00503ce02440cf839109322c120cfc005021e0fd417583f9078617741f783a30bde067c4d881d707622b2a002c5dd03ce124c0488005050e0efc35386ad05fa0e4458280d38aca034a17ec0911c95002e1d8800b1d790a1e1fa82eb07f20fbc1d181e7000a0f0c2ee810f012217bc1778d1305fa0c8c35486d7050a0a1a0cfc3f505d60fe41e18aeb033e2b4a17ec10f0bde0fd417583f9078617741f783a305de344c1918135050f2d24580819f87620eb209ac1e7008a024400482a9055e0a1429b810709d21b4436e813502aa0a040cf820509f104d61578293144a08844f440058926024400484b30d0a00141df8d1305fa2a040838a24800b177424980910d461a9c3548db3050e1b5c26284fb00ce14ac1938db1000a04d2295c5dd092614dc72583911a262c0227dc0090d0a13ec29b8d13150104d61d9813489f70bbc53f44f58ea614ac46144c18a9e121225fca2b0bf217dc3a8846109661a3c55b44bd97ba3552257c8bf116e15e444d449f852207544524499956e2b4c03486f8890b17e411184ae888b2b840f089e688730bbc59743c1858e18aa1d6c39113610c8e1fc83ef07460fd417583c3167e2bfc19180028757075471f43a1801217dc2fa81c9154616821b3cb091bda2d42191c3910ba60ec44d842cb8946151a087c0fb00120fbc17783670681024608780910596314c1cb40fb80120fbc19d80fb06710b2e19182cb0012013c0938a96869b0d344ed832116190c8e1658009064613941b382da869b0c3c18389de85b700241f782db113a0cec2a983408647043c0488009060610ec1cb430387de0fe438f42db87de144c2af833e85970b2c087809113c60c3c58742cb821e0244192830d13b509265f389df06222c32087c24900d60fd400f80910bf217dc0c0810f05b62c3c23f82cb08c10b6e124806d012201bc55c806b00120fd415782db02da075c147880e821f0c3408742db81220daa087c24900da01bc02a810f158229ec25081b30d020a1c0ac8e1914b1043e124806b01220fd423f810e8597128c1af42498012011404f81010012011404f809107de0fe406e889d0876314c124871b09ca0a5c586830d16410a5e18f8307161d037606e831306022c3206ecaf3060e2bda048c00907de037414b88790122040c07ac0f5067d0a66004887903c62bec08181ed80120fbc37a84cd067d037619281e303da2bec1fa82d303020fbc2fc82b509162f8459a81a71582002421d826501ba2b7214bc1ed03c600244f189d7113a10ec62982970982119423384bd097e279c4f785130b2e233a14bc18103da275c24581a7139e0fd416983ef0bf20ad45f089f3001210ec13281e313c60c7c4ef82970dc237044e985d903ae0a7214bc219095a27ac004889d040a078c4f1832b13ce158c71241ed8632078c004831b13c621e408183131641078e0c0847f009506be1a28b468167159405941a78bf217dc169894c832f0ec4518400983c600220cac5f709660a342e641678bee273204ac31f13bd021e2ee863680c31774581402d868a2c02004c009010e00b403081f11582059c2e78195166a06bc0298095034e065c52c409587de090c10982410422314c19f85ef0be210cc04a41af832a2bec01981cd166a38fc3418cf700b60c6c04941a79d6217ba0cbc6cd0dda2ccc1328dfa832b0fd40ca818107de17e415a819715f60b445f08b0f061e065c57d821909562cc41fa819503020fbc2fc82b505a22f8458781cd035d065e0f782d7006607b40d389bd0c8636cc14b8b2f08de065a14bc2131d620b6c52c41a783de0b5c0d381ed85d207b20d3cb3308e6065e019805b039a37ba0cac05b03de))) (q (q (ReplayFast.packedGroup 6 0x115422681e506260c6418081e31a95079616982d1012e115422681e51a6631bc18683b31a7a138c2f5803707520f243d787b283cb115422682d305a20c1c18f8d3503c7329c2704193814e045416982d1032607260e48b9b060e2e720e4c31306022e920c9c0a7022a02b618d8192814f029c05681c90f6102b6053836105a2078c36186690cda192c50680ad09e6380c3ca81710e6d078e20488ca814f04541ed840506e6029a0e4c2d105aa36e452d81c5882215f20cbc1c5086610bc0cb41c585a234fc57b8af50345029e39380a70f05068e21684311b19045616981c90f4a078c391811506c20da43d481a31c8a14b43b7411583921e9420482d3022a10a40e2841708321e8439a87a3028232b20f1c16f0e69045608a86c283930b4416a840d034610cc0e487a10746296c6dc41c9881a068c0658196838b0e3c2008115149a1b0c21484171d6e050439a41a385a2142419d84f3015a15ea065c3910726032a0cbc2d1160e2c242158d8c822b19b433482d11b02360c2b78115072a0ea43d0419385a60b44190830f1a65028e6db83151c41028623a803f032603da048c05900623b2a030c4f7080217fa02bc5df026100f601f82de805f103c0f2400989621b1a002c0570012001421d848b0bee17d40cb81c906de00bc2e785a1065a068c0f382db014500be030803d005e0dbc0cb8009000a10ec0488c530b2e22f40d18c3880c30024002843b00a602441f782af07f2040c0e2809f18a61c6c036828f12cd00f61b78009000a10ec029809107ea0fbc1fc803d0206028404f8c530e3601b465681a3134a2c741d98a88807b00146298009000a10ec0cb8597005e0dbc00282190012024445e81a3166e12a45f5402f8012001410c809100c2274c0178add03c61294254803d15d60914629838f1d7901860048005043212340298091020621e404f8c5315ae01b41c78e4b14e100be00480050876065c24580910302274c0178ad7034e2acc62981d90b2e22f2017c009032e07240028a4f13a600bc24582d1012217e42fb805d00c22bac38186ab0d52192436b880701260cac559844517fe0a1457240618012065c0e48005149e08642598ab3100e076403041e795de178c59b41a38bea15843124197800a065c629419f877e29c20cbc009000a10ec15482af1d5504061fa83f9078627cc4ed83b112c503ee2b28e1b183a15fa051c30309c9028600282d705310186050864080af07b4002c00506c203ea01cc22112a5001600280fb014600e402b8b0f00c2278a02bc00908fe078c4ed82cb0206040458a4039814603ec0028039161e00140488009022e00f656b82af094a12a424f8ab88073028c0f18afb00722b740ea8ac103c606040d3848916662b7404888f50722178434d8dc907c60ebc6eb40398146078c57d80fb007200cc23781e30122002456e80571582016c4de8bef0c862ccc6d9848903920b7401e86391785015e0f18091001206044fc81a70442122451c8b3300ae2fba051c0050146065c57983331601065e05180fb032e067c01c80050122276c58a84c11572082456b81a30bc61bac139824f14e9068e0eb81a2833f01841de4197814603ec0028197033e2c520d1c4c11571067e01980050122130455c82090e0a2b5a0cbc2d3014603ec01c8465012217e42fb83ef07f206041a28ae5033e118424483a303c2024457280330bc606042fb85f905a611940cf846109122d1c1f38427072200242fa81970a6a2d2c04388c5092a13dc563862b111208bc4fc419f896a12c456385cb1691065e04880090bf217dc0c08197091207242308a5f091a326a0cbcae5168e23d42f18e2c821f17742f18ae6814703ec0cb810f091e00e429b819f034636cc0f3803908ca00140488181041a078426486cf1af60a1c5818489034e028c1d58ab6850f02440198542841b00245698ae70d26072452741e781f600e429b848f021e067c0d18db309d2024400481e711ea2b4a0f3c56f08ca12e42fa81e10bbe079c46888d30ac217ca0f3c56f07f20fbc1d18db306ce15843ab84f48347123c29b84e90dca148a0cfc03908ca02444e9819f0da2178c262419f93ae00e42328091001236cc16e89bb0c72122410689ee832f043c01c800515e6276c019848f0a6e024456b81e105f63232087c03908ca0014048800900c22bcc56b85e3050a1b446d9869314a607241068b168203011428f800907ea39dc1af406180120182033c15914a500e6002803905de2c4a01cc1e308720d1400482ef15fe2cec247806113ce00cc0338aff012200240438b3f039200e452e85cf04e5021e6d88d9d010d019e1778009088a01860808878800b001407d40078a6608941ac4005812200240028007092601840e480390b9e019c31b82730d9e28ac1df8a43021e298c342868f1495043e249819680cf018400481c9000e124c0488a51021e29cc0338e58821f0184244800903920604048800514a2055c4eb805d1b7a190451584bf0e062c12030c00709260014048800907de17d41fc83a303ce043c0308b0309961b546e084af04ca0a74569410f800e001418484930122043c1c8839315ce27bc53085e302aa18dc24e8a82821f0fe41f783a3000a024400488b6800f0014087809100120fbc1fc8afb000e0e8c5998391116d001e0878afb000a024400481c91546) (ReplayFast.packedGroup 6 0x1ec59b84a908c207ac031407b85d601bc0028aaf005627dc2fb83f5055e0fe403d829306da173c388407b800a2abc01589f700de0a341a1836c80df2bbc0028aaf005627dc0ed82af159e0a4414782e900dd01565778005155e00ac4fb81db055e01540468acf051e01ec037cb1d153601bc341408d80aa2bbc0028aaf005627dc0ed85f90bee06dc03e81c1037a2c743c08063166e0c44449406395de0014557802b13ee076c15482af08f611f447e8b51060a09a444d405595de0014557802b13ee076c2fc85f707ea0fe402a807d00f22c74544806316aa0f341db88a712c606ec18283110f0211f459b406380fa2c744fb8005155e17e42fb84b30f02171406085cf06da2cda02ac01700aa007457785f9056a0fd41f78acf00c62d540468b1d02ce2f8401a85f3090e2cdc0d58b08811b2b3c5778005155e00ac4fb81db011a1a0c54d408d95de0014557802b13ee01be67b81be80c72b3c02a8aef000a2abc01589f703b639c434186a900c601ec0378b1c80c72bbc0028aaf005627dc0ed8031159e015473886830d5233dc046806f00c62c72037c70313ed018e15983f500ee29040b680db16560d14115882e80bf17dc5fb402b95de0014557805f012e018c0378acf005607d459b84950bc60c3418c8b1d16120d141958b4b168a064c278402b80de2b3c031802b00aa01c40368b1d1512128454d86830d520ecc17a402b80c6017c0818aef000a2abc15485f5055e00ac04f406f80c6017c0818aef000a2abc15485f5055e01bc0f48c77005739a401580431612299c13e84770cf6099c33b88a31bba032c170406380be040c577800500c62aba04bc05f02062bbc0028aaf012e018e0e68c73039e2b3c10a806f01fa39a4031409780be040c5778005155e0aa41578097159e07a463b804314ce09f432c409780be06a404b8b3703ea157c084808b16a9025e0e28aee80bf2bbc002809701ba31cc59b805f16aa1244097405f802e2cac2fc85f7038a2b3c0c182151a2612cc2308a1f00be2d2c241848f0a76258458441c5800a2abc23584950bc6132c0c9c6d10d9e37646bd865d1c1e299c0aa8a88825f0014557846b0bc6132c3688dd90cba056453340dd802e025c5778005155e17e42fb82a907de17d415783f903ea037456781cf0e9e04245aa84a508c211ec47e847d16a20e8c25740f1894a03c2084c2af0b5a03d614888a481bb085407e805e812f2cac04b83131611025e595809703ea0fbc0238307163a302404c80f4812f0c7c59b406387de0d0202fc3ef067d009615582a504f9007e27284a50182138200bc19302ea007c012815d002e1cac2fa84150a19009638a801f82e204bc117809701ba007c20d81c500be116422a844d05a61174012877506d2100c00b87790852185c49e86c3195e1dc4334819702321d9a00fc73d03c607242e781c5012e037422c8455089a007c22e81e509be071c0b88025058e100c3a381090836017c16982c905a20da426184291ada35046ab8c1f19f61b1424d806302fe18f40d985af0a4214fc2e441e5848204ba0f1c22f025d07260b881c908aa116422e844d00be04bc11780250b9e0b4c74a85c28393173c0e2812f08aa1134120822f09be1d1c3ba84c3058e35ba0e2c247025d058e58581d103be33ea084c16302121cea097c09701ba04bc1b0817502e21c54201841b08521b0c3348e910e5906960f081dd16f5042630d8108825f05d402f82d105a604bc72340ad800a2a541c88aa880bf017c0d280ad0a9604220d2c0170f3e05c40b140b7816e370a0d1ce611c11065e1608d5880bf017c00b87ad082a17d40cb805f069236340ae8734832f116422a81a3032e14ca0d1c05f0e69065e169842501a20d62084c10907a6243a0c9c05f0f25058e00b8740822f0b0c2888608822b0b0c62c410986fa02b620a80ac81d31644160828081bb017c3d240ad85a23692053c1f30349025e02f81790f25017e04b80a7022e017c16882d502b236e2053c2d305aa25440ab805f85a20b4c06e80e9014e115422680ad09ba017c01b8e8d0212064a056c2d105a6037405680e90ab6017a074c30f064a0c6c69a40dd815a037408a855b01d1045616882d300bd03a616982d101d20c041868b9e81bb0b4c168816308aa03741808319022a2e9a0b1c0a702c6064e0e2811682c7113422a82d301ba0c0418c8ba709ba2ea416882d502c60e8c1f580370785058e226845505a603741808319174e13741c8862f0f1d045e3d787b307a21ec208ace8d00bd042616982d518150376226845505a20b4c5cd830d173e138405681eb022e2dfc08482d1171a113422a82d317360c345cf84e1039a13742e7805f1d1a058c10040a785a20b4c1cb80ad01ba0c0418789d5014d03a65cd8319174d037605682d105a60e5c06e89d9014d037605682d105a60e5c76d80a785aa03a200bc115002e025e05382d305a2037404b87e508660c0458d40dd814e0b4c16880dd08660c0458e409785a60b4416a81a3012e03a6217842b07f9029e16982d105aa065c1b08097086210b406e87e507f9005e16882d3014e005c074811503260c4c056831f03ea34d20c9c0ad05a60b44699831903ea352a074c115015a0b441838301061a07d469e40ad815a0b4c16881c8802f029c16982d1022a064c00b801f012e027c0ab815901d2)) (q (ReplayFast.packedGroup 6 0x59c746827d094a129c7508291072e040202cc017000a272c4e985f90bee0aa4157856f0bc209a413f805b13e617a4252805912821e1c230847d072d016e00b85ad05221dec046892a8097001c015809903d607340028093009603d402d8aa88097001415982af06420c6c1878083152a2a641a3834508fa0164025822b05221da202dc005151a016c1fa83ef07f22fbc54a847d018232e417880f115550306157805900960a443c54093800e00ac04c81eb039a00c406080f5021a01640d4809315d6064c56540938062043402c81a9094e001415782a904fe024c2ed80dd04d21bb20d4cae715922d344de8bf30755016615782e9051e016206ecac904d202fc3bf8ab708fa012a049c0310aba2b9c559805b01ba190c04940dd802e11d42fc85f70bea36cc6ec8db10d1a2b4c102847d01ba118457087a709ee1eaa086c031021a2b5c55982451ba90436018810d162e2ae40c9ce6b0ce626f2086c03100ba06fc32186411bb228ac7358e1b15922d34078c5e901e103d6003802b0aba17d42f5810c818300ac2fa81bb000e00ac2ae85f5021a15742538e8d013207ac2fc85f707ea0fbc1fc85e909b6012c3c08015180e0ebc1e380c11bfa054c1d340c183260c6c5818b050ff22ada04cc55d09ca007c2f580f506c206a419084e50b9e0fbc04c83f907ea0f0c00282af055209fc06081db113622e41348b4d07622c5a060c3f907ea0f0c0608aeb15ae017475e40c1800a0abc154827f071e030457383950722293c569805110e903062fa81db095e14045a680c1162d06a600282af055209fc27285cf07ea0fbc2fa83f915522aac19081a9078632e402e83b11d7a24ec2bc89a683530d841f780998452026419c40f5800a17d407a80cb010503d62ae801f035211f411484e1095206f407a81db03a22aca0dec5f50377032c1a640f5855e12a407a41a9835217d40ed81b781962b620d4c55d09ca17ac00282af055209fc2fa81a901962c9c4808af683530fe41f783a30bea2b9c257819395a60c6c4e941678bd61622098c00502622a44554826b148d04c65f2826904da293a06ec47901b904be433883f0213101442e40dd8aa21472046c4d50d69017e0028aab04ce298a02cc5e900bd001e00b800515422b7401585f9056617dc15780dd13c6076c018805903ee2b0402d8007011a042459a82911ce21d2c33e8dd91cd62ccc0978461095a0c845908891068e08aa097c5f5115e0014550803108c6121c240868d15f62cbc18b84f7164215844554109800a2a840188add03b617dc15782e909620a3c2e285cf0bca04c459940078056037402c800503ee2b7455089e303b60abc0848b35000e0ba407bc28f1149001e56e802b01ba01640028aa113c6076c0fb8109166a17d406585f907ea24cc2a684ab000d016600b80051542278c0188add03b617e42fb818301ee29ec02c812f0122190c3208db31bb228ac7358b3302ce069c2308b0f091a30420b3c0051542121c3f08afa825f278c06d8321164103de0c180051542278c0188add03b605f415482af01ee0ba40d38b3508c6176c097831b06422bec59084870906130413f8b330bde2cbc59882691cd615943c4849709d23b1a097cb3515ba176c0028aa105520abc0978afb090e09fc59985ef04d22502097c0051542076c736815314b103de0028aa113c600c456e81db0bea2c3c02e808d0126190c3208db31bb228ac7358b3301ee2bec23b8e3b03220e3c13285a50bca386c59a40f7802e060c0028aa115ba17e42fb82a90bea0abc750848704fa296423085a30b52099c25985cf071e04b459a408d8bea032c04640dd800a2a8456e802b05520abc06d8b21058e05640ab827d14b2099c07b80dd007307a4689803881ef29ec1fa83f9052e2c3c1e283b312750376157828f1249036e2fa80cb8ac210cc1e040c180ba0c3c70840a18a421b2a04bc00508d6119c5544095864a0252046c2491642278c1858b0e807300e44fc407b863e2af2037c03f15c5018e2b284750ba603dc4a486f709ae18ec4a384f70d31015e24381a680ab173c2d2402b800a2abc577802b13ee076c02a805700c601bc59b846b00f6023458e82e915120c9402c8091036233dc56786d7189e132c247822316950236002836d155d01ee03785f100de2cdc02b8063005627dc0028aaf00f60db458e808d0306069c5ef86630902088c11c8325168a2d2c29b89a8811b018c5778005155e27dc0ed81f7115901ee0378b3700ae018c5778005155e00ac4fb82a9055e2d4413f8269064a2502037c05700c62bbc0028aaf005627dc0ed82a9055e01bc5aa807b16a209fc2f682690aca25043c386ed01420c3c5678b09163a11f40d3407b802e01bc5aa802b13ee2bbc0028aaf03b600c42fc85f708f601ec230804b09522c747628ace80f701bc5aa802b13ee2bbc02b8063000a2abc0c18acf0dda1e2c133831b14ce3a84584406f802e015c5778005155e17e42fb82a9055e129402f80350bce00dc2308b5104fe09a43bf406395de173c0f3805f0bb62d5202bc07b03ce00ac4fb807b166e01bc0c18063163a069c0028aaf15de00c40ed805716a2121c584831d1bae051c54480910c6a191203dc06f0306018c58e81a715de0014557802b13ee076c018847b08fa2d445848e6b0cee377447a4063802e01bc0c185f90bee) (ReplayFast.packedGroup 6 0x1c235801f007e00b401c805b0262124c63386cf0dae28ac67b83bf0076054c538403b84d206fc541815513dd00e600282af055209fc003846b003e00fc016889b128200e40c688d71bb2090c368848518ce0a1458a4039805a17d44a1802b09ee24fc310892c806700b400f8007005600cc01c846b007e00ec5698af303ba124c63386d10d9e1b5c6ec8a2b19ee19741df81bf14a229cc0aa89d6807700fc23585f500762b5c249804b03be274c6898ae500aa131429d81b680ab124c36886cf1b6628ac34983bf149e0554538404b892611ac1848c6704e6274c3678a4f02aa28ac0cf403f8bee0fd41fc85cf0e220ca201dc46b0bee0fd41fc85e303ba02fc01d803f06122c5c399804a807f11ac4ed8c670e661b4201dc1dd007600fa025c6d11da22c642f28710807f39b4033403b83ba39b42f1846b18ce1b446d98159042a0b744fe4039800a0fd41f783f915222a5465c85e30926036c041803b0072272a01dc1e1061100e62348005042a344c5008aa70a76028a019c02d003e001c015800500722a540028a910bc6060c0d384630096272c0f080330076398c267403b800a14d42428aa7091e14dc0438aa509022aa201cc01f0306069c0168007005617d40258039007614d4242803f160214ec0658af6807f07742f1803f017e118c02a8481168e123c0c4405587de01541a3833880ab0fd42fa80cb06b900ee0c181a7009600e40ee85e308c6133c36886d71b66376467b865d007600fc519403b93ae2944048815314e500e62318ad313a600fc0ef803900aa153401d4055807e00e4231848500772b942478e66807314d42428ae5091e14dc0438ae109022b9a016c01f000e00ac01682d9064a0c6402589d6805b00ac003801f007600b42b7810f000a0c94186831f00722a644ed8b0d03ba0cac58984c1162a123c27886d11bb2063c10a8a0a80730c9402a80570072025202bc345009627aa02ac183034e120c19280550096279a02ac48f064a00ec016856f021e001402580951396077427886d11bb2063c19689ba80770dac0258062805b060c016836b15ce0c640d3848715a500b60c1830d063e0c64016803b00aa015c0d381f905b1015e243848115fd015659382a1160500b618c831f061a060c02a81a7005a121c0d78b26805b00b41a74055802e17e42fb82d9162e2c542438bfe8077178c1868005091e00ec16c8b1715323a840ee8a5309e2378432e403b864a00ec025c5f5019600e201dc18313de0c3418c89db00ae275a00fc0070972001415982a9055e012c00f81f7007602540318055064a272c4f7831913ae3a84195832d04fa270c4f389bb0436099c103888480c70c944e94055800a0abc154856f04fe12e40fb804b064a272c134830d011a276c174828f113100ee01582c7000e12e4002801f03ee012c458401f80560fbc00f85570ac200ec121824d00aa0cfc02cc04118a90156015801f07ea22ca01dc01f00561584003804b000a0aa41fa82af00760d3c16380ff008e39dc0ab8159051e05b413e817b0c3e015409888988077001c02581570075012e002805900962a4202cc00503ba075c546403b855e03da00fc0070056007c0ab803a80ab17dc1f785f507f2168c2d28487074900ee01d804b00aa2acc2f18e0102b2292a02ac2af0076012c00285f7055217d424a805914e2056413e8a4f00aa121c2d185e50db22baa02aca4f000a0abc154827d07de17d41fc8ad3074a0154139405980b2018c0ac8a4280c7178c70040598bc60a7c707403b800a0aa41578a91151a178c0eb803b04fa3a840aa8a9514d611a418c8828807700145468a910076055c535403b892a075c00285f70bea01940d58a951d42121c52385a318ea17941da8aaa803f001c00283f507de0fe404b801f15222a342f181d7092a00ec098815514d6019470781ab036235ec54a831f061a1b3c0418cb9098e0d141958aa70a6e2a9201dc00515222a340eb85e300763834535403b800a2a442f18aa9055e0aa413f84b907ea0fbc1fc8155074e291c1ca893912920c342f782e91971007e0ab80070056007c02c804b012e043c0318ae7156603343688dd9007605645274063802e043c06d83f500b2012c04b8005055e0aa413f84b90bf20ad41f785f5058e189c31585ef084e1d641d7806315922af413480bf0efe24fc55b8be10a7a120c5624063819a0f9436a40598bea032c03d8159063e2c9c56c8a7716e6295200fc2af051e001c0258097097200ac2fb83f507de17d41fc83c5058e189c2e785ef0b9a111c00f805905b1007e10484cb0d9e35ec5158063003e2b5c7078a7480c7007c55c404b83ba074c559401f877e1a3c53640078056001c2ae801f03ea13942f5804b02b204c202dcb1704d22b5a025c0070056157400f81f509ca17ac1f783f9009611f402cc047197a37f2025c2af000e00ac2ae801f03ea13942f485eb00960a4400282a904fe0fbc1fc83a312520abc1488005055209fc056805907222b9c02d8ac880b30abc1488ad300b62ada025c1f507de12a410a80fd1681007e003802b0aba001415483ef0bea0abc1fc804b13a6272c02c84e5003e17ac4f9827f13de09a404684a901fa13844f3847d0746275c1c880631295023600289cb13a60abc4e7829100b7073c44c40598aba00142fb82a90bea0abc0f5805913de)))) (q (q (q (ReplayFast.packedGroup 6 0x33c11781a90e7d0056078871301e20264213817b013203dc087800d019e116c2278183002a00740c08023058e08bc066851d0176031c04f80e681ef1ce4078c13701e205c43cd40f181320da4087817102ba003404c8401084e060c315874d083610a436180f71b2604d40788ace81ef095c0068099084e18ac0c082bf01ee1df2087c0cf045a08d43af80fb8836023a04cc00d01320b1c07d862a813303ec04c40f1839e2bba067c0cf0ed103361638aed0199033e06781310306061c54740cf834e0b1c162824101e2060c0ab818102a6043c0008d930dfa033c3a4413182e6116c22b8131034e091c3b641a7834e1c4c0d782c5058e003400a80230362364c05d82ff143906c63ad877708b6113c0c18acf026a2bbc0e78745049614743698772835f1cc40d3c1a703530574006801500461ca43ce8765058e0b146c980bb0162287a0d3c137002a008c05d844f02e2094c3af84bb09e60dc46c38dfd067904de0b8871c819b0b1c16280cc811f0da404740c78e86031c27b8bd6801b003409b871d046a1c6209bc00d0e2e069c38e85f5058e04da0d3c00d058a1c720cfc8e110cd06565ef88c083270a2415b403188ea00c40df826903b62aea0c8c06b01d607d4734418f870637aa01bc5ed006e17ca0c6c4a308fe07c4634418982ba36120b3c5410ad502b621180ac800f11fc003414b8a0e274209ac005155d005e03380168203088470f404b8566012a06cc36506d222ea06bcc7f06b1003609a80d50bea00341618d931dda0b1c1e9400d81aa005401180bb026a00345c187970ebe1e6c04ec369004f106c74e400d8bea0af41638d930152003411a80c71439003608082c70bea0af46c9800d02b2055c04e80f1004e02c43ae40cf94ca2ab41338aec804f060450380cf0e5d003606a89b904a2040471482bd04ee13cc05484150c16003406c889f0656115c2278015004e060426e85cf127a16442f3812b0296035c5138a2f144228b418d8e6c8297060c0c08a071406286406786ec826f02a46c9409d830e060404e4135823605cc30e8730826314cc714876a820305742fa8100821f061c0c082bf04f9043600081ca821713dc1b181a082030af46c940fd98760e4461a40db883e036a07dc17901f503de336866901ed03ee0b9873081ef164c20340f58c3e1d8a078c183030e0a3a06ec41f07ed036e30f83f6819f27ec13389fe819b2bbc6c940c781621d0a062c59d1d01030623680fa817f0dcc19f40ad8712052c1e340a7882a16642fa815d084a37ac1c1835d06b2029c04a83990c1d029e1ae8359012a35da051c6690cda360c6c585fc8133037c3924097894632aa01ec477072600f204ac4ed095a00a200bc01703f9024e00b859a8123005c3ff408d802e1602043c017026d020e00b8dcc80f7005c5374067802e1492031c01719e9017e00b80ce80b7005c0634057802e031202ac01713e1012e00b82b0807f005c2b8403b802e149a01cc0171b7500ce00b84fc805b005c27f402b802e07ea014c01708c1008600b8028803f15546ff4007808a029a000c0070bf2007c0c1803300020ca40878009007d000600081cd0066007c00384b90056008401685ef102607341fa8039029213041ac4039839a0fd41af8221182d00b600b81cd030600142fc82b30bee0aa41fa8487034e2ffc1af835706560cb410d856117d9008601980050bee0aa42fa82af0042121c750827d0b45008600b8033005a001415782a904fe25040988051003e060c010803900f2042a01cc02d055e00e41498966807300b41fa8001039a007c2fb83f90e2227e439088648043005c019802d000a0abc154827f128204c4028801f030600840a98cf510c90006019801f030600040d38487005a001c0878005055e0aa413f84b9007217bc4a0813107f2375c1fa8153078d00e60038033003e060c00081a7090e043c00282af055209fc6eb802d05d200e44a085bf0cc61c8441f403985d2375c0c181a7090e120c01c803b0dae33dc0258a8304d229c2025c13100960154134815913dd0156098815913a5012e01884408077060c0d384630996133c2478535007609a409a403b8a6a12145a34039800a0ebc2fa8aa5155200e41f186af0dae0a142678aa70a6a121201cc579135a16fc4b44001802e00cc016801f0306001c25c80050bf217dc1fa83ef07f200fc0008cb9092600e401d8265009612cc23086c708c604c463386cf14560efc76a8a6b02aa272a025c3f9000a0fd41f78cb9007217dc2fa83c3134a17bc24385a9071e384c1f1403b803e00041fc800507ea0fbc65c8039000e00fc019802d09720aa4157803b0b5a0f0c4d2893b158617ba01dc017003e00041fc800507ea0fbc65c8039000e00fc01681830bf217dc55584b308c2118c1764039800a0ebc1d883b3155606545354001802e007c019802d030600142fc85f705520abc00084871d42118413e8039113606e44934039802e001c235801f007e00b42fb85f9030600cc000848708c23a84259803900760ec4176403b95ae099c529403980be2baa000c017000e007c01f8033005a060c25c85f90bee00042418461096617bc45e81b912cd000600282af055209fc003846b003e00fc01684b900722b845898b3f0926319c13486d10d9e25046ec8a2b0bde06441df800114fe0bcc1d781948073) (ReplayFast.packedGroup 6 0x13402d805e812b15bc69240898a2e183a034c41100d101be17c895080db37ac1c2803a80d339e41c0816102be01740a282f9195901760148ed30029014e1bc840d0a1e18645c188d90c0e01346a7404f884632b201ec2b9180100e612c816b005a3a12019c03902d900c66918bb503aa33ea005c36f17e1001e03b8c068007000c03682cd0bd6039c25284a90946129c223848d0b9e002c003803119b234b40348e1b0d4636cc0198c9f007a028407b8d0a806701a475e838f0726314c6854031801617ac07384d509a2129425484a3006234140e781d5199603ac5df403181ce17ac001800b000e01b425284a9094e12341d8803300620a0c64981db04ce2e1c3cc893a80630ec400384d50952123404a80c319ca10ec018889c80670ec40348105087d001e2548c471876073c0ea8c2d000e2d82018c20f1a49002e001806d0bd6039c26a84a50952128c2538447091a173c018800b01ee00cc6198c4916b601a40e88c2508761bd4629826518860e3c0604033806630f40ea8b62806700cc5ac805d03b6308c6698088806701a4053400b8062000c03682cd0bd6039c25284a9094612342e78033001605fc034804f1892311461f85651c3611cc07c404f839e013c1c88c27000f02ac003404f839e01a425280b3000e022461740338066002e07e8c3d001630d2019c06900660e440278c4916b6386c6f988f4809f01a40ea808916c500ce5ae81d5187d00c6001806d0bd6039c2e783950066014c0e781d5006201bc02740b3850602ae42f820f1a4a0252037c0030bd6135425184a7088e03dc25280f116f1014e036803300d2173c1ca84a500de3af402940918ca618aa029c5cf088e129c25184a509aa17ac0368003091a392c07b80e718d634a40818b970ce2014c21d889d0dea314c5e5820f0f1a10447478d25067e0e141c08c0d007e03ba037c069072a3af425e8d0c80670e5403684a50952173c0198cdb00de002c667406f8952129466d83b1072a1adc25184a919ae123476a810716fa06445fd4033872a000c13585eb09aa00cc027c3a9058e25ea019c04f113a314c1028032809f0a0c163892c806700cc1418671019500ce483892d045e235a018c39504d604b2005c4730015000e03682cd0bd6039c25284a90946111c24685cf02b2000c0278033006201bc66c8b7d01fe321a037c0b316d62e1c13483b10aca11d403785b516fe1bec02886f101da15fa019c0330129013e66b8d031a0202ac5c2805d01120e3c1c88c5319c5000e0ac806d0bd6039c24685cf01a6073c0ea8003012a00cc03480a716ed00ce16384d509a211442238453009e284c137809100660952001c0e701a607540e78159058e000426a84d1094a128c2238b7917761c040278a130122000c13782550a7206246d38bb081a7056403680010bd6039c26a84a50946111c24685cf01a6013c509826f04ea082c0878ae9056d043e0368069091a386c082c6ab185606ca069c069059a040c70d86a30d4e1ab405080d3193d040e5cb81d1194102860bf81d117262e542b28475014103fe2b2870302fa11d407cc0a10d4503b61c783911bfa2dfa059c05d03b63af4649838f072232240288dfc80632e2464a8cdb00623412055ccd7170a076c648404f809e2a5a036c06d02a603b2036c06d0bd6039c26a84a50952129c2e780ab19a22e046758ced186e076c0598c8b19be03c63388c530197227437a86530822032c19f40ab894e039c03684a301e20b1c2f584d509a202ac07c8b8f03a2326433880ff113a1bd432985fb0c5503fe68b8c41072a0ea44bd40f98bd6129425484a3094e173c0e781d517522eac5af8b71016602545cd86470272014c01f822a81e301b40ad409189aa134425184a7046202aa036c5eb01ce135426884a50952128c25384470b9e01b40ac80f1000e024407bc191008e37f4208894f074d03c614180eb90be082c07880eb109503c611580ff1d69024604881cf196632c461480b31949024668b8d19188232640488d0880db173c25384a30952129426a85eb19a233ac67680ed02aa01b461b80b319be0644734810306b503b625284a9052a0252055c0ab1d720d6a073c4d5116213543e540c7883e0dbc1ab4095812a2552053c3b10266386a04ac1711091024e1b48e9c812309b46a1400d801a029a046c00d012900260068008802f003400b4087801a024a041c00d012101ee006808c80cf00340434063801a020a02fc00d00f5016e006806680af0034031403f801a017a01dc00d00b500e600680568067003401f402d801a00ea014c00d0071008e006803280430034016401d801a00a200ac021001b0034011845b002a08dc076810508ae0074299852e817f38240d18d65063a2eca011c0230e8a008c006823b0e99008e00680ff002a031c0068023058e039c0bb862b0bea364c3028603017d039e0c181810df9031e0c08183018e033e0738cdd194607445cc40cd9c4e065a063c0ff001902ee0e78cfa8133348c66e81d31945005600a802381f2003200ac0bb018e026400683770306060407f8023002a02fc2a48e26817700341bb80990175031e006824d047e1d1205dc54d1c4e155c07c80be813303b40064023830606042ab8555002b058c5858c9703b2330a006c0cf001a08f429687310306061468f400d801a00543ce8015001a)) (q (ReplayFast.packedGroup 6 0x16e48e842700b60552096c40106d2068421484f30d86283c54941138042044c1ae411f879e0f544bd411780da295a042c37100420212089c42502ba1ae4000806c80b70b0408940218a5200ac02d802105c635da08ac8fb07b623da089c59d0776367c316410787ae0f543fd410587ae004207bc4191d39032e20a819680bb104402e4075998a032a009c013001e054200bc0f7002e01d207bc313063e0c845cf40eb975e0c345d240bb84be047c08940b384b223f426f8c4d094a37e2056c16f02ea2152043c515010d02660ff806680f70474091801480eb34f418d8bae80d307fc600403b85560a94140403584ea04b2011c613004500ae2fb818e802303dc004c009045e10840598009002201ec0158d1313f20d7a015c0090166004403d8421000201a40b88247006a139401d880d0132084c05d4011801200ec0008171048e00d405982bb015a00440758d7100ea197c4fc8c17005502b60b8824701d62c440a389f9048e0aec05640eb89ca03aa039c073079100ae01583c8820706945da40f989b20072062c57710e102b621083c9078a040c14584b307f6344203dc17117e901ce1c385c48087011c02183a4806f10840344035801208bc01b838100120904123807b007602b42dd803509c100de062807b0012091c120803b006e11ec2f3880d09c202b417b84a309520fb44a7807317ea033c1098ab480f700ec2f885bb0be6108407c807b0bf201a207cc009048200ec2f885bf162216ec62e80c5026204145fa80bb0132203205dc20b042221e462980451526374c07c4099813202ec0eb81dd192d041612080eb901a00c601880eb1732076466e40bb8176330a062c171001102ce1208008815b17b42f8847b015901ce628807305f20f22056c4210be20f0c17b84e080770b1c004402b829a00ac0c94017864a0c645ce40098076005c213800880771954213817b002e15b435881410076041c0568950814f104c062404f8dd2365201dc2f9020a00ea004c411070205ec0ae84231d660e0409381410b5636e43c68009009d02461ed8862810f10540434017884e005c0bd408586e20d5a00bc091002d01963f983e10fd5005e11380170a16005c03280b30b4a0dc421386290276058c1b28d68802f1084053842702f6019409a80170466058c1ed8914802f08cc2108115010a045c1f68583002e016c2dd84d105ee12dc1e680790486053c0e14135884e05ec032814b05f204d42df8233121104d62898141124604d401d80b90795058e4bd892d080a26120a5c3710a9a13ba087c421014f0004034406580ca109c0bd80918002029a032c0650a16109c0bd809107a601940878a7d07b61f72048c427012205ea087c7f70fbe10143fe40918282109c048406580ca1952082c2f703020e72032c163084e01940bd8421078a0e2471a8107015b015c1f6813101720e745498e3302fd0196213817b084e05b40b1817d00020be4083842114fa00ec056810f0b7e16dc6278105065e0cd41ce83530296007401a891306ca320467c8d211a7e359403281aa820b041c17c803b015a16dc0988105067a0d1c1ce41059a9e37f401a85f2807700ec082417d820e05f42db8181073a05ea0c0c13101720d1c1a9833d02ff052c173801c82fb02e42108135078e05f41c382e70262007419f8345029505b62138163012218b2087c15f1b89024604883c9020e108404883c7070e04c41fd813512460be4000816d020a00fc1a3810f18a20cfa0b6c16d02f502462f2809082fb04d41e38341070e04c20b6c0b908420574315851b0ca636a465f8e1482c7109c51b4089858616340444105820a02d400a40fb81f621ba0aac3dd122904ee09d8935133a15e44c5413b931a24dc2b9892e81f303e44a841378f720f6c3dd413587da3a0a099c7bb07ba1f0a098c5190a0e0072082c105002903ae0758030825b00145b3410f80760e241a88950820f0bdc2dd83c8820b00ac6e94103929e254207fc1471d0903e60a280f881fb21441ee885881f715e42b9884281f304ec00a40f7812a0f4c04740f182e2020a04ac2c70107025404140ab858606b200dc01b1c5d020e4c780f1011e02ac20d808307a6184c43d40f1931e26440558369011e02ac20d84031d3a10a447486c3058619a41e9851b0ca618b41a58591130e046449840ef820208aa076c5170a0a0072047c08f01da05c443b40ed932a023e047817901d9022e2438cf0806f17b401b808b0be503b6047809582e6214a047c0ed012a08f4055808f136608bc6e8408f815608bc0b8841b011d025607680ef01e2263c0558991012a03ec4744095931e02ac4c883691326100404a89310e161c3434888ca812b180420082bf024e106c21486c30cda360404a895881df03b407780f1951605ea077c98f015626441b484010c56106c21486c30cda36042b7803712f9032e1b889e517f9020e47480cb1d3900e615f815d04b204fc5f18a79010600e2076c91702e220d2075c1e114d1039e2fd8cfd1b85034e7188385007d032e1b2897c811f209c0478872818737f4009838c8183388c1e940b38a2210942fa815d0ca62e0c1b888d9090e098c05c8dfc800f001c1ae40ab8fde05c43de40a782ba072a011c56d0d3a164401185bb0bd902862dd85b70039017e2fa815d1ac60dc45c184150a1e0ff419c83870712) (ReplayFast.packedGroup 6 0x17f4051846d06fe0fa427584f9059e1b6a00ec17100460034012836507ae260c1b28361002605742d8898511c215bc000801c804b03dc011c16f00460094009813f01760d8402b812505ca2be468a402587aa1f8a011c17102de100c0068419002610a436180250b6201d43fa401d803a10940108116801b10640b8800d0062008c1eb899a8047008c5248038806305bc012c3d70fe500360b88419075e004c00680250062257401cc09311b500c60b78030804b05c420c816f004a1f9c018ca4904a500960b787cd0fea042c3f5402381262352006c15d084a17d42c7801d00da35742fa842502ba163c00e806d027a054c03383a9001a0a946e9832d01ae0d72006c34b0656003200ec12505ca0ea2009c013003a05c448a401d802600740b888e70836024c5458988803b004c0b781710fd9004e0b783ff0836007408c84050cd21b0c1e7842907b603c40b887eb06d205c421186551302004c4c2401d803a29f401c401d82e2053a009c61300bd0016132805b003a00140098ab0800b026400280d502ea044c0254013846e109c04c801d000a2ac40bd8adf0336049c2cb803b02520ae40c5825d04b6008a002c0050132109c009817a800b007404c8427000a24f40bd4005803a1674093800502521e1456d803b04ba096c0cd802380c600fc57e401d813200c4412803d003a009401183cf104d007604c8031104a00f401283cf07b600744134025804a00c6018803d013208f442880fd079e008c429401d803a218a018c031013200f470b81628063026407e886902ea04cc00280310836024c426404b90b205d43e1401d8ada164416080cb010e3624281801d0142052a01ec03d0132012c3dd817510a1012e04c803d07b604dc0ba884e802705d411a8012807b02640b6803d047a0264025809d1101012e2018e910cde1c3c01e823d013227140488060807b035407740358b7e03fa018c1b51205001600280130062049c05e859d06aa0a0a018c50b000a020404c813101623a9407e866b047a195c070836506d2218a009c0050062049c0098035011e019415c82ad1bed00d600981068063142c009c0310026049c04c8a450ade00d41f0819e806b23844414031813220ac1f08822804b04541ee81808027026407e868702623a94337870f047a05f2002c099084e37a400285f5004a004c091817b009602a4067821d006a026c02a86c90c11004e0ad8111004a001421380991bd205ec01e804b0152004c0a280310bea394c2548dcf00aa09c455f403d8bea096405982c701520332012c0050222026401280a70079012e04c8944807b20541ee881a804b026412b82c7077621a2002c427013237a400281110c4a009401e81270246054c067806910d100f6002842702221894012815b013237a4009803d0063139401840138026379c067825b00f20542012c427013237a408880050836009408e81270246054c434803f00d201fc210811d024600fc093807b02c207fc1158531009e01cc272850b068a036474e8d1d111d009604c815b01160484522859f0b16060c05f8145007a0174115802500960bdc068405d8702032402e40bf802605446f382ab0309022e20d8403084e189404580bf08521b0c336817e817f139405f408b913a022c14140bf86c202fc06c87c8807b088c01e406997be0f242738971089628d202ac05502062e6202ac0550b72328a02ac1db034a330a01ec42117be08844a78194800b109c04c8de901de0444002800100d10016213862504b2349471c815b02d636b40028147007a159c2c28df908be373c5a98a3f15da176c400403d800a09642c58183028600f402a8a23043e03a20a1c3fb07e209ea034c259028601a403d41858ec237d20a0c8fd09c501a60b08068822308f4077c42702f602660b7809881d312c406840999492026204dc279013503464a78caf04f503366e78030813303340b8842701a21c845788a8b02ae18ac43e85950132018c2c38c5d031a0a0a068c17101d21c8453e8af102ae171c04c80d10506066c03184710c01034653e81710306180204cc721027a29f421280d106be375c6038709013208aa074c17110f903360888591028203340cc80d10e421094578806701d216540ff825d00c603ba066c1110b220b040b880d104ae0614309852d0199050621181410d6200cc09188eb050504465458110830b15842ac8608822305c4213862d14fa0eec16085f50221021e2238449010d05fe40c817f1015044620a860b02221c82067c0311cfa033a0c1c59f0b16018a088c15d022101ce03983c480c321b4030882482fb01840be418187c223c20bfc061103905f643f83dd10d901d6334866d00e905b641283db1045058e428815587b6213a098c82b07ba2092089c3e1109d016e02d80391059016e09880390226058c123815502ea106c20082b900b610a436187d9105d058e0ba881f08361ed474e83651065055670b883c829f0f3c041414d87aa244a0a5c0030bdd04c601c8131107504ee1e78010826300e4098413587ae023a098c3e11065044e01c8830820b051c2e08295096a0f2202dc7b506d220e201cc16f007205c4482403982e21f6c02d841b020a235401c8908820b3a741b2891280b71f6c48e805b123e106c1ee89150226041446a411382ba27144708e9d123615bc1b084250225))) (q (q (ReplayFast.packedGroup 6 0x6c0108dea800f010c003805a809b0114011806101ca01ba022c02700620ce200dc045000a01346fe844b088e006c1c6406f82ce012a01fc001006600dc020802700160ce40358c5108f21d5401f403380fe00ca036c4a300b5011e0238e77001501a60238c0880cf01a4036806680d301bc03c80691a6901be69e80751a95019e03d808b1a6500760488037003900be01b809100221eda001c02f000500fe01f8002801b0034001406597e2000a002c0050005018605b80028027004c001405f81ba000a029c0530005016e06380028017002c001405581ea000a028c0db0005013e6ef800280971dac00140498236000a022c5fb0005010e20f8002807b187c001403782e6000a01ac375000500c61b78002805b185400140298c46000a013c40d0005005e001837b01e6005a012c00306de107c1ac8225018d007600e88468047370c001c003002200da001c00301aa00f200ec03106de051c00e80490062051c00e81691b85007601881470052019c00e8c6305f216fc6418b2300ae016a00ec029003a09640128ee30062019c0bc8147004e189c01182c102b20112012c01d005a00c40148389002a019c1c383ed01b60184011815900ca0112011c2590062019c0128147007202641dc8023009500b6018801d020a09640148389002a019c012817900a210840a3809f006a056c021802d002e015c0a0805f0772008a016c02d014a2cf43b589731539010e313804f00a90076012802907da0fe4210801d071200540188051028e039c052800b0772056c63b82948053051c0378043005205840af80148087046c0184029806210c40008e2a804b24340a38031070201bc20587d3004a000434b8161002a00a4021815a80a305dc018c011012200c2013c4e500a201cc01384dc80ff021c03c80691735018602b855104060182039c4e500a2365a02ec05d163e01cc4ee405d810e01b44f04045883a3b7471c8177086601140f7805c80af024c221805180fe136402b836f00a101fe0fa847d012a015e02b843308f211f46ef805788f211ec26c84db0c4a015c316403380662e7403f8d32806700cc03a8ba4813310cc00b4095812a34fc0438ba2812b01a40198bb281271514272408f80b2023a01ec03d02f5016e0358038807f00fc002805b018d023e19b8551002d01460288373006d00be047802e812305e4001403b90a205e401d408f87660ec46424033863600ca045c319006502261ef8032810f0c84019408187b200ca03fc30f006501ee186803280f30c1c0194075860200ca039c325006501b618f8032809f0b04027405981c60162034c3130065018e04a80831ae6023a017cd5f18f20f241da8083005e023a02dc38b00c5005e00b803280ab00cc27280168073016c019c039006605cc427403982f205c401c400d86de015419f800d0ed5019e1f687ce80cb0a8c0f48157051d012e6298ad0806f00dc0254031806205ea002c40d0009018626980f880bf10cc641403182e605c453e803080bb027c73b8d8e807b00c4524803c80b7016c190831f060e2e9a02dc0eb064a0c3c6a5404f98a6067467e8d4f1b11000e02782c7047a000a02bc2bd1b1100de0b88036809f05c4027405586de10346be85fa801b006463f800a8013003400440038006169a028c00301bd013e00188368097000c3f8403d8006256a01dc00310d500e60018860806f000c3df4033800625fa018c003123100b602880e68027103c30a8434802305dc00180ac801b00344208573108900362ba80c4801303ec4414005883e0ff2001c00d00120014117800300120014119802d0062100c00883d50832002401b841113020da421486c30cda028c42785fd07e604b41cd8955027e15bc009403180220f544c2402d80220f540028009045e1faa001c033001a00c400180050c7e00441e78956800700340188009000a08cc00883d5058600dc20980ab0696163c0448505005a09842f780ed0006260201bc11f002100c600883d7000a00240188233006d00ce004822f00090026019803901aa00240a68082807300343ed4011801a004201bc427018100ce0b8800d00220f544194031931604ec002400980120012008c0110009009e254829480470a8c149400d82ea05bc002823110610016011800d10460f5401c8001000a008c01b83e111fd008e01380330062008c00289b9021e04d2013c033001a00ec3e1802710c900ee011800d006208f4419803980460014019893d000a0f54087808e806300cc0068039007a0d8c01d84030062106c752810b0f8900ee0068023000a00cc01c803d127a00ea01ec7c1004f0d94013403980721ee201dc3e10836024c3e14005800a00340b640318cd21b0c4654005807600cc0068005007a1eec20188411d4a19a4361841b08520d94018403d804626e401e803b001a0274436403d807600cc00687ba807700341ed8005025e008c006803313720f6c09b8039813a218a019c175004500c6084886680430084069839e804b04e405d4023801a008c427810f07aa214a011c00d10a200340aa401d8256057c679401388220e9c1d4838505ca00ca006c00d02de004c0ae810d01e10036011801d001a0d940b888e4801b05c400e800d07ae23b2006c4030832008c21486c30cda19a4360801d0026104400685350b62059405788ef141a) (ReplayFast.packedGroup 4 0x232004c011001607340218005001a0024018802700260cfa00ac0310086112c6fe805d0055001672b8055045100060248001039a002c008800d0062009c001822900ba001400a85d1003a38bc63f84530096030c17280d31d710056008800b039a003400182290012004e2668816802300c401381cd008a0cec0088017000602446ff4011839a00c4013833b008a002c0248043094e154470e80130052013400f400b80b600c401381cd00160cfc00880970071004600881cd0016011c011400b8062002c00a80450066085c02c4015806200dc008800b002a00e4035802518a10056001805b08fa128c2704009839a0022006c01100d1002600489f900fa00c40218101178a088466040098016052402d4007812200440414003806a000c01383cb0aae0122001c00700220034001806500d60062001c011003a003400d8067004e0cdc0318037000e010400a8d4f1bfa314c22584470b86055c0ac80030506014c004401b803600340088337007d006e0068015000e07d40368e55009d00663aa80430109001e00e800d007200540248057000d005601e8048801b0074013800d00a20052006c0270022006463f800d0092023c0254015806e004400e80270a2602d405c804300be000400d815f002a01c403b805d00ae0d7200dc04f0086)) (q (ReplayFast.packedGroup 1 0xdc048800310ae02440008859005a0122000c85b005e27144108001102208b44184001839a010c0058011001a0014000800f00ee012c00a80090906) (ReplayFast.packedGroup 0 0x80370006022401d40038002043c04080068003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27573 : (runProg 6 (evenMask 217) (s27573,get4 s27573 0) p27573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s27573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4891,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z6048,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2332 45),Z7099,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3195⟩,⟨⟨Z141,(R Z5308 u15 15),Z141,Z141⟩,⟨(R Z1356 u92 92),Z6280,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2553 113),(R Z7376 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩,⟨⟨(R u80 Z397 80),Z5499,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u44 Z1820 44),Z6556,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2764,Z7627,Z2764,Z2764⟩,Z3856⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5713 u32 32) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2110 109),Z6809,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2972,Z4444⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5211 u15 15) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1180 88),Z6102,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7165,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3308⟩,⟨⟨Z194,Z5348,Z194,Z194⟩,⟨(R (R Z1439 u12 12) u32 32),Z6380,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u49 Z2591 49),(R Z7520 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3642⟩,⟨⟨Z495,(R (R Z5544 u23 23) u100 100),Z495,Z495⟩,⟨(R u44 Z1836 44),Z6608,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u63 Z2789 63),(R (R Z7711 u64 64) u92 92),(R u63 Z2789 63),(R u63 Z2789 63)⟩,(R Z4011 u100 100)⟩,⟨⟨Z931,(R Z5771 u100 100),Z931,Z931⟩,⟨Z2182,Z6845,Z2182,Z2182⟩,Z2993,(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5240 u15 15),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1238 88),(R Z6168 u64 64),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u49 Z2497 49),(R Z7239 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3351⟩,⟨⟨(R (R (R Z326 u15 15) u23 23) u39 39),Z5397,(R (R (R Z326 u15 15) u23 23) u39 39),(R (R (R Z326 u15 15) u23 23) u39 39)⟩,⟨(R u93 Z1533 93),Z6428,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2644,(R Z7545 u64 64),Z2644,Z2644⟩,Z3758⟩,⟨⟨(R u76 Z545 76),(R Z5614 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6682,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2867,(R Z7758 u64 64),Z2867,Z2867⟩,(R Z4248 u15 15)⟩,⟨⟨Z982,Z5962,Z982,Z982⟩,⟨Z2235,(R Z6882 u64 64),Z2235,Z2235⟩,Z3045,(R Z4780 u15 15)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5272 u15 15) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),Z6224,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2521 113),(R Z7319 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3424⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5449 u27 27),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1737 u38 38),(R Z6516 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2677 u100 100),Z7589,(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3814⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5665 u27 27) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2030,Z6761,Z2030,Z2030⟩,⟨(R u88 Z2886 88),(R Z7795 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩,(R Z4330 u100 100)⟩,⟨⟨Z1009,Z6006,Z1009,Z1009⟩,⟨(R u44 Z2259 44),Z7054,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u44 Z3068 44),Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4896,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z1119 u21 21) u24 24) u30 30),(R Z6060 u92 92),(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7105,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3206⟩,⟨⟨Z154,Z5320,Z154,Z154⟩,⟨Z1400,(R Z6292 u64 64),Z1400,Z1400⟩,⟨(R u113 Z2557 113),Z7491,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3581⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5521 u23 23) u27 27) u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1824,(R Z6568 u64 64),Z1824,Z1824⟩,⟨Z2771,(R Z7688 u92 92),Z2771,Z2771⟩,Z3874⟩,⟨⟨Z883,(R Z5734 u32 32),Z883,Z883⟩,⟨(R u109 Z2122 109),Z6816,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2979,Z4459⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5217 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z6118,Z1193,Z1193⟩,⟨(R (R Z2459 u16 16) u64 64),Z7206,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3313 u127 127)⟩,⟨⟨(R u65 Z232 65),(R Z5358 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),Z6392,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2605 113),(R Z7530 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩,⟨⟨Z505,(R Z5591 u27 27),Z505,Z505⟩,⟨(R u102 Z1961 102),(R Z6626 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u103 Z2819 103),(R Z7728 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4042⟩,⟨⟨Z936,(R Z5783 u100 100),Z936,Z936⟩,⟨(R Z2186 u108 108),Z6853,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2997,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5248 u15 15) u27 27) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1243 88),Z6182,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u113 Z2507 113),(R Z7246 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩,⟨⟨(R u103 Z342 103),Z5406,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1659,Z6440,Z1659,Z1659⟩,⟨Z2651,(R Z7563 u64 64),Z2651,Z2651⟩,Z3763⟩,⟨⟨Z550,Z5635,Z550,Z550⟩,⟨(R u103 Z2011 103),Z6696,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u88 Z2873 88),(R Z7767 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4262⟩,⟨⟨Z986,Z5974,Z986,Z986⟩,⟨(R Z2239 u108 108),(R Z6970 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3049,(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5292 u15 15),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,Z6238,Z1322,Z1322⟩,⟨(R u49 Z2525 49),(R Z7345 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩,⟨⟨(R u80 Z384 80),(R Z5458 u32 32),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1762 u100 100),(R Z6526 u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2682 49),Z7597,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3824⟩,⟨⟨(R u80 Z755 80),(R (R Z5670 u27 27) u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z2050,(R Z6778 u64 64),Z2050,Z2050⟩,⟨(R u113 Z2927 113),(R Z7816 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4374 u23 23) u27 27)⟩,⟨⟨(R u88 Z1021 88),Z6014,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7059,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3083,(R Z4847 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5197 u15 15) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1133 88),Z6080,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7128,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u63 (R u31 Z3229 31) 63)⟩,⟨⟨Z164,(R (R Z5328 u23 23) u27 27),Z164,Z164⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z6360 u92 92),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u49 Z2577 49),Z7497,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩,⟨⟨(R u65 Z447 65),(R (R Z5529 u23 23) u27 27),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1828,Z6582,Z1828,Z1828⟩,⟨Z2775,(R Z7697 u92 92),Z2775,Z2775⟩,Z3881⟩,⟨⟨Z907,(R Z5739 u32 32),Z907,Z907⟩,⟨(R u44 Z2150 44),(R Z6833 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2985,(R Z4499 u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5224 u15 15) u23 23) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1230 88),Z6134,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u80 Z2477 80),(R Z7214 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3320⟩,⟨⟨(R u14 Z261 14),(R (R Z5363 u32 32) u100 100),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1496 93),(R Z6406 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2615 113),Z7536,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3694⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z5602 u32 32),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R u102 Z1966 102),Z6660,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u103 Z2832 103),(R (R Z7732 u64 64) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4210 u15 15) u32 32)⟩,⟨⟨(R Z960 u27 27),Z5840,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u44 Z2197 44),Z6861,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u63 Z3005 63),Z4656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5261 u15 15) u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1250 88),Z6196,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u113 Z2511 113),Z7259,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨(R u103 Z346 103),Z5413,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6494 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2659,(R Z7579 u92 92),Z2659,Z2659⟩,Z3794⟩,⟨⟨Z564,Z5644,Z564,Z564⟩,⟨(R u103 Z2021 103),(R Z6708 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2877,(R Z7775 u64 64),Z2877,Z2877⟩,(R Z4276 u100 100)⟩,⟨⟨Z992,(R Z5986 u92 92),Z992,Z992⟩,⟨(R u44 Z2244 44),(R Z7008 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3054,Z4806⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5296 u15 15),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1342,(R Z6252 u92 92),Z1342,Z1342⟩,⟨(R u49 Z2529 49),(R Z7361 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩,⟨⟨(R u88 Z389 88),(R Z5466 u100 100),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1788 u39 39),Z6534,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2731 u101 101),Z7606,(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3843⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5698 u27 27),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6797,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2952,Z7844,Z2952,Z2952⟩,(R Z4396 u23 23)⟩,⟨⟨(R u88 Z1028 88),Z6022,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z2317 109),Z7065,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3103 u92 92) u108 108),(R Z4854 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5204 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z6094,Z1140,Z1140⟩,⟨(R u45 Z2383 45),Z7141,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3304⟩,⟨⟨(R u76 Z175 76),(R Z5340 u27 27),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1434 u12 12) u27 27) u32 32),Z6368,(R (R (R Z1434 u12 12) u27 27) u32 32),(R (R (R Z1434 u12 12) u27 27) u32 32)⟩,⟨(R u49 Z2587 49),(R Z7513 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3635⟩,⟨⟨(R u14 Z478 14),(R (R Z5537 u23 23) u32 32),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u44 Z1832 44),Z6596,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u102 Z2779 102),(R Z7703 u92 92),(R u102 Z2779 102),(R u102 Z2779 102)⟩,(R Z3994 u23 23)⟩,⟨⟨Z923,(R Z5745 u32 32),Z923,Z923⟩,⟨Z2170,(R (R Z6838 u64 64) u92 92),Z2170,Z2170⟩,Z2989,(R Z4536 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5231 u15 15) u23 23),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1234 88),Z6148,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u49 Z2492 49),Z7219,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3327⟩,⟨⟨(R u102 Z292 102),(R Z5376 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1527 93),Z6416,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2628,Z7541,Z2628,Z2628⟩,Z3730⟩,⟨⟨(R u76 Z541 76),(R Z5610 u100 100),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6674,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2843,Z7739,Z2843,Z2843⟩,(R Z4238 u15 15)⟩,⟨⟨Z971,Z5954,Z971,Z971⟩,⟨Z2229,(R Z6877 u64 64),Z2229,Z2229⟩,Z3029,(R (R Z4774 u15 15) u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5265 u15 15) u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z6212,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2516 113),Z7285,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3413⟩,⟨⟨Z357,Z5438,Z357,Z357⟩,⟨(R Z1733 u38 38),(R Z6504 u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2667,(R Z7585 u92 92),Z2667,Z2667⟩,Z3800⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5657 u27 27) u32 32),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6751,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u88 Z2882 88),Z7789,(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4302⟩,⟨⟨Z999,Z5994,Z999,Z999⟩,⟨(R u44 Z2250 44),(R Z7035 u64 64),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3061,(R (R Z4814 u23 23) u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5303 u15 15),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1352,Z6270,Z1352,Z1352⟩,⟨(R u113 Z2549 113),Z7367,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z5488,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u103 Z1809 103),Z6546,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2757 u38 38),(R Z7611 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3850⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5705 u27 27),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u102 Z2070 102),Z6804,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2965,(R Z4416 u23 23)⟩,⟨⟨(R u93 Z1070 93),Z6030,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2323 109),(R Z7094 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4862 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4892,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1088 93),Z6050,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7101,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3199⟩,⟨⟨Z147,(R Z5310 u15 15),Z147,Z147⟩,⟨(R Z1357 u92 92),Z6284,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2554 113),Z7390,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩,⟨⟨(R u88 Z398 88),Z5500,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1821,Z6560,Z1821,Z1821⟩,⟨(R u102 Z2768 102),Z7628,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3857⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5714 u32 32) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2115 109),Z6812,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2973,Z4452⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5212 u15 15) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1181 88),Z6106,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2421 109),Z7202,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3309⟩,⟨⟨(R u1 Z195 1),Z5350,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),Z6382,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2602 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩,⟨⟨(R u76 Z499 76),(R (R Z5545 u23 23) u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1837,Z6610,Z1837,Z1837⟩,⟨(R (R Z2810 u23 23) u39 39),(R (R Z7722 u64 64) u92 92),(R (R Z2810 u23 23) u39 39),(R (R Z2810 u23 23) u39 39)⟩,(R Z4012 u100 100)⟩,⟨⟨Z932,(R Z5775 u100 100),Z932,Z932⟩,⟨(R Z2183 u108 108),(R Z6847 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2994,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5244 u15 15),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1240 88),Z6172,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u49 Z2498 49),(R Z7243 u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3352⟩,⟨⟨(R u103 Z330 103),Z5399,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1535 93),Z6430,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2646,(R Z7556 u64 64),Z2646,Z2646⟩,Z3759⟩,⟨⟨(R u76 Z546 76),(R Z5615 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u103 Z2008 103),Z6684,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2868,Z7761,Z2868,Z2868⟩,Z4254⟩,⟨⟨Z983,Z5964,Z983,Z983⟩,⟨(R Z2236 u108 108),Z6911,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3046 u127 127),(R Z4781 u15 15)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5273 u15 15) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,Z6228,Z1304,Z1304⟩,⟨Z2522,Z7323,Z2522,Z2522⟩,Z3427⟩,⟨⟨Z380,(R Z5451 u27 27),Z380,Z380⟩,⟨(R u102 Z1755 102),(R Z6518 u92 92),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2678 u100 100),Z7593,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3818⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z5666 u27 27) u100 100),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z2047,Z6762,Z2047,Z2047⟩,⟨Z2893,Z7806,Z2893,Z2893⟩,Z4354⟩,⟨⟨(R u88 Z1016 88),Z6008,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z7055,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R u44 Z3072 44),(R (R Z4839 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5193 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1122 88),Z6068,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2356 109),(R Z7119 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3207⟩,⟨⟨Z160,Z5321,Z160,Z160⟩,⟨Z1401,Z6350,Z1401,Z1401⟩,⟨(R u113 Z2558 113),Z7492,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3582⟩,⟨⟨(R u65 Z434 65),(R (R Z5526 u23 23) u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1825,Z6570,Z1825,Z1825⟩,⟨(R u102 Z2772 102),(R Z7694 u92 92),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3875⟩,⟨⟨Z894,(R Z5735 u32 32),Z894,Z894⟩,⟨(R u109 Z2128 109),(R Z6817 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2982,(R (R Z4474 u27 27) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5219 u15 15),Z35,Z35⟩,⟨(R Z1200 u95 95),Z6120,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u80 Z2470 80),Z7207,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3314 u127 127)⟩,⟨⟨(R Z244 u101 101),(R Z5359 u27 27),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1493 93),Z6396,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2612 113),Z7531,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3651⟩,⟨⟨(R Z510 u78 78),(R Z5595 u27 27),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u102 Z1962 102),(R Z6628 u64 64),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2820,(R (R Z7729 u64 64) u92 92),Z2820,Z2820⟩,Z4044⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5784 u100 100),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2187,Z6854,Z2187,Z2187⟩,Z2998,(R Z4582 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5253 u15 15) u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1245 88),Z6184,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u113 Z2508 113),(R (R Z7247 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3373⟩,⟨⟨Z343,Z5408,Z343,Z343⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6444,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z7564,Z2652,Z2652⟩,Z3767⟩,⟨⟨Z551,Z5636,Z551,Z551⟩,⟨(R u103 Z2012 103),(R Z6700 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2874,Z7770,Z2874,Z2874⟩,(R Z4266 u27 27)⟩,⟨⟨Z988,Z5976,Z988,Z988⟩,⟨(R Z2240 u108 108),(R Z6990 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3050 u127 127),Z4794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5293 u15 15),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z6240,Z1323,Z1323⟩,⟨(R u49 Z2526 49),(R Z7351 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3455⟩,⟨⟨(R u88 Z385 88),(R Z5459 u32 32),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1765,(R Z6528 u92 92),Z1765,Z1765⟩,⟨(R u49 Z2687 49),Z7602,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3829⟩,⟨⟨(R u80 Z757 80),(R Z5689 u27 27),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6793,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u113 Z2933 113),Z7835,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4375 u23 23) u27 27)⟩,⟨⟨(R u88 Z1022 88),Z6016,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z2313 109),Z7060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3089,(R (R Z4849 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5198 u15 15) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1134 88),Z6082,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2361 109),(R Z7136 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3301⟩,⟨⟨(R Z165 u12 12),(R (R Z5330 u23 23) u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1409 u92 92) u95 95),Z6362,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u49 Z2578 49),Z7498,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩,⟨⟨Z455,(R (R (R Z5532 u23 23) u32 32) u100 100),Z455,Z455⟩,⟨(R u44 Z1829 44),Z6584,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u102 Z2776 102),(R Z7699 u92 92),(R u102 Z2776 102),(R u102 Z2776 102)⟩,(R Z3982 u15 15)⟩,⟨⟨Z908,(R Z5740 u32 32),Z908,Z908⟩,⟨(R u44 Z2151 44),(R Z6835 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2986,(R (R Z4516 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5225 u15 15) u23 23) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1231 88),Z6136,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u80 Z2481 80),(R Z7216 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3323⟩,⟨⟨(R Z270 u38 38),(R Z5368 u32 32),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1497 93),(R Z6408 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2616 113),Z7537,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3725⟩,⟨⟨(R (R (R Z537 u12 12) u15 15) u27 27),(R Z5603 u32 32),(R (R (R Z537 u12 12) u15 15) u27 27),(R (R (R Z537 u12 12) u15 15) u27 27)⟩,⟨(R u102 Z1967 102),Z6664,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2835 u127 127),Z7733,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z4214 u15 15) u100 100)⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z5853,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u44 Z2198 44),(R Z6862 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u63 Z3011 63),Z4676⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5262 u15 15) u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1251 88),Z6200,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u113 Z2512 113),Z7261,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3386⟩,⟨⟨Z347,Z5415,Z347,Z347⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6496 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2661,(R Z7580 u92 92),Z2661,Z2661⟩,Z3795⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5645,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u103 Z2022 103),(R Z6710 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2878,Z7783,Z2878,Z2878⟩,Z4297⟩,⟨⟨Z993,(R Z5988 u92 92),Z993,Z993⟩,⟨(R u44 Z2245 44),(R Z7026 u64 64),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u44 Z3055 44),Z4807⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5299 u15 15),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1343,Z6256,Z1343,Z1343⟩,⟨(R u49 Z2530 49),Z7362,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨(R u80 Z390 80),(R Z5467 u100 100),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1789,Z6536,Z1789,Z1789⟩,⟨Z2734,Z7608,Z2734,Z2734⟩,Z3847⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5700 u27 27),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6798,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2958,Z7846,Z2958,Z2958⟩,(R Z4406 u23 23)⟩,⟨⟨Z1031,Z6024,Z1031,Z1031⟩,⟨(R u109 Z2318 109),Z7082,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3104 u92 92) u108 108),(R Z4856 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5205 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z6096,Z1146,Z1146⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7142,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3305⟩,⟨⟨(R u76 Z178 76),(R Z5342 u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R Z1436 u12 12) u27 27) u32 32),Z6370,(R (R (R Z1436 u12 12) u27 27) u32 32),(R (R (R Z1436 u12 12) u27 27) u32 32)⟩,⟨(R u49 Z2588 49),(R Z7514 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3637⟩,⟨⟨(R Z483 u12 12),(R (R Z5538 u23 23) u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u44 Z1833 44),(R Z6598 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u102 Z2780 102),(R (R Z7704 u64 64) u92 92),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3998⟩,⟨⟨Z924,(R Z5747 u32 32),Z924,Z924⟩,⟨Z2171,Z6839,Z2171,Z2171⟩,Z2990,(R Z4538 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5232 u15 15) u23 23),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1235 88),Z6150,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u49 Z2493 49),Z7224,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3328⟩,⟨⟨(R Z294 u78 78),(R Z5378 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1528 93),Z6418,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2639,Z7542,Z2639,Z2639⟩,Z3732⟩,⟨⟨(R u76 Z542 76),(R Z5611 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6676,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2846,(R Z7740 u64 64),Z2846,Z2846⟩,(R Z4240 u15 15)⟩,⟨⟨Z972,Z5956,Z972,Z972⟩,⟨Z2230,Z6879,Z2230,Z2230⟩,Z3033,(R Z4777 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5266 u15 15) u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z6214,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2517 113),(R Z7291 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3417⟩,⟨⟨Z360,(R (R Z5443 u27 27) u32 32),Z360,Z360⟩,⟨(R Z1734 u38 38),(R Z6510 u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2669,(R Z7586 u92 92),Z2669,Z2669⟩,Z3810⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5658 u27 27) u32 32),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z6753 u92 92),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2883,(R Z7790 u64 64),Z2883,Z2883⟩,(R Z4314 u23 23)⟩,⟨⟨Z1003,Z5996,Z1003,Z1003⟩,⟨(R u44 Z2253 44),Z7037,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u44 Z3062 44),(R (R Z4815 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5304 u15 15),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,Z6272,Z1353,Z1353⟩,⟨(R u113 Z2550 113),(R Z7369 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨(R u80 Z394 80),Z5491,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u103 Z1810 103),Z6548,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2759 u38 38),(R Z7622 u64 64),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3852⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5710 u32 32) u100 100),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u102 Z2071 102),(R Z6805 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2967,(R Z4422 u27 27)⟩,⟨⟨(R u93 Z1076 93),Z6034,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2324 109),(R Z7096 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3158,(R Z4865 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4894,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,Z6052,Z1095,Z1095⟩,⟨(R u45 Z2335 45),Z7103,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3200⟩,⟨⟨Z148,Z5314,Z148,Z148⟩,⟨Z1358,Z6288,Z1358,Z1358⟩,⟨(R u113 Z2555 113),Z7395,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R (R Z5510 u23 23) u32 32),(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1822,Z6564,Z1822,Z1822⟩,⟨Z2769,Z7630,Z2769,Z2769⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5715 u32 32) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2116 109),Z6814,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2975,Z4454⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5215 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1184 88),Z6108,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7204 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3311 u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5353 u27 27) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1486 93),Z6384,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2603 113),Z7522,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3645⟩,⟨⟨(R u76 Z500 76),(R (R Z5587 u27 27) u32 32),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u44 Z1838 44),Z6612,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2816 103),(R Z7725 u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4030⟩,⟨⟨Z933,(R Z5776 u100 100),Z933,Z933⟩,⟨(R Z2184 u108 108),Z6848,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2995,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5245 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1241 88),Z6178,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u49 Z2505 49),(R Z7244 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3355⟩,⟨⟨Z340,Z5401,Z340,Z340⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6432,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2649,Z7559,Z2649,Z2649⟩,Z3761⟩,⟨⟨(R u76 Z547 76),Z5633,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u103 Z2009 103),(R Z6688 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2871,(R Z7762 u64 64),Z2871,Z2871⟩,(R Z4258 u23 23)⟩,⟨⟨Z984,Z5966,Z984,Z984⟩,⟨(R Z2237 u108 108),Z6951,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3047 u127 127),(R Z4782 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5274 u15 15) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R Z6230 u64 64),Z1307,Z1307⟩,⟨(R u49 Z2523 49),Z7324,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3428⟩,⟨⟨(R u80 Z381 80),(R (R Z5454 u32 32) u100 100),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u102 Z1756 102),(R Z6520 u92 92),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2679 u100 100),Z7594,(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3820⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z5668 u27 27) u100 100),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z2048,Z6766,Z2048,Z2048⟩,⟨(R u49 Z2895 49),(R Z7807 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4362⟩,⟨⟨Z1018,Z6010,Z1018,Z1018⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7057 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3079,(R Z4843 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5194 u15 15) u23 23),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1124 88),Z6070,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7126 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3208⟩,⟨⟨(R Z162 u12 12),Z5322,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1406,Z6352,Z1406,Z1406⟩,⟨Z2575,Z7493,Z2575,Z2575⟩,Z3585⟩,⟨⟨(R u65 Z441 65),(R (R Z5527 u23 23) u27 27),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u44 Z1826 44),Z6572,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2773,(R Z7695 u92 92),Z2773,Z2773⟩,Z3878⟩,⟨⟨Z905,(R Z5736 u32 32),Z905,Z905⟩,⟨Z2133,(R Z6829 u92 92),Z2133,Z2133⟩,Z2983,(R (R Z4475 u27 27) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5222 u15 15) u23 23),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1228 88),(R Z6126 u92 92),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u80 Z2471 80),Z7212,(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R Z3315 u127 127)⟩,⟨⟨Z247,(R Z5360 u27 27),Z247,Z247⟩,⟨(R u93 Z1494 93),(R Z6398 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2613 113),Z7533,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3661⟩,⟨⟨Z512,(R (R Z5598 u32 32) u100 100),Z512,Z512⟩,⟨(R u102 Z1963 102),Z6654,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u103 Z2823 103),(R Z7730 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4196 u15 15)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5786 u100 100),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z2188 u108 108),(R Z6855 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2999,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5254 u15 15) u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1246 88),(R Z6190 u92 92),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u113 Z2509 113),Z7248,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3380⟩,⟨⟨(R u103 Z344 103),Z5410,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6446 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2653,(R Z7565 u64 64),Z2653,Z2653⟩,Z3774⟩,⟨⟨Z554,Z5638,Z554,Z554⟩,⟨(R u103 Z2013 103),Z6704,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u88 Z2875 88),Z7772,(R u88 Z2875 88),(R u88 Z2875 88)⟩,(R Z4270 u32 32)⟩,⟨⟨Z989,Z5978,Z989,Z989⟩,⟨Z2241,(R (R Z6991 u64 64) u92 92),Z2241,Z2241⟩,(R Z3051 u127 127),(R Z4802 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5294 u15 15),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,Z6244,Z1327,Z1327⟩,⟨(R u49 Z2527 49),(R (R Z7352 u64 64) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3456⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R Z5461 u32 32),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R Z1786 u39 39),(R (R Z6530 u64 64) u92 92),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),Z7603,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩,⟨⟨(R Z776 u95 95),(R Z5691 u27 27),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z2056 u38 38),(R Z6795 u92 92),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2942,(R Z7839 u64 64),Z2942,Z2942⟩,(R (R Z4378 u23 23) u32 32)⟩,⟨⟨Z1025,Z6018,Z1025,Z1025⟩,⟨(R u109 Z2314 109),Z7062,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3101 u92 92) u108 108),(R Z4852 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5201 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1135 88),Z6084,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7137,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3302⟩,⟨⟨(R Z166 u12 12),(R Z5333 u23 23),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1411 u92 92) u95 95),Z6364,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u49 Z2579 49),Z7499,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩,⟨⟨Z459,(R (R Z5535 u23 23) u32 32),Z459,Z459⟩,⟨Z1830,Z6588,Z1830,Z1830⟩,⟨(R u102 Z2777 102),(R Z7701 u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩,(R Z3984 u15 15)⟩,⟨⟨Z920,(R Z5741 u32 32),Z920,Z920⟩,⟨(R u44 Z2152 44),(R Z6836 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2987,(R Z4528 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5229 u15 15) u23 23),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1232 88),Z6138,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2482 u108 108),Z7217,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3324⟩,⟨⟨(R u102 Z283 102),(R Z5369 u32 32),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1498 93),Z6410,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2617 113),(R Z7538 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3726⟩,⟨⟨(R (R Z538 u15 15) u27 27),(R Z5605 u32 32),(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,⟨(R u102 Z1968 102),Z6668,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2840,Z7735,Z2840,Z2840⟩,(R (R Z4216 u15 15) u100 100)⟩,⟨⟨Z967,Z5858,Z967,Z967⟩,⟨(R u44 Z2199 44),(R Z6873 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3023 u27 27),(R (R Z4770 u15 15) u23 23)⟩⟩,⟨⟨⟨Z88,(R (R Z5263 u15 15) u32 32),Z88,Z88⟩,⟨(R u88 Z1252 88),Z6204,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u113 Z2513 113),Z7262,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3393⟩,⟨⟨Z353,(R (R Z5420 u23 23) u32 32),Z353,Z353⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6498 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2663,(R Z7582 u92 92),Z2663,Z2663⟩,Z3797⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5653 u27 27) u32 32) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u103 Z2023 103),(R Z6712 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u88 Z2879 88),Z7785,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4298⟩,⟨⟨Z997,Z5990,Z997,Z997⟩,⟨(R u44 Z2247 44),Z7029,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3056,Z4808⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5300 u15 15),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,Z6260,Z1350,Z1350⟩,⟨(R u49 Z2531 49),Z7364,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩,⟨⟨(R u88 Z391 88),(R Z5469 u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1791 u39 39),Z6538,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2743,Z7609,Z2743,Z2743⟩,Z3848⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5702 u27 27),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u103 Z2064 103),Z6800,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2959,(R Z7847 u64 64),Z2959,Z2959⟩,(R Z4408 u23 23)⟩,⟨⟨(R u88 Z1034 88),(R Z6026 u64 64),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u109 Z2320 109),Z7086,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4857 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5206 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1175 88),(R Z6098 u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2409 109),Z7143,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3306⟩,⟨⟨(R u76 Z184 76),Z5345,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1437 u12 12) u27 27),Z6372,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u49 Z2589 49),(R Z7516 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩,⟨⟨(R u76 Z488 76),(R (R Z5539 u23 23) u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1834,(R Z6600 u64 64),Z1834,Z1834⟩,⟨Z2782,(R Z7706 u92 92),Z2782,Z2782⟩,(R Z4006 u32 32)⟩,⟨⟨Z927,(R Z5750 u32 32),Z927,Z927⟩,⟨Z2179,Z6840,Z2179,Z2179⟩,Z2991,(R Z4546 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5233 u15 15) u23 23),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1236 88),Z6152,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u49 Z2494 49),Z7225,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3335⟩,⟨⟨Z300,(R Z5379 u100 100),Z300,Z300⟩,⟨(R u93 Z1530 93),Z6420,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2640,Z7543,Z2640,Z2640⟩,Z3733⟩,⟨⟨(R u76 Z543 76),(R Z5612 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6678,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2852,Z7742,Z2852,Z2852⟩,(R Z4244 u15 15)⟩,⟨⟨Z979,Z5958,Z979,Z979⟩,⟨Z2232,(R Z6880 u64 64),Z2232,Z2232⟩,Z3034,(R Z4778 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5270 u15 15) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),Z6216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2518 113),Z7311,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3418⟩,⟨⟨Z366,(R (R Z5444 u27 27) u100 100),Z366,Z366⟩,⟨(R Z1735 u38 38),(R Z6512 u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2675 u100 100),(R (R Z7587 u64 64) u92 92),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3811⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5659 u27 27) u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6754,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u88 Z2884 88),Z7792,(R u88 Z2884 88),(R u88 Z2884 88)⟩,(R Z4322 u27 27)⟩,⟨⟨Z1004,Z5998,Z1004,Z1004⟩,⟨(R u44 Z2254 44),Z7040,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u44 Z3066 44),(R Z4819 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5305 u15 15),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1354 u92 92),Z6274,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2551 113),Z7371,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨(R u88 Z395 88),Z5494,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1815 u100 100),Z6550,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2762,Z7625,Z2762,Z2762⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5711 u32 32) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z2072 102),(R Z6807 u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2969,(R Z4426 u32 32)⟩,⟨⟨(R u93 Z1077 93),Z6036,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z7097,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z4866 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4895,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,(R Z6058 u92 92),Z1114,Z1114⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7104,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3205⟩,⟨⟨Z153,(R Z5317 u100 100),Z153,Z153⟩,⟨(R Z1359 u92 92),(R Z6290 u64 64),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2556 113),(R Z7490 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3531⟩,⟨⟨Z406,(R (R Z5511 u23 23) u100 100),Z406,Z406⟩,⟨(R u44 Z1823 44),(R Z6566 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u102 Z2770 102),(R Z7631 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5732 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z2121 109),Z6815,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2976,Z4458⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5216 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z6114,Z1186,Z1186⟩,⟨Z2435,Z7205,Z2435,Z2435⟩,(R Z3312 u127 127)⟩,⟨⟨(R u65 Z226 65),(R Z5357 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1487 93),Z6388,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2604 113),Z7523,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3647⟩,⟨⟨(R u76 Z501 76),(R (R Z5588 u27 27) u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6620,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2817,(R (R Z7726 u64 64) u92 92),Z2817,Z2817⟩,Z4032⟩,⟨⟨Z934,(R Z5777 u100 100),Z934,Z934⟩,⟨(R Z2185 u108 108),Z6850,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2996,(R Z4574 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5247 u15 15) u27 27) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1242 88),Z6180,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u113 Z2506 113),(R Z7245 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨(R u103 Z341 103),Z5404,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6436,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2650,(R Z7560 u64 64),Z2650,Z2650⟩,Z3762⟩,⟨⟨(R u76 Z548 76),Z5634,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u103 Z2010 103),Z6692,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2872,(R Z7765 u64 64),Z2872,Z2872⟩,(R Z4260 u23 23)⟩,⟨⟨Z985,Z5968,Z985,Z985⟩,⟨(R Z2238 u108 108),(R Z6958 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3048 u127 127),(R Z4785 u23 23)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5275 u15 15) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,(R Z6232 u64 64),Z1321,Z1321⟩,⟨(R u49 Z2524 49),(R Z7344 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3430⟩,⟨⟨(R u88 Z382 88),(R Z5457 u32 32),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u102 Z1757 102),(R Z6524 u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2680 u100 100),(R Z7596 u64 64),(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3823⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z5669 u27 27) u100 100),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z2049,Z6770,Z2049,Z2049⟩,⟨(R u113 Z2921 113),Z7810,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4372 u23 23)⟩,⟨⟨Z1019,Z6012,Z1019,Z1019⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7058,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3080,(R Z4845 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5196 u15 15) u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1132 88),Z6078,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2358 109),(R (R Z7127 u64 64) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨(R Z163 u12 12),Z5324,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z6358 u92 92),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u49 Z2576 49),Z7495,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3586⟩,⟨⟨(R u65 Z446 65),(R (R Z5528 u23 23) u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u44 Z1827 44),Z6580,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u102 Z2774 102),(R (R Z7696 u64 64) u92 92),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3879⟩,⟨⟨Z906,(R Z5738 u32 32),Z906,Z906⟩,⟨Z2136,(R Z6830 u92 92),Z2136,Z2136⟩,Z2984,(R Z4488 u27 27)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5223 u15 15) u23 23) u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1229 88),Z6130,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u80 Z2476 80),Z7213,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3319⟩,⟨⟨(R u14 Z249 14),(R Z5361 u27 27),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1495 93),(R Z6400 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2614 113),Z7535,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3691⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z5601 u32 32),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u102 Z1965 102),Z6656,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u103 Z2829 103),(R (R Z7731 u64 64) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4202 u15 15)⟩,⟨⟨(R Z959 u23 23),Z5839,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2189,Z6857,Z2189,Z2189⟩,(R u63 Z3000 63),Z4652⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5258 u15 15) u32 32) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1248 88),(R Z6192 u92 92),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u113 Z2510 113),Z7257,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩,⟨⟨(R u103 Z345 103),Z5412,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6448 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,(R Z7578 u92 92),Z2654,Z2654⟩,Z3793⟩,⟨⟨Z557,Z5643,Z557,Z557⟩,⟨(R u103 Z2020 103),(R Z6706 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u88 Z2876 88),Z7774,(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R Z4274 u100 100)⟩,⟨⟨Z991,Z5980,Z991,Z991⟩,⟨(R u44 Z2243 44),(R Z7000 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3052,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5295 u15 15),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R Z6250 u92 92),Z1341,Z1341⟩,⟨(R u49 Z2528 49),Z7354,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3458⟩,⟨⟨(R u80 Z388 80),(R Z5462 u32 32),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1787 u39 39),(R (R Z6532 u64 64) u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2720 113),(R Z7604 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3842⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5694 u27 27),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6796,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2946,(R Z7842 u64 64),Z2946,Z2946⟩,(R (R Z4384 u23 23) u100 100)⟩,⟨⟨(R u88 Z1027 88),Z6020,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z2316 109),Z7064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3102 u92 92) u108 108),(R Z4853 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5203 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1137 88),Z6092,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2382,Z7139,Z2382,Z2382⟩,Z3303⟩,⟨⟨(R Z167 u12 12),(R Z5334 u23 23),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1428,Z6366,Z1428,Z1428⟩,⟨(R u49 Z2586 49),(R Z7500 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3633⟩,⟨⟨(R u14 Z466 14),(R (R Z5536 u23 23) u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1831,Z6592,Z1831,Z1831⟩,⟨Z2778,(R Z7702 u92 92),Z2778,Z2778⟩,Z3986⟩,⟨⟨Z922,(R Z5743 u32 32),Z922,Z922⟩,⟨Z2156,(R Z6837 u92 92),Z2156,Z2156⟩,Z2988,(R Z4534 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5230 u15 15) u23 23),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1233 88),Z6146,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u49 Z2490 49),Z7218,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3326⟩,⟨⟨(R u102 Z289 102),(R Z5375 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R u93 Z1499 93) u95 95),Z6412,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨Z2626,Z7540,Z2626,Z2626⟩,Z3729⟩,⟨⟨(R u76 Z539 76),(R Z5606 u32 32),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u102 Z1969 102),(R Z6672 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2841,Z7737,Z2841,Z2841⟩,(R Z4228 u15 15)⟩,⟨⟨Z970,Z5864,Z970,Z970⟩,⟨Z2209,Z6876,Z2209,Z2209⟩,Z3028,(R (R Z4773 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5264 u15 15) u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1253 88),Z6210,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u113 Z2514 113),Z7263,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3395⟩,⟨⟨Z354,(R Z5433 u100 100),Z354,Z354⟩,⟨Z1712,(R Z6500 u92 92),Z1712,Z1712⟩,⟨Z2665,(R Z7584 u92 92),Z2665,Z2665⟩,Z3799⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5656 u27 27) u32 32),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z6730 u64 64),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u88 Z2881 88),(R Z7786 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z4299⟩,⟨⟨Z998,Z5992,Z998,Z998⟩,⟨(R u44 Z2248 44),(R Z7030 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u44 Z3060 44),(R Z4813 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5301 u15 15),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1351,Z6264,Z1351,Z1351⟩,⟨(R u49 Z2532 49),Z7366,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨Z392,(R Z5470 u100 100),Z392,Z392⟩,⟨(R u103 Z1808 103),Z6540,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2749,Z7610,Z2749,Z2749⟩,Z3849⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5703 u27 27),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u103 Z2066 103),Z6803,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2962,(R Z7848 u64 64),Z2962,Z2962⟩,(R Z4414 u23 23)⟩,⟨⟨(R Z1039 u92 92),(R Z6028 u64 64),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2321 109),Z7087,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4861 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5208 u15 15) u23 23),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1177 88),(R Z6100 u64 64),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7162 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3307⟩,⟨⟨(R Z190 u100 100),Z5347,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R (R Z1438 u12 12) u27 27) u32 32),Z6378,(R (R (R Z1438 u12 12) u27 27) u32 32),(R (R (R Z1438 u12 12) u27 27) u32 32)⟩,⟨(R u49 Z2590 49),(R Z7519 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3641⟩,⟨⟨(R u76 Z489 76),(R (R Z5540 u23 23) u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u44 Z1835 44),Z6606,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2787,(R Z7710 u92 92),Z2787,Z2787⟩,(R Z4010 u100 100)⟩,⟨⟨Z930,(R Z5770 u100 100),Z930,Z930⟩,⟨Z2180,Z6842,Z2180,Z2180⟩,Z2992,(R Z4548 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5237 u15 15) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1237 88),(R Z6166 u64 64),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u49 Z2496 49),(R Z7238 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3337⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z5380 u100 100),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨(R u93 Z1531 93),Z6426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2642,Z7544,Z2642,Z2642⟩,Z3756⟩,⟨⟨(R u76 Z544 76),(R Z5613 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6680,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7747 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4246 u15 15)⟩,⟨⟨Z980,Z5960,Z980,Z980⟩,⟨Z2233,Z6881,Z2233,Z2233⟩,Z3035,(R Z4779 u15 15)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5271 u15 15) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),Z6220,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2519 113),Z7312,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3422⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5447 u27 27),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1736,(R Z6514 u92 92),Z1736,Z1736⟩,⟨Z2676,Z7588,Z2676,Z2676⟩,Z3813⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5661 u27 27) u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6755,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u88 Z2885 88),Z7794,(R u88 Z2885 88),(R u88 Z2885 88)⟩,(R Z4326 u32 32)⟩,⟨⟨Z1005,Z6000,Z1005,Z1005⟩,⟨(R u44 Z2256 44),Z7044,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3067,(R Z4828 u100 100)⟩⟩,⟨⟨⟨Z139,(R Z5307 u15 15),Z139,Z139⟩,⟨(R Z1355 u92 92),Z6276,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2552 113),Z7373,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z5496,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1819,Z6552,Z1819,Z1819⟩,⟨(R u102 Z2763 102),(R Z7626 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3855⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5712 u32 32) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2083,Z6808,Z2083,Z2083⟩,Z2970,(R Z4430 u100 100)⟩,⟨⟨(R u93 Z1082 93),Z6046,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2330 45),Z7098,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27573 ok27573)
