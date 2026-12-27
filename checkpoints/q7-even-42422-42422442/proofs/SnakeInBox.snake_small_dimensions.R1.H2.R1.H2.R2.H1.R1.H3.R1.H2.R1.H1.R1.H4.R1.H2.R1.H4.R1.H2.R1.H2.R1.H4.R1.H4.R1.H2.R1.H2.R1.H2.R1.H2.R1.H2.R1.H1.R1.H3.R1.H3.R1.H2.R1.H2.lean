import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s40057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 9076536757075279380502) (lf 57349)) (node (lf 7969822186296669536392) (lf 95662008352814) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516147) (lf 7895990176750040891422) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 972862741730230294) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1122313) (lf 3473761) (lf 135256305746036) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 8855121781696298680336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 7896017206044386557996) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 891803996086911014) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 89619861782544) (lf 8560262135479863541828) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 7084252369413516525592) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856913489) (lf 118757658394704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657349) (lf 1008892084880957468) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864371) (lf 6641584557038233780252) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 1098963530625744908) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 1153049057083326472) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597579) (lf 3244337) (lf 101166210285606) (lf 1597579)) (node (lf 86321998758028) (lf 963869287243235380) (lf 86321998758028) (lf 86321998758028)) (node (lf 1400987) (lf 8265006123018195828766) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 13153894427) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3178861) (lf 1153022670682914852) (lf 110511187370119)) (node (lf 57727112241189) (lf 7895918111459421437968) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613957) (lf 8855401020266358947884) (lf 1613957) (lf 1613957)) (node (lf 132506789404873) (lf 140754334040102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745239183) (lf 711652308504789016) (lf 1108013059601662032) (lf 11745239183)) (node (lf 3154436111) (lf 7379454317788934766616) (lf 3154436111) (lf 3154436111)) (node (lf 16040845455) (lf 1130493675550572552) (lf 16040845455) (lf 16040845455)) (node (lf 140753663525096) (lf 1130537661385048152) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 47830836387863) (lf 900806791724818462) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 783712100693688348) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 85221681266702) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303352131776) (lf 6051198666989325418510) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 134152767569976) (lf 9463472261)) (node (lf 303139) (lf 123156241842230) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 6641611585233067819048) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 16846274670) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399558) (lf 3187075) (lf 9076843009546522525732) (lf 7379454317793767399558)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 7896107279136445759534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 140754334187576) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 963853888912646168) (lf 1140957193) (lf 1140957193)) (node (lf 3154485289) (lf 810731499434704920) (lf 3154485289) (lf 3154485289)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 140754334679156) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7895918115861830975622) (lf 864783498371137576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 1080949679992520732) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564270233) (lf 16845537300) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 7231862345302922264590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3178833) (lf 15838576720) (lf 1543626759)) (node (lf 95119098552453) (lf 963880284506996808) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 8855301938875533361192) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 1130522264732368932) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 878285499884830736) (lf 1153056755678101542) (lf 9887652997285959254020)) (node (lf 1044936279962452104) (lf 963849490866290704) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 8265042163909842763828) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210991) (lf 140754334285892) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 810733698323603484) (lf 12013723795) (lf 12013723795)) (node (lf 4362412049) (lf 8265042148516679974936) (lf 4362412049) (lf 4362412049)) (node (lf 134154513055892) (lf 1130494775330652172) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986913385) (lf 17180983304) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330428896601853558792) (lf 864785697394393132) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 7379454321087469649950) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 1071941933398343700) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 9002839851673342902292) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 237595) (lf 900815593925050414) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 7084360459103108497438) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 1130533258909286422) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 40134926016521) (lf 3162467) (lf 7231871364596804927524) (lf 40134926016521)) (node (lf 96218610196615) (lf 6641530507245635469328) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 900814488306368556) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 972868789379727398) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750407) (lf 963849490866397200) (lf 1153049061109858372) (lf 25840603750407)) (node (lf 7315234829) (lf 8855139800492854706200) (lf 7315234829) (lf 7315234829)) (node (lf 1044945627757707400) (lf 8855446067257749012544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194665) (lf 138004547862608) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268876933) (lf 756694358199435294) (lf 10268876933) (lf 10268876933)) (node (lf 64325255864357) (lf 7895963154052764991516) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 140747891376140) (lf 135804116164759) (lf 135804116164759)) (node (lf 208914457788476) (lf 91268860657676) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1089541) (lf 3424565) (lf 129753513033766) (lf 1089541)) (node (lf 1302559) (lf 1008905279020490804) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8855337962174994251806) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 13288824902) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3211631) (lf 9076680879959936892964) (lf 110510650499205)) (node (lf 31338833174537) (lf 6420223621556246741008) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 7379508373079091216430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789159081) (lf 101165472284728) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 878296495538143256) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049810471) (lf 6641602569237720039448) (lf 61026049810471) (lf 61026049810471)) (node (lf 15973728398) (lf 1130504670667014152) (lf 15973728398) (lf 15973728398)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327047) (lf 963857187447791646) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424759956) (lf 8264925057125391384604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 1044920335231418382) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 91268994875406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 13153992772) (lf 10000375941)) (node (lf 1351843) (lf 131954482479158) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 7895990182247599030312) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 16846340214) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3416479) (lf 1153056755543883812) (lf 2885787659)) (node (lf 101716168335497) (lf 7084333429808762830864) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 8855401021365870575662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 138001863278660) (lf 7584194605) (lf 7584194605))) (node (node (lf 10035389073414974177288) (lf 1008889885857701912) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362461225) (lf 8264952076524132401176) (lf 4362461225) (lf 4362461225)) (node (lf 16443449555) (lf 1130538755527983112) (lf 16443449555) (lf 16443449555)) (node (lf 974935) (lf 81372987424776) (lf 974935) (lf 974935))) (node (node (lf 963857191810515078) (lf 1008913530189774888) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813353) (lf 8855301932278463594524) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 1130494775867523092) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 8781388847497343172622) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 127557845188696) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 1008923970718318659) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 8265105207707556298792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 734173610343907344) (lf 1107986671322398776) (lf 95118293049483)) (node (lf 7181017131) (lf 8265006115321614434320) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874249) (lf 8855446060660679245876) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194347) (lf 1130522267014070342) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496403) (lf 107212853133340) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124835161132335144) (lf 8855446045267516456984) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 65426915254343) (lf 1130511268005314572) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815033) (lf 7969741112153366380552) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 963864884028997667) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703145) (lf 6420241643651337650206) (lf 106115288703145) (lf 106115288703145)) (node (lf 778327) (lf 10066550806) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 101165136543766) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 11006509092) (lf 1335429)) (node (lf 1269907) (lf 1008913530592428078) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 8855247890182446678046) (lf 2056381) (lf 2056381)) (node (lf 17181712606) (lf 1107970730551590934) (lf 17181712606) (lf 17181712606))) (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 9002758795676143108132) (lf 79791760605864921497911300)) (node (lf 1035923583082487970) (lf 8855139796094808195088) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 11953940559313576148996) (lf 7379562415175108132908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879765196806) (lf 1008885487811190800) (lf 1153040265150922822) (lf 9961448981879765196806)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 698134917183275016) (lf 15906414733) (lf 15906414733)) (node (lf 132507192107241) (lf 135250333057104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147990677) (lf 878297595452440606) (lf 12147990677) (lf 12147990677)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 16845488142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 129751768203276) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 17181229094) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 105557613084726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532541) (lf 6420241649148895789096) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 14496235547) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 3342703) (lf 9002902910864219226148) (lf 92919001391241)) (node (lf 2751766537) (lf 7895963147455695224848) (lf 2751766537) (lf 2751766537)) (node (lf 15503794375) (lf 900815587817996334) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 1130531062167699512) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6420178585566483398790) (lf 83566507876376) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 8264916047727113371672) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 1130512367248523272) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679221) (lf 1130534364192292972) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301523) (lf 1080971123556745246) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7379508363183486566428) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 1130534357884059662) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 118756785979406) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 17181474884) (lf 13221666949)) (node (lf 1351717) (lf 963875879145439267) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 8264952085320225423400) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1130494776941264932) (lf 6778560549) (lf 6778560549))) (node (node (lf 765696608578928779) (lf 3359103) (lf 1153022670817132582) (lf 765696608578928779)) (node (lf 128105521160357) (lf 8855220860888101011472) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 963869282075590708) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 1130531062973005892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724123619464) (lf 711654507528044572) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583834159) (lf 963853888912801816) (lf 7583834159) (lf 7583834159)) (node (lf 16443400341) (lf 698139315498287116) (lf 16443400341) (lf 16443400341)) (node (lf 7986798679) (lf 101164197019656) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346069) (lf 783720904101576748) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 8265105201110486532124) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1130511268542185492) (lf 2056415) (lf 2056415)) (node (lf 3326221) (lf 90169885884436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 135254426697816) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 5829855753602429288464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 783720896786710572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1107975678689460260) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731940485) (lf 878294295977984016) (lf 1153056756886061112) (lf 9731940485)) (node (lf 11611234443) (lf 8855337954478412857360) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 1080969471201902646) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 1071965573368102982) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004465157) (lf 900809546141335580) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 6641539521041959993372) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 137998105182220) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 882780299124572168) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007063) (lf 1008900885470511148) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532881064) (lf 7379472335485979164702) (lf 105565532881064) (lf 105565532881064)) (node (lf 1843423) (lf 1130493676490096662) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 17181098006) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 130852890460196) (lf 1335431)) (node (lf 10478164998020038606868) (lf 98966985687092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 1008893184392478750) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 11141341222) (lf 827459) (lf 827459))) (node (node (lf 84122371432583) (lf 3211625) (lf 7969822192339821985828) (lf 84122371432583)) (node (lf 1384489) (lf 6641539514444890226704) (lf 1384489) (lf 1384489)) (node (lf 13490495621) (lf 7896107278036934131756) (lf 13490495621) (lf 13490495621)) (node (lf 7584161865) (lf 1130537658029604902) (lf 7584161865) (lf 7584161865))) (node (node (lf 96216999387271) (lf 734172511369134104) (lf 1062968266563715152) (lf 96216999387271)) (node (lf 1062952877763674252) (lf 7895918115857467949080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15839297676) (lf 1130484879457419272) (lf 15839297676) (lf 15839297676)) (node (lf 1153054011731837160) (lf 1130531064315183192) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 17044108140563) (lf 89620801306654) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025331) (lf 7895981168451274506268) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 1130504671069667342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248944352) (lf 738667310071709708) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 118759604551736) (lf 2483200005)) (node (lf 999886538786652302) (lf 117658683621430) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 7379472340983537303592) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 16846225512) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 3375481) (lf 9002983975657512042532) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 6641602564839673528336) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 7379562416274619760686) (lf 15503909063) (lf 15503909063)) (node (lf 7315742763) (lf 1130537659237564472) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898509) (lf 864774695835664408) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 7379481339386699038744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078722576) (lf 1044920334828765192) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7852564533) (lf 1108016360619688046) (lf 7852564533) (lf 7852564533))) (node (node (lf 118207768879239) (lf 878297596123529256) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258007) (lf 864776894657511452) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509721) (lf 1130538755930636302) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 135249460641806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 135253218738246) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 1008911876090257472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516151) (lf 1080956277062287400) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 1130511269615927332) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3506559) (lf 9076770953051996094502) (lf 24740957921293)) (node (lf 1044936279962468516) (lf 8264952072126085890064) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852101) (lf 7896071253637961613364) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 1098986071620747332) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 1543675923) (lf 1543675923)) (node (lf 7583670313) (lf 7896071238244798824472) (lf 7583670313) (lf 7583670313)) (node (lf 16443285653) (lf 16845471756) (lf 16443285653) (lf 16443285653)) (node (lf 16577872086) (lf 118756383326216) (lf 16577872086) (lf 16577872086))) (node (node (lf 31337759285257) (lf 94561624227875) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 6420223629252828135454) (lf 35737953542185) (lf 35737953542185)) (node (lf 137453853360282) (lf 1130522263658627092) (lf 137453853360282) (lf 137453853360282)) (node (lf 3293455) (lf 134150351650836) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 17181769832) (lf 13355835527)) (node (lf 30239321546759) (lf 7084234350616960499728) (lf 30239321546759) (lf 30239321546759)) (node (lf 140750441906360) (lf 8264925065921484406828) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 828753601303609382) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 783715955024183312) (lf 1153030369411907652) (lf 95118293049477)) (node (lf 1417261) (lf 6346382606463792283672) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1008923970718318646) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974385) (lf 1107994370387132486) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 963859940924637212) (lf 10268876947) (lf 10268876947)) (node (lf 12148170899) (lf 7895918118056491204636) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 1130531059214909452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862694456) (lf 7969885227341442498568) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007049) (lf 1080971124496269356) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845361676440) (lf 6641611579735509680158) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826975) (lf 1130511268676403222) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 7305649325995941199894) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9076545764274534137878) (lf 90117)) (node (lf 972878684850667656) (lf 107214061092910) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 8264925058224903012382) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 1130522263792844822) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 40133315338247) (lf 3490145) (lf 17181868148) (lf 40133315338247)) (node (lf 88859811084653856798556166) (lf 5829873768000938803216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1130512369261789222) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 864770297587589136) (lf 8707836088069808390212) (lf 1171471)) (node (lf 59926403964941) (lf 7379400274593406222360) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 8855337980866691924032) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211049) (lf 138003205521488) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339658901) (lf 1008913529384468508) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987412517) (lf 756690502929416220) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 1130537656284774412) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790492) (lf 78074720927756) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1335443) (lf 3277107) (lf 11140726822) (lf 1335443)) (node (lf 103364630364308) (lf 963869282075697204) (lf 103364630364308) (lf 103364630364308)) (node (lf 2056363) (lf 8855301933377975222302) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 13154607172) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 3244397) (lf 7305793448880598712356) (lf 110512261111943)) (node (lf 3825541159) (lf 8264852992934283558928) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 882806692436803640) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911371) (lf 756694357796782104) (lf 9076897093423981297774) (lf 96217938911371)) (node (lf 7449468967) (lf 7895963151853741735960) (lf 7449468967) (lf 7449468967)) (node (lf 15973728454) (lf 747682759421771784) (lf 15973728454) (lf 15973728454)) (node (lf 7986913395) (lf 1130538760896692312) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 900809546275553310) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 7084333436405832597532) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 137998239399950) (lf 5973401673) (lf 5973401673)) (node (lf 141303352131776) (lf 82472901722126) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 135252279214136) (lf 10000343173)) (node (lf 319523) (lf 123151745310774) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 783718697763455016) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 16375832692) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399556) (lf 3219847) (lf 1153049058962374692) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 8855211853688846254096) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 7584194667) (lf 891820488761327684) (lf 7584194667) (lf 7584194667))) (node (node (lf 44531361882121) (lf 963853888912908312) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362461229) (lf 7084360455804573614104) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 140754334695542) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664914) (lf 900812295390167080) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 93696104730989123407757334) (lf 7379562406379015110684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905540248) (lf 738675560972320788) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 7305649321597894688782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 15972810832) (lf 2617368583)) (node (lf 99517145063557) (lf 1008916274136809507) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 7896107275837910876200) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 1044925283906158628) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997286160605188) (lf 734172510832263184) (lf 7969876246530466807864) (lf 9887652997286160605188)) (node (lf 1400875) (lf 1008885487811084304) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 8855337974269622157364) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960495) (lf 108862053679174) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 14161207443) (lf 14161207443)) (node (lf 7583834153) (lf 8855337958876459368472) (lf 7583834153) (lf 7583834153)) (node (lf 134154915709076) (lf 828747552983023628) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986913369) (lf 7969732104954111623176) (lf 7986913369) (lf 7986913369))) (node (node (lf 10330573028832560988180) (lf 878307491996762156) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 7895963155152276619294) (lf 4362543145) (lf 4362543145)) (node (lf 6510338135) (lf 1130534358286712852) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 1153055654958497812) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 101166076067876) (lf 1106053)) (node (lf 253979) (lf 963877534318641198) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 7379508364282998194206) (lf 1548467) (lf 1548467)) (node (lf 141302345490649) (lf 1071941933532561430) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 40134926082057) (lf 3195235) (lf 7305658340891777351716) (lf 40134926082057)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459221259681833026) (lf 963864884029079596) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911015) (lf 1130522264866586662) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 963877532305375248) (lf 972886377069412422) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 6198817661073102192664) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 8265105225299742343240) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584194641) (lf 130852286480464) (lf 7584194641) (lf 7584194641))) (node (node (lf 12147957909) (lf 774708756708950046) (lf 12147957909) (lf 12147957909)) (node (lf 64325255864341) (lf 8264898035527627112476) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068439) (lf 698140415144149006) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711431637323710524) (lf 101164465455116) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 872488965) (lf 3359031) (lf 130853024677926) (lf 872488965)) (node (lf 10551816850382935736334) (lf 1008913530995081268) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 16845946950) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325701) (lf 3244399) (lf 7969885242734605287460) (lf 92919001325701)) (node (lf 57728185999399) (lf 756683905859649552) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 7896017207143898185774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 138001057972280) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480967) (lf 783715955561054232) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 882790748243132424) (lf 130856783495310) (lf 130856783495310)) (node (lf 9224480056519836713138) (lf 1099005862830047336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371463) (lf 963877533244899358) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 8855220867485170778140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287234073) (lf 1130531059349127182) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 101164599672846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 118760409858116) (lf 11074117765)) (node (lf 1368227) (lf 900825483422728227) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 8264925063722461151272) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 2097307) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3441021) (lf 7969822193439333613606) (lf 5033287691)) (node (lf 128105521160359) (lf 7379481334988652527632) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 8855446057362144362542) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 972885282054144068) (lf 7315693613) (lf 7315693613))) (node (node (lf 79724190736521) (lf 1080953530968047640) (lf 79724190736521) (lf 79724190736521)) (node (lf 3154452497) (lf 8855247886883911794712) (lf 3154452497) (lf 3154452497)) (node (lf 14564352149) (lf 140747891343368) (lf 14564352149) (lf 14564352149)) (node (lf 974903) (lf 82472499068936) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 1080956280485314600) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 7896107269240841109532) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 828747553519894548) (lf 778267) (lf 778267)) (node (lf 3178765) (lf 9002749776382260445198) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 129756868477016) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 1080981565829988387) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744825) (lf 8855401018067335692328) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 1130534359360454692) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537246859) (lf 711647910458277904) (lf 9003074058645175894072) (lf 10537246859)) (node (lf 7181033515) (lf 8855301925681393827856) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 900825483422728246) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192090799) (lf 1044943975603830854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004465171) (lf 864780749122306076) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124825265393434640) (lf 6198817663272125448220) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 48934106488855) (lf 891797947766325260) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 8560036922513145774088) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280507029) (lf 963864884029186092) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703129) (lf 6641602572536254922782) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054815) (lf 10403102742) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 108861718052886) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 118758262374436) (lf 1597573)) (node (lf 1269899) (lf 1080959575597105187) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 864777994169139230) (lf 1564851) (lf 1564851)) (node (lf 17181712600) (lf 1130538756467507222) (lf 17181712600) (lf 17181712600))) (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 9076545771971115532324) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 6198817656675055681552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221259480481796) (lf 7896071249239915102252) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 1071947981182058534) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 1080943082922598416) (lf 1153049061244076102) (lf 87420906365067)) (node (lf 846771849111306380) (lf 711652307632373784) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1933508) (lf 1130480481410842632) (lf 1933508) (lf 1933508)) (node (lf 141303419363565) (lf 138005219033168) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147925125) (lf 810737553727979550) (lf 12147925125) (lf 12147925125)) (node (lf 93091568025198314593337364) (lf 774704901438930972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 738675560569667598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 134149814779916) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 107764488110136) (lf 1409392645)) (node (lf 10551960982613777367054) (lf 109962102112310) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 6641602578033813061672) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 14496784472) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3408241) (lf 9076689887159191650340) (lf 110511187435657)) (node (lf 7046766629) (lf 8264898028930557345808) (lf 7046766629) (lf 7046766629)) (node (lf 13490512007) (lf 963865983540707374) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110232232) (lf 1130533261190987832) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1187857) (lf 89620398653464) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 6641611576436974796824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756680) (lf 85221278613512) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852679221) (lf 1130537662727225452) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879251) (lf 774711505823563816) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 7896017197248293535772) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 1098963530759962638) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 127552879132686) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13288210502) (lf 13221798021)) (node (lf 29140078370853) (lf 963875884313002048) (lf 29140078370853) (lf 29140078370853)) (node (lf 532543) (lf 900812289283113000) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 828752501791981604) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3383707) (lf 7969876236634862157862) (lf 1155085)) (node (lf 128104447385737) (lf 810727101388193808) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 1008905279020384308) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 1130533261996294212) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731948684) (lf 878288799225069596) (lf 9731948684) (lf 9731948684)) (node (lf 7583686673) (lf 1008889885857595416) (lf 7583686673) (lf 7583686673)) (node (lf 16443449541) (lf 1130484879725854732) (lf 16443449541) (lf 16443449541)) (node (lf 7986667575) (lf 107761266884616) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 878297596391964716) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 8855401011470265925660) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1130512368053829652) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 91269397528596) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 17181638744) (lf 13355786375)) (node (lf 1368103) (lf 6198790635077291409424) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 7084333445201925619756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293082253) (lf 774708755769425936) (lf 891820483728162884) (lf 95118293082253)) (node (lf 15772000427) (lf 8855446040869469945872) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 963880277192015926) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 1130534361642156102) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836929063844724740) (lf 900805692213452828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 711654506655629340) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 972862741059141644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 7969876220142187741192) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094446217) (lf 1008900880973979692) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532881048) (lf 7895981169550786134046) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101321375) (lf 747682760361295894) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 6125057705276382412822) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 134151425392676) (lf 1597575)) (node (lf 10478164998020038606860) (lf 864790095440904244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 1080950779504148510) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 16845684774) (lf 843843) (lf 843843))) (node (node (lf 92918464454791) (lf 3228009) (lf 8560118002699601379364) (lf 92918464454791)) (node (lf 2751782949) (lf 711647909585862672) (lf 2751782949) (lf 2751782949)) (node (lf 13490495621) (lf 8265042159511796252716) (lf 13490495621) (lf 13490495621)) (node (lf 7584161833) (lf 1107976778201088038) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956871) (lf 702645109250031640) (lf 1071975465952673872) (lf 9731956871)) (node (lf 1062952877763625100) (lf 8264852997332330070040) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15839297676) (lf 10402988040) (lf 15839297676) (lf 15839297676)) (node (lf 132507124990184) (lf 1130533263338471512) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47830433718291) (lf 86865915330590) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 882790748645785614) (lf 1777753) (lf 1777753)) (node (lf 17248944320) (lf 7969732107153134878732) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 127555697705016) (lf 4630683653)) (node (lf 999903581552459926) (lf 117653516083254) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499757) (lf 7895981175048344272936) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 15838961772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 9076770951952484466724) (lf 7379382255801213173892)) (node (lf 3825541129) (lf 774698304369164304) (lf 3825541129) (lf 3825541129)) (node (lf 14430036103) (lf 7896071250339426730030) (lf 14430036103) (lf 14430036103)) (node (lf 7449960523) (lf 1107986673805738040) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973577) (lf 900809545872900120) (lf 1140973577) (lf 1140973577)) (node (lf 1071952929991475342) (lf 7895990173451506008088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761491) (lf 1130531058946473992) (lf 1761491) (lf 1761491)) (node (lf 7852564533) (lf 1130538762373087342) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 810740302842593320) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 900805692213346332) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 140747891392526) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 17181032462) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 17181491270) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 1008913531800387648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 7379562412976084877352) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 891802896575283236) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888517) (lf 3539327) (lf 1153049059096592422) (lf 24740957888517)) (node (lf 1044928033423917192) (lf 8855247882485865283600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 8265006135112823734324) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 1130537660042870852) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3422740499) (lf 783715955829489692) (lf 3422740499) (lf 3422740499)) (node (lf 4362444817) (lf 8265006119719660945432) (lf 4362444817) (lf 4362444817)) (node (lf 134154915823812) (lf 738675560435449868) (lf 134154915823812) (lf 134154915823812)) (node (lf 135805928259798) (lf 127552476479496) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945329673) (lf 94568939175980) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 6641584558137745408030) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 1044920335634071572) (lf 794717) (lf 794717)) (node (lf 3326223) (lf 135249863294996) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 134156257230956) (lf 11208417415)) (node (lf 56628540153895) (lf 7379382255796850196496) (lf 56628540153895) (lf 56628540153895)) (node (lf 565315) (lf 8855220876281263800364) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1130504672680280102) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246853) (lf 878297594512916496) (lf 972885277557784644) (lf 10537246853)) (node (lf 3020251173) (lf 6420169582758764707864) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147913) (lf 1080981565829988406) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946281) (lf 1130538759688732742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626131) (lf 963856087936163868) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 8264852999531353325596) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 1130533258238197772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338057388088) (lf 1153030365385375752) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 828746454143238280) (lf 810743601377476654) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 783713200205316126) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 891797948437413910) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 7969732112650693017622) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 9076770944255903072278) (lf 90119)) (node (lf 972878684850651272) (lf 864786796906020910) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 8855220868584682405918) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 1044920335768289302) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 22541666230281) (lf 3514795) (lf 17181884534) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 6198808649475800924176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 8855247897879028072492) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 91269867634726) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 864780748316999696) (lf 8781623064364780814404) (lf 25840603766799)) (node (lf 3020201997) (lf 7895909108658213191704) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296258756) (lf 8265105220901695832128) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211025) (lf 127553751547984) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537345173) (lf 1080953531236483100) (lf 10537345173) (lf 10537345173)) (node (lf 64324987412501) (lf 7084306414808068325404) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 1107970729880502284) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790460) (lf 6051207673089068548108) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1597587) (lf 3375413) (lf 118758396592166) (lf 1597587)) (node (lf 103364630364300) (lf 1008905279020367907) (lf 103364630364300) (lf 103364630364300)) (node (lf 2056347) (lf 7896107270340352737310) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 16845930564) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3342701) (lf 7969876235535350530084) (lf 84122371432581)) (node (lf 2751782921) (lf 8855148803294062952464) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504451858498) (lf 810743594062610478) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108608430249) (lf 1130511270958104632) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480971) (lf 774708756306296856) (lf 1153056760912593012) (lf 10671480971)) (node (lf 7449468943) (lf 8264898033328603856920) (lf 7449468943) (lf 7449468943)) (node (lf 14899789966) (lf 1130494775062216712) (lf 14899789966) (lf 14899789966)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 900806791725080606) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 7379481341585722294300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 972862741193359374) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 6051207674188580175886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 17181376568) (lf 11074084997)) (node (lf 352291) (lf 123158389325878) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 7084333443002902364200) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 16846323828) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3375485) (lf 9076897052742051069988) (lf 1138699)) (node (lf 92919941079177) (lf 6641611572038928285712) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 8855337970971087274030) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 1130512371275055172) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 1008889885857439768) (lf 5435957261) (lf 5435957261)) (node (lf 3154485265) (lf 7379508360984463310872) (lf 3154485265) (lf 3154485265)) (node (lf 16309182611) (lf 1130537656016338952) (lf 16309182611) (lf 16309182611)) (node (lf 974963) (lf 76974940848136) (lf 974963) (lf 974963))) (node (node (lf 963853893275631750) (lf 963877533915988008) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 7896071240443822080028) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 7969732108252646506510) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3244369) (lf 16509747280) (lf 4764852231)) (node (lf 99517413499013) (lf 1008916274136809539) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8265042157312772997160) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 1130531060825522212) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 702640711203520528) (lf 972878680488017976) (lf 95117487743115)) (node (lf 3154485291) (lf 1080943082922754064) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 8265105214304626065460) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927727) (lf 138001997496390) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 89620667088924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583637521) (lf 8265105198911463276568) (lf 7583637521) (lf 7583637521)) (node (lf 1761367) (lf 1130504670935449612) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 9002749773083725561864) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330573028832560971784) (lf 900814494413422636) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 8264898036627138740254) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 1130537656821645332) (lf 794719) (lf 794719)) (node (lf 3211543) (lf 90170020102166) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 107763145932836) (lf 1138821)) (node (lf 1286299) (lf 1008901984982138926) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 7896017198347805163550) (lf 1548459) (lf 1548459)) (node (lf 15101313240) (lf 1130534358420930582) (lf 15101313240) (lf 15101313240))) (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 7969741127546529169444) (lf 79790579942186610048679940)) (node (lf 127005338427527) (lf 7379400270195359711248) (lf 127005338427527) (lf 127005338427527)) (node (lf 1459205866317692932) (lf 1008900880973873196) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781959) (lf 1044926383417786406) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961376916589078724614) (lf 1008885487810928656) (lf 140750776565830) (lf 9961376916589078724614)) (node (lf 130303739125925) (lf 6346391613663047041048) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 8855401035659521736776) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584161873) (lf 138004682096720) (lf 7584161873) (lf 7584161873))) (node (node (lf 99516339626117) (lf 878296495940796446) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 8855193845887406506012) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1130485979371716622) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 9395896332) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 134151559610406) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 1080962877555081268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 8855401012569777553438) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1269840) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3285391) (lf 8560181053094384680996) (lf 110511187370117)) (node (lf 57727112241161) (lf 7084306408210998558736) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 8264952088618760306734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461608) (lf 1130522266074546232) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 810737553325326360) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 7379472332187444281368) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 1130511267736879112) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 1130537662458789992) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 810733698457960476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288921) (lf 1130533258372415502) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 108861181181966) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 127556503011396) (lf 13221601413)) (node (lf 1400995) (lf 900825489529700416) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 8855220874082240544808) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 2097403) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3506557) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 128104447402121) (lf 7895990169053459496976) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852103) (lf 864790088797044788) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429734148749317144620) (lf 1130522266879852612) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79724123619464) (lf 1080971123154092056) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583686697) (lf 864774695634255896) (lf 7583686697) (lf 7583686697)) (node (lf 16443400389) (lf 140754333794312) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 90169080578056) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 1080971124227833896) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 8265042150715703230492) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 1130504671472320532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195149) (lf 9076536752677232869390) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 130856380121176) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 1080981571400237142) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 8855446054063609479208) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 1098968479434702884) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988683) (lf 878288798419763216) (lf 9076897063737167347768) (lf 11610988683)) (node (lf 90068884478223274941366282) (lf 7896107262643771342864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 963875879145439286) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175194343) (lf 1130531063107223622) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944596496389) (lf 864776894858919964) (lf 15944596496389) (lf 15944596496389)) (node (lf 11216124835161132302352) (lf 6346391615862070296604) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 65426915254295) (lf 1130512367516958732) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 9002758780282980319240) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094462601) (lf 963877534184423468) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973658265) (lf 774706000950558750) (lf 101716973658265) (lf 101716973658265)) (node (lf 778271) (lf 16845553686) (lf 778271) (lf 778271)) (node (lf 3490073) (lf 134150485868566) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 127554355527716) (lf 1138823)) (node (lf 1286173) (lf 1080959579020197934) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 900806791724974110) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 11007123492) (lf 843877) (lf 843877))) (node (node (lf 79791760605869320014209030) (lf 3424615) (lf 1153012775078117412) (lf 79791760605869320014209030)) (node (lf 1035920284480454790) (lf 6346391609265000529936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646789) (lf 8265006130714777223212) (lf 1646789) (lf 1646789)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 1080953530431176720) (lf 9076897071433748742214) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 7084261376612771282968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1605772) (lf 698136016694919176) (lf 1605772) (lf 1605772)) (node (lf 141303419363561) (lf 17181925456) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 810734798842003486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 7084324429206577840156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 1130493675953225742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720439936224313406) (lf 135249326424076) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 108863999754296) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 109964249595958) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 774711498508697640) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 16846094424) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 3482023) (lf 8560262117887677497380) (lf 110512261177481)) (node (lf 31338833158153) (lf 8855193839290336739344) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 1008901980485500974) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992018976014504) (lf 1071957876786708536) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9346855575561) (lf 83567380447256) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458745999) (lf 783709901670432792) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271052884049936) (lf 137997836746760) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 958565) (lf 1099009161364930670) (lf 958565) (lf 958565))) (node (node (lf 87421443301511) (lf 878296496611885096) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 8264952078723155656732) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384921) (lf 1130537656418992142) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 118760544075846) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 963875879145463872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 963862685005824040) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 1130504672546062372) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3408255) (lf 972868784883367974) (lf 15944059559947)) (node (lf 128105521160329) (lf 7084360451406527102992) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 1080962874132054068) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 1071964473856475204) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731948680) (lf 756694358065217564) (lf 9731948680) (lf 9731948680)) (node (lf 4362444841) (lf 1080947480969265176) (lf 4362444841) (lf 4362444841)) (node (lf 14564237461) (lf 698140415009931276) (lf 14564237461) (lf 14564237461)) (node (lf 135805928259798) (lf 108860778528776) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346057) (lf 810742494416699427) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655849) (lf 8855446047466539712540) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 85222083919892) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 129752305074196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 134155988795496) (lf 10134610055)) (node (lf 30239724216359) (lf 6420151563962208682000) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922748) (lf 7379481350381815316524) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 140748495478820) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537279629) (lf 774698305241579536) (lf 7969885260326791331908) (lf 10537279629)) (node (lf 11745452171) (lf 5829873772398985314328) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 1008916274136809526) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 1098987171132375110) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 900827138327379996) (lf 86321931657363) (lf 86321931657363)) (node (lf 7717953587) (lf 7084261378811794538524) (lf 7717953587) (lf 7717953587)) (node (lf 103366625961301253300994070) (lf 1130522263121756172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862825560) (lf 1153029265873731592) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307280490633) (lf 1080958476085461027) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716906541208) (lf 8264916051025648255006) (lf 101716906541208) (lf 101716906541208)) (node (lf 1827031) (lf 1130504671606538262) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 6789140491931134230550) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 135250937036836) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 878307492533633076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 7379562407478526738462) (lf 1466523) (lf 1466523)) (node (lf 876611) (lf 12349300792) (lf 876611) (lf 876611))) (node (node (lf 110510650499207) (lf 3309929) (lf 9002839860469435924516) (lf 110510650499207)) (node (lf 31338833174565) (lf 7084261372214724771856) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907571875973) (lf 8855337969871575646252) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047028777) (lf 1130538757541249062) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938927759) (lf 878287699444989976) (lf 1108004263508508752) (lf 96217938927759)) (node (lf 1433647) (lf 8855148807692109463576) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 16845438984) (lf 14966907023) (lf 14966907023)) (node (lf 140753663541484) (lf 1071975468972752984) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 17044108140551) (lf 864780749256523806) (lf 17044108140551) (lf 17044108140551)) (node (lf 101716973625493) (lf 8855211860285916020764) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 891797947900542990) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248813248) (lf 8560027917512914272268) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 129754720993336) (lf 4630814725)) (node (lf 999903581552459918) (lf 117660831105078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499741) (lf 8264916056523206393896) (lf 499741) (lf 499741)) (node (lf 1876069) (lf 16846258284) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 8707908128071660404772) (lf 7379454313395251101828)) (node (lf 7046897705) (lf 7084324422609508073488) (lf 7046897705) (lf 7046897705)) (node (lf 15503777927) (lf 8265006131814288850990) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 1130538758749208632) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 900803493190197272) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 8264925054926368129048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990867) (lf 1130533257969762312) (lf 1990867) (lf 1990867)) (node (lf 16443662517) (lf 140753461534830) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532423) (lf 878300894658461736) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 963856087936057372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 698140415546802196) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 6125057700878335901710) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 14496235600) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 1080969474624847936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516143) (lf 7896071247040891846696) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1130512369127571492) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652990688889487364) (lf 734170311808974864) (lf 9076897053841562697766) (lf 9887652990688889487364)) (node (lf 8560118005452542083208) (lf 864770297587744784) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 8855301945472603127860) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1107993270875504708) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 783712101566103580) (lf 10134659219) (lf 10134659219)) (node (lf 7583834157) (lf 8855301930079440338968) (lf 7583834157) (lf 7583834157)) (node (lf 118761350267028) (lf 1130493675819008012) (lf 118761350267028) (lf 118761350267028)) (node (lf 16577773782) (lf 134149546344456) (lf 16577773782) (lf 16577773782))) (node (node (lf 48932092846101) (lf 107213926875180) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 756691602441043998) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 1130531059751780372) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 17181081620) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 135255768875116) (lf 13355901063)) (node (lf 56628540203047) (lf 7895891089861657165840) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 108203214782563847118569510) (lf 882796796832153638) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11610988677) (lf 810737552788455440) (lf 1044942872669454404) (lf 11610988677)) (node (lf 3020251149) (lf 6641530511643681980440) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906181) (lf 1080987063388209206) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946257) (lf 140750777180230) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537312403) (lf 963877533110681628) (lf 10537312403) (lf 10537312403)) (node (lf 16308920467) (lf 8855148809891132719132) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 1071941932861472780) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693417238545760312) (lf 972852292208951304) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972861642219094152) (lf 95661135872035) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 7084333437505344225310) (lf 499763) (lf 499763)) (node (lf 53332555800657) (lf 1130512368188047382) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440927) (lf 8560027923010472411158) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 1153056754604359702) (lf 155659)) (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 11584834534455200006170) (lf 810734797969588254) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457315920) (lf 1130531059885998102) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40133852274697) (lf 3539297) (lf 6789149506826970382372) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 6420169578360718196752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 864785690750533676) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 137999850012710) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 864770297789153296) (lf 1153040265016705092) (lf 25840603750411)) (node (lf 7315234853) (lf 8264843990133075312664) (lf 7315234853) (lf 7315234853)) (node (lf 972888033719779464) (lf 8855401031261475225664) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722695761) (lf 138004279394384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190661) (lf 1080971123422527516) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 7379454319987958022172) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1130538755796418572) (lf 118211661586583) (lf 118211661586583)) (node (lf 208914994659388) (lf 90169349013516) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 127554489745446) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 1008905283517022260) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 8265042151815214858270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 13288128539) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3162479) (lf 9002893903664964468772) (lf 92918464454789)) (node (lf 7046766631) (lf 6346436645261274316816) (lf 7046766631) (lf 7046766631)) (node (lf 12027664485213765386246) (lf 7084360467899201519662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789388457) (lf 1130512370469748792) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222795) (lf 774702703288090648) (lf 11745222795) (lf 11745222795)) (node (lf 25841409253391) (lf 6420241640352802766872) (lf 25841409253391) (lf 25841409253391)) (node (lf 15973531790) (lf 828747552714588168) (lf 15973531790) (lf 15973531790)) (node (lf 16443662547) (lf 1071984265065775208) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 900827138461597726) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 1130522263255973902) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 90169483231246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 108864805060676) (lf 13221568645)) (node (lf 417827) (lf 131952334995510) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 7379481348182792060968) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 16510050422) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3391869) (lf 1153055656032239652) (lf 1006739467)) (node (lf 128104447402149) (lf 783705503623921680) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 8265105211006091182126) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194661) (lf 107762542051396) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957257) (lf 1008895936929988632) (lf 5435957257) (lf 5435957257)) (node (lf 7583686701) (lf 7896017195049270280216) (lf 7583686701) (lf 7583686701)) (node (lf 14564352197) (lf 1107970729612066824) (lf 14564352197) (lf 14564352197)) (node (lf 974951) (lf 78074452492296) (lf 974951) (lf 974951))) (node (node (lf 963857191877664902) (lf 1008898681950724136) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737953558581) (lf 8265006121918684200988) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 747682760227078164) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 8560027918612425900046) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2097232) (lf 2617434119)) (node (lf 125906229502117) (lf 1080973872671359048) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 8855337967672552390696) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1130533259848810532) (lf 1892455) (lf 1892455))) (node (node (lf 9731940491) (lf 878287698908119056) (lf 1044936275599687736) (lf 9731940491)) (node (lf 3020251147) (lf 7379562399781945344016) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852041) (lf 8855401024664405458996) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143666995246) (lf 972886381565771846) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 85766403702812) (lf 1220629) (lf 1220629)) (node (lf 7583834129) (lf 8855401009271242670104) (lf 7583834129) (lf 7583834129)) (node (lf 48934106587159) (lf 882790748511567884) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986815065) (lf 1153011673687425032) (lf 7986815065) (lf 7986815065))) (node (node (lf 84122774184073) (lf 900827139401121836) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 8855193846986918133790) (lf 3825541145) (lf 3825541145)) (node (lf 6510338079) (lf 1130538756333289492) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 91269531746326) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 108862657576996) (lf 1204357)) (node (lf 1302683) (lf 1008901980485607470) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 8264952079822667284510) (lf 1548443) (lf 1548443)) (node (lf 140752589668568) (lf 1130537656955863062) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 79791760533807327459983364) (lf 3260771) (lf 8560036937906308562980) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 8264843985735028801552) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953940559313576148996) (lf 1080958476085542956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 1130531060959739942) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448974183116652550) (lf 1008895936393117712) (lf 8560262136579375169606) (lf 9961448974183116652550)) (node (lf 130303739125901) (lf 6420178589958019465240) (lf 130303739125901) (lf 130303739125901)) (node (lf 1486246156182241290) (lf 8855446079352376918102) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13577312605488510992464) (lf 138005084799056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537312389) (lf 783715955963707422) (lf 10537312389) (lf 10537312389)) (node (lf 93089501971846011145191444) (lf 6420241642551826022428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 10403037198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 118756651761676) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 135251071254566) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 105564055535670) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 8855446048566051340318) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 2056272) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111941) (lf 3309935) (lf 8707755005684329529380) (lf 110512261111941)) (node (lf 3825541157) (lf 7379454313390888255504) (lf 3825541157) (lf 3825541157)) (node (lf 14430052551) (lf 864786790262161454) (lf 14430052551) (lf 14430052551)) (node (lf 8855486620552901755048) (lf 1044936279022436408) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745353871) (lf 810731500307120152) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 7895981166252251250712) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 891797947497889800) (lf 53331750363153) (lf 53331750363153)) (node (lf 958579) (lf 1130538761970434152) (lf 958579) (lf 958579))) (node (node (lf 84023517546404981246148614) (lf 1080950779503992862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973286937) (lf 1071941932995690510) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 9530114062) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 135253084520516) (lf 11074183301)) (node (lf 1466531) (lf 900825483422752832) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 7379508369780556333096) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 747687708499165220) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3539325) (lf 9076626837863919976486) (lf 11476787339)) (node (lf 101716168319113) (lf 8264925050528321617936) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 900818886352879668) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177963) (lf 1044942876092203076) (lf 16175177963) (lf 16175177963))) (node (node (lf 79724123619464) (lf 734173611149213724) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362461201) (lf 900803493190090776) (lf 4362461201) (lf 4362461201)) (node (lf 14161584277) (lf 698136016963354636) (lf 14161584277) (lf 14161584277)) (node (lf 7986896983) (lf 91268592222216) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301653) (lf 783720896249823267) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 8855337961075482624028) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 882790749048438804) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 1153012773601722382) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 134154915053656) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 5756068777307456864272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 6641611587432091074604) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 1130537657895387172) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 756694357259911184) (lf 1153055657374416952) (lf 95117487743109)) (node (lf 11745468587) (lf 8265042144118633463824) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485861384) (lf 1008911876090232886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507192058031) (lf 1130533262130511942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004497941) (lf 878307490923020316) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835160998084624) (lf 6420178592157042720796) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 65426781003799) (lf 85221547048972) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597305) (lf 7305793433487435923464) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280507017) (lf 1008900880973791267) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288604825) (lf 7084324430306089467934) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321431) (lf 738675561106538518) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 135249997512726) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 129753378816036) (lf 1204359)) (node (lf 10478020865789331144716) (lf 1080971124630487086) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 963857187447685150) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 16845668388) (lf 876645) (lf 876645))) (node (node (lf 79791760605869320014209028) (lf 3178857) (lf 7305739405685070168100) (lf 79791760605869320014209028)) (node (lf 1035923583015338118) (lf 6420178585559972954128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369576645) (lf 8855301941074556616748) (lf 15369576645) (lf 15369576645)) (node (lf 7584161895) (lf 1098969578946330662) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731956875) (lf 1080971122617221136) (lf 1044953867785797712) (lf 9731956875)) (node (lf 1062944631225090188) (lf 7379409281792660979736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1933452) (lf 698139315229851656) (lf 1933452) (lf 1933452)) (node (lf 141303419347177) (lf 1044953871208480856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 7379472334386467536924) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 747682759824424974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419248833) (lf 17181016076) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 12348686392) (lf 4630618117)) (node (lf 855771350710796430) (lf 117653515976739) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499765) (lf 7084324435803647606824) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 15570526312) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3252619) (lf 8781623046772594769956) (lf 110512261243017)) (node (lf 57728185999397) (lf 6420241635954756255760) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 1080959575597170734) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973581) (lf 864780748853870616) (lf 1140973581) (lf 1140973581)) (node (lf 855780147877691534) (lf 7084333434206809341976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890756624) (lf 1130522262853320712) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 958517) (lf 1130537662861443182) (lf 958517) (lf 958517))) (node (node (lf 118208171548823) (lf 783718705078321192) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258023) (lf 8855247889082935050268) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 1107970730014720014) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375365) (lf 130851414065166) (lf 3375365) (lf 3375365)))) (node (node (node (lf 1105927) (lf 3342663) (lf 127556637229126) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 1008911880586788928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 1008898681950617640) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 882795697320525860) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 3441023) (lf 8560262118987189125158) (lf 24740957888523)) (node (lf 828755251310133384) (lf 7379508356586416799760) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 1130534361507938372) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731932296) (lf 774708756574732316) (lf 9731932296) (lf 9731932296)) (node (lf 3020234769) (lf 7379562404179991855128) (lf 3020234769) (lf 3020234769)) (node (lf 16443449493) (lf 10403020812) (lf 16443449493) (lf 16443449493)) (node (lf 16577872102) (lf 9127460872) (lf 16577872102) (lf 16577872102))) (node (node (lf 48932092846103) (lf 810742501865848876) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 6346436652957855711262) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 972862741596012564) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 130851816718356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 135255500439656) (lf 11208351879)) (node (lf 56628003282983) (lf 6641512492847125954576) (lf 56628003282983) (lf 56628003282983)) (node (lf 140750441922744) (lf 7895990184446622285868) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 140754334023716) (lf 7986798663) (lf 7986798663))) (node (node (lf 11611021453) (lf 878296495001272336) (lf 8560181070686570725444) (lf 11611021453)) (node (lf 15772016811) (lf 6198808653873847435288) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 1080973869248479286) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080995317913796782) (lf 1130537660177088582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516071190675) (lf 963856087935901724) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 7379409283991684235292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 1044920335097200652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862825528) (lf 891787498379329544) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007061) (lf 1080958479508570156) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 8855211861385427648542) (lf 105565532782744) (lf 105565532782744)) (node (lf 14967038111) (lf 882790749182656534) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 7231862349700968775702) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 17181212708) (lf 1335435)) (node (lf 103914386137229) (lf 900818892459933748) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 7896071241543333707806) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 16845832248) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3342697) (lf 9076626836764408348708) (lf 92919001325703)) (node (lf 22542605918217) (lf 7379409277394614468624) (lf 22542605918217) (lf 22542605918217)) (node (lf 1876165) (lf 8265105209906579554348) (lf 1876165) (lf 1876165)) (node (lf 108807456308923179341512744) (lf 140748629696550) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671497359) (lf 734173610880778264) (lf 140751984590928) (lf 10671497359)) (node (lf 3154468903) (lf 7084306412609045069848) (lf 3154468903) (lf 3154468903)) (node (lf 16040648847) (lf 738675560167014408) (lf 16040648847) (lf 16040648847)) (node (lf 140753663541480) (lf 1130534362850115672) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 30238650343447) (lf 864777994370547742) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 6641611578635998052380) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 1130512367651176462) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 9002749775282748817420) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 78582687194285503361908741) (lf 3506497) (lf 130854232637496) (lf 78582687194285503361908741)) (node (lf 8191210140077751713934) (lf 123151745204259) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 8855211866882985787432) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 15973179502) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 9003056033251550101540) (lf 7379454317793297612932)) (node (lf 7046766601) (lf 7379472327789397770256) (lf 7046766601) (lf 7046766601)) (node (lf 127008023044231) (lf 8855301942174068244526) (lf 127008023044231) (lf 127008023044231)) (node (lf 1126030764565946538) (lf 140749837656120) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 5435957263) (lf 900827138058944536) (lf 5435957263) (lf 5435957263)) (node (lf 1071961176664227982) (lf 8855220865286147522584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728659) (lf 1071941932593037320) (lf 1728659) (lf 1728659)) (node (lf 16443547829) (lf 1130538762775740532) (lf 16443547829) (lf 16443547829))) (node (node (lf 711652314142883974) (lf 92369915920424) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 1008892084880850972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 1130485979774369812) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 6789140487533087719438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 15570108496) (lf 4764803079)) (node (lf 99517413531813) (lf 963880277192015939) (lf 99517413531813) (lf 99517413531813)) (node (lf 516127) (lf 8265006128515753967656) (lf 516127) (lf 516127)) (node (lf 15906676901) (lf 972867689868099620) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652997286160605194) (lf 684626312694005776) (lf 1153055656166457382) (lf 9887652997286160605194)) (node (lf 1044936279962468488) (lf 900799095143579664) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 7896107282434980642868) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211051) (lf 1130538759554515012) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 14161191059) (lf 14161191059)) (node (lf 7583670289) (lf 7896107267041817853976) (lf 7583670289) (lf 7583670289)) (node (lf 134154915823764) (lf 747682759690207244) (lf 134154915823764) (lf 134154915823764)) (node (lf 135805928259798) (lf 135249057988616) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48932092846089) (lf 864785690750451747) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825639465) (lf 7084306415907579953182) (lf 3825639465) (lf 3825639465)) (node (lf 761885) (lf 1130533258775068692) (lf 761885) (lf 761885)) (node (lf 3195157) (lf 7305649324896429572116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 135255903092846) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 8264825971336519286800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 7379508371979579588652) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1130511269750145062) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 878300893047848976) (lf 140750642348100) (lf 11611119757)) (node (lf 7315234859) (lf 702645108377616408) (lf 7315234859) (lf 7315234859)) (node (lf 119310502109321) (lf 7896107289032050409536) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211053) (lf 140754334302278) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147925139) (lf 1008895937198424092) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1130534357749841932) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 8560262102494514708488) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667668) (lf 95668450803758) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499739) (lf 7379481342685233922078) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 85222218137622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 8781388851895389683734) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p40057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c1425281848605640e783b1050a49fe0d788150fcf22b43f343af85aa140c06043ab875e102c1d5527d8416179422f8791227a08ba93dc5f5095e163a93cc5ef0c1946ae03f91aaa4ef06dc2fb8592a4eb06142af52738be218420e3c431087631f20e1c1c7002e070a7aed083203e0e347ee4f499e923d741c68f4ca4e309240258268a4df05740ca526d8b7a1832935c66504e149a62a785d8a4cf1af437b5265819a0402931c7250e81498639286610e8108f620784090be608f292fc125004d497631c8026a4b705740e052598c42188e31186f6a4af1744292489f9072227a92ac7a7112d494e06681308ebb17d42ec47598eb218ac3ae5169841e45a42ec417d82fa44aa14bc24b0d1e0a5a8dbc461236d08ee2fc823a906f236c2038843106d49461df924f91ae20be45f882ea36711948d94225841a0892926c5f30c19492e12682f1004d488602f9220a49344e41f78194a48f0ecc142524588c211ba427c7c10f4f1e9c42784a8a48714f43955241803218ea91fc67b095311f4254523d88fa01ac255523b881e1084189523984961a2c31d5237850a48d68a587c0a3d713448f552338a021aaa918c5f10a4948be164868b00e20a4a916c091100b2014915c8c30f85208645b8820a4531a7c1419227a296225a912c8c11039486e2a385d8a3d747ac90d8090a4474804430522188fa12a490fc091243b213c90dc8c10f81486678792178ec23c4a90ac4e9099e34c2909c2ef066d484675c83871bc9483e29e85d8a41b01b4292520b8c761dfc39485d8a3d711f4121880f109e0a143a684aa861f1c4c8f5830ea41313f435551eb8aa647aa903c67f0d59231e1eb83e519d50976120919f04b91ee646387b9240b21f43015203885e11a245ec8cb0ef21eee3dd88bc891f11ec24744a588fa1292900c8c1109d47fe8ff9027053640528ffc2b3054e40228fec3b318a509661208258a3f701bc05d51f980da47de0398524a3e710dc3c245498cfe1aaa187d1f30e26196c36d879b0f32182c18782110426105c210851501ee03f48fb87410b7e44e42a451f78c5618dc31c86f7004e04b419b807f0a491526108820f0b6216f40e187590a92092c345863b00360a522a4c6b3018238b47238e371a3637ac70c870d028e0eec572430f8e261e64305879b0a2a110432d80f7061e1c9c3a085490bb210648fb846e8e4f1dfc39351f7873244e48bd84270b7a03043598e2f1c4a347471c870d09b6051c57851f595e21a7455a51f38e2647aa8f8ce471c661d9c71b51ef88f6190c26d848ea3db1f3c40351eb8f3247a62f8860c8e4f1c9c2ec51e7870e191401c825a819f0bbc0678130a3cb47940a281371f5d47967c1813f1f19478e24a8514a3c3082c22b819f045d1e363a4878ca3bf220c442883ea3bb083c11d47ab8aee11e68d187fc88ef09240228663073e0b3c13740c388f2102423b40c18186002c06047a980121eac3d451db8c0a47663c991d7a27621ea3f5c8bf0fd5475612582cb0529474e3228258a3a314ec2c951218b0213022a6c54d0bb10cb6067832d026143a634691c6a197432c3b390cea1b31dcc3b490d8a1cf448487290e70ece43a2890d1d1222e1dac89051d18ee61da488e51cf82ba07128e6c4830492014c01351cb8a7617623efc8c30fbd229e46088a69b5f36c46d785d8909721e442551c9918620128e3c7250eb546961bf83f2901b16043ad47b58f6a2032068c21301a11fe68d287f88f7f200430287bf110d46e68dc87f8a38b1b7419e51c38d1e0a528e0c24b052d05860b081bea37f05740df51bd825e0cf28ddc449044546e6469887a831f063c0be8026831305e40c48026a36f0bbc19e51b5a34e18128d9c5f9041e04bc11e51b184961a4414b51af888611d23e7c8b70f9d468610691a08fc322b43f048a3916e228a8d6c8c3108d46ae348829490cf234c43351a98fe221f28d3d14310f9469646988c490db221443651a38f7621aa8d0c4430449467e4258879101546762209176a33720a445f87f2a3330bbc8b65197908e230c44c519588a6117465c51338c3e44cc45051938e6e10dc3c351918d7a1b6a468c8d111a620928c7c2ef067141d639b874b210141be31087568d6b1ad43b6876f20711ad681d877120d11ace35986210d694106820906f0ee641d28c6c7bd1199462e06986c122ed46263438756a30f064c2508562a2bf10e48af5185a27623128c1c8d52303450c8ba517f888211ba8bac43522e945f61f7846ea2f70fac89b5179849a093c213517785de0c628bac5df0e6e1e1a8b9c44d22a545c68ac8468a2df20f43f8c8c90fe145b612f916b888a0c4a8b4c1630475209e4648826a2cf121c2ec51658942009a8b1c16722c31cb42af515f8bbe1b243c4515d85de1114213515b8412177c10c5159a28620f28abc44722ab060c895515386e60efa8a8c5df0f0d453e0c58204a29b200c8a5c8c1101d21063df884091131e9c444861ea29305740135147841e08f28a2c53b0abd450e46488c6a28320ec89fc8d30ff144f646c87ff910a1ffa89dc8d311a144e61f49137887e11ba89ac445062944ce4608888a2632344469883aa25f083407f912d889208923dec7bd0fe9088e1068185044544ae1068222a25308242ee842f0431449e10585e708a208ba304c0b70409181e30485c50c0d) (ReplayFast.packedGroup 6 0x2286cc4e5099a42b2865c6910981410634184c091a719e48f548c980d64cc2461c68f0ead1f6e03187da918301d494648bf80ba4a1245bc2a9246d22d63379228915b18fc98348958ce64ac2449c06b24fd0c3e35e830e9123436486546b58d6a4102447c059261d223602e92b2910b120c94d488380d64b6243cc47d253121de03592f490eb09048e9478d8bd21e32438c6572411086610482188457082c1154231841608c212bc24104ad0956120825484b7090412d421b8412086a10ec2090439085e1048216891711ec245448d88f61232249c47b092521be1e39172846b082c11a422f841608ba116c20b04590a1e121828684ff090c13f44ab88fa12aa141c24305050a061218280895b11f4256484389be4cfa400c84310011fde42187f6906722144194839910a220a3f6c8850fd90bb641c82ec8f6720e43d947d190721f423e4c8390f911ede43c87b68f6321e43d8485590f221523ecc8790fb1216645a88588fbb22d43ee467d917e19f2414c8bf1051208e46488228f5f23243d7483591a620d2415c8d310550dde4568376903722dc40d4865916e21923e6c8c30f991e9646087a48cfb225433e461f9126187a42fc8910c3d2176447861e90b7223430f45cd90ee173241ac86f0b9920ce43a85cc904721c42e6450f90be143a40dc85b0a1d1ede42e850e880f20d420347af9066101a1bbc82306ed0bb640d82ec807f1edc01f40098f5e00223d6c7ad00111e963d280088f631ec400447b38f66002296bc06525ad4d262d89278875f07e41d752b580d64ad2948c48525214b5626a92d4a4d70924935522f849648ba921c77f248548fe035923ea3cf0adc8f3517f88c245fa196c077065944b6106912c82cb08440b2472b8efe1caa149c24b05250a461258290844308341104227841a089a138c24904e109be124826e84d70924135426d849209b2147c24b051d1afe3c086be898312142604269849209a211cc20f047108fe107823e846f083c11b5347887a4542458c68d1161475603d91d4a36301fc8d8534580ca01ac7de5343804e18b414946178362009a18dc6170dcd0c5e18b840d06354d06378871aa66f1734203933710e94cfe01d8490a4530a9c914533d8242054a99dc4f9090a16049485339808e14123fac7f5080e4cde4428834a66b0b24038829584961a2c14a533380e20b248e1481990722062983c2bd260d4aae15592aaa663090c336847d054e0c8c14188191072215c96e84aaa65f1a1c3aa522984860c8c3819228a44f489c34f532d808e13fc94945978cda165a995c66d24a9476e2f291daa6534a8c34f532784961a3c14853258bf2148a8e1c24b23854c8e930932186fe05ca988c47d26214c7e34791c6a56f11ec32192b6850b090c14252ab848619bc95552b184864b5c19592b0909f19b4427531d826a024298dc07b052d4c6633684a8a62f185c34f5315805a076c0495313824e009a988c56b09554a8612192a0892311ec321849090e715cc435c5cd10d622fc439530f8cde4aca986c6430cd21c0c34f530b8282024244fc7c9113e1a7a984c89f0f914c1e384869ea5fb07cc97e5305a46a0232944c07d2511152e2a585d8a50314742ec48b1890a01f42c684c091171b9c30f88a91186222a455c06725011f6e190867b048611f498288ab116222dc41c885310261f6c2568287035a0442982c6b70dfe1b9a3e9c8c10fa54c0e45b88aaa603203c1b5527f877615c493f92b4a5f719ec035824306464bea912c24324494bfe0fa92fd808602fa97dc6b705061b9c40c883911614be6062810e9063234c4188406a58b1a0c96252b384860a9495952f78f9220e442b84a788fa129a97ac3b125694bce0fa804301754ab603592ad256946ae12591aaa5e3079c05f52ef871629da953c06b254d4bb60358097255b4ab440c52eb88820c4a974c681238d4b9e25492e5821e1f5c42952c78d021ab2423c847118601ac963522585060db4407d225101d4b8e33d806b0b2d4b8634282cd2597140496547e391821f8a955c3b105094a9e95592a7012d4abe9578092812f090c04b52df8d6e1b3296ec5650eb108ee11d9252a5131a0c24284f725114b6e316862f004d4b6623e83bb25324ad4953d2a710a94b1632b92c4a243121434084f722414b5e33984a8a5ab017c95552d38c2a4882968c8c31116187a967c24b05294b3634184f32597195c35852c98006043a963c851247d491e121805d012f19e49234095812a000404b52c589e61aaa961c1e9239d4b0633d9220a57f11ec95b52bd8242055295dc7f10ff54ae628f8154a45748ac42352b78062124295ac2430cf60a128eac68523a948de12181d3076248dc04a52b386420a0a958c855254e0a0a957c7c9255b20e442b923ea55711f433b856909554aa68d688508b2f165c40c52a790f2205a3d3c7a710894a9634391890c6318c437b52a3a402225a950c32305054a7e23d864d0921165e41c8857095116562ca85cf0b2d4a762da91d0a5371c94330863aa5070eec9414f99805e00ac7cc52998cee15c42555297913a4a5604987c790f21f1a949c1ef00de02fa948c68d00e61302947c6550d61479e12091e6a507090c941528d838a070c007811f01754a2e40987d7916e1f5a944c58309814a1e007800b037d4a1612182a9050648d404952838cde)) (q (ReplayFast.packedGroup 6 0x2a8409f92ef02a63f949ce85530aaa144429391eb20360eac7e89017039e48a2977cfe505aa4e742a985550756402c7e892ef20354cc6337867b21594bbe0e792eea53740449a590d980e64e0486c8aa0a51704fc94550d9852a4dd27fac6810d612a86808933100e641049b142959f4e0a540fc934f21b22a84020920927563fd4058809926e2402c80482a326b53fd60fc929b201e3fd4805900905464e8a7fac1f91fea403a9d5d00f00ca404480a866d027e1c349d4c4a910a64e9e4328534a733110c895538988c608da14ac2951f4d4e1601d929e852b0a549a790d924124e640588099270a4dc6342829326e2149a9c2d20921b24d3c9cc80b1052a4e140f99388a70b403c9c29099211a0a8c9ae5385a01e3fd42b58c6320124ace151900a9feb01947fa92b31fe50a5614a8fa6a15f3fec7fa87731ff90a56857920921b24d3c038939901620a5429350af9f4e4d3c86c8aa1241240449cc80b1270a42ba9cdd39b1fe54e16804939b270a42d4153935ca70b15ac8ff8c62a15f4e14857539b80c63fe47fe82a7260d4e66808852723d24e349cd93a7020a4e646608d0b0de214c468653a7a73230929d1c3b125594d3e039929120824e8c0fc934f20154e961bc8164a6ff4044288871b01ce14a401385cf02ca104c19f901526fe40229d1c07320824d929b8c6f10d65436680890d926e24e7480853a18e2a1aaa86cd0d91f4d4a6e166807101794366808929b21b207d499850d9a742436432b92e103f2154c1d5929b2022149c33f92cb0d5602c43788fd12016402480d838b027e0c8456253a1a5364dea86cd29b241240440ff90d905aa4e2629393510cfe4a3c2af529ba02201cc82093a326c5426e94d909b054e421a550caa10a2926869c491ee821b04344d087aca73b403c262900c9fef3fe42628ff6a6e301cc82093708f5b1f5c3d64f85a55212aa3d3cf851ffa3fe47fb866d00ca00dc3d391eea6ef21944244f9b90021732550cf9b154207d40fc855320224ddc0a993a095432a847cd901126ee4e449ce4aa195424e8e0fc8553202a402c3b7901aa7430eac56b900b1fa20e2c80d539f80c6090c7e88f871fca056401987a9818e1ea2550d01126ee2a847cd939d82a648249cdcaed2733403c809856b1fc94e5e80a877320154df684c90b505564232550cf9b24124044039929121964e0429485f926ca07e49bb937d15414d96948936495432a845768adf035a1d4c800537fa6fe40629bec0b126f94e4603990409f374e44039809f1f364e5629393938cfe4b2a9c8cf9b2082195c293867f0d561c4428b4f9ba0223e6c039934a9f3740447cd934aa71f396c72e85d89f373e6c90490112522432c9be81f926c54df6805900926fa4e3c62a874920394e3e1559014a71b17e411c4f9ba0224ddc9a582990982432c33382d903f23e6a550caa115361d4c84f909326fb0ec41d99000a61f46b42465209a41201bc987904126f94e2e7e184c51f814e263d28844a61f4c3c904c06f2412003c0e25385a15a0a9c845530fa61e4df69048047008607bc9aa53779f4e4db609c8f86a6ab4d442ae530fa412003c03781c5116207b40f7930f26a94da68cb9382a6cf4e0c321803b250b226491bd1ad091d42be8568fc3211648dc33793872296225c34f93830c7e428c28890aea4134824037936900de4a14820920920220a6416682d5210e3efc84b8063260e133484c81ef0a4a4d862f885c2a6bf167c2d68b5e9f3b44fc1174f9ba6c24d7c03183210506204c3eb810f018e3e742728f9aa50b4824037901126ce07bc94980bb02664df49bb936d05923efc84d9285212d4db614c90110b8617ec847d08f1f8e3f0c7de870d26da48fa847d3850a7221848a59201271242b491f908ea7134e1c845934526314e1e03183210cde0a0a9c2d2370e1a423c33d91d325154e0e321869ea7031a24260537f8e020cac662537d80de4d9c0f7937726f74d2c80853799f8e133c7e1537789821a249bac5c326e717c42945371a02a136c806536b9f8e136c7e05367a41201bc9b3936b26d14dbe336870d09524db69118538a6d7404486c829920160b249ad5369817e07b4805536791624d9680a90130ece40729b1d01509ca404a9b0cfc509ca3f1a9afd08d09ca423a945c06306420a0c9458110a6ab426484f8767213548260379209017e4a4c0f3930f2082149c9a8867f26aa1abc38a901ea6ab195c2ae520980de0a649049355059a41049ad535da68a3f14983908ca6b73e9c807900926b3019498352b1a56248fa9aad20900de404498781ef017604cc9aa93579f4e4054807928580ca19b43869284a6ab22c49a7d0150ed2407285ec70d0e1642f2987d0130ee64052904c06f261e07bc8e7806f269e4c3c0f79208a6a71cac31d53518b9e1492904d0410a4e19fc8f581c502c648229a7d01100de0f1416c934da1964d2e80a84cf201d4c3e1e2806f20224c3c8209331a0261334807530f85b2432c86c5307a47e19ec19092b0a5eb1e5c06152d98be6451a86cd0d92156133c85a52b3a47e19ec19082a32563215c40c8282a5370af4151908ea5331a2c149528da51a42ac26290a4a51b136426690a2a50b12a4429886524ff14e42fd85c2a46f1c3485652298e160e2c5a552098d5621c432a8560a3d71c5493985c2a3a708a40e151738fc2) (q (ReplayFast.packedGroup 6 0x21448d690150fae1d84809901b09fe40343218557091e00ec7e84fc38f4e128c088810d20163f2428190130ee21dac7e14fc9a01640543b4876f203a4c7c80d4fbf8ba614927ded2a925ad232619286e6912b128c29347a78222043444a8fbd0f4e232499a85269193425c3b4876f21664c7c8584895912a23248074fbd9f7a42b428190aa9f7b13e427d90b48f4f1e9c08647d78fae4052464c10d09f6405244ac1110d2a1f5e9cb8767266640720fac46308e9066e2d6859f16cd04467d39009202204fc0fa819b021a130c44a8501201a019491f8857103219ec190828710a61f5c088810f000621448d6929f1fca0eec7ff4895821a130c0fa9359054e4052088d1d3022107d6804810d1ffa04340fa8ff88f4f13e480941f5a02204342618fc923fe4054337870d270e452c44b93832019066e804810d033607e40f981f509f614049aa42958cfe194c38886ac83eb066c0f6810d03ea3f347df41f5833607e47e590128337043446484c30336140c27d92b31f79066e03184c321364c1c84d8063202204fc05984c31fbe22543d3819b091213e40fa9331215a0a54449419b83363fea7efcab10b3e3f7a7ffd01d25d2406a7fec4fb201d3efe03284c3247e215c40c901303f23efc80a4ff9a02613e4807419ba16a4df484c83b103353fde9bb8534912b225427c9018912b42ac27a90a48f4f130c0f781ed216a42349be90990ede19bc0318769217242ec3d390b7112a0cac38090ab050613d48a590a721493f2e7e5810d0b36122428290150eda1d9c80e90e920353f7e2cd91e915653f3625190150ece1db47e1cfc30a4d3f2e8068fc9821a13d485687670eda3fe48594fc58fe244a27e1d01d0f4e406a7e0c3a10ab53efe80592ab1fc9232608684c30532232428184fb0d4a0b547df9087211a1dc43b590911fee424a7dfcfbd1f7e3f143b8876b1f96471c7e64fbd80c63ef498390aa9f7b4d6484b87710ed642c47fb8ffe919340540868299098623247ef8fbd00ce3f047e188830eb23f327e0c4c309f213d47e28fc10ece1db43218fcd1f9622d43d38fc89fbf404408688c9016e02d414c84c300c23f7c7fe908b027e1c3433684a910a6480443288970a724e0c84484ff26ba15ac2d68a7c9ffb043414c84c3202219bc7fe93870e1a205c8a58855112e48fc9c190ab203313fc8514ffd89861d9c3b68fff270e205c42a923f1ff342c47fbc7a70a4d3f7e26184f909ea3ff414c866f1ff219bc14c8fde9193043414c84c320223fdc80c8fbd1f8619bc386934511923f1427f8fc124aa4e0a464c7670eda3f347e587a711923f2280cd011021a3fdc05b80b50532130c9cd9019211604fc38680650cda12a48479201112e4e0c84484ff26ba42a62d6859f14f9429e44b9382a033404405b866f0532070c114928a9fff018c98390b29fef0a6426184f909ea3ff47fb8fc50ece1db47e690e91f953ff684687670eda424c87490909fef19bc7fb8ff99fe642927fbc66f1fbf1d9c3b68fdf1fe7190c386869f112e452c9c34fdfa15243a48534fc789521c049944aa1912e1f6e900923e852b204440b91ad10aa48fc851933f1fbd066e3b490bb0cde0a143b7914b2172225c3929383265e1c0485b410d9f4e0434038829524520434038829521b2404490482950fb604340cd807121960b24550900e9f4b05fc0b24aa1a02204fc55093572016075c8094aa1827e2d7c2b593572025268601b91ee8f4f1c94997419b80e2432c0cd80bf008e01043d3419b9ffa01c48658ff90cda0194254885310ca0b24857813f0e1a49fa086cfa72012043414a92090fb63f9491f8857103219ec032819b271a26820cdcb5f033606b41908286821b04349c8900e93432684612819f19e526860d181a1182921c68a58284821b3e9c90487db021a4e6c14a887123fe2a82438c10d0fb60a649ad419ba71a2c5a086c7db052a48248088073270221c406080bf026600a4023804100864e347f280611f4a268461289a5033604340638f869343018480a9009033206847c3900d0486297c06389a09f4b018449e90091f0e40649cf80c706561f540874fa19642318c0d08be095432c8463181a318a521c680892090fb601cc9c084c10cce0a644388aa12012018480a9019201a190c45a4aa1a022482414a87db26ca01cc9c084c10cce0a644388aa102a6029c31784850aaa4dfa550c073017601049b68a7b15da068c56f489386420a0a438cffd1fe63ffc031832b0e020a0c409914b2606225c98b86e68fb70a5480887db10e23ef403890cb27164de402382cd017d21c690487db1f4a2a8414a901100ce3f1c9c88fc3271619ec32b8871018204cc7fa85c30d663f342fd86f90ae212b4911853690e348243ed8fa520220a545508fc727224e2c2aa8fa102b23f0c14c82d51f7e073c4498fcd0d02149c8f588709f8f4de47e3936b2522154c7e687611f951f6e14a87db1fee01c4914c2cd21b302fc020815301813fde3ed8071269a40423d6c7ad021d1f6e14a9229018204cc94d90d91542482480885c30bf64bbc2628ff70fb64e5484447db8182054c8088133273a4b2c288867f202e1f6c80c4ff780ca1acc37c8ff71fe6195c965867b1fea19fc8008fff0a6e0cac430914b24020a1c3a984aca5df43648075229a5360b5480590112412436494d82d5052a) (ReplayFast.packedGroup 6 0x242a75c26d0492189c01354e988a211a2a73d4e30a025396a72829b0562348aa72ce4f054a347aa71d4e305660a9c72754e39cc60a6c74654e1816a0b6aa6fd1ad253d53763369220a9b7084410989d313a2009aa6cc1a10459535e36786d50c7553562ed91710f11534e126824b066d53462ee9418a99f06ec0de8026a99b125428954cb8a7616cc2ae54c98906144aa63c5e528c6475c30142398bee06dc11c54c58bee06dc8ee54c38bba52b2a60c5dd295a46a430154bf8bba52b48d48604a97b1a8425a8504a97703ec11354b9846252de8dc8602a96b16d4a4f54b3a27644fc22f948704621b74081852aa96317d429554af8a7617d425785b324f6164493ec743032e49f2a56c43901b2086aa55c09b02a952a60c183aaa94f03d4a52433f8162055a19dc33f082a0ceaa52c185044152162239484a9471bc419e54a187ba0f4c667549f830a1572a4ec6950ee9526e07a8220a8a30dcca2854998dba09cc2308338a92f176c8c954958a860592a49c46122f952462218222a91f10fc1f58472a91b01dc147548b8e6e1de2a44d1ab0a4d521e22f85ed0f250e56219825307be0e52a42c183044d50e60b39438a90711848bd46318c5618c2a40c3a10e8120de3a58373106e1e42a3fc28907e922f645e9346a8fb1e5489e8234a8f71cdc892547982064712a3bc65f04d551d646b88cb280217143c454738e6e47caa38c0f5234151be0c581faa8db114ca23c5e9288d51ae3a4946988a61e42a33c86d0aed519689d94638bca5002a2fc0ef28bd51863708792a8bf0394013545d822e0342a2dd1850f0951662f694008c271e6c309545781ee055a896d12d225601240748175004d51561b99442a8a709cc1de5443886e510aa28c4570bd606b43a68235077e513e41787fca89b1a2c14853f588924fd2a25d13b0f2551263788338a88f1d243c85445918a464aa21c3931052232c3c35441887a177ca1fc6c10f1150f62209408a87714ec2c8524fa49e0ef2a1cc72d075150de1b9874b04ea0ef441788d7280150d63a58cf2a86716fc30654318b7247a2a17c18b075150b62df91e8a85701dc01354298be2183aa13c0f70a2d509646688390bfd508e36b80f7063150863cb9272a83f167c303541d88be1e44a0dd13d046150660b78218a82f2354a0ad1432325504e0c8912aa82346143c3540f8ef250363dd88d6a81720cc46c540988c211d2a03c461067950163a98790a807068c1df540188b21d2c3c853ff86e620c29fcc5ef27f14ff62df860ea7f70fbc06153f98b62183a3f4c685052107863f481e090db21b446c53f78cc609aa9fac0f304491fa63f887e8a7e7013c13453f18cb209aa90ec05d09aa19ec049921d09554fbe3289356a7db19649f5c04504d94e4627d9390a7d3016409d808ca7cf07649aa88050129452603a9148a7cb051c04a53e38cf60a0a9f0d357028248b29efc61505054f7603b8ff8a7b700bc0a0922d27794f660a08094a7af19bc32293d58e1a1a7a9e9c6590d593f7e03b8fdea78700b49e153d1809609b212ac38704a94f3e261848ea79b0ac4327838d011a4f2e402825aa753013c9d450878ca2421a9e4c5f7228d4f1e005826ea78b0b1c13753c389c2123a9e0c04f0cc60e8c13753bf8c864dc29dec64526ad4eee32193b9a6e202429dbc83d08d14ed633684d7005e191444f53b38062024a955c6450cd21c0c9559356a63b00ac02c931ca7630b0c8d553af8b0613c4865489f913e02429d6c57f0afa1762404c80904b53f1e3348fc6a757193c9ab47d7858e1f5a950c67525414ea6168865927430e74137539f8caa1aaa9cec651091d4e6e339802b028648829cbc173102b1f8440a53958cae4e2e27e86b0a6ff0ec4629537d81224de691a8282a6ef4dc404953758d0613dc3585371a46e1f0a9b6c6850d614dae03d87d6a6d31a4414953658e1a133c34f53638f4a4d763e580dca3f707bc8fd535b80da052c0f780baa6af00d41828258a6ab00ec9a7c38704b54d36281804505a64a4a9a5c56509594d1603383b105094cfe331826ea14b429444c5331888a45da994c65909f64c5e34186b0a62306cc0b2530780de07b405f52ef80e21f5a972c65904d94ace2309138a557472444c869e8ebb14ec3ae52a9807a19442478387109a1ed412d529b807a4a663289236a52301ac33d92a0a5171f6c401527f95421a7a8e9c2b309be474a914c063064219bc91252238df21aaa904c53f02c947ae33f93a0901320243f08172a3a71944874c25921b3467c24750bb8cca09ba85cc1990f4942de5768a7b03422a7a859c44108de105418c50b18cca09b2857c06f03da02e2856c04504d142ae2fa8528a14f17d42c750a5a392096a851c07309f602f284cc5f923b9425e02385010179424e1d88c54a11f111c895508b807a1914844d2850d3d421e01e848e9fe719bc7f94fcd9f9a46c280cc66f055a0a0a80ac5fb0f41403e02e82ad2629403633d806b06464ac27ffc03b09193ff636b871a9ff719b426793a89ff30ccc34591c09fbf0ccc94c4fcd825e070a7e5d36913413e9e0349310821b04347d345398b5a14e27e4c603104621f27e1c06525ae0c9497247a78ab20e9a17bc2f70c7519de2e7852882230594013410d822201c408687a71f860b2433b87d78d0a4b3a33bc06509864ccc80e86770952)))) (q (q (ReplayFast.packedGroup 6 0x35f46b3c091246a4a82438c08d1abe35bca7e8d2f0422084c26e84e71ace35cc8e695370aaa4a247fc8d7d1aa235540e69304811b53f46978211042600ac74f8515239a02347428e4f09ce3a242aa92891b8e37cc02d81cd279a154c74b408da9fa3a7c69785152a6e00ac02e93bf1e16139c78e953522424a240468f391c161f0433c83bb10e154de6978e6d0a2d54d678e8555251237840e68e0aa77f108410985d3082e083c36e8339277e14a2a99ce8509ba39f2982c05d260a4a82a98cf0b09ba3b5274fce9f0a2954be04a950f03b637cc9448e88a33f467c9ce4e9fa9fa34bc3418517084208442078213239a13cc1898e6d2a5e017474f552f842608448e686532a5e3a7e7428e931c9e1c141828c9d0e2e3a7aa97c02b01221f1443287c122964a8435586f90a6a3c2a736c711258934be29c84210422103c1098d771a723c147468141054a54bc7938d2f1d9e47341898e6305b60c147368aa69a5f54bc793805d054a050401584dd01221f0c3e091ad2296123c30a888d1a5d54be02e82a5028200ac10882130e0a0c8c9508813102e20843e3836b01220c1426e8e63239a3b3aa96c14d155154ae108820d009e0e740fb81949d5f0aec75755299abe3a4c7408e711b2d544601580311acd4ef62e9852aa43f487c96a8abd068e2baa96ac34306a22b0a90fcab715a20d7456451ed8ce64882729c2b10576394a8a6d1ed01b942e68a692a09ff300bc0158d5a9f330ac49f74d2f8a3e36a268ac05f243e4b5247ac3370ded14e67fc85390422084c69591cd11ea344468f8d33060a00d415993bd099e201c69787cf0a3e542c68a48f5881e108410982110a7234ac8e683131ff2130c10784eb057e13a426b94fd1e0235bc7cc90111dc6090418293bd0a3e4e04401880b02a236842c187c711ea2a5406380591bfe42e49f44ff98a7208441098ff9239a34ae69584e309d23b1a695cd3309b634aa7fcc5390426083c7fc8d111a7e347c6998703060a0acc9de8145100e2084a7b836b1a2a0c749dfc15702613fe6108821309d60afc27184e909ae53f47638f011ade3e6478590111dc6120c3818305277a201c40588210f8e0dac1918e8504964ebc0138dff00a2543c6ea4d479e3a4c3476545399a360afc29c851729fa3fe46b98d6f0e1a351a7fcc21304224ed47fc5323aa4637da7fccd1b29fa14e49df8ff91c2a4c8ca8855278666393a7fcc2bf0ba6175c9c793db2556017402c8ef11d023fe46ce5511857e4f6c95580591e3a147c6d2550581ae1e92a7dc21104264ed68e68514a6470afc9de93db2556202c02c805b0f8e4f640e595231c16147c6c54d47a76a53ec6ad8645005e4c8c3e187c7235a2274a82869f1ace19a433584f11afa351c2c09380aa0b356c0178645091d4c8e99180910396016ca8254fb857e4ed424282110426092432f91cd004e359c014804f1aa253ec991950f03965416a918d54a9f71f0c3e391ad113a4a7c98693831b0235f4335866f0d7a36146af872524714ed610882131ad64ed4336805f239a359c0189481a9f64e0a9dfc02b2a214ed66ad8d6b25cf017c9da526f8c8642228b2c5d30a453f0e03588b49ce3031c09b8fc29cdb147c0a84def80ca4b9a6dec2b327791a5e2c0931e8a73145c2108211081e084c29c86971a2234ac32e91cd0626347c15992ab1a7e1af46a587130db53626028926e9a87084410793d9039607540df8dee8d2f0afc2cd85170842084420782130ee61db43b38697239a0c4c6a38d431b0239b49ed92ab00ba016479a8e971ff236ca6a3c2bf1b0a39c49ed92ab00be016479c8ef90a3e36da6a1c2130422473415f85591a86362473a8dbd2a0a4ef26a1c559042608448e682bf1a861be43898d4722ca4c8c6dec211041e072c0ea81db037e36f2991c09527b2051c6b751658cd2174c2eb87c30f8e1f7c44e869f0c8a356c8088dc300564e6c0ed9323271e05643468def0b1a471a6a3c2bf1afa39a46f093bd03b654126a1c65d0906084410986db0c6a459234bc5d71d463b6434b8edc8a73166c28b84890ee61db43b38d43057e14e26a1c5d71a4e350c6a386978cb61c94a40855c8a731d9c3b68031277e4adc42291ad2296480444c930d0a724e0c38686972a4e54ac02f95290b4e024aa95d52b1de91a5e02e828306a6024229cd3bf256e46b444c930d109221943b384890b36175c336866f0d2e156c29c952b9df23a0439288c28a73549c0a3853901294efe01893beaa53017c25555279ade3c2c98e851f1b41549635e92389f83175c2ae8211041a175c7e08194aa4708441078583038154861328312a4bb0844109863724b9547602f82b52a39547e154951d83be024a96dc21104264b6aa8dc5d32a3319fc3418522a61f024498787c2aa2f194ca8ac7110d5512b640b88550959544e32b84fd26d9544615f94dcaa1f016c0e6808caa1b011c021855caa17031c09b80dcaa13154c1d64ff79fee123aa83c4e90a3e3baaa82c80b0f8e4f62a81c7cd01b953cea79880aaa03472440f54ffa9fe014c0238d1ea9ff34ac0228e56a9fb051c0a08d6ea9f74c2404854f98bce52e2a7bc325026e0daaa7ac3230cea01741b5880f050553ce42584929b5f36bc19283211d2536be2e985d71b2e0c8c6d754f19cfa0c846cd54eb8422084ca7554ef816a1aa428454eda46a) (q (ReplayFast.packedGroup 6 0x1b403880732582174ca9a4d8586223612a9ac2950a553f067e094e7801601040464e0b8422084c7054fc1aa6e3f02a71c06d1f7d3f06a739535053202fc05c808d029654e4a7185031f8154e610885d30426092c06b54e7aa6a0a64a9b80bf1ab6092ca7355378ba647e2a9ac2990ba6197c136831123f20232a8dd22b26292026327838d1011541e015931d018e540608587c0a9ff0b449ba54fd854a0c840e983b127d248d413f4847908e4e72a7dc041017953c61088213049601fc01354eb8ca200f4916d22d04b152061068213020201342894d39853e0242121c211042634e2085c2430fa6452c141827f0216186c0d287a4a83b17b411853ef89a2541a9dfc63f055a1a7a9b4cd2b29023b1a700ce0124664da29dacf0b25423a129c5c5df087a1e229b7d14108d14da6046807922c94c0603f93689c0348cc91145a58b4a068470052d3899e4dba960ce37054e3862933c2a5057e3a32919c7131c95488e2e98528a43b0c84554519f8bda516489e91e0a2e736f486cd50106d53e6698488ac9e5713449cd4f1d86464c049504ebfa2e605ca74fc1d50ad6487273cc08d1aae04dc0a08d8f00da346a72fc03d0ca243649f74dd79cbe375c26484df1dcd397e7618ecf09a63b2a6ebcdd71dd5382e3138629004d375e2638f169b97133c26d8ec281af009c2428524811b023406b824b1c1536ee24285229b0b0114a7549b58e2e1ab23ecce15055e387206bc08d0a2e108420784170426083ca7d831301ae36ec3ec833922ca04c44da829929c6194ca8d84fb0d6126d609989b51bae355a4dacdcb29b51f6606b8517011a38b4a7d840f08420c4c4da8d850fb136ee06b89b5081e1084a7d83131c5a023428b8dbb1b0a34fa6ddc7d91a7f38641918e3e8fb3174c2eb851f1ad64e3c77583051b7a1c34405884b13423b0c77e8d5b0e2627da06bc42129f638b40468517082e0cdc69f80d71b5e1f647298035060a396c6de880710161f3c4258dbb134253c26ddd50b008e4b6c93387131b75396e6d483211d19394e72783211b251f662e987110a2a4b1429240d79c5a34fc0a2841708420cdc4da840f29f60c4c28b820d0ba6394c4e8895b060a035c72d8e4f1b26018c28a8529021e1f6440b8e6d1c9e538c9c38e629ca70234705cd5b0a29372e55b80a71861356e10882130906011c0134d3f936a023410882131ad6121469f8027008e145269fce2d082e108419b8d5f1a9e04fc190815311f126d669f84a3081e1084a7d83131c5a023428b8d5b22ca361428a94e3028a08441098047004e372c7058e15060a26d405a88f29c1727946ebc3051c29372e207841d099e13347318f170aa615541828f2b1bb60eb41c689d69b0b145c04686532a361c4491985149ab7128c2e98d5f1ab614546c28d770a0215242914d858536133c6a1caa127ad34fe24185149a73092402280269a67108420b8213041e04c428f8338936b084410989b3136a009a697c4a322c9349e1c48c328a7339f417ec2a52581023604685d30a46145c29c808d05fa194c388867f23c61aaa2a4c6530e221522691c0910f8646b4969848e9a2f174c438c2950a450c6e382853485fb35dc69c8f051dd653f4108821305fa4ed473142fd80be134401582b125a64f82046c539011a38da17dc4dd233e3e62046c5171a5e023428a423384663b2c26e8f00846713842738ec6840f17b4a0e408d8a2e194c1098211090a023412580270842103c2e9841d239a13cc02883130a520c6ca7e887105fa345c72983a5040e22c4100823305f60c148088e5f1a8639a43e28d1f8e0a4e9a103c40f083a0e9486585d30bae164c0cb820723610bee1068b9718fe2cb40b78dd703be372a119c40f083a0e946ad8d511ac607641c38b44840f083c0818207041a048454f8a8d157e2b5c56f843506e6117c2f682fb0465345e16591aa9a233fd42c942fd84260844242824b004e014427991cd0d220bf4165938a85fb083c0818691040e103c106841d074a47040908a9f151a2afc56b8adf086a0dcc22f85ed04620bee3fd87af05f60bf46ad48718a2e02342078421042608448e68313063653f427990cb0aca1214125802700a200a434888711ade356c6a884e7056235cc89092891b0a355402d8159039a543c9e687c11b021f8c94781af05960ed46b148718ba614a41098211090a092c0138051239a00a4207841d10e240446ea83051a2247541d28ea9070e2ae409091b09a230ac46ff950f0f86472412a92cd05963aa2438c4e7236213cc1098211090a092c0138051239a194c34881211a2239a4182922310e13446279821304221214125802700a2473432986910e0a21c41828e750e2e1aaa438c65315861c5c4388aa705624e2c72f4871881e105c20e82cb074a11c455d8ab9157a0f1c75f431b84260844242824b004e01448e684891a2234cc69f94ff0e0a0c149668d17081e10741658d27074a0e1c64287171a9502361088213011a34446998d23028a21c47058d3f064619d43828515239a347c01a830506d6207c40e91c9114e0c6c12c4e0baa6e1452697ce6d0a2921c60468d231a5e145c32982110bae084c14c82a329ca21c4693408d8a2e34bc32982110bae084c0468299054a0aeca728e7910e347349d493750ab9023628a8871011a357c02e94fd0422084c8e695371ff2) (ReplayFast.packedGroup 6 0x124436888431b5e213402c87cd122704ec04847cd8f821f1c8a5889d20321f32426cd971e16017445a4843810234cc78581330cd21c0c742805d26d11a5e1b68491090a042ca7880490d2e375442186d11e1619a438193669087147c3dac13b1b411a5e36884910c860db49b88643250a024434b851f261a3c2a34bc0591b410db6248810b0da2357c489800b009a01240258d6f028e1c346bb851f1b3a190c942930d270639a46f0866b27ce3ce475a8297063a1a5c424884d10421f243da836d012a096c23381cb23491a5e986929f10863cd434b8d469b3b083c72b8dcf0c8a3b54334869f113a1f1c04a950f03964a1c6fb4d778e1a01340a3804b009212143688e3b1b3a395c6e78d9b0c8a016404887c30f8e472444e825b0d3e0e3433586691db23b746bb8ed49b3b051c36891ef041e21343e48091012a016402d81cb250e362a6bbc6bd0e4a196c91c4d6f828e042c48980490016357c24886d11ade024404a805d00b6072c6e38df32a46076c7444d6f8216244c025804d0022357c24886d10f8e22746b78d770f8e22743e191ad090a1b4471d8e7d0f9a1c3435e8689253e4e0c74b866b0cb63a6c392863a9aef1b443e3889d27ad35be72b8e4f0c861c34337869e9227357c248848502161b4471d8211042653c428881471ade35dc04887c30f8246b48a591ef1cae39f4124888f004e01e44894d778422084c02b805d004e09247274d6f8216357c0a38491090a53c43688d6f1c76144436887c30f8e46b444e91ef27ae39f26b7c0911acf017470c4d5f8922121408580811c7600a4018802f005a53c42888e571b9e197c438831104e20e7416f4491821638ec8b284911aab00c42888e229a9f345c71d44918da238ec10682131abe359c6a781330202124417c8311109a35548084d4f9ace353c77144918922345a6b3c6d1028e359c3e1809100be38a26b3d1ad1ace47bc7114d678a2238ea6afce3b0da2002c026804b01e2357c8d684911d86345c72b81470e1a4b9a6afcd5f10a24c647144d5f8426083c02f805d00b23a046ce83330261355e8d684909aab1ed443a4d4f8da2537268bc5111d8d244e2888d9a82171b44046810b1a2e01dc4898d4f1aaa357c7408e9327363a126aac6d1011a345c03b89130216353c6aa8d572a2200ac0168d6b1afa35447e186410ab236026abc08d00ae39e436880910f82452c80c83230da219bc73c92211de1355604680571cf235dc7468f270056359a489c08d1a2e01dc0858e791bb6244c7758d771d1a00ac17e49138216345c6ed808d00ea015c73c86d11226205c3e3885501225444015802d1ad635546a885550cda3e9c6b949138da2042c68b8ddb011a015c73c89130cda4884254802b10a635bc432870d0a69244e368810b1a2e36a46ed89131c76023403a80771d0237ec9418ef90d0e36dc77e4913811a01d403b8057063a04644898eeb1d02355c80c4913811a015c73c847d122635dc746802b0cf64df2489c08d00ae39e4040820d1c02355c80c8d5f1be64f6c386802b1c9e2ad44898a9115e2024416f850b0f821f14a9588211b8e0dac0ac95049aaf023402b8e79102e1f1c6ab80909c0335bc742802b29da40626edd3ef1e0a135c7714da99b52355e0158d569b5339e4046810b1a2e01dc71d87131dfa376c6d482fd1d19376e33684d71cf21b449104db78d7a1c4c37b4d4f9a9e135c6d4c4d11e09353e77584e91dc534ae6c992d71cd1345e7df810b9cf2023404086d11c76108420b807f00f20cdc085923b05b605449118aa924662a9c1a38ab48f9b3a34749930d1cf9042e040808d00fe1f3416f807900fa015c73c8d17021636a42748da0821702043688d4f09d234ac2758dff1ade3a14780802b018e0c842aa810b1baa1f04a874d4f9aee38147468e5b1e0a00ac06384e702163c5c3e0952b2a1e376a68bc07900fa01fc02b86d11a2e35dc7028da91d1a396ca834d178da2015c03f807d00f234442e98d170a5134466d08dff1ade3a14688802b018e0c84a804d17803238ec35e865f00361a2431d807900fa01fc02b86d10e1a345c6cb8d8b1a9e19bc01580910f821f1c8a5889d25061a7c6db86410e4a36ca68bc07f0da234443e0914b270e3862688d31d1aad1f668da87888f9b023403c807f1cf2020436887cd1cb61f6403c84b302a22aba3ecc4e90fab3a141908da08f9b105c0468079084201fc19b8e79010254b2368ce3b05321b4468b92671a2221c4046807f05321b4468b8d1110e2023493380771a2e174c29586bd0da20a6420e85d724ce1f6415f82b11dd636a4731805f0276197c438808d1aee006c005802b018e48e4137826d073e0be43959327063a043c3ea87cd2a151f6615f8eae8da31b4414c86530fb221c470092c68da3174ca8c841d0bae1f6414c8871011a002c972865304de006c12486ad0da218ec6a5c73d0e5521c602588708fb31f6414c94e50d0a38744da8d4a9c3b1f64a72829905621a1473a89b58ca626d26c2c04f0ac5345e3ec8d1a9a23385415c8e3690e3197c188826c8fb3344470c807110e20a640468d850fb1344643882a31c3921c614c8fc103f254d468891c323e207e42e981ed0bae470c2c9939110e134467e081ed03f20a642e985d71a2e4b0432984fb1a224e4268bcd17258154e60a5808c9a2f0a6468b55358532))) (q (ReplayFast.packedGroup 6 0x26dc26d87d49a4702ec05e81f905b1345e08586aa8f6b00a468d87b51c76539ca71808d0a22348c68b808d0da238ec2e985230a4a04843788d11122d348e10785d304261494a9c81309a2f372c77184c91d8d1ed63da8e36911f174ca9c888f0a453446106821306220402667cec31cfa4d646cd4917841a084c08082f90422174c2eb820f199e009c68886430f8a4e3c808866d26ca1c3444b89170a56494c3ed95270a4534462e9820f1d863b1c72b866d0e1a191434f8917112e14e43ed92531cfa0ccc2914ccf841e092c7df9253063a211c32287c5109b3b0c4218e7c908f174c2eb938f1c9e210e035884c8f8b00f487447b580521ed42818d1a8f6b38ec2a491648a733b1c09f8d9a8a57404409f8d9286db00a468d431b807a194412c42178ba601b4295410b841a084c36b8100805338ec0858217098615248b2810b1c76174c014808d00f2210c294423380f234ca014c2171c761444242802929e2042c2108211082e084c18d80790a3e54cc1199531004e0ce4191912113fe1d2c723431b842e130c71d810b0d06194ca8a9222842f0c6c10b8e2886370c6c01486d11c761214a788511108e1ed469981331ace388c24294f10426084401382490a7200c404887c122964a8428f836c8f6b121401494f10f6a017402c8d968f6b105c242802929e2108419b87b50426084442380270492497418d8e3b0a221b443e28ccf1b3639f472b8321005e282404884af0f82452c99788930cf23b72667c2491c761444242802929e21b4401880910f861f048d6914b0a724e742478e5327bd211e18d810b1c761444242802929e21b4402b807d00f21ed442187c510e20b444238031261d211e6fb8e7d1daa3a8c33a88b690871a0c329871109661aaa3e2c7b506da1f1476393b5006253b21b6ce6906da3b523e2c7050a724a849d388128a73393c73e836d805e1a5a18dc21700521b440468e790636015c00d8ee329e201f403c8d1086371454046801b1cf200a471d810b0102108420b836d063653c403c833702a22b2c7368dae8637023402b8e79042e042c3688e3b1ad6152401580910f8a219418d436d8a2a023402b8e79042e042c3688e3b09e635ac01580910f8a219418d867f06da3bf218dc31b1de1085e0858539042e00ac0168d512a2215546b98ff92752358c2ac87711b0114e671d8d55042f34bc10b84a31c76042c32986d10ba61af438886db0a220be418880f7108614944478539028e3a144238d168a73017ca758538911f084c107833300ee04c23dac1470f69210e02f90111cae051c69147cd8036490210bc4a31c76042c04687cd0d7a1c4433f82168f9b017c3688e7901221f04900914b1c76042c32987cd10861a1491086150ce635f49f08d2b058e1ab438b8f3c9087128ca948daf27c51f3602f8e7901221f048a5808d00ee38fc9508e18883b0a2419b42178ba6085c37b436d8ba636dc10bc12d0a49020e3e681d9252a202a014c08322ca38ec08580290d0a174c1b6833301061492014c2170106002c046804b009a00a43688e7d1c9e3a0402f84cb10863a1210bc05d010600a471d810b0da2085c8b2867f06da0c7420e884d1df23b8c33c814726f9213633d92b0883b38ec36880830216085c8b2867f0022194c00986bd0c76002c046804d00521c9420e81471c59107602e809105fa1f0c76194df1de9085e005808d009a085c26584dd1dc5085e76184d11d8d020e005808d009a042c71d8421082e1a0c0418273042e448494484f72a2e0ce420e8e2d09ba388a20ec2731a7e391c6f583bb1961085e02e86830096012402680290022002c0098e3b0ca61b441198217083a370c6ea8843828e1a5e04892990f851076026823300ba00a4368841d0f861f048d6914b2542123c02586d11c76185432882831cd20c741b6441d81224c540a38f0086db1af438886f6842f08cc02e86d11c76373c72b8ec71d961a5c0a39315260a4f343e08ed51db2452c35e863b0e4a3b7433c888d0a3e366a041ce3b0216002c04680d30092012c041836d042e10723f1c65127cd1f363289354883b175c005808d009a01242ae42178d06002c329840f0ba61074890928909ee545c3e68529074a040c8d88121042e051c6ea90111e2237fc7548387076a333a10bc20f041a2a3454f8ad70bda117c21a82310ff61fc410d82170bba05bc57785bf14f50db6041810b001602340258049009a00a43688e7d1b8e393c3288e85028e4dc4a9740838216002c046804b009201341b680832a66042c005808d0096012402680291c76194c36884dd0466375480892890f9a19446ff8ea92a1e20149aa408389ba38ec32986d11d0a3754041808709ba130c82085650466404489092890ca23c446ff81590f9a3aa49aa83b510061f8c0d747cd85964dd21b6c00b011a01240268dcf1cfa1a5c1b681471d8d1a5e0ed86971d950db6005808d0096013472b80491b9e042c26180290da208cc82085650d0644849448edd1bee016ca878159279a1f0476c87e3251e06bc16583b51d45042e71d810b06da38dc27484e31a2d1a5e0e581cd26451246124804b004d0db671b810b1c760db424880311a2d1246085836d1a9e0db424886d10d2e1f3402b807910863a123e6c69706da12443e68e8500ba1b4428f88439b4204eca76888e8f9b1a5c321848906da) (q (ReplayFast.packedGroup 6 0x20fa858cc8d07a22cc280cc379004d403e222915d22f20dec31d4ff38ff63fcc5e34ff98876177c744918d0f113fce3f88e889f971cb41d64fc783163b8a79cc3611e713f0619c8f3d06793e86a40851685ef45e417b84269f0b0d3c1ad8c789e2f113c78b4f3d80ee4b3a79cc35b18793cd696183ac9e4f033c929916c9e2f113465a4f11819a45b2785c483090a1412782c10504613c06124839f04ce4d4a115c1ad04553bf61b0834f18953be6394863a9deb12548284ef180e20a3a775c0ff17a93b9e1b3835b19453b8e24a85c10ac53b761cb84269db311141a783671d8e332c12f8e749dab034c28b4ecf8322089a765c39d062d3b1e1b0836718d93b0e1f290449d7f11348b84eb5908211a2757c5c1293d3aa622480ff06313a8e22394129d3706b42f5822e9d27111412f888f07593a3607f82268d371a6c83c4e898bbe52b2742d15f0bbe4634a564e818dd21bb431d4e7d816e39e612f82e09ceb0bbc18a46eb8dd61bbc31d4e6d80724f321e1c4c9078539a615293049cc70174a7e4e5b827e4b4a72bc66f277d394e21894d49c9f0174a8f4e4389aa547268ac4d51a2938ee15993da9c6700f48e94e29899e3f1a711c2a72451387633693649c170b1c9b54e0589b63f2a700c4db1fe522de02e88b69bff1174a304d9b9b3614e2121c64f048537ee1a792d485f700bc17d4df78a7652d26f9c5eb29b13786016950e9bb710d4a0c4dd789d6403a12ac03904a9375615992aa9b9f0ae49734dcb806a4e726e3c5a926bd224e031889286ef091c1bb42ed848a0bb240dc47f1035143e23f850e8f6f11fc3db4d638bda358a6aac4591aa9211e21e88469b6f1a1c6db4dc380d64f8a6d7c585263d36a632c93c49b4b01f49d74da1854e4e1a43cc06910f1367623192d88ce71bfc33983250d6e1b9a6a3c5f91a8d174e32f85d29b371214a784d9780a642c26c9c2d327d9362e03f90ca9b03014c9354d7788be44fc89d8d769afb118ca624d778bda358c1178743032e164a6bac5f327f935ce2ee84350b5a180c8d494d09adf44ac11280cd031d35ae2f688c5227e44ec1188d67864a521a6b1c45f0f21357e21e85df0fe2450c10c9439268d35562f494049aa317b489f913b1a9f08bc1da87909a8f1194097823e9a7f17943014d33889244b2697c5e70b3e06b42bb91270b8e52da68bc5e30bba180a688cd751ae617623d5c7ab045d0ede89d87930f1e172c1db8830999f102418a4ab1818e00cc75f4a338bd6068411749c38bce18148ed887b0dba44fc8db8103046118462f987970c2124ee2fc8917823e451a47dc60311e3475c3c8488f8836102c12f8314909b0ce419e80cd2855211e2ef821a8fab1b5c18c47c58a2e175e2eb85288da31efc11845d7a4a601e429145d380960c4413845a58cb654921e1c0310c864ddc33680310c86169c7c2848e87830f0c20083c08b03017480c45498eba4e4229cc4f300fe14ae3ae9040892301bc0ae81e703890db610882130921096e2c0875884870e3412d4217807a48da086d2270505028e03a81c8805300a40518d1a81af0fbc16b40a38146035c085c06d2a71035e71d824301ae042c0398fbe8217539c10885d304260234288860d02161214a7880270a5238b4711841708420cdc26d84d91e2e36947448711064228342968a148217388c71984c71c51035e05194e704861b4410885d30426042c08680d71b1e105c12594d314120c8470c410da9ce08442e98213016a035c20b824b29a626dc70c83211b1d042e21085d3082e175c1078073013a01c4037809b01320cdc2c88c471f421f52051d4e70da238ec108820d0426085c26180a3011a0404688851105f2042c1258027090a1f1444782cd021a23c2085d4e704260834051808d02020be471d85111a22085c26186d1041e042c9298d33063a211c3da884c8217028c04694e71c76344410b84c30a22084c106810105f21b442108211082e0cdc086810b1ca623e447d802682171b4410b84c31c76539c051808d1a221444109820d02020be4086810b0422245c3da848509f63b3c76380270e1a2452086c5390f6a14aa051c2170986539c12186d11c76174c2eb807300e2028c050806d00de16441b68e791a22144448b810c86db105c2108337041e2aa45398a93156206843ea42178da2090c1b6808d1cf2105c038842100da0cdc2a4821700e6174c2eb806f0b22083c72d85a50faa2abc04f90b68fab37cc1908d8a8b4b1f5426784e51dcd152603985d30bae01bc2c8820f15962aa45668a97013e169453a421786da023471d854900e6085a1b6d4e7048638ec2e985d71a2214441b692db00e601c4036806f0b22043448b8dd70cfe4ef248bc213041a040417c86d10f6a333a1b6ce3b29ce084c10681010db21444688824306da54dc92e80bd01761f1424294f105b20fb43a08e431c6e1db471947c59c76084c106810105f2344408582430da2375c48b8e631d9e1ed632887c486db539c71d8213041a040436c8d16848738ec3da848506da539c03984f929e2382c96d808d048624ec08586ab1a4524ee368836d0f6a01cc27c848529ce53c41098211004e090c0468e3b0a224b6c26085831276174c0a585290a9238da49dc08d29ce1a54691814b1c4638b410789c30162136c4d18a33127634ae0cf8dea9387105c21083371386) (ReplayFast.packedGroup 6 0x27242228f01296a109c17894cf06964c3c62b8c690dda1d343ac902f064641faa5acd1d028e38ba780c26504ce0924222820f05e618ec3bf842705e2492ca6781630eb23c02508cf1107d211141f58133049e106c1bc839706262844107823b046d28464e481c50bee451c06694b4939328441a589c8aa47010405c47f9a4be08da3c1c7f90f05547e69482bd1a7553c6980944d291a50e4a78530f86a60d2c636488f8bbe10f420d888f261e45b2a8ec6a30c7553760679253063150e61a58c5726d64f8e5f293e18e96081a9ebc4af2a3140fe20d83129e230bb47884fb38f3a41ca788d3e304be40fc222846f197a3c441708685238201dc03d8237184204147d1cf47028e3eba788c44508de33bc9f1825f207e32f452b8a5b026601c47d98b5b1e2230847938105033e3e8c9eb81be9e2342649f0825f088a4f5ca6e85f71e22451a9f0c25f088a010c02093e09e23533c9258f109f6740fc038943927c60b348d8844508de33bc65e8133015602dc680952318423c9c0828fad1f723ecc7d583b509a63e8c0f78fb0a7c71114237939baa3a32f281fc44508de33bc222846f197a547c12f82d905ae04cc9f18b5b07ae40841a98321064634247d5903f0e221aa4036939b008202ea9f1c44508de32f4a8f825f05b20b5c52d81330156027ca918c211e4e04147d48fab06a60c8c1d88d091f6e3e8c38893d727c5548e52b8a5b270d547e222846f2a3b0d2c62f55198bea148aa78d4b129e154560369507017154463408756aa1f01b405e9507801a04c2920d241180554162da81fea9d753ac65a5501a50e01bc05c54fd91b2358aa78ccb5198e300ca76c5eb08be35540d69352a9d733f4a158c18853b0a7415a82a920110a767a7829d1e99539ea7382ab05523d6aa73d02705823d3aa71c45d288d078621e81e122b5537e41587eea48309d492053878bf247749c39146a857116ca1554dd80de071296ac43d25a953661eb8b5a878320bc1e054d580820c4aa65c2ef025e0cdaa5dc7430f2952d607e8026a8270bbc19b918f02061b74a09941ca947040ca51549f88c611baa3cc071259d5186147948d00f608da920c3d52041403e3bf900ea27b44f46ff40e9a2da03a4920543980e20a5aa15c6e128333c14a09d13d290d50163ff88d928b14ff6232915ca37b11948de53ef81f20c4a9f6c19f077d4f9e45388a0a7c7492c18a53e1a2da106c1d253b7810e16bc0f24ed9a89a3b62993c5ed23c14c4e07f8516a3e34d442c84f39a64e46c4147807b0b290bb675182ec9db346c4a46852685db0d9c17691651d8e3b645ea82ef22da1b04218931285db0bb41778445019210c422986d7062a097c79c91f1276d4c3e06986c1261d0bb61a780c91dfa3c5c59e8cb507a210c412f8ba9088a11a441e87f122860bb49efd15b268e059c7e553db83461d4c1e053d786f205741d253cd88621e1a9e2c79d1c994efe2e58790a77b2fd47828c78a37b1bc48de53b588260de492f9146a75f4aec782432986521e3a9d3c5f51b154e763a186dd0f294e6e12f8316a70f06c492f53778dae0c5a9bac4af0a0d03268ab80c9078a10c42298469107a0fb49ba8f3988620d8479c930517154dd61f68efc9dab211c36b8ed4a6d7312c0828be4a6d307c48ee40d5a6d22fd2064c0c901aa3b9a9b4cc2f1d0a2dea06acea301a94d9675a88daa6bf12bc29352e7a5ce32329aac6f10e3d4d4e89e822e81ab114c064843106b6323406a8bf526a61fbc3f88d51276d4d4e1ad93531735035606a931d8bf21bc498e5353908e051464683d3206d48260c5837924114c760978528a2ab093c80c40c9a2aa032406a82ef08624c72064c0d506c203248aac44522a94cbea4394792839032637c82ef088a032412f8d4f8dae0c52064c453063a10c45c58c5701924c1423488d50ff63554634932317ca17b46a75323836e351a98fd143287d4c761b38ec71db22f548b686c12627177c069930f8f1246368c68846a60b450c3f885df108e1e2406986c126614b568a187f1088a177c6af88470f12106c96a40d581aa4592179c78105e6109a973d45917e93c162f68f0481ab03547c246178dba1c6a202c1b50c2d03568dd8f170df20d3c06a8cb485db1b5c44740c98bbe111417c883d080a1fc48a18847268e1e24064864705d94b6e03680bca5b331e47428ba8a34b469466552d581a61b0418c52d396f604145d440d59752177c21883d308d220f406a92aaa58731e47448ba8a4bb497464652098362482292fc12b24bd49d62da853b24e9229676a88468d73177c3c440d5907a450c3f8844505f22ea49a38847080a1cd406a82ed8d720bb445286cc880b20f441d82091abe0dc44184329880a0ca41de52b188b608c2955d1430f114a7e0969312a53308441bc915ca52b177c21e9267043104a62cd8202824704a40915285831a52ea935cfab291a4082933d18d268d49767448bbea48303e4013523b8e5a1e1a91bc49529950a4e03d8292a46705ec0c680269cfb1aa473e522987ca0f4c5a9522788a20f949b78a32a4470eac6cb8562a3e30f8c1f28b24a3a7062c1d551c3a99e47728d2c105185d45961a7836719950bde20d840d08420bda896cb65035a2c6a890c41b081a0e9a091c123004d43a68ee91690389432e5a98cf90342306285bc3a70752013c13647ed8fda))))) (q (q (q (ReplayFast.packedGroup 6 0x6fa13ed2c3068a021459886f9258610fca098c8d08aa548410783d708aa02144f789f30bbe10f4104874b2a76456c0b383a906e2107c19488c5268e1e2439a872f2a6e235446b87af105e0bac1de86cd04fa44caa9bd4472a6d0ca622a913b10560ca4418553b8e9611544f789f30bbe10f43f787f72276233c3c793470f121b9437187350e5e222445086ccaa730b5c1708685238154de3ae8c9eaa6b01b405c52c3810a04cc63c92c30fde44ec7fc86c1196a500422c874b0bc21e3c36e85292a67145c289804d24c954c62fb823ea93f0214a4f9527997a53c61a28c94a5b34b64665549f887e53c4a4f941308ba5484a17837105ca10e410488310fde3a22a90c085277953c604292c30fde44ec65a94591aaa300c6be8cc6a9cf494c0059264a8271cb4a09808529ce0d149f754e79f0a3252a6ac463228d532e2fc8528a26f118c89b54b58d1a1d5aa09c43f293e504aa54c7bd11b10356a30845d01aa4ebca158bd4a8c32fd4a158ca2a8730d4c1a28ca2a4cf499c7445413a826021422e8345277b4ef43ff88d925cd504e396808527dd5016231917a861b1fdc18653ef9752499c96153afa75e3a223fac45504121fd2935d4e7207649ac1568f50a7c717542ae525da4ba30643f7845d227e3c129efd4e71ea24084156903aa7374e6c1a2834b18794e6e625835718f14dae8b784688f5717ac3d54ec79d8e317c1b28d08a6a706d49c65305a3663082943c10527c149060368071066d457637a92cf066d403e3f7913b28b13bf677e939a83c311141cb81e09fcf111413293ee9bd7111413294d4863f1a2c37b42ed81a61b5c8bb4085810a0c7c176846108ca308467794591bd623527f2c6f106750c7e176831f197a3f941a98d089fcb11140428fe504be10546a74fe585da0c7c9cd4f278e92081a788c43d22b50c7e0428463063e0fac1f481610696296e65a8c03233e2cf218fc0e9010a296c8d88463082a11140998f1104be0c5406187170e260b8418f85269e23021452d846329e1296e0428415088a03a452d825f062a0b6438b80c294b7296c65a834b18ad1f565df87d5108d3c0636b871c94b702142318a5a8d7f1afc31d47d581a61f5252dca5b26d60f5409f903694b74f8c9f09240863f01b479340e98f32030a042c0e91fce296c378808505da3f9c52d86dd184233bc18f8d09052e067c5ad83ed06ca317a52dc08505da3084677845901d20bbc19e8103280a507218fc08505da03a4677831f0de203a4176808519de3f9c61085ed08be0bbc19e8103280a08c218fc08505da3f9c61085ed08be0c7c52d80e905de11143cf8e4b1e220cf436e868b0de60a5ca438f01033e2354312826716b60edc18a8bc70b4a52a2788cc21020608c43fd8deb876e44bc5e3431f85da0214074831f299603a218fc88f18410a5e22f85ed26a6521a042c445010a11d20c6cf8105663d9a042c085052e37ac12580e905de11140c6831f0c5a1a2c807884d06260e74113431f852e457407440859fce0a5c1f483eb1bd603a41778133250e1a2c1468685236e0c7c08181611e22021468d8fe49e233c4458d5287888a03a414b847522bb0fa41778a111f81403e0bd908e9fcf46cc0744fe59a3a3d6c8ae82b3072e3d3218fc4452a460c7a7a5c74919f13c4622f941d0ff61ffc46c83b728b22efa780d00f247137ae222847501d2463c508c6f10f31223e22f9412876f10f4982431faa4202e214bd17f01d30bb478880e9076e0a5c610888f27350a5e1768f1101d20edc677874b0f3a421418f8296876f0fac1f48ef1051e01eca30928682c32f94592919f18ad03a678882ed02c203a461083b7111f0fb45ad919f19dd0ede1768161273503a61768161197a0d2c0b08a1101d20c7e1768cef139217dc3a58759210903a6176816118be28440b082ed19de083c65e8a5714b611143a5831f1c9a42145e38759031a03a42fb842723ba0bc4a67431f887a115412f84452062223c18f8323076e1fbc46293de942305843ce40e988360de4074430d919e1e2a0f0c30d084d058678883e907d607840b08deb142250e46258cb5167a300c0cf8fe705363f92508c06f2872312c5088b3c9bd7058422283e907d60e5c7809439189632d459e8c03010a067c6f58ded1e96109c036830b23c93c06037943918962cf4a9380851a35058622283e907d604cc0b08f01296a0c4c06791e4aa53312c1b28ccaa96b04cca919287a872312c65a8b3d180602140cf8f4a9e0311141f583e902c204cc1328397017250e465a8b3d180634aca9341618266058494381bf01720844a1c8c4b167a549c508c0851e9e0a6c7a641e183c217e44e4d1dd00ea451a0f0cea303c10636222818d01f2089a0f0d0991e0211145088f1107d20fac1e281971392312c65a8b3d175247fc042869503c2059c1d6872d268e232c3dd874b0eed27267808a11041e3c441f489c9088a0faca9494b522f2109ca98800f0eba0712a98c2f1088a492ca67815d075a1cb41a58c57171631a4a97d3472a5b2314a95d13b1aa954a60999523062e1b5c9874f019422083c78883e9139211141f5813304ca0e7405c94b5084e492c78081650b9e4772780ca11088a083c788813307d20fac13280b91e02549e6258b3d010a3474213830b1e8a05147ab4f0182663c441f483eb04ca02e41248a11041e) (q (ReplayFast.packedGroup 6 0x10bcaa155b58b6a157a93bc34f010a2f1c66d843522ea177c46288cd22761ef4a71915b1bb634140b38b5b0a7616d42af855d24c249daac9c43d2b2556ce1ed936b1bb5564e46a88db1d6b323475a558f8492092c16c4c51810a564c6288c5706e62e2c21a8209189645d41e6958eab5f098407e8316ab5b083c3ae559381aa11048be80852b262d245da8cad08ba334cad6874b07ae1b5c28b851301a612544238ce10fde1fcc2d7913b0f761dec3c786950c2d56b60428cad06a633a2ac9c0d5088245f4ac98ba9160e10dc22e83e10e6e2efc9cd83732b121e442e285cb2b1e464aacbc6210ded564e06a844122fa56bcaca94532b2545f6231917cab2710d41048b5306e645d4ac7d4a3118956160d19250aaa7118caa5c44108e9528e3a58328a8a7177cabe543988a6466aa0ec83b2276511a9d7c74b275d4fbe1ee8c20a75f11641e68373041617b46b18207106e235c08182e3105e514c19b52e78096040296cc35f2872332a398c7310e72187a92ec22f032e358c3a187492b2e331a65ac6830c7530f61e98cd282c3117422c8cb481ab30f406a81612b262e6c92e8461177e2dec22f85ed010a2ed421b820b273620dcaa382e3294549761a28ba882c303540b047f59c9a1f56725875c82c32e6c1af8bd481ab30f406a80851906460446a92e681ab0d6c61e808501aa0584ac28cda82c33a243fb88cf010a058423095a30fea103423087ef087a552c3ea47f5810a3a243fb88cf283a568a0b0d3af24ba0dcc3fa93ee81ab03540b092d908c23a243f7843d1d0a554a61ecc3d2b1e564e5cd835b178d563e042958519b60d6c6415585887a563caa1c4532887460441e919b87ba11a2646c43d2b2530f661e919b2b0a32328cdd1b3010a56b48d99542991b02146418c8d06e62e6c2ef8737079a466c6be8c9f0e9a22f4a21859b0b46059c3048c9aa4a311643a992511aa956c60b581710f6556be1f083cd16a5561604283c507de466c8d995852b5b0d146565585a3660f141f7919b2a870d149f7519b810a2e6c6468c83166210d4ac2816f06e61cdc8cd4c3daa8630f2ad5c3132b4f197cad355a98cb209baad2c7ef0fee44fc46795a4ab4f011413755a5a01e568e8ba8c0eab430bbc8c588d50ff64cbaa0ec45f0fde44fca51941cab3f1fdc4679192ab3b45d48c29446880f10f42ef82090ff61ffc8a18789268e1b041c2831905c6101aacdc6fd0f11566624a86c10a354fbe39b93eeab2f17d494e55958bbe2cf4abed57d22e9564e3f8914322b60e2c9a355918de21c72ac2c5df2b09550e0428c510e6e550aac7d5831929563641e958b889a11a28c5c43d0bbe1fc48a1918aa65f117c99747d5977e0214669873722ea499c4668c8d0f7a0bbc3ea558986e6235446b88272b0f20bc3dd8393077e07443bc55859bb63a245984e9b88ae3a6aac1c73724cd462e423918b0f1156062ef941728b142ee02990baa89f06b42f583bf289e08ba3fac2e508761fd474453af810a2ed46568c0f190611749d7525da4ba32d2abfc6550e81466e8cd8392aafb23343de8ddaaa53003c00b80b8861b177c21e830d108d4cfe025933ea61f4c3ca94557b890e120c2ad5575809601241d25567a0ba3d6409e8fb09e971d2c7a55413a82620eaa6cc74b281d52163ac90f0a45300840098100a16317b422f822e9aa3117c6a8500f88be507213ec6a109621422042c27d236602127f9d00f2af52fd6a9b8045074905869148c948193060c9e89484810b3a8c0b0808521620584064808517ea559c1ad919f1841032604280c882c33fcc1f483eb010a0582914ce851a11403e91494d89fe7403caba8ff31832308458d83d12aed55ee9148cee9fe7403caba80851d463fcc858cc8d06b633ba7f9d0b12ace0d6c7f99326a163115c64a90b1166210c4abcc46922824c9aabbc79d208955d613e9573887e4912807d157010a03248bd827d010a1184064c0c9192a33bc6108bc7201e3a22ab8c6f10a5115de2e38576aadf0bd407580d0aadb12bc2924ab1887a456c5588846aad7365c28d51f18bea47c27f2c12f1fc955a67738c9506be3422ab3cb5b06b62cc2ab2c1a3033e30aaab1c167044d5586139955f8dba040c19d5489a9120cea0b0c16106ae2fd2aaec4950ab9556e32d86daaab34d943c9555785ea0342aaac24d04960ce2a0dd48708be17b4a0d5537874a54dc1364bf596622fd48cf8c8caaa733f4aa58c2eaaa30a2c19d554fa9521e4a379c6f30dea18eaaa6c53b0b6612542ad554ba276552c36e9486aa97115c105913f227650741dc810310620b8c19e55499f0a01ec19b43b988b217b46b183b9045d551e1038b7aa7371d2c5df515da2ba30f41af8c6ca2bb0d5c1b28ca29f0b457419e427d810a09f49cd83e91f094a162239284aa8b1aa438f53bda77a31e2aa1d2671715500e3a69402aa831d2c821486d90da15caa9fc5430bb142c68588c9483c71ff43f581e2aa7b4614a7153d1aa6e4f441d2553b8dba42aa9dec45d277954de1d2866307514ed62fc93b4aa4f01f40e24f859f0a549a13ecea304f95186a308c78aa430e9c32f90b6a50f2d4c9438b1aa93f23643ff8a32a82744ec6b1427d84fa2ea40428345173509f60428f8504f94b0e8a19133908e1e244f7c0d30e5f1b0428b427d810a549ca4f8085258609f4a1c42eb80ea) (ReplayFast.packedGroup 6 0x578447c834311e557861ad834f13a1577e2d48cfeabbb03c401355db8a264b342914fa586f23e929f5c65f27d54c461bc9310959b2b1c74d8accabb304ec09f8f56abaf2a541aa9588abab1cf492155d3892a1432ae8c6570ab50036006800b0261573e102820302ee0722ab2c7f1043546e612582d6a36b442c88b84d71ef93e36ab283e307a62f727a3c5e7236904e67a38135827204d47c64f4583e607b40884135826a3d5a09cc139027a3d127d7c073008a02f27c1d1b9045d3d1e7d78f8302863d1aa5bc5e7296e08ba76ec39b1db957366438add29822ee2846cd97286e14327b1c18702ee497a15cd5cd1ec60a8415c8f689ec73d8c156908cab9b42d47bf829f21ad572e2d685a91641527eadf949eab9357247c681411ead57260a281471e89571e31d95550f9957160db85bb0b212f5e1ad8bd6ab8746b495f55618bb64f32a75c5a9157d4c4e1a28cba956f2adc9895019888e08348bc9019084d40ae19283212055527e5f78bfd068a2a72989d313293e558461b531398e631141ab8ac8956f53ac55b4bdf8dae4c4a5ecd5c317be0d3c1b08bd8ab872a5c54e834915252f7e5fe834b17bd570607a8224ab7f56fc5f4834f152956fe1a1835b152d56de2f384510da156265ef8bef06ae2a72ac3cc750b562c9aab4c45b29f155965ef83d5182555861a083451559541e2cf8b2ea947179c22894b8956f528c55b8355155153ae1ad834f06c230c2276c5ab010e14bc27654a386860d24553549f86960d0455e53ed823e08e2903c0b102a915de2bb91928c47481c33f86228d7310f43f89143108e1ae406995a4905b4fb41b99461105951d62fc8463122d51ce29d8d76a8b746143c450cb86e651820c0c1812195471e33187408e4b1c943a08621238d020e0188082900b024c40282588f9b56dc3e6863aa89f01b4a8380baa76b3604138865f0a25028ea0c80a2a25b40841dd8fe885d750641754181aaca44b207cc0f90302089a79ad4cf276a471c79a544583da4772a1bc0450171506600e801702613be68b38ef90bb11f363e680210261503628f8504a77f0b6416b80b70d554c3e22b944ea60b04b419d51f38412082c5bd51c3a83251122e4c1810b911deea06877aa34b06b4928516587921174a1b4ec78bee470a746c41327a105862248e8c81ab058406a8ec682c3058406a943d261d457621a93aea133118c84c4f0588ba3c12775cc6d04a6328a773d47724e2360428c4161a2ba035614c816101aa3b9c1b38449042a0214674842b28721cdc41e91430f0a1b04775917722c93b9e773816090df065c4374a5b8bea35da2e4c0fb04410ca689d93bf06510c06218878882c303548d28161010a51cc6778c3d19b60dcc22c84370e6e296c3c391f30b8a1724a00883711aa209c1c8830128b5296e3a584592286296c9825473997a33bc61e845919b610dc39b9419118a1e1c2e285c9106e0b94a2dd12f1929506621b93bda276528c2e59400a6a7497c9a98026a4171a34905528788321d72393c5f90e4e3a0252dc5ed11aa1fec4168795201e55841de4719a64e1ff4417941882c30354221940901aa56f4042816101860f141f78a5b250e516c38c86c1277a3c143fd914328e5518617284330f5d4ef660c84370e6e0dcca3a874b1052561a38cd5bd01860fbc52d9287078a0584a4f93bd0e320b4407f8316a8331d2c9f64719810a516c38c86dd28325182a4fc34514b5518660c84370e6e1d2cac4878e9d531b5c754545b981e467c66953ed86e60f2c9f6478b886e1e2a96cc45f293e511a8d2c0d52ad246948978d091842021466d8437192a1b24677873728b651628d2d2d9287a469406183ef06a6296a8d2d4eb234a4f8461752d981aa110ca0492d928c1565e8c886bd2b2d55a689795692b7b110c0fa55b58a7656d2addd1412b1556e62e08608a88710d4a21551d8d4e5472adbc01f003204c21dfc3cb077d56963608316a7ff11549ff55a1a31620f29f7c3c72b154cbe23084412b41101e20b875c81ab0354203808527de117c61e932f176a336c669843d08d2568e8989458a65f021461e93ef08be568c2158469107620f489f913b0fe2358c3a5932eab472f1cac08ceeab2b4614a2c4c3dab2a30f466d559587ba0f3467753ef96f6303c61093ef086a114c23491592b454cbe60c932f2af304dc807555988be55e2aa3c37307211ca63ac87290b21550e22995588e571514395539bab261e4a997c847177d4b4ea628758a4bb177cad9524f9ec2051c8334407a366101a176c77f06fa109a06ac40701aa0214230925d05da2ed45bd845f111e2efc9cd827306e60f349278d6285db11041769408a58744fc89d932e85db110423080850f320bb4ad0918d2b45497620380d5263a456e3cc943c98a31dfc90747c5885650e2203cc5101aa02142038ba9195a300c8ba959508be17b4462913f22764972203c7c5069e101a3e2c45d010a2ed4607843d0bbe041478287fb2b4a4b0a203c45d0266101c5bd92d32a8e10dc39b8f050e921fec3ff8bd1228623643c294870d821b742fa87c4880f117420395431841101e22e840722b6550e78291810ff5456e04295a3119a1ef476a44078882177c21a820908ba0214acf884722b653ac06984071e0a568c1e688c529470dcca515277895e142a628cc51010a49dc5d48cad197a))) (q (ReplayFast.packedGroup 6 0x1e9c3ce521da6d6086a901c1772621404ea32887a8f4f0fac8a7843f01460fac237841302aa040c225947528e2166c0c585b503f60ea42f281970e5a1e9c47dc5e511e3176c30147a790f621f489f913b228608d49a3944716f10ae63d383a4814723ec37886dd0572166c47880a31c5a404a812c5550a25404e2ed85e50c0621ec89d94e69f63154c1d44fa3820a55a26a5c789119a20e469f4aab88a228ca47dc5fb0f3a2aac7d188fb0572028c2fd843f08d6149c33b871b1e6a121412d86c1005245e43ae85c30962535c1bd8d4a9f4717ecb018aaa9ed311449014aab8bf61e7447d8aab05be028c21f846f2bde149a555c5fb0f3a23ec15c859b014655cc293930127be176c7168aaa959b2b3454b4f599b16149a711c105256123ee15c80a32a664a24711946f11f539e68dc86b09c4717ecb0188fb8572028ca9984f70bf642ac2e142b981460ae4711906b2ae63d6438a86ed1cf20a4471688fb229e49da7acce23229e388c15c906b1eb239e47d14f5985721114711906b08de1054209846711e2028c37c87172a66195418a868304be1ac425784b32b9e3da279ac5d10a51388e05186f91e6a559ca9990130de241ac23383e907d6513471696051c453cd62fd960320261bc4ac380a31c5a41ac1f491ab1e6a23ee7d8902511f64872711cf591f6241a4812813b1c45561e2fd96030e2a028c37c85fb0f3a119c1f48f68aacf142ca99c7150a4d3fde2fa859085730ae48a78ff6a9d701f42605243802a002c0804f839f061812912c6910c7542a664394ed192542362f387ef0fe244fc43e8231027e181235fc24f0d7d3fde15c80a30df20dfc2fd8ff70e261c543ce843f08de38b484696051eb2417483484e90bb65792846c50b2bde0b7c8464ff781460ae47fb90a92156371a854c0a30a4e1be483584672ae646c49124ff78a4e12bc7fb8e2d21513fdeab38f5920ba574c26186a91fed2bb685584c08d7f106c1bd86be865b0cb453d85a115d90ae605186f906fe41ac1f583e920261c4c38a86f1289a38b484696050572435e6cb8512a11b142c25784b3211a42a415c5013a0d60fac1f48fa388ce028c37c8f698a4e46ac9128e2d1e6b581425790a89c5b57647d148fba1ae3dfc1538f6891e3028c2fd85f929aa1e7239fc8f10c091c9e2f28d3f08a64762179c5e528d1028e05186f10a3e1bb4374852120260bcc39347299c5a051c68d47278e261114a6e80750e7e040c289849f0f9a0dec92187430e52166c2ed88fa85e7404c222906b08c611bc83584630256049410780a30e26404c22293e30a421bb48ee8513093e532439384a11d0245541798f352485539ea438793152e115454d53e3849257f239fc73f0e7a1f328c3c5c10a1541b628585090aaa154c241849b22aa0ea2809c0a30e263a8ca994f8f88a6476a53ed4c717b90cb62d58a7c81470cb42fd80a30f3a45fc05186d7014617ec3ce8467088a3e3c19686f929ba01d403b85130a2e175c24a85f52026170c2aa81faa027453cac34ffd8bb65624ab494c718291b3e2e8852281470cb42fd80a32ae61e72051cea31f1e0cb408185fb29ce3ff436080292b92478c3ce843f08de10643ae80a328de58143674ffd8e363a8c7c794e70e2e145a367c5db0d9d3e3e19685fb226e1e72767c4471d9d1b56a638bec865b58247fe832c8d9f578c1ccd4c715350cb6a7585fb20d6119c21f83eb08d60fa4b04832d0e361b040148ea30daa1b3c1cc85c30bea1d746dd85230efe12e4ae34399a3c612542d994e7245209f43ac8fc12b8e106caea432d9ffa1c6c36080291d461be4ae98f8f24ca0124288918727c60e643ae84271b8e0cb49124f8f8a2a57246cb9605202641748348f5920da3e3cb05c4e91ba949de85492772c09582683583e907d6119c2fd87172c12144caed84fd0bea170ab04c6f90a26576c32b84950bea1ac46e38685244958162d49604ac0f14fc7d256058b5a29eaa75c5fb29d6580e1f5879c85e7099c17955e5a98e2b7aa75c5fb29d61e741f486d72c05561e6e3922485e71114092820f049209941cb839f299e497c17987592bc953ae2fc85fb20d611ac8ee94eb2b0e170c2c18522ab0f17e48ee8ea3025616cc0e2800f24ca478aa75d06b025e0fa4a4684670df2581438b95d3244a572cac385a929d60d045655605a0d60fa4b01c5f92bb61c6a835c5fb0f390ae615c906aaa3f547c15d82bf1d6148ce919912aac031efc80750a586464292affc4870c6e18b43ab8598abaf10bc10d510fabae4404265910eabfb093418a55d789ae138c87a5589a98e32c25ebd58917ae0d84aeb4bd797ae2a4a835d05d1eb241a4274906a94fb167453e55fb8d8200a2afcc34517452e962d48ba4abef1a44a6b55f5a01e2daaaf9c5a9170d57c635191c08cab195432c83a6a1af0a9415f90d6ab0f0d2c1ab9586a44b41747ac906d204a051c02e8323054a429633a9224a0d741a47ac906b204a404c31f8e57005e4292af7c461236157b63a58bbcabd7531c5b948fb8bca23ec103845d08b22feaaf4c9b306b62702555d4c71555579e2f288faabcb1cac31d4ff7a59a3fdc018904a9fef1be438b92cd20d6412c3248ff6abc7117ca7c5509886253a2131d31b0b1d064e0c982632a12578aadcc3ed031656e2988c53f262146e612491b8abc7064c1318054abc3) (q (ReplayFast.packedGroup 6 0x22648d695d32b9d580e16284850f021dfc2ea82492bca18ec73f86631d324e146e484910b06156aae9c4850f0210942e882490d1a482caf2865f0cc639fc74895891d3122463bf88912ba657f634695f58b1a1d7aae9c2c52be9224616282cf1122574cae7806b2bef1da477d55f59c5601ac70d55d39d4e01ac73d4f239d0e01ac7724891858a0b3cae995f5118222444608f232bde3af2791c8c107661dcc79155f5aba60b1416795eb2296386c6d08db907663662ae9c2c5059e57ac8a595f52ba636846dc87691b3157d616282992bd6452cafa82811c3557d616295f51d3a0c8c28f8f3aabeb0b3c46095ef8ed21d9c75648c189f2160c0f788c0abd7225c16782c505a60a646db8e38abcb1e043bf82490906199431d55898c8e122a6eec6630ab532c6190851f1b5512d674783b30846106434483391e520c8c65884b5016e13e46598b351e3215b40ee8e0709223772ab4c4851d1e3ac43c084230efe10942e884190492199427a920b0c763cbc34483b306723ca41918cb09b6f1e0421285d1049236dc24295690cca482cac45569aad239ec752866f2bab4e0c3868eaaaad312143c0877f084a17441249569241618ec34495d50ed23b7aaead30d0ed23ceaab4c65f0cc655a4337876f1d3155a6456876f1e6536deab495d52bb236dc18e95e51d0639fc3218e1d1d0d57964218ec527061c347724db7abb236dc7538ea50c86387475555d98cda19bc7414db78f0222b4aec86870dee1be49c18ed31b6e3b82aecc7691dbe3bec3218e1d1e2557563c0877f0492120c332863b0d0e5622ae9ce7b2b9f1da474e5589ab12572e3b987671d795626ac48ead1d7a154cae3c7611d7156263b79575aaea561e3b48f22aaeb154c3b48f3eaad355a47538ef3261a1dbc3b98ec51dee154c7745569aad23adc3b78f372aea3b5c2a987731e3d55d63218e1d1e1955a63368703261a1a7c3209569201a39faab4d00d1cf63a643b985531d15559e32186411db5559603882c901790436153806b0219553e1838258aa6f018c1538321021954860388045058a02f2113c443044d0436337810ca563114c2ed92b0aa0f1b848ed54fb88761b243ec533f8bce176c36852f18882462a94bc3d32b15447e2f9846323b9078e0cf91e10796078a12ec65104b9201618382b1100944461cf933e858300c4160866d252e4e0a886c06f00864bc2883c7051e3943fe87f910d21f21364888480f80d60c8c950880f06d143fe87f9107098a447a87fc4a3099a43faa73c6d7284d53464df89c1078e26ea985c02b054a4c2a69cc02f1a7152e602e82a5012148f633d923ca1ff43fc263910ca017402c810829f1ea13bae7758ce8a967179c30291d71ac51cfe92194fa8927179439f425d84ba124aa54d1a90c014f1e2d686069d8f118c763536b833e115ca5b51458b62451295dcf11257608ba960c3732b094ac62188d3f2bce21f4443914310824f343b28468a50f521c8eb8606a4d7117ca23519b8856466a90ec5e30b3e180a8ecc43504312bb65768526a36b1174af3429185220a3c31093c68787017c1e14e5b80ca396a721c02f1c8538061538e008457115c11542438072090a887c43529a1049e09395568e570df439550d7884200a4360840f0631270e22f89c2909b55544264d2f8bda52ca41bc459106d234e03588d294fb1d3469747d98bb61f62051cea301451b5631386b08aa3126cb038026861710bc90e40a38bf6028c3ce42ed84220bb20c9c4b90d9d028e051815701ee064a15cd1ff25820c2c76e8d1d057e38e20c9c55105721c5c38a819307d21e9ca6686d51b8d23ee21c95650ff51546051815502ae040c06994750aa11b562fa95da8aa323ec2ed887d2bc61fc436a946f2bd50ae60c983e901460554090948d0206055ca3a87a70aa21c6c28f90d723fe0ae22a8c87123fe176c53e859b2ba6572a0c9c193014603dc9b5419383261c542a882df27ba4ac26b5c44f1ad515460c986f10e2a1b74051855102ae05540698103023e3f7c9ef8ea30bca443c3c988d511b21fc43ff88472be9443e229845d188942de2f291d90c053ff62c194ea8aa3064c37887150f4e028ca3a81550206147c7ef926b0573176c53e859b0a16572a0c9d06b014610fc95882b90d821c5c014819302ae11bc20984192bde55d416f95372a4215449404f7f890a092cafb419385721c5c05192b10242040ca3a81930f4e142c0ab85110a4617d46e38ffd221e46d47b984db1efd0ae6958871b0572147485b86a92bb542de051871b05721a0c958811b087e1304836c46f1f4b105c9434e8d8b5a541a15cc0a32562045c08d9475087e1e9c28b85132992148c02685cf0bea45540e18fa5239a0ae235fc43b0f0d064e2fd80a30f4e4ac40c98e8d0f3a1c5c16f86c10052045c08d8121087e46c435f4e8da0d6064c36080290e2e028c958811702361e9c2fd843f0d7e147421f846f1d1a10642a54e8d887e055c746846e94fb179453e845f29711afe367906d0eba170a0c9c5fb0f3a028c38d92b1022e046c3d385fb087e42dc35191b90d521a9c2e185f50a7636ec35f852325123e940139575032542de21f871b26d611bc2098655216e155c9e8546f8872086a9b5c15701454d0ea549128a623553c10d53019aaa304a958c15501454aae21892aaa4ef092c9a147a78bf6) (ReplayFast.packedGroup 6 0x138c95f48bf80ba164414c88bf09d2135c6f1cda125423c34772851f1b45231e3208f0e917f11c43bf88bf1c8a1644463805d1bea22648d6956705324a843b092bf1bc537d6ab3829900ba4a84337869f0e1a3c3c3b08de3006216041a994b92b861f0a6f1c77f1dbe462476b4db18c86570c44c4b4f8efe22fa463c05d0b2219bc23882992542231c786870d028e2d3c1cf839d1e6e378c320802d19631a7c98494b8969f01749508da11b621994241866f050a1e0421285d104922d3c79d920b1de633cc98580951afe174c7988e57112e480491e81a31c1a01d46584cf38f82480496e923c969f0174950877f0ec22d3a658c05d0ba6033479891cd1cae057444e8de30f8e00b404848c78b223684af282990cde017414284710efe1a1c658884f261633cc6fa88c70ec23ab475c85d3238e360a75cc77f238e3cca756c39f1e6638262888d829beb1644238805d265632c2679c05d261636e47898d870e1a051c0488095005a072c6f3839d0ba641f472b8897240248f42b281a31c2601d48e74cb1abca1a1c344877f1df61d8445f8ef6969f471c79b48c78e12395a45fc39f238d1a9637f8f1c8b2311c41688e3889570be4af2805d0d123ca42558d7906223c9478386ff028e3c72255d5e50d123ca417c805d02823c743828f0688e3382471c8ead1c3e09c420885d1083217541248659196a12ac35186810d4a19fc2c888c70b1e124423885b5117d231e24888c719e61d247a148c78e963d0a45fc8c7169e0f4c5ab4765a94233ac1e68cd68b23092432c8cb50ba217542c888bf1df632c43b2858e917f13442488f148b2312442c88efe8957092432c8cb51d5a387c3c0877f2bca18ec2558ec5006222fc26e8ee4917f0a643bf87571d06017477d9247102e1f1c04881471dc912ae255803109963ae445f829925da37d43548a358e9628d26fac4911d4122fe14c8e9d0cf622fc3548df5201a3cea45fc6ab146a0f5c45f8f4306461c5479d44ab8efe12ac3ab8ede895739fc33d8299248e205c42a805f0e9212ac2688ec89d5b382470f8271049234ec32c8cb51a623b84af28ead1a593b86692867b00d60a6421184190d0219fc6a483391a82025c1d98323102e28f442a934a9d5b32d47568d491d731dfc3ab4ead9a62349414c83b3255a34c42628d34996b1e043bf848519693826138869505bd381e015802d1aa51d962a987651ded1beeaf2866509061e0421285d10492482c34487691e761bec83e4e038ec257bc2a98eb89bf3124476041438056050c0484df58f021bdc18e88429bcb3ba47668f1f0d1257926c6c4e3276532c6211841906723a0c77983b3064628f63a48cb28b233b842658d4c896b1d2451e449188221064237879a84ff1dfca88427185321dfc16282cf04fe12d41388491296a1642455ccb11d9a136c7814591915617442ea85910eb122ae99d8df50aa622ac6c68ea691574cec6fa85550aa6576426787590aca3aac3b78e991bca22ac7074df5abb237d42648df91cfe3a943b787591db615944558dfd8aae37426fad5d91d4e3a0c6fe87590aca22ac6e9876f0aae3bda6eecddd1d7a1dbc79f4ddd8ed2571a6c6c76f1ded32c626f84e51d91230676f875f8ed23a92248c4b5059e387c3b48e4884e309fc261806f04e212442c188c127023cd2248c2cf04fe130c13888b1096a2244138827f09860b3c45895cb096909c616282cf04fe12d414c8271196238aa138c4c3008a12446cc91fb0b0a15541384491898601143af84911b1a47ec1388d999b32133c26d8ec49b333b942648ec884e301142118411083e19942a983a904e2508c6cc84cf1e2636de3b48eaa9b33104420f83a91d4e3a0c77d8dd31dee3b941d9838b0e1a33526c6ce2b09a62246ac38eac8ebf1d7c4488cb189a638d2448d60f1d4d1d7e71584c30efe13242678755008a47ec0998411083e18843438f231d0e3c3476487030aa6155478e83a905f209c225ac2d31c7109fe16782c505a60a64af5914b0ebe3ac4747827f1c0e32c47768891267613e479784b51ff932c63af82d32bd60b143ed8e8e91231d7c16982992bd6452c1678eb1058a3a3c13f8e070efe22446d580631126025c33395f51e5d224616982c5059e1d7cab48485053257ac8a58eb11d1e1e0421285d10492147c794867506460a0444883b324163cba448c5d51bb909fe033887707624a84776827f19623ca23afd5eb2402452c16782c5053236dc44c91ad1122574c3378da125061d7c03393452542366475b8ead1f4e147c753475f8efe17442ea8df51b1a380c7098e091bfa1644035875f25421a1c7064e098f0210942e88249090a1a3490595e50cbe198c6fc8e092b12383a701ce0307664a9cb0152839b4219bc9418df51b1a57f470983b3256a580e1408dfd0646147c70655fda67648fc6fe52838cde4d149418ebd267648fc75355d3858a386a448c299058a0b3c6db8899235a2244333866f2c065762448c2cf2bd6452c3bf88912ba63684b0495fd24020a648a592a12c1a1dfcb08875f0d0e48fc77956118aca1614255960f8ee63ba2b06c77f1d6e1a1c3af85650b1a12ac7535609853257ac8a592a1059e58246cc8eb70a3e1f6c7535609853257ac8a592a12402025c6dc8f3b0a3e48fc77d55d391220b14af592012ba612a474155d3858a0b3c73d82991b6e)))) (q (q (ReplayFast.packedGroup 6 0x319c28b951f22220ae2258c6950326020425e95e50962142a15ccb4f0abd064e0a38ed70e0e12f4af2866704b642ec25f84fd1d9a1a2c15f801d0c7e1a7c44e87c71da2365c360842308220c642789257019a064c2418249156a025408f811b0396154492d82b89daf096c25e8ed12bca3b34343868b097e13c427e8193003a3bb47478f2f0e160a94635875325593b4625e8ecd0cca120c3bf82491d013b3625e84bf09e21b3a25fc6c1097a579412d8d97003a145c07b84bf18861a2438d8ecc897f12fc3674ecd828e1c2c57844bf897a1b0481295e5003a19fc34582b99c72386c6e0863f005a0ab20c9c0810d8212f4af2825b2176365c0298483003a10442e88419083e1754124851701ee03b476690250aa60ea425f81930cfe1a2c7688e2d05722aba0c9c4bd0326579225fc4bd2bca096c85d84bf0b06581c8e64ed18d0e1664a6780750dea04c2766c495097932c62d692b0855b0ab433781470e1a32c275cc3231bf91bf637e92de9d5b17449064ea583f202fa707c7610eda352445f8d369c070c8c2c04dfd854a050402e937c9bf30a9c70d4df59e1e1d843b68f13117e3c0a6f3c0652631379633f86ce9bb31c543674dd1a4721b3a6e4cf2525d241f2247c037091d35368068f309a5b017c01681d90125230e3bf88c2969f013c9d048c1918213442658ec8918334d42628d2c803b0074261825b0ba212f46cb95e50cfe1acc36b95da897b096c28a88710a25007671c84bd003a203690a8d3509ae3b9200ec01d00da174425e8524803b011425e84c304b602fc00e84830c4e18b413784c30822107c4068d991a9a4a3c331ceed1da21314783401d8986096c02280bf0822107c00e88c1169e42ea00ec25b0986011405e8663003a02fc25e8411083e092440692ff03f21454a2f93d104d1198e12d80450986107c2ea8249004e198c460c4c304b6011405e84bd084610444068d9728461acc4608dc91dca134c7834dc989ca133477648c19dd23c642678f02901b20344608ee9098a3c0a460c4d9098e3b92406cec51d9213347664663a5264bfc0b244bd898612f440686631a32096c0228073017e372445581f9267623026e4c4c3097a20343318d1904b6011403980bf1f5e310c24284a30f02108c21284110ba2106420f85d50492365c33290bb2bca0b0490586890316508c8c78b4f0abe11dc87384e50e1a37947458db1854e0c8c6264b4f8aa63532406c4bd1886203476884ab9886092433282c11d1e096c6cb82a50955203625e84e909d620346d887690ec2380c5a78f0e9b63174424282490f021094332920b1e2520363bf8ecd1b62203476f4db18ed21d847528b4f1db536be2428781084a17441248ed70cca482c6c6c5531e761d8479b4663849212f469686650ba212143c08425241635246218d3b1a6a139469b855309bf1d846a244bd890a1e043bf82490cc618ec25e86631a32136c26f84e30986363469a42719a823494211841906720a9c1384d8d8492121412d8423083e17540228faf04da3c0c94992ff02ca009ca2f945c9a9b4bfc0fc83a88cc7346426d84e30912130c12d86631a6a22ac787804500e602fc0fc876f1d55346671c8c438492196465a42718646310a12dc27104b60b0c16382490582198c71c8e450ede387a1d1c68f1d4e57dc776427184e238aa160c7810efe12149124271858209c46d78d2d1b1a096c1638d3b0cda0b0c69482990efe1dbc6a28d4d238e0e8c2488d190df24d9a6d7c25b09461e043bf85d10906199491c85229b1b096c1638271058234ec2518eac915b15547d842c18582096c1638e3887874bdc04942c184b60b04af2868f07861dbc3b995748787096c16095e50d1e0b0c7018ebc8583135c336825b05860a641608ea51b625752160cdc904b60b0c14c88ad0786363479082c103a6383c3b48f3f118f161446342c189ae017c16086f909223d026c6c05f04b60a646e883a31b5e36343e18dbfa35a37d26d7c3c303b2074c6ec8dbf1b5e1da46f34dd18efe471a456cdc91db622b40ef81d91bfa3b32456cdc91db6135c336805f053212a442b88550f92227404993d9115a00b46b48ed31ba20e8c2e94dc984b60b0c6e4876f1d49372614c825b0586135c336805f24aa3722463c77f118d372633693830ede1be46fc48c78d1e1d5245fc77f1019165e2e88483049219943c0842524163a745a785918ec23a6212dc25b1c3511c67438b4f1d32190426b805f1c3a051c44e87c7012200b42aa8dc884b722fc44b914b04e211c42cb859105322d3c6a287610eda352469b877f04b6462469892911a8122fe13884710b2e164433782990f0210942e88249117e34b42418665118e2d3c6a286410ec21a7c6a4920b1d5b485469a48c78e1a34d245fc2710b2e164445f8d450eda34dc3bf87611a92231c2648d31101b1a3440648c785321dfc98691891a8122fe5a784708b2f164445f88c709ae01742cb4e0d90aa4c62704c66509061e0421285d10492395c3208ef71e42482c3b38f3e9beb190c6fa48c7917e452c44b88170f8e16443378471053209245a78e0d0906199472b805d0c7e19044638f3309d24c2c7044e579cae13a49ea4e578f0210942e88ee51e1e482c90b4e0d88e22d3c45f914b112e20448d685910532559c70684e909c63b22706c66f0d3e4adc3868ec89beb) (q (ReplayFast.packedGroup 6 0x47ac14c871720c63d5c83082d505a60b3432490372022408c01e806b2172064a68fc4d9098a415268cc4850906346482384cf2099346626284db20ad1bee261862d0c4e1aaa263c6fb090a120c2638f6f099a3dc2263c4d9098e3dda37dc4e10df5345612282470f5d33ce242848329dd2d3e2419048916f182c8b3484f909e177c45b887d169d310e21f8474969f166c69f4a6188a611a249fc0b50d59234e3968167252922de24184870fe2450c788934702ce1cb42b048ad8906532428a86c11137034c448d18d2715213e24184870ab6144c28a872d0d82034c18648058906121c53085a10ab6144c2ae893f0a2a1cb4360818501a60c344ba46fb890a120c27384d521e51a4e32588048d1f01c497e468d80b204f42748090897f016c25f459780be00bc91645698c8a1a7a25fc02f03a60ad4049448f80ba4c2c915848e897b10ec36485db0f1112c62218d6e891f1924247439f873e41a482e84cf20a912ae2558feb0ada4162255c56b0ad23fba238c0f71b2d0ece038814b259e1a2c3488526873f0e7c82f84d320a50e7e27284cd20ad09c632282b31c39096e33d84d1028e22da0c9c307055e096200ec01d03263c0c25e95e504b642ec1d98eab073e3c3c3b6876304e10ece3b5877304e33c4c3408f06803b007412d84bd2176104420f88ac803b064c25e95e504b642ec1cf801d0d1e486425e95e5003a1a1471c401d832612f4af2801d1d9a3c1a00ec01d0326096c25e8f1321760e7c3b08f0e803b096c25e90bb073e12f4af286870d021a340c9801d1dca3c3c7438f071e1a19047e14193897a096c85d8d9700a6104420f8271032613fc2a98555075207e405f80c100da03dc0a94193897a57940c9868d09610e8ea9e938a857310f48b8938a8327064c15c95cb0326224415cc271097a199412d85d50571064e13884bd04b619942ea819309fe0e8c15cc47705710e8e13884bd0326140427f8f191a323bb4af28665090600743c0877f1d6212ac6e88e8e832709c468c8193097a579412d90bb1b2e014c00e847107463bbc7768ea70dae19fc34086851de63bec7418705076633da1d1c5d1097e062c1d144bf8822174420f85d50752154c25f86810d66163c36b8dc91d661dac78d44bf9d623c642558e8f0d1e1dac79744ab85464a9c8068f2f0d0e3ca2238c4bd04e2346412d866500a617442ea8477169e157c0fc83a3a41a02fa138c193097a199412d847104e22d3c1d184bf095612f4af28667003a096c7778eed1ba621c433f8685005a35b47798eb91d0512fe1d1825b097a19941388b4f21760e7c23881932bca199c6cb82f9090600743c0877f049212fc7778ef71ba621c4320802d1ada051c15f870d055a395c741889b24722084779836b29ee0c74a468d9e897f092425e8665058209c42cb84bd2bca1a24386825b21760e8c1248665057e051c2e884830f0210949058271073e11c40c986671b2e0be4244801d00ba377c04887c7113a382478e8dae8747096c25e90bb04e20e7c2388d311a8a310c7078d3a84e311c425e95e50cca120c12d8781084a174412483a31a6234a462182c124161a2469d8d251a920ecc13843a388e212f4af284bf0d0a1a441d144bf828e11c412d84bd1b2e0be4af284bf09563bb47538e830cfe0aec02e91071de512fe0a38471032612f4af28667003a096c34a951f0d2621c425f8d6d1d4e3a0c0158dfd0ed20c8c77d86871de512fe34a8147097a5794333825b1b2e0be43328483003a1e0421285d10492482c344870d097e36c437d8eb71d7239ea37dd5cf00ba1da478e8f3a8d27096c25e8d9705f257947778eb31d221a2437d805d1e3a3cc2238c4a30f0212f4241877f0cca374423844df8bf61e62238c01d097a579423884df028e064c333825b0d2619fc3438f251d1e21c41528db124411a4e0a3805f097a5794333801d0d263a542548d1f10a51a4e0a38193097a579412d801d054a40347988f2910e21a044278f3b0056234a26fc4a31bca34ea238c01d08e2137c6928d41054e403226fc695094612f4af286930326096c00e805f057e137c6798147012200ac42788711a99213e8068d7e89bf064c12d8e911d2a21c47958d6088e31a540c984bd2bca096c34384df057e213c7488e9d10e2051c6d88d151d1611c43b48e7a909f12f4af286870326377c02f801d028e213ca5c4ddf8d2a12f4332825b005a36c4438907d1bbe1da45a78eb2909f00744274db1897a199412d802b1c0e2d3c25f44df897a5794343825b217635243b48d29073e137a0c9c4bd2bca199c332801d04b6174412486c103263b4476b8d3b0e0e18fc6d88d310a461a2c69282a724fd36c669d842308320b043448d250e36350419c8db09daf096c25e8d970d82108c20883191dc23b5c25e95e504b642ec02984830ba2107c2ea82490a4a1bd4036814b019a04c405c91cd1ec610140b24ee184b612f46cb86c10846104418c86cf1daf096c25e8d9709ea03dc7d74ed1897a5794766cc431bc912c634386ce83271b042588192897f35e46c387691ac912c625e95e50962310c344871a896312f4af28de5097a1994241877f04923a0438d41938326020436084bd2bca12c4255870b1bca142c25f455180ba051c2a846a580ba154615286a48963064c04086c10d2a1c1c25884bf897a199400e825b0baa) (ReplayFast.packedGroup 6 0x141428386a92a450086069858b0326130c4af8983066a1214012801b0026120c01085230a4e1784402813328e2052c090878d0a0e3d5c82490530b3600c442782fd19e649dc8114805866a121424185130d82149c99281930b16257c4c1801b002600840808131088611844028f0b0b36176c21d8d4a900b0cd4242932503264f5c4a6478d890a0cd4293810327ae009400d93250382120c28980d30986257c4c1813328e2052c29a850910c248047c1878d14da26c44c38df30bba23ea3c6c4c3090a1c5c7b88ff120b621e4103458b8df21e320c9d4c903261b044af89830bb6201446688390b1600a404b859b2026459c2f08602900b1e249c5843b12b1064e8098eab0bc2120c28986c11456162c04b859b12be260c402852f03262d3a402c8f70876176c3dc87888b17257c4c190130906279c2f285db087622b44ba85131d561b043c488cd1072176c24284870c06166c4028dd30b163fda82ec5e52981404e19a84850d9d3c2e785871708e9401e00e83072021353621190a692bf353419ac95f13060cd4a64871324e53dae158829b05663daa501c45d08b2280a7c0c10329f13dee86182a721293dd62418487030a1582709d1430f121b04289493f9eea24fc7bd4e11860e1ed26cfc643007a0acc844495f8906257c2894a078206506a4e9c11d1b3d257e4af88ad066a1b5c36086dd140e28ac70888d90ffe23548a183350bb61e2421d898d11ee3c1437889d29c23179419a86dd290e1e4c22e86f11321281e4ac89530bb610ec4f1d45b290d257e19a86c10dae22b44af87132b7a281c2ed89e30f11281e19a86c10dae22b44af87132b7a231489d83350dba17943c9845308ba1bc450349e3886210ec4f1495f866a1b744ac85e50bb610ec378878912be231422e944a9bbf034c0a9493f89923e02476c1f70ac122de01487091c6d213e4c384390bba22da19ac3350f1b18cc31384831bbd0cd631686330dee404c3c689b1109e0cd4199888e909f41744c384850a4a17c442789828f1b18b431986f72026189c242878d0be25324292833506661b6c82e888f1ee11e363c6862d0c661bdc809893f0b361b744c185311c224a1c4764e118c0e21ec89d94871ee123b682e835f13191e3631686330dee24fc36e878c916f52a410d478da026166c45b878d11da521c2f688d9107223c42df89828f1b404c24284830242149428a85f50be203d44c1859b0f1a117ca4390b711b2177441c85c10c0e14b44ba48b7a026166c2428483116e048429285150bea17c407a89830f1a117c70890b70bba24723c6c95313561e348eb8d169c23117c96c90b70bba25f245bc8ed290e23643ff88ed090a22dc2fa852511c3040c80748b791c223b43168025003618dc3aa890b03821d240d08e11200e384c45b8798929b26c44a692d914d912d63a584b4a14f007418a50758f325022834c4390612086a831c01d0846104418a506181fe0c4a7d8c48509063ec282ec48301fe1452809c4850bf204bc2924f7d890e120c757493f927e18cc3138483225e377e36d8512927f025c6ef91e90c5a189c24284830a0e141449f89830f32419c4568f7d0a62239a805d2290a293f0e221846e9f63141c3168627090a120c28280b70d593e9eadd8e9a9a332aac8a094e8969f3464242848320922d3c8294f83915a24727bec8ad130d3de6456895e9eef06442b04f73a3be11a27b8c8ad12a5265e4a99175132d3dbe456896e9ecb505443e46018c0246a48874f43a18e0a6c86f4f378e9641f2797c2d30d613a4e74986b09c1308643f8883d14c1291624186d71c1128ae24180f50a29260e4c18a2b0c5a189c31b87570e8241d45224983915a260a765cecb21653c8e07a8ece9e43189c31b87409e334614a434f15a2b253a2781c3e901853bfe31386371d461d0277bc4531ded260e75189829def10aca0e94389dd31e8406a4ee186e60f348d24ed78e960f5413a90ce9da31d248c18d629d9b42441528f649d730fac0614eb38bee5712758c0b304093aae10691669d4f117485b4e579ec20a7c818429d853a402a704c0ff0a31381e8eb85fe9bcb0b4c1374ddf915a25d268fc4632791131e2309212812f025c6ef84cd1a3e064c2634ddf8906347c24290469ba3120c243855c8df7192caa744c7890a120c26390f709ca43ca263c4d3099a43f204bc4c7090a120c6f282991c12377c166809721a61bec87f86f91bbe1c5438b8dd125f6440a186c3050619025e2418e091bbe130c31686270d56382426280972232120c6ef84850e2e43fa04bce09098e37942418ddf059a131486a806b05aa3a9c1698e07053218b431b8e571006452c04b875722393a9e87184c521c9395e183831a8df7395c37d90689d071e7c8394e579c121324241904a9c13121482a4de5890a4154261862d0c4e1ac46f24e07890a120c94690109bcb120c6efcddf21f6132488b4ddf899e131488046d58c5a1b526e8d11b098a4412263c4c71ba1097601e825c9ba7121424390a69ba312142418dd11ee63de42628f7c9ba312142418dd109a2137487a4dd1890a120c87d84cb22153726a6c94009b77404c3024db18bce115c7c14dafa746410a6cfc465228d35fe2de91e89a9b17c46dd4d498be2176268fc4851a3e064c1cf4b4f8992417a0c9c48520a6419c5a784cb098618b431386b10d56))) (q (ReplayFast.packedGroup 6 0x24762898e25123a257e00e8e16923b051c726824111ea136c3868781123a2bc44af831f066605524afc24b0ba2148c29482c10206047c32d8c291c8a1d84103491d857e136c32187131c82085e10b930c91eb007416d8e1b09b6190c386801d084610641538c670e260ce462383231cd6350401e82ac918313a401782ac903301043c085d108321bdc344852501ee01b436fc0bb288a494a31ecf1311863a1a10bc217113109060098e4d0f021dfc120824b0d0a0b2c31d89b50dbd15461848d5c848339343c084230832230412086830a3e1c5447a42418d061754120891d0482007421184110ba2106416a895f06720c542a88d411e3e3c34798896909ce1c2c4f2897d1939154600e88190c7a39847458d370aa23c6a40cc01d20223a1c784830706461bfc40c463d803a1c1431e8d251a4234f41918307103331ec4e8897c8c7b0a6400e84e7028e18f47488e67064619d402e93791a7118f631e8cb50dbf195c289463d803a2794504830706463942120c423083222fc4ba83392512260c70d863d0482392231ed2891bd909061208e410cf2019c14c83bb050a20641918a0113fe32d43a2863d0d4e187c36f8cb69307007473590111ca239cc6f883230e0a0eec4ff8cb712fb1a9c65a49758d064b344da85128aa30c1c2a848c19c9a25bc6ec82d5053238ac3c085d10a4647ac33f86570dee230418e88431c3525be6ec86b292d3007473583071e61257e38b860d0f3125661918c7a92a71d2c644494d826e12d248ed2cd251e156a485c6210ea9057e0af9169081244aa47bc451085e1774846821a915b0f6c68c47a7a4d2145231bc41b081a0e9225ac2b3060a45ca242c01301ce5772241c0130cbe54921b6c01306da023204bcdef00064882041c0831eb60a948134083857e0a9c7a7402588a252da009c01309061212009c013004a020c2da809714691216009802512b2020c4d385b5012d004e012895f130625640098485066a269a242c4b50907277410343358b524ac2012c335090a149c08180251e4e009419a93d70026114c4af89830c6e120c243c59f2bcd00962428335090e149c9eb8083004a004c4e283610692242c0908a0a890f020c2e08fb08907257c4c185dd12b2020c24184871d5e254a31bc9590e9226aa313c42f252d004e0098ea30106189c31b87411ee9020e3d380828027004c7b747a7915a1e9c47b85ad123923de3d3859b2af61e9c2cd8f21032237423d3c013256222b44b78eff00264ac4456896f0bb61e9c43e91432326287424184871eed1e9e19a84850f4d203e2d683e50f9b177469f91df00411e9e30185e10a451e367e2887c8dab10ac1ed84688c6714b47038dfe8c5b17dc4e9408392be260a010c42f14c1006e15a8082802718b4010801b0026257c4c18335090a148c29385f502064fd431989b1130e29b480785dd227e21ec90e46338042006c9fa801b090a0cd429381210206148c2f0862d1ee23de489e900e8c5b51d400dc01b004244bc3c6401b803644bc010401b8036257c47b8982865717946ff401b80420cd4195801b10f10cae19580130daa004c407432b8656008422083350c6618b431384850c6e45f43e687a70e9252c450548ff8a6223b622e95068f4f004c1a9874b14910cae195801b8042110419a862d0f4e18b400d91c086570cac476862d0c6e35f43aa48ed866a008443c832b0c5a18cc31b86270f9a0cd424294b10ea921e6230918e8657257c4c183350c6618b4313863710f2118423187cd0bb640bc83f8fb9065604fca59899090f3004c0108441066a11bc8c783ef0daa203e50b836513711b561a9834b139908ae891832321b9004e01084410c5a189c00d80130c6e253411588ed0eae470440784631afa45f48bd84b51e4209bc36a8879237623fc1a58f7891ff1cdc47f480f929a5244115862d0c6623b431b86270f9a006c8e080210df20be42338335090a1e347bc89bd06963eb47d4880f1f6d23b601083350c5a006c230918f259e00844a68441292508ae4a6802108820cd4316822b0f4f118417794931f8108ae0108441129a120c243822b08c611bc8bd8f2111da156a36ac0210df20be42338335090a445489190dd218a0a6c407422b80424fd44af89830bca12144ee86d512d2254ca3188d90ffe08b4115819712fa17d4aff46d593ba0cd424285230bea12d4103895f1306253419a84850a4617d425a85e5131a25d421e8a030f2223548a189970f121e9c36080b101661b5438d49dd82060cd42428526937b0cd48158f78931b253401084410c4e004c061847527f60fac20a826f1a9d03ce079831292eb257c2ed898292b30cd42429324929b257c4c188f7148a0082494c5ad298d23ee703946291ef176c7c185ad298e22b44b448e790724f1a3bec3e10ef921e639b89bc90c3395c80f484fa1360abc159829b219920168c9859f28491e3645688e68b17048419d41938bb6509425e4021890a120c0c980210b1602cc2e085068b17120c80581931efa0082012c48509061aa405b85088043257c4c180211252162c47b802513f214c49e3887b2276257c4c1946313b900962c580210326257c4c184830bb61454012859b298e27722c5c95f13060084a3889590bba24a40c98335090a4f5c992852713da263408185a12bc5008624180210a290096242801b0906) (q (ReplayFast.packedGroup 6 0x43a150c01d05560a8472a42ab803a0adc1558e5086d30904002836886df49842ae43699c6a1dcc70f42a1856e0a8473d42419c720014726801d0f02108c3bf841104820e34abf836909221c5c18a8551076614dc1b79025042d0dbe00e842308220c546278c3306de137426885a5060e39649668e5c8b4b3b4c9668eee8aa3004c8dc951c8a6f0ecc00e8d291a4218f46938d44876700741d98d29055e34821d9c01d05620aec72a43699c9a00142ea877f071a55fcae88013003a1e043bf8368871b004c00e87810efe104420f865506d30da465a863b0d0a0e3416b86b2871b1a8c4b743698c5e39e2120ce391c9a0014120428187a25562120c419082211bc3cd879d1bb24d249c84217803a085c72a8e6f0716371210bd21107120e346e641438ca6050638b86da821b372c915814281c3017469c402b9b32198a002c2411c9a1e043bf85d10832175410b85a50056011c08686c10cba144436d86f90e260ecc00282c900e21a3c05f81f90c1a157c3a0917b0f3900162e885d5000a35e46b8853709ca344445f85531b0e1d846c14005803a17442ea8551000a404473284e5099e39840a0938e800b164401a830501c23c1c747814506463c741b580052a06207a070c3c51c3636f440388210f9e200c8a58669060a00d419192a105020da4002844d057203822a8cf291e1a13942678f1f1de622fc6c645379af235c42678d6c8767090410b810d0a2239343c085a50cba1b6c389839f92be390471c8dd51ab1043610b802b008e1b7c1cf810d059255941d98516873f011c2e88419288a245c05d410d873e090410b895f0b4a108c20c8537063a0ce419b86dd0206147c40c836f060e3c947778e910c8a1c3408645378482085c015895f0b221b7c1cf80470b4a1e0429b863f1e6a198436e86890c8a1bdc37c8551060e36b4a9b8e908aa319145f8948711b21ffc80795371c3514de1cf86df042e00ac02385a50ba2148c29286dd020614dc2a88819a8362fc236fc91d00551646159829b1d1d0e7e01585d123f2090410b802b0b221b7c164839f008e007469185d10a4a052c28b439f8b220e7a36fc047017e07e41cf46cf9312263c1a0898a8b23011c3bf85d10baa164498380bf03f21b7c3678f35270246242c946df8ba2175499985931b1516464af85a50846106414c82c90b223c1c7928e8f060e1c2c330851f0e363ca419c89588cc33c1c792870b0c960c1c7478dab0642018c09f836b103e20748e487d3259209622c8c2c90cc23a1c2728e8b117e154c2c88e9c8cc3257c1648299008e16943c0842308321b3c19b8f350d121bdc37c86df0cc20c846d184e51b4e22fc2a98db90ec236d2330c0130f021dfc4e8863b0cc220646d18db509ca369c45f87611b7120666d0881310420dac09f8df48dbf0c1c71e46cf8846106428f83390c7f145c29bc5d10832052c36f4141917e154c73987611cdd00ae10b85a50482393400e802b0a6e18fc3679011217a39946908e5d028e0502367c01d0d9e20341598c3905b6206444c88972392480443a8001005e4c646984819856620647848ee50e1219b42b4481985661c3413885690e8e230c77d46cf9e0e3c9469d8eed028e192c158859789a2165a31fc5a50f02197436d87130d9d14de2d2801d0f0214dc32e85110db61be4389863f202239946908e5d1aba39ac15f8f2a8c7f0c146bc8d711a2635b40a38dce8a6f00741b7863d028e14dc7338f251dde1c346e745378c7a051c00e83070e16399472e814180be3fea015c2170482393400e802b028218f429b8e65060e3c9231ec01d1a420c1c69e45379c9a090410b802b028238f41b784e9057e1c3400e863f060e14dc16d8e5118ce54dc38d851f1b2914de00e824b058219847378761118639ca1b7d0071e110506251801d06de14dc8088d35056600bc0a088748a6f0dbc01585a51a3a1c342748147193a2afc95c871a86df00ac00e8e651e0e3c9469d870b0c96051c158802f04b2201c410886506de119c83585368aa3007431e85511ccd18f618383051af50506401914b02823a1c12582c10cc223d20a0c05d1bc500ae2d2801d0f021dfc32e85110db61be43898f7f05b618f401590111a6a35c47868e8702820c8c25a402b8846106419c8819054e00aa40cc01d1a4a394474a960b1ac100ae00e866f103222ac6908e6b1aba13a4191802b1bf922ae32283051182344a40ccc39186213a41918d408c7b00747328f071a7635e47948e8f1ed6051c18294f48b4b00742118411062614446a645818e26565a10bc2411c72144c726801d0b4a40447648651056616047868217003a404415985811d92366445584e31a6a01cc0fc863d1b7a35c402080bb02963cd231ec01d2022194401e94f28b033b2400e90110f021c4c40c8d3509c625a417c95972ab60c747879087108a452c2c0863c92d3138c00e87b5202123d6787863d8ec218f240cc515083220644b4862929a6464428f82f91b321ed22d2c5131c9a1c3471284db0b4a23d43898a670a2a25a648e8423083220644b49257066e1a4416492ce92d3004c020841f0baa052c0668f450175206640c9596923b01cc75648f59c82257c33484db0e1a367a2d2c0131c9a09042898e2509b61e043bf85d111ea24744b48d410e26169418f8d450666383c2924969803a34841598643042d) (ReplayFast.packedGroup 6 0x2bba241c88f129d0cf619e95550245107616c884f13650bb60d683cd0e9a115c8a94261a6de08ba0f2c5e70bba16ac3004135a08640e43b3903a824f10bc46a88d90fe21ffcabc821a813f26441308991083a0794678809f196e113c3078cfd07b626443978e52813f027c57281e519e246cc0908c1b08a2049c204840d088e33541768135258602c441d89a685db2644176841da94a2d52093c12712d20bb63078cfd013e2b948d98c1b0bce0794678845118b20bb466a83d9085653a441d913f045e065c41f8839024222b467d841d0b3616ac8f884af19ed10763078cfd2366306c2f388f085db264476741279322049c130cecf19a9049e04f8ae50242079467891b31836114409389910c1e33f40f28cf1026a020405a80b119ee2d542d583db2ac61fb209ac9910299049e4c881e519e210b42158c8f2332335204fc9910c1e33f40f28cf1148e0d3c1ad8361196e323c62c82ef024e11248b683130632335413086c108a617941768c1b083a14dc013828906761b74a4388d911b61ffc42082310daa2d5404f8134883b183c67e81e519e2114c72983e502c205d45aa42ed85de0c4c1308127025e119419e848305da10724dec59d0a5e181a4dcc1a10b4252da4d8c11f271926ae232811d046d2646897899101ea2b924d3c6d516a926460f28cf106b6323a455c52f278d183e0f289910c1e1e6c455460f83ca455c66a8991134e306c2f9879b0c1d269e0f28cf107ba10ac4c894e91dee20ec67d85ef28e5265e36e82969323079467885b119f63a8c77b8cd491572d5430785f30bde306c0e18cfb034222aa0f2d49103ca26424c3c5a1034225f622f94b683cb25f460d8b55132e33f44c38b55132e33f4221912b02ce4f1c7518cd510fe1fac43d913f12fa306c2d683e103ca04ec807499796aa25f460d92d9269233ea4c8d47115c9261e22f85e70a5e33dc4c382311466040c67d898d8bea55b24c3c5e7227e1ffc43d88d9290e1b749eb8cfb0bb6260e2d08602922f110c1128917225525f62318443148e25d62fc896fa28e2724248496984462d524afc5a11a2d256622983e5288e254e8988020923b177469f4917a23e20646ce49138bce388a47ac4af1fed120e177833722ee120c18948c7885e3822461c55f1b12156a3f6c1e50fda11a2460d13f224d22fe229842b24b910760138537083922ae2b287590b4e1d2480248758fe2450c78891630f0d213622995e6815b137408640a1815a0284013481f854a4a8240ec03109ba01749dc4819819a0124009480da28e102411247f9aad60eaa3c0c2ef199e463a3b4c05912251d866d0923527d11d7e35e868905551bce8328fb9027a3d7a335c5ed0cd51bae3f788c50d451b7e2ef830b13de0ae224cc49901f61452351c84713de4e2a335c45f227e44ec807879302061b749b9466389a24f92009c013229119860098ec68cbb004c91946558026455231fc0131ec518f600990188c77004c9a94405802610122e8c0130de516960098e808ac3004c3fc455180264e1a29bc013253d12c6009925e8247004c09142f780260bda248c0131add0ece009884c873f004ca92438d802634ca1b4c0130dd50c7e00994ce8313004c0c442dd8026535a0c7c013031d0b06009945e856f004c92542ab802618ea013c013004d0a8626e908685171e6406a424180e613d43ae84c0842f04f49104069808a3792015d51b27850016726800504820da4034802b117e085c2a9828b1e26136c76f428b8516136c6db428b8aa61d7a10bc02b117e3772015c4110d2a00ac2a9841908de1e746ee93490eb101a603482410d2a001400e82d9042e001412080690542174420c8e1b1c3e451c1458be111b2117c2f687ff26fe08ba145c005048201a415082170ba2106470d8e1f228e47f46b18be0842f0014120806905421a5400e821705ba040c1b484191c36347470f91fd040e39245f092d316421dbc0ec8e450aae370211dc5db1a95085e002824100d20a841b48695003a1dfc208841f00da0b6497f83a5189e085c2a987410cb6144a03fc013096101a615b82c100e20adc1458e4d000a09041b4807f05560a3c14c823b003a38ac70b8e411c5e37b432280691c5108ee20c85d100e20a2c726800504820da403f84250a4a0c7c0a5823a863f39343c0828b063e1c4c28b42ab80fe1e042e882ab063e1c4c29285370a2d0aae463807f073e0a641d982ab09221c0c1c6889912be472429b8dd51aca479c6a9929b0aaa35a229bc04126b5124679d87691d6d0ece1558e410e060e341d98e2a871b00742b4838c8767225c90092d71b210e7e34a929300820e7a1c6ce550ed239ca15bce4d000a090415b836885173934002824106d201fc145880d05160b061208695000a0074170951f1c9a0da4208841908de1e7462d85bf16420f9470f428b9c9a00141b4824109221be403f801d0822106420f8071056e11bc3ce82c125e60e942df8071003a108c3bf8411018202ec14580410eae1d941898e551d7a35941828952858317ec18e801d026638ac70b8e2f096a396c6ac814b1b210ade03f8e2b099e38ba088c013265a011c088407f856e01fc20c91ab23621a541d9824b05820e3432e801d08461754170833d02424bcc2b043b384960b0432d82b7071b1c6c24842b7a3621bc424842ab8cd619a479d410f827e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6437c81430e6e16442ed843b000a1754a6691e30496093436087130f12144419c88c50ab627ec89d85b329c628820a1c005098618d412582491cde3a6418283071b063ccc0a185111e5a3b6c3378d9e8b2318a431c87410c5e30c43ab8a410e963cfa213c0d9082211d431480d90c6a1e5c00286db299910760a086290c7203643a0863513ce3d0420e87970db627dc799870b1e1d10760a089d713e2176c2f29193118a44eca0089da828344e421380d9083a036431c862f0eae18a4356824b04920504750829b1ced050631a862904960934124871502820ce42c88e6b1ca239cc191874b13fd1646125829b1d3a3a443a5830713b5109e236842701b111b61f4958e884f0c3420ec9bf0c7218bc3ab874b1c910c3612582491bf216447324101a35251ba06cc6290c720c344ee80d9083a109c21f844308da04043a0877d128e1e2c3608721134e3f8c4fc816f148a26124a3c77d0d821b2461987210f1718bc31482d50d624b2c28185628203277406c8427088610fc3be846d083a0c343178629049618e412481f907de1d0408089c50ac64b2c8ff41018c5218e43a086c10c5e0044124801f13ca040405986b10e421b244e58a2d04a61e2a213c41d061a0934127842704920c1c70a441d81b2093400c8023049e10741f5843f124a276c213820f131606fc695441d81b22774314824b0022093400c8639049e1074213808d18b61d040a5833729b6279c74b83211b6510763148639088611b43a089e70efa10744d983ef19391df6008802303e6065220ec24b04923d0a06cc9dd061a1b0431786290022007c237844301b210743be86ab15e21ab23bec43f13ae110c3be8956883b092c124841c8efb4bd44f89175118a44eca3189da81b311bc21f824b049a18e412480d9109e030cabf877d0e2a0ce44a3834113f5251e129824907be1cdc84e477d8492092c42782990c5e18a435640d993ba0c343148639049210a421f8443018603644aa89bb0bbe1d044e291751912279206cc6c90c72563cabf80d90c5e18a40088249003e30cc35589e5016a040206cc6392b1e55fc34a824b00220934124801f0d524bd438a833901b2258c4bf89710e6e16a42ed89e50d7e040446580b10f761df448c40d98bbe03645138a1f0b52179418486032352211a06cc0110492007c4a38a35020227945a780d91405251e0088023032a32d4618894707c205bc7f04cb5849232dc2f2820912560b9441b893295e302d428081010a35279618483071f3d277618689dd196a030c221843f13ca333c5784cb782de32da578c629049618e4124874115e226cc679c307218d333e125824913ce27141838f67054a42524f2c6290022008c31c824901ae49243a089e513ce0c1c80f49e58492431c4f28fe2996f0c1c7e84cb593ba11d24f2c30713c92776186824d049e277421389dd08de092412594e5041a18a400880230c72385418389b32272035c92489e70e8232764f28fd893bb110c4ee846d193a0924125829c993b11b48dc8443087e10a44aa89bb11de177c0ab91751913034c46687bd04352bc65788ecc915b047419b430d805245e4456830c8f17092c124878a9323092c1248f7a92d3136c844478ba17e0a9c848430d887e0c3414c862f0c52092c126824923fe1ab43c589d712d2405c3888341067227ea4b4c9d70492092c8ff8011049a008c14d8305068240a47c489fb0e220eca3c5c6290c721d0439b824b049240b414d901a861b110c21f86290c7209243c5896912aa26ec4d987410e6e0c324b4c443087e18a400880230c7225a4236924913221d0465a49698c6a092c008824d0c72092400f958f018625a4abf81430202052c81e9017205241ec19b8fb507120c844fd4991888610fc008802308da0b549248c8911fa275c05a8a1f112218d4314824901a6264436d81530e3e147c182937a861b0c3480d4c898c5218e43a082491eb91e2e221843f08ce18a41258011004618e4124878b05ae0b6c06b846d24921d0465a8891191223f464e88dc996b09247ae8962993b18d4314824b04923d240b78fd31faa017436d87110df242947eb478b888610fc21488ef12aa26ec2ef8c9d0fee233c39b878a993b177c10d8c8981a6055a456c02922f222b422189dd8022007c09981012b91035e125824901ad22b664e88ac92d318d464448ad888610fc4b48011003e04cc08088ad13b932762218011003e04cc0808c9d2b1e11b47cb814520cd32762218011003e04cc080843f0c6a0b54644c0c3028618e41248f91207a405c4c8957f13ae0e2483d4c5b8022006400f820d0202023261cc24d049e11049f195fb084d30ce39b8a2c98631cdc5134b4f8e6e23f2578c2b105363db2536c4410dae4f8a533c3c7146529261ad836713ed29163648956946b02c48dc4a338d725632515c7f122861a8a50ec5e928d21ae446a43d987920f645174a17886a56ca505ca0b07960f1c49b4a0b925a0f4450d479586461e52501cf8707123e2a500c737143d27e63648a2c93df17147ce49ed8bb648724f3c73713ad27964eb892502de255a4eec9bb0c5218e43a087371f2527363a08ee2938b1cdc4dd49a78d92252a4c8c309060a405a4b4c357049609341b0834b06ca27844e889f708c25122456c9b301b225521dfc373077d1d9e3a58ae28c1f4bc443e4601810a) (ReplayFast.packedGroup 6 0x2662079c44901e50f3e1b1824b0492164431e8409078a0f3c15182af27c6213c52387172129007e06b89e1003e26cc4d1834911e6274406b89e11366172c218898b04960f8c31ec75b29d11646125824d06720cdc36e8a06874f065c1b99250803f27dc4fc801f13b50ca66b3900e803f0ca406b83f3003e035c4f095e113a218bc12586390dee1d5c3a5902f0642047c7dc401f81ae27843178011049a006431c801f0dee1d5c3a584651c92421431e891f0f390ca606b89e107da276c2c889d7252e20ec89d83a701ae278494b883b227644fc1b9844d13ee277419489d093bb092c2e589dc874f035c4f088f32bc208ac1d3846528b2262a4fcc62f0c721d5caa089da93ef035c4f083d313b527c6126824901ee0c4a12cc035229a09624f3c699149927961b991a493bb1df44c54991849626444e2c29b0566436a194c74b065126fe2308c3893770d9c1a98a04934f028c04243d987b2286c1e78a18934757a41b0835713c1264e2db91e8874f04cc1d3492d87ca0f74496498f8e9628ba0f8c1f107ed25c64b88a1a861b110414c824b10f211849f18c39052a0c324bfc43d079e11a24bcc59d1a2d25c648f8a27123228643138965a8ca20ea499c3e507a624ca48fd349123d175639685d492af0f741e98a18928f1ae43fd492b937626cc492c445049d23761b388dc882f28ac41e43a7882e5782127c24f04920e9c46983a4923f18e431787551232114c36f845304920f4c51c8749288e287446a89db0fe240741828846923310c40f4891907ca114c48f897912474d94a23491f923e14ec2f781e9123216c4218845307ca11a441d8d77129e16c4926491f83d22464658897e8eb720ec89f913b0ef91b6e378878083d3259436d874b03d11b6e31786390ead07a63ad81e912ca0f4c226824f04923aec75e909f0db6062c1d2844512ae247c1838e52923f14ec4bf85ef0bb11d6e4b283d303d218bc31c875b12f21d3482146db8c5218e43a089630e6e43b20f4c965086207a44bc92972a5620ea0f4c96507a6113421886db032e06dc4a781e90b8a09820f4c43112ca11341e986db032e06dc4a7891f12fe07a42189297107a45148a1923a923f179c13046db924a25fc2ed892312ca093c124891f0e5a062c1d6840f082216d431786db0ac609040fe491f8862247cab049258bde18bc31c87572539248e4b2843112c6464c48fc8cf10824a5a47ec5db08620f7478a9192917b469c90e48ad86120c1c7c3482d860a38ca3cac5e723c11e2e2d3874d0ef11df6807955f290d1bde49289db233e262a36dc62f0c721d5c2ca46cf93e20d0c50646358bce16b447845d582ce45122e5c24b049a11944564591885610b44eb446d8bca1e4a20bc24b049a5122115c22b149223cc1ae89148457241452e835f13c105065058a19145e0f6c49940d981b22744502835d1429036606c89e106a227da06cc343068e297206bc63901b218bc3ab814101ae1184231844b04960064011822b07d20fac0df86cf0bda105c4db89230e96067c8018321064651f220bc24b04921d2c20b892b033e400414d9002882f092c1a08275124a067c801422b8492036420480d7049e0e941d386390c5e1d5c0a08461049608ac23684171dae26ca236c24b049226dc3a583d5219e0a6c84f44178682059c3968191252a2552115c24901b2102406b824f074a0e9c396814108c6112c23686950322062c11586a9082e247c4a789a30e960f5c2d788bc882f17b43a5879111aa235c8a187bb0eee0f5c492891908764542115c0d901ae18a48dc846d08c2118c31a862f0032007c37b86ab016a13ec09885268283035c06c8409049e09244ed8141137e0fa41d383a502ce1cb40c8929512c90506230834113fd035e06c846101ae05044ed859113fd050631486390e820364317875701ae105c2308463049205044e889fb136e094c3a590c4828318a431c8741045626244d989bb041617b421d81408457092c13a874b21b9035e06c8461045627fc50c89db0b96105c3178629049618e412487410db611acac791b901ae4efc35580b50ba9035eac786db04921e5c52087190e2e23143be913f07c23c1449980d712011df684e830721d51b6e21d824b0492437c67983231e321e12115c41701b2118431786290c721d5c3a0822b13f60f343a590ed08d64492115c6290c721b6c3a0841701b218e4317875704961d2c892822b08d61c54ac746db882e036423086350c5e18a431c86f70eae1d0431a86290db61df44e88a150d923cda3bec24b0e9608aa38cc5db0d7d172e20b80d908c2118c225898b132626644c7837305ca10ec1a288e901ae247c1e587190e96172a38cc43b104a0e4c0b79471129d172e89d882b10620ef42e587948bab036422587190efa0d142ea89d68efb082c47e88f311ba1d2c416471993b60d1448045d58e32249206bc0b101ad16461a089be8ab70c1c3c44427864a0c8c7e7441781b218d431489e7082e1b6c20b86c10c7218bc3ab8463087616443be841d0bda500446a91430f12176c61887972109105e31c862f0eae105c61986c9084d105e20c8417299a28042ea8c310ab61df639b8a188bab1e5ca1485130be2486a2c8c7371325156e2ed85a9298d109e83e841d8e6e050e3a58a1882830b9441b40d981b2050431486390e8210742088475084e)) (q (ReplayFast.packedGroup 6 0x9661828137018e0962070c0e1209e194414d9065028e2072070c05d000e416414d80e120ee0a149508da120fe0ab628f8fb8850b00bc40891c9050736f437d82439f2a144483e40e1805e017414d824301c23ee419087690f861f048e4914b0df60a0c83e86150a224d5c7ca40e1800e416428f906501c241fa121c00720b213cc341805d0536090c7dc851f20ca41fc0a384e7254241c440b85551ffa1f1c7ed8de11fdd090e121907109ce4192121c13b000e41642798683005e0a6c2aa8ffd1fb63fbc6f081cd0f8639a48e4907f258a1bec388907c806b13748324007806a001c7af84d120c9001e01a800701bb413c2629064800f00d426182ad0cf601ac14d8047075e04cc83284cd20e2154c2aa90811fb600e41218803100e452c3e78893050a3ee40a5806d1f2a0c1406e80071012072c05f82d507ae410a1d7c2ad006a130c023829b20ca133483891fb075e154c2aa8fef208642047ed803902b2073c4044035926600d47af4933a0ca00bc495c14705f90ab683b8645125624cc7af802f055a4192499c92b006b00d4832492ba0ee133c8324845a10e413a01ac29b006a350c83b42579542387201ac29b26b23ee403680351f2a1f6c0a58803108a421c8278511212e41f416a864b0df60c1c821803904ae3f6c1c489258ab2420201ac29b201a41fc72f904f0a024a2c01a867f0df64eac83e90810e224e7a425c80b1096421a453c29b124a24ac03780bd01760b540f388a7208524ae82c829b12560b541d79071125b16542558c6292573fbc14d8dae924b0a6c03990a301760b5482189251fde0ec456f892b20fe147c832813f1f7124ae832829b201a41640708f5f00e61c1433a8133028a3e540208067209e422c83b84fb214602ec16a9043124a3fbc9a2929b102124960f388a7a5523f6a033c07304a209cc7238e490a9213d483b80bd0176191445a82d903da019c7f740e1828e038444fd235103d219638186690496051c27491ed113e1a7c82c805b113a3fbc3e38819012a3f6c0e581db1f9a160c83847018cd21c0414c84db270622648d6864312d2421c0008031203a3d7c16288b5205d14ce3b79042894b1c0433484db0c86122c35b8845109248044538865094a1b9c299845d0bb6121a086c7732085006e086801b1f2a20647ed491589fa140c8278f5f0c9200c402f81472771003e007800b0389240688791a912bd23e622985e5273523ce3b182f283a310bc41d883d227e1fc489381d1043123a62f2946a91c7083c9fe43d987b2534246ec3cb2581207e02e881e8d1f0b2434748b3899e379a17bc41505ed027e04f8bc080d319640344843939243a232ec4470cb91f8e1eb940283c300740f047b5856a1f8a211c01d1db90bde21182f68f031d747df8213042212ec24280270eb7128428a470f8a7616cc47a46f7841a1d72241c5f52ae10f3e298941f067321ec89d926a866f0bbc754430d9ee6180a0f4c0f726ed06569368d22803f007c0ca81e908820934124831301fe093412484410626034c9f186c11122256c4f888e314da0d4c4c241e9803e093412481e927c60c5c89a844901a625c418682b912d50c364b880d312320ae62ef959f108d07a60ca801f03d21b5c15c830d142a26ec47c430d869e0d4448a42b98492093407989f1123211144b882b906a21bdc52342b98492093407989190dee27fa0f4c6c1003e0f3c00f824d04920c4c00f844912d61b040ca844514364e2c46687bd1e22059c2ef8ddb126e28143178629049618e412486d714ba26ec1a68905138202c416d89cd0d55065600f819503d20ae4186824b049a092419c878127c60c5c204844901a60cdc4b588470fde04bc290851f1a5e267219cc9050dae1b04125824d049229741b289c1079e0c4c2048449067225ac36e86b9271622cc46687bd108e0514387869505b602dc4f343cf81a603fc448896a85730c7415c801e861b092412680f30b9625ac4ce824b04921ae446a87fb0ef907a60ca801f049a09240f4830d126e0f3c3fb88cf27161b0489a945314350f3e2ef824d0492211c6ed80d322d6286a186c31d0573092c126824910f226fc22084c720c6001418984c30a22147c186824b04920ae44218e510f6a39fa15cce5d0f6a3b120f4c01f0496093412481e908c211042638313049604bc07f848283d3065400f824d04921d6c4b54195803e093412481e911d206541e289251259065647981950812112c9f186c1057106564798215079e119c125824d04920ce437885df032a1b049c588cd0f7a211c0698313088a25c46ed88dd12950656126821508ce247c008802304920c5c89a80d3032a25c442387f7119e4d1c396879f1eb923ce126824911d324643adc44920c11b6e955883c879f093412480f3123224cc217824908a61d6a0f4c01f049609241e781e90b961b6c22988e9078a28d44c4892b128e564c3be48e9885e09243adc4690d7220f236dc249049a03cc2e5824b12aa253c51a83ed078a258c215863c83d30f3c12491bb0db607a4217875b078a28cc4808367148d1d6e3178629049609243ad8367277e23ba3adc62f0c52092c12493bf13951bde2178a668db7092c12486d70db50f3e126836306c21bdc48a8431079e46f447446f7849a092407986f7085e07a237bc249049a03cc2e583cf129e114c35c883d12fe) (q (ReplayFast.packedGroup 6 0x3f6c0168039203a19a438180650f8e227483284e9028e47b434f90590c8246ac84082c320861dcc2a9907080cb015c83b8039203a3f6c83282bf005a13a40a391ed012a41640ec93b1208500e60238fb900ae41dc7ed803900ca076c83e8067113247246de85111f29019e83b80e11ebe41dc15980690a3e019a0edcf5f000e40bc83b82b300721c2437d91c9113201a42b4866927ba41fa034c4e920c9019683b80652392226403440e1a0b209c48324069800e40bc15986451c8e39248328e1d20b21a44120406585660a0a023c05720ee019480e86450566011c0348f5f09ea416483288b325463872034c0470986019480e805720ee016409d8e3b03b6090a033d07f0cd21c0c2b4404780ca4074003902f00ae41dc1598fdb0072011c18e832520fe01a483e87090df6472444c80671ebe04ec0ed406780ae41dc7238e49245e410c0709059274e153403340e18cda15a426980e083b7015c83b8065203a0acc7ed80390df6202c3e38709000e40bc3b48de11b9e13ac7f790591b4a41c2034c065203a015c83b82b30c8a144412c8f94808f011c7af813b00d241f42888f95129a025e386906480d30acc38486fb060e4362023c007205e0acc7238e49008e025c7ca851100d241f482c87090df60c1c9d388070a9a2084840836b0266559429940978566191412c40698566144483e86fb100648040ed40658206015c83b8fdb00ca0004019802d1f2a3d7c04b8103058a01c48d58871259e416483e868b20fe19cc10b88af09863832032c10300ae41dc0348f5f040a0b1403891ab259e4164345806520fe085c26193191ce2214c7ca930310e219cc83e4217858a54842388152840b01a47af810300ae41dc04bd02f0642368440b8855040a015c83b902f054e19940298e471c92090427a868920fe0cec381831b00e60b3c983826d04de3ebc6269607056e0e6ca11406980ae41dc7ed813b057e01a40ec81cd20863fbc04b902f1b42205c3e3868d20c9025e16193b100f60a3c9679059063a199c26b809680d30afc3b0902f00d2085c82c91ab09e20b0c12ac10d20e1085e03484c3057e4fa43e0920100b24c62034c2bf27d21f049008761205e391c7248069040b41640edc8b320c901a63ae8d8a80af3f6c7238e4900ae3ee403490590a923d7c016813b03b640bc00382a5203a014c199807d1fde07340ac8e631bc2410c3e182d10fbe4c84ad441db9c92391c29c4069a0ca015c7dc80650cae3f6c09f82550cfe129c03481db205e001c797901c83b7195c10b40699fb6015c7dc8065027e129c12a867f1ebe055401684d105fa40bc0ed820520860aec1918d2d00d229ec3e1861503f6472412d420585964e520edc05702aa3d7c7dc813f1fb641c40ed820514f6407470581fc894f128c261850109fa3d7c838802d05fa076c817808f0f861f048e492010952129c30a84ab04b701ec8ea87d720864074157934e84ab015c44a4217859a4db2034c4d1042d015e7ed806900ea01b403c80771fde3d7c82c902f000e40740168159039a015c00582a51d3e41c412a904305a24e54ad4867f06fe41fc0b988152541095612d906480d3195c7ed8255203a1f5c817806920e213f425a82d305a23d7c821802d064641940a38e6920fe47ac84244b584aa4074029806920e213f42a38e470fae3924199905925ca56a42669065205e12d483f82f91c8e39246a484d8896b0a8c15284b489b31c14035900d1e3a14bc04244cd8cfe4e5225acf5f075f3a9482140699c92391c199806920b10cce279852a80d3095480e80691ebe1f5c81782a51fb6076c016805d09aa4aba034ce470fae40bc0298e4905a6364c2a4850100d24b6c82c844520ca133419993072c0e1acc15b942286673924723854920b2410c151900d272641fa12ad065000e40bc1d7825520e24b847af81472a260b2c82183230aa63f6c82183871ebe094484083ab1cda29dc02f81fb2512416212acfdb000e40bc1d78255040a3d7c1668047017908162cd80810562051c27381db155e29ec165820484ab166c7ed83af0072130c28084f31ebe4164158814703b6017c33191ed0d261f0c83f907d23923f7c1998711059618248218a7515020d1c12a43af826639249708f5f02ae0ac402685111b3641f482c864b060e165a191c1df03b241c42aa8fda8637410c3b980e1a0e2154c033c76f2101018e2a39280800f391c724800720b203847af854920ee4194386831b1f72147c83f832300c604cc0a584b51f29018e031904f01c23d7c003905906363ee428f907f20ca3924723854920ee011c27a807304a209cc691806709ca41c218dc0e11ebe392400390591c8e018c827854920ee4194386829b064236844a6813f10263e54410851106d60c1c83e4063a0ca018c7dc800720b20a140318fb901c23d7c0039059053619d4382831b1cbe3e54020814b211641dc27d88a68637018c7dc800720b203847af8e471c92136c26c907720e24e442be928085ab147c82c42858a3e41fa031c063027e4192031c0e11ebe0a147ca804100c60c84003905900e60a6c8328e0120ee1a0c27d82d5075e0c6c40188070fa62084087836b018a1be4385907d003e194c9cf875f0e56009a1d7c00720b203847af84fb0d060c1ca8b907c85ab001c82c80e11ebe13ec039868302062bb2142c6510536) (ReplayFast.packedGroup 6 0x6c83b8035205e41c402382c90219011e8388047009e006c83b8049125a4c1c086404f803641dc027805185664072027c035205e01c400d9077005e011415e81db208611dc3478562809300d481791ab006a40bc00d9077058a4074832870d009e41fc28f8fb9027e01244318534809f006c83b802f0e02413a023c01b20ee00bc8278041008a3e54416901c806b006c83b82a7006a41648328039803641dc017904f0c86095a01ac039006a3ee201cc02f209e006c83b8e0120c900d600d90770cde00bc82786430a3e41fc45a870300024222015c01b20ee00bc827884b23cd006e00d902f00ca00d401c802b1ebe00bc8278659008a4ca482c804720e2140c0288fdb009e07e423b80bf0d624204036867f270a3ee47de907e809f00ac7af804720e24d347f78503006a00e400d804f205d01460158f5f008e41c49a68fef0a0600d401c801b205e4ea4027d04307620a8c6294047809e3f6c9d48046809f00ac7af80392652416401a801b205e00bc827923f10a246b47ff4047a08600e49e08050806b00d401cc02b1ebe006c033902e806b130c01c901d0cb200d498b9058806b00bc06e402b803640bc017904f006a410c01584cb09c241648388007203a1964a7f402b803640bc1528035208600bc827801b205e011c02f8fdb00c64074168804f00ba00ac324805680c70174328829f0055017e01a9043003640bc9d4806480af0a5483e404f803640bc152907f008e00d4821801b205e017401c901d27523f6c44f9314808f006c8178065008e3fbc01a9043003640bc02e802f209e00c49d482d11fb6073415280930f861f048d6914b270a207c840907f22220a547ca848f20f9011e01a904320e2006c817928920b2011c01c901d0cb20b44152881f20fe19fc14a86b120fa24548324047a0e24a2482c801b25c640ba01ac01b205e0174017904f00620aa401a8047102e1f1c42a8e4f012641c40e98fef2512015a01ac02f006a413a023c01b205e00bc827803100be3ee40238e631fdd011e00d902f00ba0aa4017904f0062017c040804720b21bcc04887c10fa641947dc8039203a4a2403e9071009e3f6c01586151119013e124801b205e013c0ae8027018a0c84087405f808e416400d902f0a3e207c83f404780724074124801b205e0aa402e802f209e00c443b8dc31fde0c7402f88570f92011c04980911fb6072c099804f02ba018c25882ea80c704ec7dc405f80360812024d1ad0091015e91f9058809300bc422403980c6006e017904f00360b347af8035005e413c00d82c7203a00e40248fdb005e413c00d82cd1ebe00c41659043058e407414c824b0ed212fc7dc8fef1032397c7ca4049805e413c00d82cd1ebe0b2c82182c7203a419402b84dd0f69011e2658d2c80374bbc7af802f209e006c7ed906509ba015c02490430f6a407402380770fad011e83292ef00ae01248218f5f0576006c7ed802f209e13743da901d008e05545398e0b03f5015e83281471ebd01269778f5f23aa3fbc02d802f209e1374023801b1fb600ec04787c3235a00bc246904e808f4bbc7af801b1fb607640e6904323aa3fba00dc685003651e47af401ba0ca00bc82780810062137400d8fef00b6011c80e93a90fae4f0482180772102074c379864d26e2023a023c2b120ca006c7f7805b0d0a011c79e8fb8808f00bc82784dd006204f404887c3235a0a8200dd0650d0a092c017904f02ba475403d829320861f5c18e82bb203a006c82c928920e2077c0238fb910320bec7ca4047805e413c26e803100b204f405680931f2a1f0402487d325f2009a00dc07b0fae40748ea9043057600bc827906509ba00c4040824b00be006c379869680734a6c3e1402f805e3d7c023907700724b84817403980ae00e402390770aaa41c40178f5f0a02038488684ab0b2a3fbc003901d2752410c151909281c3011c83b802f1ebe019e1698065800e407202bc02f1ebe391c7248549008e41da017c039008e41dc2aa802f203a4ea483890430ab201463b89080805f00e4028804720ee392401790591b36018a017c2b10072155483884d500be128c01780571fde12ac0ea83c280af001c8178039008e41dc2aa907123aa410c02b892480c7001c81740578c9e00bc7218389056a4f2a023c0390ab2420402380538eda41c2023c5550073018c82c805720ee419438684cf00ae41dc01c901d00a601940238fb900da019c27f81db0aa64204320806320b219b4070869e83b70a6415e83ae81c300e480e866500ca019c27f80471f7201b40298fdb1132225c3ef80e104de02fc05e932d06fe072c0a58fef1f2a0564019817281c3019401c901d00c6038482c406780ae41dc0329071007240740ed847700cd081691f902e83b7095483b40e1858a1f6c8174063808e3ee402b90771c8e392403190710a3a1534033c76d2101018e7248e4700c501960238fb900ae41dc7ed8e471c923d7c016806500ce416407084eb00c641c2070cf5f205e017483b82bf20ca051c04887c12296380c14240679ebe0194817805720ee3f6c01684d712564192032c05720ee019c032907e80cf019c83e805720ee00e480e80471f723f6c7ef82c320860b5415f84d70cda3e646964067807240740238fb900ae41dc033907f1fbe0b0c821876f00d34214187908080cf015c83b8065857e)))) (q (q (ReplayFast.packedGroup 6 0x15ea142c20b090211fc2e68801045d0a0e07580fb00e6008a138c6c1299909b689f87ff10762364a74876b28d1053e059814e84b712bc4bd4259890211f40d0857481e7581c079425784ae4424265911284af138c26b90f884ab44fc89d8328849f376ca6f83be849b11fc24088228497171c2e287490ae5092621e87d8814312542e08eaf299a145429f853d00f603ac05086a10a19090e1e983d7079a2d0a120c4311d7e4f32115c0792081085e2ed941728c5081622984312562176c234876b0ee2504417940138bf203640af841908224774009912a82bf08340af85d883df1b5c8ce41e18bb6371c30141df8c0233820edc11d067507662f8852283a714c4a5f40358296548a008c011006907360088974839300443c041bf80222062050c01101410656008875e831f00444b741898022245a088c0110221050e008848480270044009407f802201fa0a0c0110cc104f6008863e8277004431d412380221012087c0110ba1043600885a481e700442b040e18022154206ec0110a6d036600884b081af004409140c580221242056c01106d1025e0088d5a8127004418f40918022062203dc01105b901a6008818e80bf0044160404980220e3201dc0111109009e00882aa80470044013401f80221af434385211df1006636086168023004431786290532007c3588019136a533200fc011049609248ff40198126004412582490032007c15182af2129007e008824b0492428414d90d080330f1400882990c5e18a400f899106aa0d5c1a086950d62241450285cb133a00644c78d6311ae1eec3bb872d1f8e02b200cc01105320fda008c0690092024400c801100be093412480f30b96036406e801f00460d0c19a8a08804717ec3ce801f0876176c317863904921d5c51794630e96235486491430ab5004602480190122017c125801f05f208ac0088905068a3f94502401180be007c17c8011049a008c04b95e100f611942f2833d0dba1e4c46a914300761c6200cc0910092017c00c8a57018a025c48740c5849a092407985cb01890066048806901ae006408f920681bb092c12486a929c1006600c802313624d240e240d780d20124048805f249a007c17c822b01c2035c204912b03ee0372070c0690092017c00f82f90456092c00880190492038435480bb05ae3a8c1f940e180d202442f9924d0496004400c8249032a0b6a06ec24b0032092416c82d70d524bcc92640d78be6092c12491dd249a4da40f782d6818b1b3c52b409180923a8c024805f012102b639b8a1a812318e4317824b0eae001c0a18437012228bc4cc89570c7a007c1a189fe812318bc31c8757000e18a43a0824b0032008c048841d210602b43ce9431039102b681683bb1fd902461258019004605040df83f32259017e89780d68093024c02f8091123e18bc31c93490092294a048c2490f3a407c00f8305060e2242047c74d000d01ee229890508be11744ce85cb140901a60348091011e01ea04bc35b003d02464c480911382024e04780d68123023c4d9809112aa0d6c1a188ef136e164420495c08123023c4d9843108ce092c1a189b70c7a16441e28409049e0f62047c2f9003d01a6126824901ae01a4220912f062a034c4aa86c1112101ee4d989c113460d0c47785cb136d01a6126824925d6035a033c0f50bf2019608f880c80c703d428b405f923225aa02ec5e500a1016689d832a80af44fc37540538dba512a028c53129f5013e3a5800680931d54023c749000d00f6a08926a80773a8c5a740398a7616c42c940379b2e361201ac189237d00c61449304805f1d24a2385a70ef500ae0ac80610f49006e03080c70f59001e00d9077005e413c00384db20c9001e02480071ebe00bc8278031006e22743e387691f7222648d68035205e00ac00d90770c86419428489a10a3e3e54432907e806f006c83b80970092006c83b802f209e4c3483f80071ebe00c4321869f0cda41648328147277601641564007a0ca00ec83e8037205e001c80e80450492006c83b866f009200bc827870d1c0a00e47008f9520b23ee40a580cd0ba60c44039865d24c900ee00d9077006e40bc3378049005e413c32187090d3e54dc44c88971f7246b43ed905920ca47bc00088b5050900de024802f209e01c401b8667007641f4708901d058a4b3a01dc01b20ee00ac01b866d20b213e4838866920fe006c83b876d00d100de00d9077012e00bc8278049003641dc937801b20ee00bc8278037007600f47ca8fdb203a0b149e08871210241f402385328093013c0248f5e809f006c15f90768093006c83b8051009241f4029902f00e2013c83f8299003641dc72388710cbe01149f58f9504de4b3c15e8691208641640f08e711de20cc47dc405380360a9c83b404f803641dc15f82a7057a3d7c81793352085012600d9077057e0a9c15982bd1ebe40bc80e9043008f11dc840802b003641dc99a907f008e416427c8052808f419400d9077005e1294827402b80563d7c017904f003641dc6df88990f8600bc827802b1ebe00c400d90770c860afc986876920fe3ee428f804720b100ae017904f003641dc321804920b2013c0158899008f3874832402b805e413c0238035205e01c401592ff1fb600ec00d8d5720ed00ae0238035205e006c83b82c5203a0b24821876f210200ac2ab8fda808f) (q (ReplayFast.packedGroup 6 0x3e6c11a40118a763fdc0dc8eb30bea163c0f3801126ea461c109827f24d1078e29d898d2aba06fc8f1418f802601942d6891a81f703ac07d8022822712ec7fb401380ca004c2cf85e50bb611fc24081131352082c41a882311aa358c462912f13d61d8c35f411382260aa452a4113822616b448494a71285044e089818f128646ec1ad89ea831f11ec71085ab092a297a089c43108a617942ed83670902186c30c861d08fe20d441188c511aa0d3c3c4879306b61b9c9f392de8027004c106822308221d72009c0650b5a004c46f912f2b8251c449384090852111c49c892f031e24842fb89c90226451a0c7c4530bca176c240847f041620d441d88c52a121c643c4838105fe4cda009c18f126a17942ed8dbb0a5e24f44c68499024a004a0c7c5e50bb6120423f89210416208c03fc8d50ff60c14a43406580fe08a40f185db05560194113818f055a24820c7c2270bb617dc49a82bd031e24e215ec4590bca120423e847f1f92579c15e8e311c4e0ed42c18de8844f17942ed848108fe3f242da8e3080cb0aac2ed85e5090211fc15680651f9251c42ed83ff0c0621f48a187870e5a220442c847b08fa0bec11388eb09da269429d82da85f711ec71085551c6101962ed82ad0556179423d848108fa11fc7e4860307fe21f4440914310b21e1c39692b1133e17dcaa68a4f09da241c07a80648557176c2f282aa85773d9430142ab8c0621f48a191930575078e114807f04b229a415581e312920964a4885b51d05078e0f182590f320f941f383e114b2271c7818a288557096453481e3055652444a483d714850aae12c8a5904b229a40f182ab12220d6c5ef89f285570964a5380f512923b3c15541e384b20bec4d685ed03c62964a8484311076550c89f83058dba403c08190aa83c709640f194911291078e9cc825902ce0bec4d685ed032228a40f18a4285fb1d743bf8005299a01ec2d9849529790bee12c85f705fa119c17d847b060a06440c2855507e640ca182c25908ce3eca113c5f708f611f468f8463044e03348ee8141009a412c2c1904685f717dc12c82fb05fb063c52c42fb88ce09643ce82fd05f6252217ec5b520e50bee23381cb1d86423c1f942db8b66157a15dcea314450ab6240847f0416179c7e442ab87b628a2151c5f7031d05ee2a181bb02f64e92114c2591302176c114428f82420722114c25913021794240847f051e0a8c11482bb12a108a611482ac85470a3c4b682591302179403f897b08f6120423e847f1f92180c201820b110242dc4a888590dba35f448d84ed12e6096c992428f84b226042f282db12a201fc4bd848108fe21347e482bd051e0f9448d428f836e37a41da896680ff01fc4b385e9090211f4147407f854601fa070c2230b92102407042a385460aaa16ec46301c10aae12c94910556296211bc46501ae08da03fc07f04b22524151c5db05450b6e240847f0577082c7e4407f857601fc0d18966857b120423f8603057a21ec1ff883480ff0aec0d1807f055628c216ac5db117a464a169c2d30bb10af6240847f061a100c7e4407f888644ac0cb81a1034601fc9c4899a80ff01fc03c847b08fa411c2aa905485770af415d42d38a7e036215ec47d0902178c2ba91a310fe23c215dc259130209647518a2911ba290a154c44308c607320c7c44308c6063a151c2d308060a8a147c4590ea60aa212cd3491afe0b5412c82db05ba0a3c52f94911d46250c15d8a2307c21cdc6e48a3a851f096416e828f05aa0b6c6bf94911d460bec2d1848108fa1d2415e857308be219c490899511720f84a4542fb934a4b6449e42dd851e0b549a48d7f12e625ec4a8845f05790a3e16a825905b64d2488f8189032e25ec14791a311ae46cca71895c84b3096416e845914610b7612c934914aa35fc15e8a4e85b74d242f485ed12f606244d442d584120b542ef82da85ab35fc17d82d50bd20824240847f0bbe0b4c41185a311aa0b7216ac2fb0412447c0cb85df05a90beea168d7f2692096452a82fb1352001423185f310850bee8f493490b7e250c2ef845f0bda0a140cf8a3a85bb49ac4d242dba69209646bf8a4f14aa168c16942d5890211fc2f4886b051d0b4e240847d08fe17a43a48872856b19ac37540398e8600e2156c8e512da51d44a84259855a09649a48453057a25ec8f482b512860b361f286de8567119c3cd9272855b50b415683e507ba3a8c49742ad84b20ab42299349057a250a156d349055a44bc4f582b302ce526c1ad890885670ab422982590b5e10c4159890901ea1fb404081568567021c3f64113822601a4a4d42599afe09644d285f30c1a166c15582b284b335fc8f482590b7e24f2165d1430fe23c442ea9346807317bc01c42c98eba14ec1098211058e06e425d943a858f024401184a10ab90b162b68d628583083c2f88d47025e4dcc29286f529d6161c00285d8857b168c15142bb8b4616bc4a142b58b3616e43ac800705561d2c51d42598b3635fc12c82b38b62297a12cc5eb04b211e4555413b82ea04ea157c48108fe17a4a058d54855b169c155c4530545023e3ac808e8547120423e82a2855321b4a2342a38e92511c2f4886c85435334360829f9136478a14dc4af1fee54648f885410a861c54a06810d093a036214ac2710f110a4e3cb954a851f120423e87490af50a26240847d0ea6) (ReplayFast.packedGroup 6 0x7840e68b0483c317940f0887b227650045a8401988c600640e685db0bca0bfc298819b17a60dee3018325945621f217fc5db0b5a531c67d88ed196500661548018849b464c64040198bca0c94297837b0032093436b88a50fe221f40f0c2a103c109362ed83ab0b5a1ee200cc5db05fe00641268cc0803300641c4c2a11b8d006636b845d087a17942ed8603216e006443e86dd0fe21ae4423825f01a6146c966932486f70e242f2837b1ff2530436094cd1b8d0dee21e8e8d06f632621c4cb99179616b421d837b84e208ea192c5db0bca181443e91430fe21a8c2ed82ff8b5a531c5de41cd888607320a4c325029101a603482ff16ca30ac6828431050233e217fc06904b617941c4838d06ce0dec17f8b6686f70e34034825b06f61024378835b08062cba204c25b00d20e241c685e505fd100e3ce8f0085ff096c17f84030c690bfe2ed82ff0c09101641d913b11e5100e43d913f027e403a1c6c25b00d20dec1c485e50bb62d641c68d070a6218141ff887a871b2d642ed831d071a324c1ff887b0c0a14bc8978cff05422f121ffd13f264e33b21c6c6f916b229442ed8635002610ec43d887d2276450c1c69486876b004c21d845f0bb618148ed887b10fa44ec8a1838d9ac61afc3c487230ce2191c362888a8713307c58c8389071a0d845f1438d88a6176c1c6912f16f10e362188a17181a097c60b83d114650e261ad8bf286f7096c1c6837b076a0e221f3c34f07b30d9c66443b5a25e176c1da8cbb174e0f0e47b83bf826e0514adb43b588be176c4898105069e1feca7c8bc50fe2450c2d5843d04364e2c67f80d32b310e3660f834f18010e2612d836b06790dee5ac834f16750de63c4827119fd0dae1ad9312867b31dc1a78c9280d301a46158b65233e33e2198c0852b063392034c33d0bce096c198806906d62d9c2ed853100a2270c597436b84b60cc419e806906d6110c83a436ba2b6176c2f3825b071a01445e994bf1ff214bc1c4406988c20dac1bc8b0508863f0c034912f165d01a61bd913f22764b0c3be82f51d4651fc034912a86f3179c9978b2f297e3fe429786c1299a2d7a1b5c36b066e0de21b5c3b506d50ee643e8634876b4cbc1d7436b8bce0ebc1b583b18b5a53021d7d19f17790eae8c98bb2873f462c43e433184b60e7c19e833116763c1489f912f06f62cba198c25b06620cf619e8b18873f0cd41cf8b051676015e02b8f04873f0cc419acb1916f2177c19a439b86962f8a19ac5ad06690cc61cd913f06610e6e782932719650e362f28ca10a62181443d913f264e322a1c4c2711a190e065f9805118590dee2f2843b0bb621ec462829503c10de637c833d06d6467c009843b0bb6117c51b85ad29f242dcaf3823b0ce21d1436286cb25a222a4464436ba33e322a1b4c5db1eca18d219ec5ad0bb60cd6a638c1686671d2c60b433190f618d2196c32d18ee0d5c624432d868a0d2c61d432997e60d14600432399160d14659431f84ea438218dc3e5061900662ed823b003242da188c83d04090c3e12483078dfe3e3a17fd1df04090bee150832c855b1fc415642dba27e0af641d887b118a11a4157c8f10ee25582156c013087a177c788821b02b200cc9b142ab88be082c89f913b077220c201bc26927ee00da144c431280244c494b4227a162089c80742858bbe1fbc462827fa0d24e2a12dcae1009f1d6402741838892097c73a82ef1fce45b40c183ed07560e94209837906f6196c447839f0765089e009873700c2514c8ba9295119a05640b887bd035e211c3d487e483ab02c40a8401383aa179400985dd090211fc1048833119a089c3fb8259887a44ca127c763268d093636b94cc844f004c0ea85dd0412120423f85e50b99075612c81d514b2004c1138949047f114c16642358bf2047c29442298a76296a113c25903aa296411385ed0bd226b453493ed264624441a78a0e844f0964521825903aa296400983d30e96254ca3441d58026177c12c8a430026082423f848103aa25241148d7d135a17b4113422984520964534801304120abc52141d58026177c12c81d528ea26b422f85ed050a067c52141d584b2075448842298bbe004a0eac0130bbe09640ea8a6900260824114824d10d208d44d6825908c617e48ee81970512290a11ac47f090209640098209045220d43f78085145210d410d80d3295a27cc2e688011e0a283c0f7828a83ab096423f84810026082411488350fde07544a485cd100220cc46c853b1afa16d44d6845f1e0a0a1480794ad141e065c08189f3236e17d49ce859283ab004c12c808503a908a612c80130bc217b42f489ad14d235f429d8949010a28a46ed816f0fe61fac1f093b714ca16cc257927b28761d0c0cb8a4308b2093a113c74b106653f2112c42f035a17ac130421f8b6a0b220eacddb145103163b1878680cb14ec2fb85d88027004c12c898100ca25240ea8a592376529c4f9835b12210196009825900ca16bc53280c508f63bd2062c01304b21e740ea898108860964009898100ca252423e82252256031412c801300ca25242d78a650b4e263453441d580260964a488980818b087c0df80c500f201b47f581d51ea9079e2fb8093047d063e36d86d48027176c009818f00ca166c2d4859f12e625ec12d853b1fee3acc0cb895112ce179c22b820b0bea120423f85250206))) (q (ReplayFast.packedGroup 6 0xc32029c25b08324c74029433d8c8e1212029c36b067a125c1a786d7198e179422984310f3a1c7402982bc892f083c65d834b18ba17e436b90630f3a1c7439086a7241e0432248c1752255057e015825b06d6057c1a791bb18ed057e12d836b02be00aa247c35b06be341a20cc25b23660f021ecc41919250f061e083d919750f061a783531a0d01261e088d680630124378812d00625222224c435043504ee742847b000d03e6220917c806300c4024401581f21124024912b002a04ea027c04f19d903e622480f8891b0a2460b448585664b7a240c0fb234110265e8932f18550eae1508c98849b176c37c8461063a46cc2f2860510f621f43f89143049a10fc1f583ab1d12357c5f9841b25850eae5bc8b9912ee0ed2126c5db07563a2412641ef85de110436b81ef062a03f437893411b5221e21c0c02b0396096c8d983810bce30b45f98e8516f10e062ed83810c0a120443e94bf0fe2450c8c989e91916115c6d881a5035211e499f42ff8bb60eac8c5887d0c0a181c2f382fe8757176c5bc8f470755037606e840889032f4c0288b9888ff341412d8d070a62176c2f2860510f644eca008cec88fb31dcac18caa849f11742ed8105049e244a23dc74b19150f9e29794be87630b0443e860705ff16a4166c2a118490b068a186b922ea097c606424f840e1feca7c9143049d08fe3a58a3c82bf46ec649410f8bce1efc489402b8056096c00c80570862114c1a78b3b23662c6433587ef107611a41b38b67021e0d6c597410f8dae0cdc5828b51108e0f1c0699331168d00ae12d80570056057c1ad8431021d04be24484ee821f322c1408bf28057015c11f82cd003200ac2f9820f058204bc6a385252a4e058c2ec877f021e1b6424b8512859b015c17f823f886244bc11f82cd16f10bfe00c802b025e4dca166c281177908f60b2802282bf46cc015c05704b600ac0af835b18ed057e1a7825a80d317cc107800505fe057c895822101f604ac11e402b80ae0064034802a8567228c20e406997be0ec403491e9059a0f9a015c0190566015a009c0130055006e009801a88f3004c558447780261cc2238c0132b6100260098008888f004c3d9442980261e9220ec01310b51026009885e87ff004c30f413980262172076c0131111037600987b080d311442278c0080af006412d805716b201a406e8797027203b206ecb6701ba2c141ff8e85165d0ffe5b380dd160a46cc9978b1881bb44bc1af8b2e80d3015c5ac801904b62cec1a9942116cd015e03480dd00ad04e6378942903b213dc38f40ed8be20ffa06ec01901ba04e415086110f2e03b4002825b0be250a4375841d1ff21b047d0921b0a2503b630887970dae1c74390867f0dae50a42048513093e15542a98e9281bb006409c80ed236610a415080dc885330b48cf8cfa81bb46cc12d8e85000a118412d86eb0812107494c80dc883b19ac5f940ddaae60fa40608e2d2b9203f406e44098dd619aca298c0c81db006409c80ed04b61bac3358c0106a630b2076cd9d0be647a420480d311221b04289804d01da4992204d1e90be6083c28a921b080749b400243ff8de255c438f822b03b104e600c81390c221e5c2f8942907ce1bc4ab8871f03b213dc11543e796f217b422f85f104b62e9c78287ff11b21e4c36e852903b2175c006941900f2145401184f10a8e084c0029280875f0d7c5cc413982720ebc5bc413984b62f4c8d98353174d03b693685f3041e00142ec82d30a8e03f428a405780d20064076825b178a04e460f805719760f9c6498e890cd61fba1f3c5df0dae0ffc3f78ddb108e336406993308273096c5e285f3041e0ec46498ff90d82145c28994cd009a04e21d8c5f3041e1b5c28b8513299a03f409cc49f000a0b4c907810d26e503b60348bc5003203b415a8c1e81db006412d8069178a341c1d885f3041e0b040978d4726e614942598e85192604e406980fd01da224401186c102c6144c2ec84970efe043a09cc51509ea04e21d8c25b1a0e0d4c65d406980d200641c6d399041a35fc188c00505ff17c42a591e880d3006417f83110be249b42f895710de204b410680050bb214fc03480fb0eb50c4620182ff8032096c68385f124da17c410680050bb20bfc1af8c9285ff03fc0b0854f0a2901a633b853f01b9006612d806900320bfc188931d1dd10c4617f80191a0a096c1a78cc685ff0bfc0348311071a096c1ad931d04b62f7c1d8438d8622096c17f83e70a6214bc686838d06b632821f3c31107ce0d6c12d43e78622096c03483e708ca04bc204841986ce3282204c5db05de47147c743e787ce096a188c25b05fe00640348311263a341c897805d19250c4600c825b0bb60c4400c82ff0807096c1b58bdf1925035e06b956e871b03fc8f143798dba550a17fc01900d2096c17f91b30bb60e34188834f19921794298830e862332ec47f8d0685ff006412d806905fe2d641a791b316750bfe00c825b00d20bfc1c691b306f20d3c1b08c49117e32ac12f86b906210de621e85e51daa176c3f887f710fa233c30185ab06f10e365e2834f23662e9a17fc38d23660bfc19e43b1869e31da1c6cbc506b62e6200cc06900320aa45b2825b17a2177c042957d19c9006600c91b300d10bfe2f283b083c3021c34c84ee839b14c42978ca11a1a09c47fc401980d2096c00c806908c6) (q (ReplayFast.packedGroup 6 0xb4445b400d865a0034a1e80ce85630afc15890c2819f0b7c006832d08820c4caa9831700da545406794dd1d72569a18bc98d05be0c4c16480c08627003492742df865a0b7c00693fa85bf0c4c196800d05320b7c26193d7095e4f74aa982eb062e1b5c3548720862f18c48c4800720623fc4441905a8627263416fc00d05810b3e0a283be8513118c04940cf819e494c189424f87de0b7a006c32d001a05062fd808320c61d74041919d01fa0bbc230821114220eca041c6d70f3100d629d814124f5005e175870e801b020c00b832d0882093c26f828900da087c01a80b9286e003418b84690e2e16cc1cd4289865a137c00b824f010611042fd89a72b9211a40d7424f931a020a10fc5f5088235f4144871329b9020e2fa832d002e0dbc10f84410bf61e644d382cf2b9211a4929800d00ee020c2978bdf049d020e04187170e2a56a42eb8316849f311c5f0824f170d0b3e2fd832d002e0dbc10f8799134e1104ae48f5708d20b3c92982a500ee408a234c4631afa0fd423744298c4a41ba1b7c0171c5a17d48f2804123ee02f2167c5e50bb6181443e9143292e31040878bda843f543c6be80c0835f494c03a870e802f0cb400b844120d9044e31b916c819b01bc039943a809b17d410f4017802e0cb42d980050a760fbc2fa95ad009a513c39485d8809b0fbc8f28e2d008247dc05d40178a760cb423583ef002e0134214898c802f0cb4066912f08d6005c29d832d07de1b5cad785170126494c1758112802f14ec23583e907de38b436b95af0176005c0378073249216540a0c36f0abd033629d832d08d60fbc066804d085212bc93d92a50a4d033600280cd0a760cb41f785f52b5a0baca278ff72b92147c2eb40cd8a760cb41f791e51c5a03f405d806f00e63fda049c5f523ba06ec06c404d888217dc68f91dd0376024c68f95c9019a05040269374812702bc16781af01260334189442985d623d220cd38b0f12102621b8bb6880b117c14943d984be44848b643c3a3625234a2694b087834f5c00243bf8b7623d21d8d13f21610ebe0c59236873712bc051933905350e0606080a282ff05fcaae407d8a76163c03e91d086d716a45ff433786ce0d3c1b08c4c866310a43e5432d865a078e2d9853b03c623d2114c87b0b6a08a2196c5fb000a1e743ea4329800a56b2191c3dd0f990bfe43e888710820efa14dc4af0bea0a6c04981250a490b3680a87f4859316d42fa800505910b0600287d485730844a9f42b787da39f2149c5e70da1095e1a78367167d090e1218256851312bc291424384860f941ee8b4084af090c5a683e1199909362d68a70804f1b6436980268483095c49f41ef88564fba0e6c841233505160dc8144836717d47fb927d0b1d06be20a89c9056d057e54c8217153505160d98022827f518c3a583cd281d04ee0d9817503fd014e2f294be809f06bc3f380088063504c313402b8056096c0298031027e013c97a83ef0eb2001c23d83570481013e12d802b00a600c409f814508c20bfc1f78fc302be1d64003813b009d051619681ef07de4bd209fc759000e11ec1ad81378e9633b2018c0530056096c01884410eb204dc23094930526001c0278365048104de029802b00621d6412d81370f2e4fec19b41378eb2001c11f8353009f1d2c67d403180a6096c018804f06c204fc09b8145056a2f8a0a2c2b5058220f43138c16826f2de42f68288809f00c40278bc5027e04dc60f413fa366013a018c04f027e00c4015413f809e00ac12d91b3027e0d9c61691bb17a6177c093945919f504fe8d98c1f23762f1409bc13711aa51646764137a286462c8ba844519b1013e12d8759009e001c1a7823e80a700ac12d8053028a0ae42308137193e0d5c63483ef1f860cc45e8413784b600ac029814505720734a4891b3049a14bc09f8323026e0b32191c3c316f10736029825b0056051415c846105fe0fbc7e1815f039a0e0217fc2ff18760d7c63542ff86ca0d5c65042b98572327c1a28cc68573524417f82b9026e0ca217fcb99068a2e9a15cc32d08c644e415c847d174d0ae6196846322720d146408217064507be0f78cc906be31da0f7c353068a32820afc3af17a50516029802b04b6057c0a28bd103de331c8d9840883df11041a58c6922fa30ac78280850ff64604672414582be014c015825b06d6520c8d981ef2906110417f8531028a2f4c15c8ce686d7057c029802b04b60dac1d8839b07b20d2c1e043d9826e2e221cdc39b18010ec61b583b1026e2e9c08283c3abda081a1d8cb79076214bc16643c1974e04de2f385db08be42344238145026e58021b5c0f90eb20cde003823f069609063a58c5482bf00aca48805384b6014c0af8241066e0d6c5cc8bf30306327a19bcc9306d60cdc24743bf88623234a74424180a6057c12d8241077e2f44615808508a2339467c83c70dbd0efe2ed85e508a60f0484683bf108e0a261448bbc87831794246424180a6057c12d8d05178a307c2ed847f08be423476a41838bbe0f0a0afc05304b6060c0af8241066e0d6c5f98c9f0bce0a246454337863a1be46828a511926307c2f285db08760d5c1da845f18ba14bc09f8cff04621aa43fd931f268109060af833703070854029802b04b60f0424783d908fe10c41b383611a1e30b463585db08a2179c0c18ce7013e0f1c1208469080a) (ReplayFast.packedGroup 6 0xe6a27dd21d10f644ec47444f78b3e00aa27ac79d290913ce43e897889e3487401544ef8bb603120bdd28502f603644c680050ded13b62cf92b089d717ec6e385c320e5139e39b8779117222ec43391430aed08f605281f30479139629285290d12509c628802682cb5104a1340a98816059204ec0a9013a008a242c4e5090a332c1a48c6c89cb32f4684834d18bd1386059815689b3004c9ae44d791c2054a26ac1fb09a702c45fa44cd8de2162a010d413004111de2d38476897f055c2398142896b02d40a844b1823e17e428b852900221492255cd8128ee1462253c1170236008c0a1875a894b050c28b44998bea03d410687a688ef1d24a0794e288e31d647a5800687ff02440fe40ef8932047c07780a502990dd623883ff08ee0dd41c8449385de124a24bc0b1092d127608d802280bf039402f81450132080a24cc93b136210540d881b50246017ca2e44979362047c0d881b500be0532249c9ab08ca04740d881b50582017c0ea448f8132008a246c3711f95044e12f83ed022512161b1835118950bc6178945c87fb4c3c1fe8194848f0914123883088ff0f348e1403d8e6e10dc01e447d95ea06b457f447ba88e23548a191931d462d0a23cc6e113c511ce08d94aa88df1d24582446bab425422234c43d10e90f6612f916d07b2234c31b444d84aa1fba027d4e3009d109ead187c488134d94a344109886a20da027d0b1201e358c0ac81090e96013a01cc197007100c63a58030880f1a6459043f5a0f21c3483343d58a1a1a0c28343bf969a0f5458f43b38766095e59b825714e90ece1a8835314f10e760ac84788737176c18041a38b42179422c87530346171caf3436f8bca1fbc3f887f7227621f446794872b361812168c4570e9a1eaa0d1cd5503460b42194c5ad05750c8617a80228637178c4c14317802e487a189cc0506ba2fa2175c35117390b7e6b98b7885b30ddc09c42d18ea6519a161d52b10f50b0608e95491355011e3ac8046857f1d248da40c58862114c2f292b1040a0af441e913b2286031417942a78a5a181a0e7c965252d00d621785dd0bce114401a8603061a073ca5b4227a2ea231489f8226853b10b42158ab8853717ec8ad42938dde55420ebc35d172500d62178293006a53a43f781d711810a4e894842f006a0774a74426797220d745db40bf87ee3e348224041808202fa131c1210de25222130c5e71ae5093e0cb92ba849b11748654233887a1022022c04517f508962d485ad162d087e053815083a316b42d48b38839f073c3c641b388ae089201ac5dd03a1005e01a8133002d00463188010811f159404741af801a00aa0cac45104c1057e226897e82830f5c3c540fd8dc2024a05ec5db017903ce2ed80cd88620c3205ec4310b5a0c6a05dc5dd085e0c32036c3d100d902be22f84af0bea44fc89d8231045e040c0cb935f26a21b74a5d8598812716b485b40098fc20022036c42f2b1501162f288fa80771d2c2494035806a32fc1af8c72806b0d4c1a28c96802f0d9c6fd835b18f5004692c8194801b0cb4006943d065a0504006c32d001a3e94aa5400d8bea0cb400685b5002e01b400883eb0146033402280bd043e2632008c00d007616d42578011006901b600685b50a760cb400b806d007602dc354824e80db17d4021d1b1035e3fda01dc2c9001b0cb4021809300763c0c29d800d078603f42ed806d0b36581412684af036501b603682330731010e01d9553065900ee05780930a760cb400b85f50146010c2d9870f095e49ec06685230e2a1bb43748505007646fc2af4043a89e030412f83e9008602ec25d80712a660b62057c093065a005c05180f30b6602ba079c4630182097c1f4804301e606f405d40af8a76028ca86829a8127024c00680fd0bb602bcb0294af02bd02be2f2860310fa46d48a1874b292e2b4a049c32d088211a419685f729aa118c19485b3012602bc24d9374846753e485b8103084d01b622c8232808b0114021c0430c6e37aa00bc26309be005c2da8f3900da0b048188267054e41e2036c32d04c635f400b800d152652bc2ed806c84cf005c31193d684c7005c1e1853b09be005c006832d0882159413190310582130c25785b30e1e49ec82d9073247a214442b91ad0f920a7413384730526118ca80426787ea0994133839d215e4b1c7ee8f611bae41e214ec4c3203e21844e290870a024142149d3df053a1a049e94263956a2aa4539845d0dc216b42ed90b68467117456340cf8dc23a9a036caaf156a2aa429688ec802f005c19693fb019e0cb4220801704661c3c036423383ea0baa0d7d1b104c503f654b8ac7233e29d2067c01700da12bc2fa84c3053214ec2d9870f0b1e4c6c7dd905b26b240c2036c2c1002f01b4067832d0bf6005c220846f08c6020c0d790b2802f0cb4067806d08d60fbc00b85f723ba06ec06c80fd23c501b600280cf065a11042fd823300da0a4c237846301065372149c32d07de56b4a2742898a5a0a4a119c0cf065a11042fd823300ee020cad7828929b908ce002832d08820afc0678005065a003417c83ef0a7617d43ae820f0052346c70c823305d61a942cc92a51c7d033e4c682d1019e001419684410bf60b0c041831508421d72067c0cf05a300141968441057f101c23740cf800a0cb400684410eba10840148e191b1e1b04190831515a2))))) (q (q (q (ReplayFast.packedGroup 6 0x45ec20983eb018610fc28480c880bf006409b83eb087e176c02581d10bce06940c582d322f6104c22583a5075208fc132872d240616d402f81ff2166065c3608783045d0b4e1f5818b087e45ec11f84130b6a134c8a741a58096006409b81d10bb606940d78259867248720d2c04b003204dc0e8949104b22e3c0d2859f0b520b4c01541a5887a062c2f385db0c0621ec43e913f22861e1c39695b5034909660e883eb087e0964185859b0b3e16a4015853b062e0ebc565431783164584933430b8876179c10585db0c06530443e87f12286357c10d878906e20c0c56384570f5d0966a4881d10bce176c12c921d0c0600ac1d78ba484b3524443d913b28b22e820e8c1d107d6176c5fd823f0316531c1b585bb1d6107462be85e5152e52445b794c124ce16a43968fc717fd04de2ed80c5003207442d4813683a3012c00c81d10bce176c301887d0fe2450c8ab825917450abe15e913f224e08c418287f10fee20f443e88cf055e5422182c061073a0862169c3af18e904de09b83af197109760d7831683a3176c0628bfc834b179c56694c118ee3a6c638419d87d610fc1178231032e040c0fd84d50132029420d80d10ca903762f3913f1aa2449c118830b118e069406e41378b3e32ea049c1ad05a1006600c8b3300962fe404992d91955024e00c8b3300962fe431a887b227e176c22f830501250376019801a8033012c09b80191d462bec2ee81d1096100662d6801928e209742ee82d30bce4dac301887b10fa44fc89d87f1228627f480790b1290e358c4238f11268e4e2c063819d03321adc3a2874700661cd406e42d38bba152a12ecb6f233e2e8200cc5750bce006412e8afb0af20744169425d8032064412e85db096100662ba80190af2147431a40198aea08342fd92d9003115d62ba8b0e8afb2fa42bcc00d047d15d62ed854b8b5a531c5fd452b841a154228ec87b10fa44fc3f88795174231c4a618ac6826f012c09b84ef0a39074615081d08a3b2ff459b863510fa3c8c5158ba284bb14742954257971e0d745d541378096095c12e86d7001a04da12ec25d0b3607442a5802b04bf1254aa694bd0e7a01ec289425d8bf63a8c3ce90731c961544a4f8ab7005617942e182d32a8a06844cb42578bf6012c18b81af001a0be43d184eb04ae1254828825d203e097c5ec81a103863fc22a5c5650a5515263f8887d24390b7689d94631949012e02582dc8963531c59a42dd8aa608fa169ca7515f6530459341378bf61e74a6684ea8097012ca3a813709de0b4c66e832b11aa450c22e85e50096176c25e8c7d225e12c45d742d38aae012e02582bf835e064e00680468097012c2ba813709de2b546be825b2922538c46a914315124e2c36082dd0942144a070c5e317222edc2cf85310325012e2ba813701c235f402582bf005615242a542bf8bf61e64ade404b8aea038416e800b057e0fbc05595c9009654e215fc57501c235f401585790df204dc1698b810b3e0afa2bcc0e1292215d22a5c353176d03862ba813709de31f42f2857d19ba17e410780e10af2167c2a5457d8bca14c4a5f80e1175d15ee5c88051176d15e663e94c1175d03f622e80fc8aef1b2411d4575841e17ec2b080188ae7176c18f45618b3e1d242ed91b48a9714e466c42d386820d2c55c42b7841e0b4a0bdc52d29f504de277817b056e51d409b45438b3e577a09bd3ed0eb2001c3a48136856f05ec277845d056e154c243c02b08f7177418fc749090d0afe22e85dd2bce42dc3a787510dc6150a15bd40522ae2a2c15f800d178a538c46c88390e92167c2f285fb0f3a176c2ff85310a5e2f245e182b7170a3b645dc8759063d0afe5458b950bf2117410785db06a610ec5e492090aa204345e28561288e128470988d482f713bc15f817b28ea11ec7518b0088f73c8c2f285db0b5a155c5e4832b11aa23648a18839097a17fc5ca852d01ee11be8f18bc282f70afc277846f0a962c042ed845d02f611ec015454b88de3a8c2a5456181b2532a2a5c5db12522ee2237c20f0ac215442318ea3005611742f2820f14de11bca2385110bb6235c46c91a3107217fc2988b090bf247740cb8579021a152a2b4c10d0a45158610785fb0ac200662a880188ac317942d094e311b220e4478455b8bf215322acd1430fe210f44238f110f12034c0b386c10ff10afe15f84ef0ab211742f285dd28ea08d421e86dd0f2623548a187890d82509c2ab8b2b097a2d72258c23509621b74069843d2621156615f845d0bba08d436e80928aaf083c2fc810d0469150e2f294c1067b17942ee860310fa450c85b8209087a08ec3c38d1506790afe2a185530bba00ac15f802b0bba16842ce855711fe0bea2abc2a116c5154e10785518eba153e0f180048a97128c29145438a86152a2a6c10d299a14a4291822b0e35152e01585498b3e177415f45438bf2083c29cc75d021a0f0229bc5a9017514d62cf82be8a67034c8f1423f8eb208fc003452b8b5a167c59d45218bba031228fd13b050904363768c51021a01ec24f85128a3b48dc0e845118b5a167c58241e984be07a2284c0b10145140600291ca854f16ac15342eb86860baa272c20f023e17e4272414fa7da047c2fc89b1036206d40a744fd867e55aa0a7c525028614a40a7938088db00140e441dd8bba179485b954308da07749a1439ba0d2) (q (ReplayFast.packedGroup 6 0x453c2cd91b32ae602742fd879d208a3e340cc81fb032e176c4be4199831602720c8c9ab036a06c408e8465014a02c41904139986e30d43138b7e813b02fc04e837f066204e41778445284504e609c85fb0f4602741bf8331017e02f417780f722da0fdc2ed9045018a0efa09cc09d06fe0cc405f844505de508c04e837f05360cc205fc2bf013902f604e844506fe0cc417780bd28460afa05ec09d057e02f42fd837f066202743cc943d088a0bbc07b916d07ee3a8c82283e50b5a176c2f3936b0c060e7c5dc40bd8bf60dfc1988333013a1e64a1e80bf035e178c09c8453017902fe1bf833106660274a1e82ef01ee45b405f40ad9632167458b40a38416180c43d913f10fa117c85b95e7201e42c468a86b70ce21d3c2b7841d1f92032c40d409d83223a8c04e83890a21027604e81910b36097c05680a30bb616a40628b5681470644056859f01460e242478b0483230644056837f1d46176c22f94c71262097457f4191866602b42ed94c7162502b62d68ea3032218d443d845f0bb6579ca5b819910fa42dc05692b1233e082c1bf91430fe2321c5dc82d9108e0c0c9c54191815a176c2f2860310fa1fc419992b117de10ec11d8ea320d22dd2056c5ad0bb60cbc2f3860310fa450c43d913f0562083404e837f06620ccc2fd8ecf0322154424781c3137237ccb0383fb020603ec3c487870d821cb4a6685c30abe158c29e849f015a0772197c5db0bca180c43d913b056251c419983990bf6518c5f6843b04761b042958759091e1d24a668c150b8614bc88e42b18b5a0dfc19884610562179c2ed860310f644ec89f887d26d6082c22f8987258642c4807877d290e358c171819902060cbc16c90ab17790b663389143268e1c8c8a1843d27164d1c68a88310c8e1adc16c42b18b5a176c19985e50c0621f4515892916e5028e04e80a3013a0dfc198843f256655cca0482b107010cee37893d6851b176c21e83ae82ff106c25e41198a5a181205ad4ed1a0d02761bf833109be02742758e4d051e0a3204ec28d06fe0cc4068809d016a166c29f817e816b137c1469067098641cc08c80b50a0613e427f907920b64144386866d1b3e407c9f5851282330dfc19892bd051904561ea850d0d5a194ca6640d185ea045407380d0813b02740aa81570232050a17bc12113190ac6aa683a1246d0a3626f87f503cf0ddc01541dda80e0cec14682f6837b114c0ee418d856206320ddc11d08ca54c40de81bb03ce050caab43778aca011a190c3211f0901c603880b8843310e42ee8218866b176c0628bc486670dfc8d9833085a33a6c0d6913f10f6507c90e85c70bfa0b42198c0c90ac2006211fc2a116ad056e07b91e28273068c60940c9833a0324a7381ae81930674006815b087e012c09c83eb005645ec2f287590826112c0038333019257b46af87fb045e08c40cb810309aa05dc1ec41398096003475183350272179c2ed823e82730064006804b1d460cd42ed8b05173225dc2d68138847f0e241bd419d8032012c0ad800d0bf6067411f83eb01d108fe1bb823f16ce123c5e983890bb64dac67d423f835e123c07b85db047e176c1c480ce847f2c1406785ab08f10676025801902b600341bb83ab07d6116c2f3848f0056176c1988ca117a60674301859b047e16a46864331805604cc24783eb08b6179c1a389e917320cc42cd823f0b5232621d5c04b0032056c00683ab06ed123ea38802a8757123c0158133095e32844f48b2f066216ac1d544af871217742f3860310fa09fe3f8914304fd123e015947117a60d1c5cc4479a3c62f2a1bbcc2d005651c41a38bf301ee2de41bb8c2d069a2f8a20dd14300fd0f660aa81530132050a0cec87d0fe221ec89f843928de0864069819c867b0c14117400d801a028c19e43af86de0862006c00d06790e9603d8516827310ec09c4203814a123a0dfc1bf0405028e2a887f5084a028c08581c8801b17d40068539073b57ec7d0437787d20f6219ec5fb0f321fd2196c5a91785097621e85e729f252dc30191a9060907a668a830482b713bc19681e904ba0064528845b0df20e745e285dd087a0dacaf390b702721d1c3a286e3067904e6172845b0bce082c30194b7298e579c85b823b10f61d1c3a286e30d9620c409c815b06ed0e76791802a862f17d429c8425009907a612e801900960cb40158c1f06920d0c5f181e917e50b3605884be855f1b2421d847884bb097400c8ea3062e179c22d82cd073a0e945e98a6b0bba00d421782ae874b006412e8ea3062e0b341a8839d8266341c5288bc506620dae15085428663177422d85e7296e53e43018061020e21f48a18330859f14ec2fa84af0166141c24d82cf022e1492198d15f05590c5e0258019059a30b41a88c1e86170c2c1a8834317ed0c2e611834717dd0b4e2a8802a849f03dc270401980be012c5fc824f173e177400c8259195500662ee804b00be2fe42f38019054216d429d8ca908d209962d49204849f0064a53805f00962fe4562826518de06bc1698ca7049e2e7c16ec5dd04b10b4e02f8ac504ca31bc27681ae84cb017c1328b9f29860b743f7426580be0d6c653824fa922006211fceb10166059c1278202833b059c0ce41d18e0a1c2c4f141a988ae179c2ed8603296e53e443e81a90fe20ab40638846834b0cc4a8541378bb612f429694248193) (ReplayFast.packedGroup 6 0xd745b68bf105b314ccaeb423783f600b411b425783f600b4261800504ae14b4608828f1dee30b212bc1fb04ae09962ee82b116f9095e3038887108221f43f881fb005a095c132842b2252575c06985151b0240441c38a60815f335c0578cd885a32f0c4c68bc4858f44fc89d82c5858a42c2161c34301bb10bc0f780dd10750afe1858312857b02cc0aa42b183f60d745b640bb8bce114405d835d07a6335214dd46311a2551a0ebc4510bce10ac18683c703ad09965b6835d16f9095e0168c11046f0d745f541d783ae027a02ac49b0ac64fdc02a420197622b5ca618c7e83f70ddc0a7820f05a507ae98e804a8247048c77b8adc83d30c3c0eac70511f105d65448ef71515048e2ee82c32439038601680e11511035e4d5811d0322034406b81b50362048c0f58143094201540ea84aa81af274c4d580d10b9e06d40d882c68153172405481b101ae048a054c465046e47740ba84910b9e02a20e7c2eb04ad06a62d5859d16b101260248d5483331e649fd418b84761b2c051402d86fe00b41984139839e305a016c4ef005a02748d9948322ae2dd42ee8139183e057e192921c8273177404e818b0b6a14ec2f2923708d2099460e409396fa0144541405b96da52445f7402d89de024c016826300b504be46288cd227e1ef416c4093813a00b48ab948303160fb405880931772057c22b85b50402176c0cb94b7246e0cb2049c09d005a520c8ab83ed0126179c2ee812f035210e443e87f12286086c3c3878901a61cb436084fd23a504be2ee809d005a0fb405885e7031616d429d8201032e117c11784690ff5024e1bf809d0316072c6438b95065e115c2ee82bf0199016e158812f01260dfc04e9157039610c402d82d1107620f489f87f1228607a414d835d1d362f4a02dc2b106fe02748ab843108a204bc04994830bce072c2ed83210272016c893859b033207ec90e8b9883f711442f381fb05790b461ae8355171a189c62c405b8bce04e430185dd1726016c5cc4139910e210409c82d106c62e72168c3e31ed10ac6097809d22ae520c2f3832f02be177419981a986d6180a0afcbb905a22f12097c09306fe02748ab94830bce062c0e585b5025e10c40af835d035223c40cc81e90b5248dc5e741e98bb611442f3828503f623020ccc09d03161fc43fb883d119e5424ab083c5033106a62ed843108a2179c105887b10fa221c158913f048e1fc44208231060a54241f18b8c82bf10c422885e70bb60c84893823103522e7464789f5187e0c148b7815e835314ec0d4883d22864584ab041a986c604e2097c09d005a455ca4185db0a7616d4099818b035210ec09788c5119a1ef441c837f013a520c2ed85e70c0644fc0e581e908be0b6611781fba27e082c1188247060907a617b832c8353321c5ca89df057e06a2049c37f013a00b48ab94830bce062c1f680b105b20e042288431012607a4478859b0402065c16d912683d321f415887f12286065c100859b0bb60c0483481fa812711442f381cb0bb60c8489381970402166c0f480928703176c2f3832f0666180c2cd85430402065c1c088c5227e08bc22b921d19d90e0621d8294866721ec43e913f228612f46788e9b1a0d0cbe64382d119250b6604e802d01620fb42f3818b0b6a08040cb82d908a2449c190d13f08620af216cc09d2906455c158853b0b6a179c0c585db0c060afc21d855f0e5a1e1c1d888c4857f16a491b8c908563179c43d887d227e450c893822f08ae33c45dc915f190d04be8b086be805b176c09784f1005a0c5c04e412f90f644ec0978229a4d600aa097c229013900b604e85fb025e00b423393c5009a0aae4f6802a805b04bc2f3802d013a17ec15885db278a56e4301825f809a150a097c09d005a0fb40c5887b227e04bc2289127032e07fc2da8573005504be12f887b227e21f404e802d07da179c0c582ab08ae3a6c097822e8557450c3f8829b2986457c572429b897a027a12fc87b22760ac414d425d86b60d7455240939732024c5c9424584b2324a06ec5dd0306114406e8245055507ee21685e70c06221c1ae8841252e027a0f4c451087a179c1058603294652dc43e87f103d107c618290b0819b179c301887d041610f468a825c810342c400d900e805b02740c58081005a07ec21f83eb17ea107c0f840819d460204066802d2366097c15885db06fe02740e58a8b1206097422b8adc84bf02740c585db15062a7421f83eb17ea107c12f887d1a2e07da12fd1430ab21cb412f40819d46033401691b301020ac6a41809c825f00ac0cb9504810302740c580810bb60ac42f3860310fa22048a18859057e10eca6086bf0f122e1439686c11dc61cfc5e185190d3a14bc09742bf8bce0dfc04e81cb13be2e5412e84572b990ac65f7905d16e90a6ea2c8c8684bf4d1c35f8b6c819b3a8c066846703f717ec9e2809d03e3013427b41998e5a488a066c1f10bb606642f380cd0c0621f43f8914307c62a141cd8aa683ef013401541f18332060c1b0835b16fd066623391b317ad00b604e819907d600b42fd93c50099016e74d87fd234629f2016c37f013a06641f5802b063a17ec3ce87591ec2001c2cf81cb20e607c40fb8ff11fba056402d8571005a416c8d59031077619e49cb82868127115c0d680930b8e52da066c5e708a203320eed1ab259e1a142854199813a))) (q (ReplayFast.packedGroup 6 0x40c0b885e702b204e41af817b043505660b88009002600942ee81030242048c002804d2152117c144815882e307ec00981a5004904e655e85310809048e08b811b094e024424a85c10a7e1572012c1fb00262dd40168baf0012040c80787fb2286525a009c139004a048c2f3800902061144118913f1076060c009802d23362ae209cc123004a179c004810308a208c489f82848247009420b812303f600b45f581ef17d9048e00980250bba07ec091883d107e1fc441c95d7295a034c8f18005153e01344bc802a824707ec009802d0f8a0d6c54c4013804a002400985e70206114411885dd294610bc2f3826c802707ec2298013004a10bc18b847b02710166608832b003100960048103005a009402c85e708a208c489f883b024610b41ad94e907ba2a2202cc1fb005a2dc401285fb0315009600480250bce040c2288231227e20ec016812100b2048e8cd8b9080b30d0c3e28018804b002409081708013048c01281fb00b200245f783170bba09120e7c8d50ff621f41628602801307ec0048025024601640e782dd0231086e1508ae6839f179454e94c1297e14bc11b8c1c80b3048c2ee802503f60024016805917de2af463e8c970bce10d4298860510fa1fc410d80d323c6001402681fb048a2fba02cc123004a00240e785e700b253040e994bf0a5e340c11bc98d09ed016657585e708be08dc43d805901b508de2ee86050a5a2b9c4c681e9863e096a0e7c123004a07ec0048c231d0a2a72091c1fb004a2dd45ca80091516048cafc8483005653b45dc412383f600945ba8b9500122f2454580dd8bce0142012c02501ba060c0fd8009024656fc5eb91e51c5a1bc41499243016e2bb2091c18303f60d6c1b38bf681bb073c01285dd001200b406e8123157207a4aeb831701a6096c8f18abf05fe25e2091c02d046e0d0c1618123158d07a62f387ef0fe244fc89d887d00fe449c17981e90c05048e01682370906048c12d423786860064241825b29da2b4a0f4c56d04b503760e78025001200b40f48ab915860d4406e8aba83d300b40f482c306ba2b920f4c35d15b5073e00481fb152a00b454c825d1dee046618b802a804b0094004802d03d2073c5c8834f171e120c08c41e9804a073c1b38b9c83174f140c541cf86b600920c5c04d02333bdc015402583f6002454185e7005a0a74544817500560f741bc90aa801300942f2800902320c5c15085dd0a860dea08cc1fb0012009408c818b1746116c18b85731789062e5ba8bfd0bba117418f8317183d05ce60e8317145613cc60f40e78b3a062a03dc5a917610096004811902e600940e780b3092a17048f194cd04fa141c073807b0a7a09920e7c42f0bba073c22695d701a6145c36081d79ad61e220e7c3170bce114c00c847b19820f7429b40258012046418b8025066a00b41a18ef717210096012801882e707ec08c8453001205c418b847b18020d0c5f9417183f62db41a18b6e82330024030d20704c5002608c80610012166c0b9800504bd05661578cb8823301840e785e7001204cc0eb85dd0c0621f43f8815928de046406991e3000a013468385e70672180a0acc5e70bba180c43e87f1005a277c63e8c730892476422d803329f252dc08384d8823304cc0e781d701a3179c2ee8603019e036a008c67700224d42030c00902e204642cd80d10b3e341c030846c823305c40f48009023217ec3cf87f50542324c2ce8c90823305c40f481cf00120c742fd879f0fea056408c4219806605ac11b88c4823304cc150811882b30a840ac41198bba179c67f80db023105662ce94ed19d5036e43d913f216221f43f885dd08720864a3780db02b105c600481cf03d217742f3860310fa1fc443d831d026600b412b817118f9095e43e87f110f644fc2ee831d026610e410c946f006642c40acc159046d05c621a844923b205c40b58237a27e082c040c45f048e02020f4c00903ae166c196859f059e2f120ebc02d00122ebc5ca84330aee2f220e7c00903f62dd40d2cbef18461794a7d852d0542307205dc0cf17f9002600981a50176073c0048c7b0bba11346ef95d6801300240d280bb0b36167c0eb82cf0b3e11b40ebc343199105ce059849523c6533428380e7002219dc0b941cf97560d0c5ce41a58176004c00480d111fa06920e6c59f0b52013468641a58b3600b42cf8ce700c20b2205dc0130bce00242fd80bb0bba0d743cf87f50b3e0a84187852d193102ee009802d06ba23f45c840618166125491b8507096e0242009c00903f6004c5be82a1000a30a42ce804d1859004e15882370bba17940f44009802601840098257001211442f38603110e073405d4009801201862ee81ce804b3bdc5d340098bce072ca5180250c06018443e87f106ba00240eb91292bae0d440b8816b018e273c0d2425783f60afc009c2570bb6004a132c5c102e755742598090802711442f38603110e2104009919b017700b45db80bb1909004e2f38603110e210443e87f108a252dca5181cb06ba00240eb81ef2252575c0b880c72a161f2c4ec801280130184016826713aa44a4aeb803302b205cc063800884af07ec016825704ca17745b88b770b820b3c77b8b7884cb07ec016826518220c8c5be426584ca1c14393426583f60994303887d0fe2095c0fd82db16fa0b6461442db8c0e21f43f8825703f6) (q (ReplayFast.packedGroup 6 0x34637c83b2819317e415b40bd8886491205bc0191959002e17c800a816b072c05e409386fe0cc203dc37f0191017e1bf805e80b7039417840558bda0ed2029c5dd061d000e071800301bd0136249804a807b178c4024009807a0024015854f009900260fd805300121774005802d243a21ec43e913b0fe249ac5f58bf10a661122029c03d098600140fb802d001607ec02a82d517d500f600485dd001600f40298005009a016c12c8c9880b700b40298005009a00f4004800b00b632044f48077ab02089a02dc03d00ab002419c8978807b07ec005802d17d6014c002804d05aa2fca004c00b0012524423381fb005a016c5c885e70bb60b54a4b8b99119a20e430185a903c62e5a005c055007a177400581e323c600ac069854928dd00f6005803d0876176c14a88cd1072015490e811880ab002c029c123057900f6004949100a601542ed800b03c600ac01e80e080ab17ec3cc800b0b82002405993fb092a045201bc4bd03ba0342005c0530bce0014005803700aa074ca6194c10fde01dc0e640558bba001422f831f00a901de18b817280ab013412d403780160024a48802d006e01545d882d5023101562ed80370016014c2f38009292207ec016807710fa450c8c980b4806f002c02985e70012524402a85db0012002c02985e7292200b40bd8037045101565e78051151900de548852f04b9002e02985e7001201542ee800b07de02c419f8037240d002e0298055087217742f3807b001609fc3fd887d0c06166c8ba87371196233494a88290f7a059ca3780d302a6040c1168231032e100422b81ff078a0e441298c528017015403d85dd001600b413f887d243a0c5c66f407b80aa014c2ee85e70b52180c43d887d227e1fc4a3780d309ad0156005800900aa0fbc01680f080ab0024a48802d00aa2e1c5d88737292e232c4148025177501562d48009001601ec39b8217292201845d0834100a90186090806080f700240059491005a2e0434e807b00a6024c1e28bad28b21d2c3bd40938bb6002402980c301261c5c38a80b7062e145c0a593910a4d02de22f8f8102a9024e029843b0bb600b4004949117020c5c5d9926b11aa450c3c486c126820d0400c4055827e2e0a01bc0d3020651bc3f787f1227e21f41168603032e04a2005c0090bf60664099800500a600b400585dd087200dc02a8c4f0432319a02ac4390bba179c02a80e7009a31aa02ac5dd0bce14b406d8604806f014c00581cb005a17ec01b805504a61e64773901e80ab10e42ee85e719c612f422f812e806f17ec35987990d3a41e2005c00900a652440168093086600dc00595f3026d00de5e784bd0aee05fc46282c71795002e01685fb00aa360413493f104d642b401b800b0c4216d426087990481015601680092922024c359805481272edc1ac8b8080ab52441298359179e1a7402a85a90b6a42d202acbd30e921d64860405380a617040498009005a01541f786a9016e0b846c0850c80ab01540298101086607ec2ed81090e6e464c46288cb119a44ec41487bd29862a4c1ef8253072a0e440b38401288e48dc015410980a60404004949103f60422080c009292207ec016826680a701540498009292207ec0298b77153e179418b84f72981014e01681fb0012524402a80530126176c8c988cd0bb620e42f280778c06167408c405396e2302c0298a9880ab00240fd802d020202cc2e082bd02ae06fc1f78245005a04042e080b300120af40ab81bf07de015403b949103f6086c133424584be2f6a080c1fb005a0404605821718290406004949103f6176c01682450b5209e42f2833f0c06034c08042798bb616a42f2860310fa1fc4a3780d3228600b477388ad271503c619f80f1240e02c42398121276a0b5caf882e0848b2dc4084c21716e5024e12282a102120024a4881fb012509160848009292207ec12282650bca05ea136ca9703a62dba132cb7d154a014e2978052848b091454f4109801217ec0cc826503f600b4608800929222f9c1ef810884cb099400484df27f50996004949103f600b42fd8265016617043cc826700aa407c12982a116d50156134927127e60152132c1fb0bf61acc3cc869b04c9099e1508b7084cb17940bd8be084c7085c60d425f842e2f72022c5e50a5a18cc02241098bca10cc5be89af17ce306c104825306e6518c3a5810908b20a6c46a88d705ce0ba439c8827105e0e3c1de827904f60dd212ecf650c09024e2f2809284af0144671405d80ba30a2122cb77185217940e9423795b605ec56b40b595122ec44b08b710a5e02d209bc5e5026d08a62bd8a888437094c7a682a5201106fe05981bf1d61086636484bd051a0abc10c889081b723b406d41dd858e231203bc07703b904de5c68137170d069622f94f90ada081a05ac5e700a2043c1da40258866094c01240138bca02d2004c009041a154401681fb0012004c27782ab10f644ec0d2852b0451074635d86e70f6e22ba0d2c87d2286525c604418b87be0e420b9d13f22760b14015417186ce32120acc5db03a104e610685510bce00ac19c859f11e102d6229830c804b0f24aa34013a94e002605a81fb0012004c0128139020628ac3fd900e82730a840b940b5804a004c00481fb0272325c61185e7016a2baca5f852f0542340a05ac123000a013405a8cf0827300942ee80130012) (ReplayFast.packedGroup 6 0x6bc02b82a1029e01f46ed94c317d501f62f287ef22761e4c36e807c829f053c1f38b16829317942ed8a711532443c3f8887d0542180c2d58a9e82632bd40218b70822b00f42b081af293d043e58a8901181102562b981ae80f7083402fc56105a5010e2ed85e5065100f60058043007a017c03d802b035e0bf403e8e4b0b023e8203dc5db00ba261c5158afa80bf017c2f3800b08b6244c3ff88d90f261b7403d802b00fb0bf48559519042601e4098407b80fa017e02185db007a017c15085e72c0a0dea02fc09315120da4537403d801206bc01e82d5003101762f381ce807b176c01e4043841a01740ad82d30aca006496c804280bb0834169912f001200b403e92d9020100f622d807a8017002c02f803d180a02545be80ed01262c746088901035e30b45fb81e304ca0172076c5db08ba01ea04ac5db180a11744d7820d02b615440498b1d185a304418d85a1086e21f44408ea72bce08ec8a187dd0dca1b8c3a786c10f0e533439d8c2901da14bc04388a102920c24366407b80120c7c0d7403d8bca00f40d7805f001601ec04a826d17d10256004853111fe0cac2ee88d911ce2bd203dc107007b017c2988353007a006202fc00b0bca2a9454b8dff11b220e402f8a9913da01ea02fc5e500162a9454b8dff11aa1fc416a825b035e0024538910f0a562a0a005c00b00be116c2b9807a80170254005810f142604540d78cc918f6015429781e31989045612c85dd1756056c96c8b3e821f043c0d78095001604542ee816b02e5045608781af012a14c400585e70c0a21f43f8816b02e6002408a801882e70d7c5c7416b821e041a08ad10f03a62c9a087c3cf0129002e2ed800a80fb244c3ff88d908b6511a005c09512261ffc46c94870dba0414103874328561fec7d1810f0016166c0cd85f50aa242ac03e8213026103c637b802a80171b8c372800b0012056c0d7874f01e2450c22d820b086e1e1c20c8d1502d5041e10682d2812b02545688107035e002453a825b00321544a57820d15962a1c29681e4820f176c12c40958bce116c04a8adb1bfe23643ff88390462040c2b9825b035e26340048ad7054e29da04ac2d5035e002404a8115150102562f3845b1bfe23643ff8231020606bc12d90ab0aa2565c7d0403f8aa2096a001c5db130e10dc22d85e7041637fc37082af11da033c46a88d711b244ec14b89e30a5a15b42b58567228634540d581a7034a1b1c361870710661e1c083850f10361ccc15687c90fa2111c424841d0006122c33e832704ee1ebc04a8385070600fa0b5c73b05661bf20b0c00d06a22d2a078c0f115b503fe2ed85e308560f6c2d0831b02c203fc079887d02ce10044139143071e1e2412895a482bf1264a4d4015802a00220add12f001105660f18224829f0024586413f85aa06ba01ec5db00790376004802d165229dc5a580dd162104de2ed825c825306bc00441238542337a08cc36916f104561b48aa482132c141508b5e82030b5453b40f18b3e3e8a073d17527fe231205fc0bf14ed039617293fe81c701bc0e040e18242120a066c6f1099a04847ac40c791ba2e82061c3db089e03ca05dcb0906a22bea019c37f28ea02b42b2800d006502b605682d50176030ca3880b509da031a061c0ad05aa02ec2d085e30bb6180c43e80b51456030a063d2d91811030e96c8b7081770b540f540ad801a02b4a3885db05aa02740af8afc815b003404e82d500b313bc5a1404f801a027400c8bdf06862ca2026c2a10159011647c8afa80870b5459d40338bf61e841f982430e92521200dc43510fa3ad4443400d801a056c004400d801217ec027803322b6006c00480330926001400685dd0086117c18f80e700620a3c67f40438bba0392019c033009e17ec021879927f61acc1fa40438066006c027800d0bba331467b845d28c61d2c46c87ff008a30a418f94c7000e403c686859b254a17d429d8043205501160048cf70bca1104026917d22ca319a019c01b232a00342ee8033063e01ec2908a4b00ee335a019c01b001a1774072801b009e17ec3d08009009a0dfc3b29045092e0fc200dc0090036013c2fd915b0bca002400d8493009e00342ee81cb0b5200cc29685ff10fa450c07080450bba038c00440338b5217940048493001a17740e5860310fa450c0708033008b117c0664033818a308a00dc033009e00342ee81cb026617ec2d49475003601143cc826301860fac608401b8bca177422f94b729f2531c301831f10f621f403d87f1003600640678cd48067013c2f2800d0bba00242d4860310f600cc026801904aa0162019c5a90bba1794301918110f9006e89d913f0bba082421a844923b2091c063803302d6006a02cc5e50c06221c420887b227602ec3e288e9033a016205dc0bb1845039e0628cea81cb031460e404fa9ce002200dc04f0035038e06283b7181103868ba800c81bf466c8ac9496801b0024a73800c8167016c24e400d801200342fd84410f324fec061847501ee0fac20a81572b560c62006c00923760034277814f16ea179c5e4800908be176c21b80f701662e8c19580cf11da236406f852d0ffe238416840b3824205440598bc30a5a476c37f87d881bf1674237400d89de176c00640db8862176c2f38159060e1f62006c009225e2f2407b933d17462ebc00691e30a86033a024c7530091)))) (q (q (ReplayFast.packedGroup 6 0x2b5a004c00b03260022025c5e506b6074c66e404782e231f2022c019017e203c56a4043803200545448bb706ce2eba00dcccd15a60d9c66a40198032010c00d800301c20a8406680028037010c00c801b008a16842d582a101da443c21a85dd1a1a22fc1b78cff28ea3092022c0430032006c15080ed001a000c2f280450b3a2d9c296817b0492014c59786c1007606a2022c00d06ee2d7a01fc59d0b4217742f2800305422d8c1b3853116ae183c30240198036006401f85ad0b3e16a40d782a10e6e58149338b2c807f00542cf802b0b5a00fa021c0150036006428885ad002a00fe2d481e3160500f689f8080807703dc8ce4037800606bc220839f1a2d006e2ed85e50575006616a800a802b00542d6801928e2006c00a80b501ea44bc0e3872f0475006600c8003007600dc00d8015016a00f40d18c06807b000c00a803b0bb6261c01b403b8036005405a803d0bca04e401d403d8bb6006c00a80b5041a2a644c382d280773044028912f17d500de0158013841a1bc4009401b8086005601b801b02b6027400a813300062d0401d852f168a4c7437893d7162253b4015403b82b600dc04e8b4108b2176c01d403789de17940ad80150266176c16a802b006e0a8ca4b88cd1072180c0ac801502660b54015841b292d00de0ad801502660b54015801b000600dc297833b16ad006e00a8133000644bc00d801502b604cc1068003007a2d548d98b1d29da0b4a01ec5e5002a14c409b40378bca04da00dd1b301b900668d98002802f09640054015802a0034a38809d00b20b5400b845301bd005ea38800d041a017200ac20d02b60274080803e802717d4855812d0079002e004800d035d000e01b800b0006083c2ab82fd0055002e0018019041e179400b801328ea002c2a88015035e33245d381d318ed00560018015002e00640258901018d002e001801328ea005c00a80190096083c0058a868027005c00a80190006012c107855106ee32ec5d384530025005e00a80030096083c03382a90036154401588dd002e000c03382a9041e15440158019009603fc657401b8006005415480670bca0064025820f1592114c1ed855104b61684079401580060114a3a80190bca005400d857903f62c9c59f81d315f5006e001947508c617e400c804b14ea006c00480f91552477456383c9074d011602680150bca0064001804b008a2a1c5688ac903aa014a022c04b001a08d459b86dd0089006e00c812914e9005600c8003002a2cfc1548003002a019c068401980060064023801b0266083c2a8802b0bb60c6a023c003003621ec89d8133041e1544a71802a807b148c1e082b90972176407d8541074900ce1f084768037000c107801b28ea00dc01f401b8036000c2ab803300321794001804b041e0b4c48085a101862a2a019c003041e019c02f401b80321794001804b1ae60064001801b055251d42ed80fd1521006e001820f0aa2006c19a801b000617e400c845d00960dfc2d094e302ea0c7c46b811f23461494251824a8037000c033803c8033006c019813300321174001804b041e154424382d51609006e001801b001200cc09981af1afa011a019c01b08ba000c10794750bb615440f4401b80360d3c00c801b0066000c1078b0100ba28ac43e89bd047d00ce00d8003009604cc03d401b8032000c025820f009e006c01982350dba017447c8557017501762a88b588037000c0258019009e11741078a6f14f2006c48e855105f5013e22e800d012a002200cc019009b04cc001803d841e0b4c01bc00305aa012a00cc0190552000a00cc0030bb6019c00a80c514f1004e2ee8a168017240401f40038016003400185750006002c04980130bb6006401b80ad0b42033c60840198016176c076801900261794001853505bd0066001800b012651c400c8c0906a23044056803781da303200cc00b0026117421b8063007a1b042d0823a8027000c005800d00262bd407685db001a2c640568b1d009a033a009c00b001a000c2ed9471018a2c52001c00b000600dc2ed801904c2004a01bc00d00fa2bec2ed813301da013c59d8b3f006e0174593914302c901f60069471166e036c59f804f801a02b40768b3a802703b422f801913722e9ca3880f51976478c21583db198216ac00940038016024c001804f0bb6261c2f380ed04c228ac43e86030b56048a027c00d012603b402780ad128201dc5a3404f8bb6116c18f82150bb600345b388ed0a5a0422001c00b0126000c02785db130e01f40768bb30bb6261c08c407d8bb6261c22d820d28e2018c01e8bdf0aa21b040e381d719b1013e00580030126176c4c38369009e2edc5d988ed03c614b45d8404f841a51c42a8807d19b100f621b85db041a51c407a80630aa2478c360823b031e16ac67f4003801a024c00180ad009e10dc01e80ed1609013e006809315fa51c40278b42807b176c006947100c61b043c491431ad601fc5ac40038bb600340988003007a2c2458288ed03c614b4581403d801a0834a388551007a2d62001c4370bb60034099800300ba2c248a1943f00c504c60068afd02c251c45a1411594560ee2076c5510422109425381c880fb0d44673403d86a22d9a005c00b007a006403e8043161d01f6005801900f704fc004400b807a002c03d80ed0126176c08a84670262179422e81490ac2) (q (ReplayFast.packedGroup 6 0xc5df41158006334a087c00319e904260018d0a8203000c5e840ff8006343a07ec003184d03ee0018b7a81f3000c60c40f38006303a077c003184103ae0018c2e81cf000c55140e180062d6a06fc0031a0103760018d0881b7000c56c40d580062d22068c00319d1033e0018944819b000c5b240cb80062d4a063c00316d103160018b068187000c5b040bf80062b0205dc003192902d60018ca2815f000c59240ad800631a2054c00317c9028e0018c568143000c5cd409d80062f1a04ac0031799024e0018bb4810b000c547408180062e2a03fc00318d901f60018ab280f7000c6324063800629fa02fc003175101760018cca80b3000c65e405780062f5202ac00319f9014e0018a6280a3000c577404f80063382026c0031985012e0018c9a808f000c0228b4b19d24b649a48ce68073117c2f682cb11aa1fec6b18039045d01160018ce90b7e000c8f48ce88087455c004403f869a0d24575403d800611c201dc00300162f1c66d8d050076308465e845b2b3900ee00591b3000632f4077800319de336c5e384350412325401bc2e501cd00d60018ce5181e53b4669402d8bd208242ef8285227e44ec858900f1ac6521c3a8856f106a032c0e8400b8006002c016942d19ca2f441ee9175118a233c41588411ed20d0c6158cc7135633e4006886e805b50b4005802d006e00d44d5811d032206c40da8143029900d601a80031e2e567201bc2f901ae0d0c05b402d800600b41ee803716f627945df403788a6567201ac00306862ea2016c00308a62ed428f9446801750b4005800308a63bdca218bd08017000c22981cb19ca28946418bb50e9217a4a2388d511b21fc43ff800b01de303a005c43d0bbe114c19e820680130024015800b005a07b40fc81f324ea088ca528df708164984a4a82830b2900b6004802b030a16d42e481fd044203ac0a2400b801200ac0c294a50b6a04ec0ff81b901f50026751942d0012002c8d994910006334c60781ad0bd61d3466d8c3d07f90026a488ef70006002c39b80090f3a1d240548c211ac6235c3dd80a11a02168c3ba869526a900263d18008801750b40054019aa5a1e1a005c00b00323a8c05b4019a922002c00c401b8006021200ccea30006336c001834f15b1005e1e693bc802b000c774400b9dee50b4a48800a801b000c7a5400b800632f457491bb29e1002600180d515d1000e00191b300120274005802d0006520c222800d002a462c46a883d040a4c0200ac00d001202740019483002a176c00584fb16e90036004809d0bb6005a004c0030032002400d85dd006a02b4006862d007624a4668400d8006002401a80e10032006c0068009006a02b408a8c0c801b002401a80ad001a006400180e1168d00d6004803528ea00da01dc00d06ee2d1a01bc01b087a00dc01a8009003208d436e81bd01da33640d18ccc806f179400d8009001a00640018b4b06ee2d0c5a380530a5a0bdc5a240358036002400c8003006a179401b8c110076092429682a1181500ee36086c900762faa01bc037006a006c2ee80090032000c4c3932f007a03b4673403d8036179421e85dd04120024099801900060c74146836f02da05a4423803d01a621ec4628603097a16ac8f18c7e806f179401a801b0bba0024006801900062d2c588845f087a4cbc09784bd165100d600d80190bca10f401b8035182230240298705037900de00c8009001a2d0c5a580db162100d600d85dd0012006401a898701da336200dc019002a000c01b801b001100de00a801900122edc01b8baf007e51d45b8403f802a00642ed8009001a2bf44c380ed176500de00a80190012000c06d835d16e20d8c5c88121046a17e42328b8101ee0bbc37a8525043e12d40a892410376130200dc0ad01c22eca004c00300364c7402280430bca00dc1f3803f08ce002402580570036006400180470676302a023c045008600dca6187f1007e119c004804b00fe015a01bc043008e011401b8019054231fc19288aa8097010c2f28047008a177401b801b0032261c2d094c1009d011e02180450bca00dc004801916520f9c7fc82711689011602185dd0012006405f892915a5010e01b801b00061be400c8015063a25845c8804500aa010a022c019002a01145d98a890036000c29786f127ae2ec2022c019002a0112021d31d16e100de01f8009003206bc0238037008616741508b44808f005400c81af008b00240238afc807f002400d80190bca012c01f8045009a014400c800318fa5304a6183e7263a16843f780af181101460c1835b009f07ac5f5404d96860d6c594404580960024022404b803200542778bae807f006c36b80030bf61e74ac8401b80321794025804d003600fc64283e70542095a01fc01b009601342f280090bb6006400a85311d0a18141248b2910fa220436087f110b2211c06985190912125410085ab03c1006e025804d0012006c0d7803f006d013602585e50012006c00c80bf15b6010c55c86c9053e08da025c5e50012006400a822915fa06bc023c1a31759010e0d785a1006d006e2ed80190006006c2f28043087a01140258047035e00fc301823b10fa450c9a38647014646cc08783671821006e2ed80190036031466e401b809a002c2f185db003214c4302887b2276355400d404d8086002c2f1801915aa2b6c029852d0542) (ReplayFast.packedGroup 6 0x1540058003018e23742a980fe8017003c005801501d6118c05940158006031c8cf80548017037421880550006031c00580ff0502154c075400b81ba10c402a8003018e03741e887530bd200ba001c0f500aa000c00783730076017408980550006003ca538057087a082401b4003a94e0054018800b078a0fb41f580dd00fe015c001835503b602d4075844508d50056024802d0092002c02a80ff008e0fac06e80150121011e07f80490062002c1e28055001e01dc06e83ef00da124c263804701d501b602a800f0e6e10dc1b980490176209441580d705da03aa01dc00b078a015401680ff00764942024c049001e496431880550f324a943a0874b28f5012600583ed07d6000a018c27300160f1402a806d01fe00c4024803b80aa065c0d689ab01d500c6036800b00ba00c406e834900fe0d0c1f6803b016901b6016803101ba0174005806d001e0fb41e1406d80aa11fc1a185df016a44bc02b403180160fac1f7879900fe3bc414887e9031900b60058055264603ac01883eb08c21e6400791af2b02015a00ac3d3036601b2005c055002a03fc00580211aaa236c42080e900aa037400d81ef001d002e005801501fe015422c8d5511aa1fc48a1802d00ba520c05e917f001e08cc02b80b506e608242ef938b268e1ebc06b830301d608741c589e4805b044c02a801501fe355446a914300161164172843b28e2015c10493470f5e09343968371001e10fca17400b81ba002c02e8027068602d2005c01501fe17a402a875301ba51a446a94a700ae002c96a801501fe529c02b831d016a00b4048d1b301d50056048805d002a03a4018d4a701ba4c8c07580550062015a00ac0210122017402a855301d6006c007801508c23f0c8ae80568123044407b8021020a024207bc111020608e4075953b004e02d41058055290e2354126800f0682480c07b4113804e02d2048c09101d504462a980eb27c2015207bc2cd00fd005600a802081eb05a401040d9a3d216f49a492bd01b201cc6c593810b150366090923081a3189448540bb80fe056c0c540ab8e6e013a050c74b021d027e8d9812e812316d404885f72865024611c812502560244a6284130472028404f81b71afa07fca4a83f101560362050c12b024a06dc1ff409f813e06dc11c813d03f9027e11c920327da4c8c06c80ab1afa051408e812f069201f202cd4752366139402c40778016085403640759da201da036c06d00ea027ca168b08813f01d423380f52936184c2aa851480eb015ca5380c680db119c3cd927303961594233805700da1e8c751800f013e0fcc39b80ba805f114c2044021805e2bac0108aa5023e01d4050800f07ba1cdc6ba93f904b62b941f980bb8e9a43c439290ee814301d40178aeb023e00845528ea31aea4fe45488a8112b2096a03ac79b005f00bc007873701422a041f08021154a0aa4548816f0bbe5154572402f95ca047c017934904b500be0508a81023e008455283d708b210fc1548a91087a177c88f8d9d00ea159400c9585005e0714396837102ba058c1d4855f07d216f48fa40a180422a9423180a122f6003a050c021154a2b946be825b05522a4421e85df0e6e0062010c0a11502008405d9491152100860508a8101a2047c575842b0bda03dc54883dd1dee0654010825b032e1d0c2f7929c81ef028454080d106fe0022050c0f704b6068406883e1014103de08f85b124f2047a068cae5001e467c05d8a8122ae2a4205dc11f0072096ca768ae480b3016405d8351025902ce3cc8c4280b30d1c1ae805881630d7402540a18bd21d242d384e6811f2e4c050808f173102860588b6d014217cc107850101622db405085f30b6e1832058c0b115f250b405040b181624b645cc40b1816216c405040b181424b6493c8b98815b46cc07340a58be249b48f48513000a486a051c08d06da108420780290d820c54a4040998132524403140998262036c1e582a901ce067c21b837308ae1cdc9cc8167072651544f788248067018c06d812f0e6e00ca041c083029a0f4c00d81308107053400d811c80db072c0a4405b91aa236410387f10ffe07c2023c10328a100ee9fa803a808b1e74390402780b603dc86b8045049e539ca2b80a50162080c01386250efe151413785d90406151404c837d008e02c431586250d5e529c2fa851502f24b3c088884f0abe020405680a30e5a54ba013c0f700da009c28b406d80b6515c10180b1014a026402280f70c4209bc28a81790a7e01b408887410abd01b6205903e808f07b411e404581ee054ca1394e70242011408980831d72000a022c05b030e05dc10180b302a1003e0228b4b01a2011c608800f176e062466e83e5086201b467380c988a6248a007c16b19ba03440238c110be649b40028d9d223e0114036800f019105ae0228b4b00da2564673406d81a24fe40688047182201b45db81890f3501b610a8045008e30440688cd500da337488f874b000e10a493185850b12230a036c0451696034403682cb1079000e001848482d3000c14541658006077a0b0c0030ecd056e0018eea82b3000c0c0414f800647ca0a6c003187905260018ff2828b000c77e413f800628fa09dc003163504e60018b30826f000c486413180062b8a097c003159d04b60018c788253000c601412380062cf208fc00315e504760018ae88233))) (q (ReplayFast.packedGroup 6 0x7404e800f0862000c0478027018a04641e8958b009e20ec2a9913b1aaa0402001c1190066040400e809d085a0f4c0018fa701f500ce17c8038800700fc00a80330aae000a01fc01d06b60272019c01d06ba027200ec1190066017c8d980fb003a024ca41919f0189007608c803300be46cc07d8461003a00fc9d74033823200cc0498373003a023c22a8059029e012407d405980da51d400a40338066013e07d806d002a0464a7680ed020100ce00e808f08c644e4019401d80da0054a3a8119003a03148cf80fa807303b41ce855080670d0404040298066024a00bd0532092013c82f4011802200e40088029019a009406a80590276005c5ef8ed10189016600880150052083c2fc81690dae1532014c011005200e6a3880c528ea04ec066874924d623548a1938b0d8253340ac81c30eb2170c02d90048053004409c80cd002e1d2421d8029027649ac46a88d722861eec01c812300b21cdc01280d480b31e1436094cd2682016ca4e40398022005401ac345027100a6154931d006a031409186c10745005e00880cd002e426409d802501aa3b840654011a4e600e42f8926d000a00441088029094e1b040aa923100e61292008c0d90be21764008853f094d00e601585e90f2e005c88f838d0e9200e422f8d6311aa23643ff822f145611f201cc5e9223e0e3457a86eb227650045894017803e005c01c801702d2005201cc0590385005e00b85f10805005e2f880170385007e00f879b00f9007e001838d00f600e45b380030e92083c2f98d9d223e49b400388b1000a0344052801f03b100e600185ef00722c74107911f13262d54002874b000e16242ec403980060e3401c8b0880fb49cc001407b963a0ad4584405587e655da01dd1b3028a04cc55b803b0dae418c03d8055005501ee0a285f302662adc01d85650dae083c2a6400982660094004800e8017417c005904880cf3d440a39036807704cc19b803a80034f3c000806680d3190c42891ad00d10126a3088d528b100660328043015d00468f492731a921e5c0088018807f10f421d808e80430124010403b80f600ec556803f159100ee01d8353188901ee630803b004101de0688ff480db04cc007406b89861a7a034c4c30915019e26184a88017138c00540658112002a031c5af0015018626e800a80bb136c005405b8b46002a02bc4d10015014e267800a80a3132c005404f8992002a026c4c50015012e274800a80931a6400540478cf6011a01fc34b007d00260998008808f01ac25682868087021c005403b86c20d941a58cbe8047029c04d8022806f1b5c01ac20f0aa6156a019c133042a003a017c74904b5003600684f4805b022c0054025803600560128ea300290096016811d01b60054004806307b610ac012802f04b63464056402f8a560052012c015001200cc08340198a8e144a005c035005e002c9a480de802f118c421400b8076002c06180430092514c0b2805728ea03f2005c00b002e4fe401a400b802e002c07e80470086012475c9581009d002e0218049009610e400b820908c6523c027801900164fec0fa80ab00f6011c2068025006e2094072804c8033005c02593fb06ae01ea00bc043009201443cb80530142006407e8017006a01d4103804f0206480c1ec40198086012402887970bbe10f40238d7d02120064a0280aa80a301443cc404b803a012a021c04300b64e64106831080b7010c1549471041a03f40b280471dc215440844043805e016c60e804300ba33fc96c94a716ad017602195c10822057a02dc067008700bc06f800500d230740218b5725b203c202bd19f008d01562f9820f23950146a188034805f00ec017816500a23bdc02a4051805e0594028801b00ae002406184530daa20ec89f80fd264e011a02bc453009200bca218164805f015c001802f004e02c202bc02f00ae0184026405780ae0d0c0254057804e00be02b8553086204242f4805b005e1d4c023405b81860f440234057818610c407e80ed244e042202ac5530211012601a80950b6247a404a4047821e00ee9a480358eb2001c3a4943480631e74760402d8132005200ed491004e003e0078017802a006c00b80fb0232024c018845f084e0dcc1e68d63040e027446b8105105e017c1de8461275e09cc219888f011d005e0a780150036007407980f908b210d48ba9443118a03bc3a58459079a0dcc89d882b002e20c43c783bd02520b8ca4c401d802a006c00e813f00ea045200ed3e1002a0414081801b02d256548ba80b7090600d200ac137010a00540738131003a0dfc2ef843d02c251648cf805a803b0054042813101b656040734015810a002c08e842f010600b2005c00b01b602142ef9193118a44ec02a809e8017002c21f9245010a0054098940111aa450c21e85df0f0e1cb446b87bb105e11640058049087e083c1f58063003a00ec1d6825b083e019200ec3e9010a4e2c3608463041e0074211804705ea365c9738518801704bc02a88d7105e44dc1e283eb07d2018c098807d04ea4f6c0054055a9c6002a024c01502ce0214098816108b21e442ef843d11aa1fc48a1821d2716034c3608ecb061202fa023c8e3072e55ca01dc141091a1f8a01bc461058100c63a58118805b04740b0802f002b17a4005400f8aa600f2005c55304b5000e0018055018e002c8cf80ea8017) (q (ReplayFast.packedGroup 5 0x1340aa40118022005a000c0010025005e108808d0286028a001c0030079004608d80368017006c0144007804e00ca000c041003a002400880190002001c017804300ca1d2459140018032000400e80110082030400480770016012c00b40198022007402080c100023d4c00c86b31eb601740054019803a004402080c10002346c7a9801d001200447ab802700ba3d6c115803500720432000c011001a00142a3801d00820304004802b003e0064012804f0042346c0004021804200b40328af7163e177ca36812700762c2a016ca7314de29e421783e3019100860168043007d007e020801d00220124029802100860194203801e80a7151c00880050d6638dc0004049801a00940208011000a00740608d1b2435010602480410a4a0044002804d894e011e108804680830044002801d0082129c1088044808305540a980730081009e013804d00c23d52028c073275a4e0200ac0730029013e10685d88093009400640478a7e0002001c67f0005011629f9280807f2a144ac8aac80033524000403d83b2000201bd231000100d69b9800080634d240004029a4da0002012c60b000100762df8000803717c400040198f2e000200ac001000a47a400a85150032052c9c093728033000428a814b2461005600085f1002a48c4085921a802b00042f88073012e486a009d1e9000100462de8000801b49cc00040098b620002001c01d0d550006000801501da00f2000c00900360004008802928a6000a000c1690002083401e85f5001a12ec2b4400d888605f424040018002002400d83f2800304cc041803100da0024008800100c640e42e1856501e100060068299004a04cc0048011010605a437c86a92076004c01585a7207213e427f9035206619b4034864300d6465c000401382d2003435481330036020c2d986b5026a1c3c2c692610a090036006813301060024008802500360fe400c801301de0d840544013826654a401a8013005500d609985650a7616cca8680b92a6a01c4039806f1f56408481a8fe9020a067c02340258266002400d8083004a0fe403340258012004401280430f3a3d82012c009003605a435495c9004a174c0228168804b0fcc170400d8012006c099808307e6154c006401381c606847f44011802204ec01f80e100260d6c09c401382d2004401b813a8023009400880cf0036035403a800302d2004c5ef80350245009609980250106015201fc5530021006600a80c100323d42019c033209100e62bf936080673d5c0289052804f3d4c02b9046803b195c3298512802f0184826400b80163d5a007c017001e41340269056801f017402990468007) (ReplayFast.packedGroup 2 0x803103cd00060058001000e001400180470045000e00380050026000c00d8213022e014429440078006055403c8157000a005c02281428007001c0018009001d001e004800f0012003438b851b001a004400480068023052ca9940098036001400480150022176200ac547002500260098009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40057 : (runProg 6 (evenMask 217) (s40057,get4 s40057 0) p40057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7318,(R u1 Z3 1)⟩,⟨Z615,(R Z4375 u91 91),Z615,Z615⟩,⟨(R u29 Z1473 29),Z5229,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z6266,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z141,Z3761,(R (R Z7486 u16 16) u80 80),Z141⟩,⟨Z958,Z4747,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5437,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6414,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,(R Z4002 u91 91),Z7748,Z294⟩,⟨Z1102,Z4910,Z1102,Z1102⟩,⟨Z1860,Z5712,Z1860,Z1860⟩,⟨Z2846,(R Z6602 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z496,Z4171,Z496,Z496⟩,⟨Z1311,Z5075,Z1311,Z1311⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R (R Z7412 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4446,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1496 93),Z5263,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3810,(R Z7521 u64 64),Z176⟩,⟨Z993,Z4778,Z993,Z993⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5495,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2660,(R Z6448 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z336 103),Z4055,(R Z7806 u104 104),(R u103 Z336 103)⟩,⟨(R u24 Z1154 24),Z4942,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2023 103),Z5976,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6644,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z519,Z4213,Z519,Z519⟩,⟨Z1349,(R Z5103 u91 91),Z1349,Z1349⟩,⟨Z2249,(R Z6138 u104 104),Z2249,Z2249⟩,⟨(R (R Z3315 u124 124) u127 127),Z7039,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R (R Z7441 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4494 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5327,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z192,Z3866,Z7555,Z192⟩,⟨Z1009,Z4808,Z1009,Z1009⟩,⟨Z1815,Z5545,Z1815,Z1815⟩,⟨Z2734,(R Z6532 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z365 24),Z4097,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),(R Z4979 u91 91),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6708 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z560,Z4270,Z560,Z560⟩,⟨Z1384,(R Z5134 u91 91),Z1384,Z1384⟩,⟨(R u106 Z2283 106),(R (R Z6176 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3351,Z7085,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z99 1)⟩,⟨Z921,Z4568,Z921,Z921⟩,⟨(R u93 Z1581 93),Z5369,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),Z6376,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3976,(R Z7632 u64 64),(R Z272 u38 38)⟩,⟨(R Z1041 u88 88),(R Z4843 u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z5612,Z1833,Z1833⟩,⟨(R u63 Z2796 63),(R Z6568 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4137,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1218 24),Z5016,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6052,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z3054 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4326,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1429 60),Z5198,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,Z6218,Z2382,Z2382⟩,⟨Z3417,Z7245,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R (R Z7398 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4382,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5236,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6276,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z160,Z3765,Z7491,Z160⟩,⟨Z968,Z4755,Z968,Z968⟩,⟨Z1712,(R Z5444 u91 91),Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6422,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z317,Z4027,(R Z7758 u64 64),Z317⟩,⟨(R u24 Z1111 24),Z4917,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1867 u104 104),Z5743,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u24 Z2853 24),(R Z6612 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u106 Z500 106),Z4190,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1322,Z5082,Z1322,Z1322⟩,⟨Z2231,(R Z6098 u64 64),Z2231,Z2231⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6933 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R (R Z7418 u16 16) u80 80),Z35⟩,⟨Z724,Z4451,Z724,Z724⟩,⟨Z1500,Z5273,Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3820,Z7529,Z180⟩,⟨Z997,Z4785,Z997,Z997⟩,⟨(R Z1788 u39 39),Z5511,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2673,(R Z6502 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z343,Z4064,Z343,Z343⟩,⟨Z1161,Z4953,Z1161,Z1161⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5988,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z529,Z4231,Z529,Z529⟩,⟨Z1356,Z5110,Z1356,Z1356⟩,⟨(R u60 Z2259 60),Z6146,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3319,(R (R Z7069 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4500 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5334,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R Z7566 u64 64),(R u1 Z200 1)⟩,⟨Z1023,Z4815,Z1023,Z1023⟩,⟨Z1821,Z5573,Z1821,Z1821⟩,⟨(R u62 Z2749 62),(R Z6540 u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4103,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u24 Z1206 24),Z4986,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2165 106),Z6024,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6749 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z564 u91 91),Z4296,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1415,Z5144,Z1415,Z1415⟩,⟨(R u45 Z2301 45),Z6184,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,Z7091,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R (R Z7468 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z930,Z4675,Z930,Z930⟩,⟨(R (R Z1629 u16 16) u64 64),Z5403,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3982,(R Z7710 u104 104),Z281⟩,⟨(R u29 Z1051 29),Z4854,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1837,Z5643,Z1837,Z1837⟩,⟨(R u103 Z2816 103),Z6576,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z460,(R Z4144 u91 91),Z460,Z460⟩,⟨(R u24 Z1223 24),Z5047,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2197,Z6064,Z2197,Z2197⟩,⟨(R u60 Z3061 60),Z6811,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4345,Z594,Z594⟩,⟨Z1450,Z5208,Z1450,Z1450⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6233 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3433,(R (R Z7296 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4404,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5243,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6286,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z164,Z3773,Z7498,Z164⟩,⟨(R Z984 u91 91),Z4764,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R Z1736 u42 42),Z5454,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4031,(R Z7781 u64 64),(R Z325 u39 39)⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨(R u102 Z1969 102),Z5954,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2867,(R Z6622 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u106 Z504 106),Z4200,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨Z2237,(R (R Z6112 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6941 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),(R Z4471 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5313,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2515 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,Z3825,Z7536,Z184⟩,⟨(R u24 Z1001 24),Z4793,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z1797 103),(R Z5522 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2678 u124 124),Z6512,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z347,(R Z4073 u91 91),Z347,Z347⟩,⟨Z1191,Z4961,Z1191,Z1191⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨(R u60 Z2950 60),Z6676,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z539,Z4240,Z539,Z539⟩,⟨Z1368,Z5117,Z1368,Z1368⟩,⟨(R u106 Z2269 106),Z6156,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3325,(R (R Z7075 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z883,Z4529,Z883,Z883⟩,⟨(R u29 Z1556 29),Z5347,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6352,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3880,(R Z7587 u64 64),(R Z244 u101 101)⟩,⟨Z1030,Z4822,Z1030,Z1030⟩,⟨Z1825,(R Z5592 u91 91),Z1825,Z1825⟩,⟨Z2764,Z6548,Z2764,Z2764⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4123,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1210 24),(R Z4996 u91 91),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u106 Z2172 106),Z6034,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3016 63),(R (R Z6782 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z569,Z4314,Z569,Z569⟩,⟨Z1419,Z5178,Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6196,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3380,(R (R Z7188 u16 16) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R (R Z7472 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z934,Z4734,Z934,Z934⟩,⟨(R Z1654 u88 88),(R Z5419 u91 91),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),Z6394,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3988,(R Z7732 u64 64),(R u102 Z286 102)⟩,⟨(R u93 Z1076 93),Z4864,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R Z5659 u91 91),Z1846,Z1846⟩,⟨(R u103 Z2823 103),Z6586,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z476,Z4150,Z476,Z476⟩,⟨Z1254,Z5060,Z1254,Z1254⟩,⟨Z2209,(R Z6072 u104 104),Z2209,Z2209⟩,⟨(R u60 Z3068 60),(R Z6840 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z601,Z4350,Z601,Z601⟩,⟨(R (R Z1461 u91 91) u124 124),Z5212,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6240,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3452,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z7407 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),(R Z4422 u91 91),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5253 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z172,Z3794,Z7515,Z172⟩,⟨Z989,Z4771,Z989,Z989⟩,⟨(R u102 Z1751 102),Z5467,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u60 Z2645 60),Z6440,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z332,Z4050,(R Z7798 u104 104),Z332⟩,⟨(R Z1145 u88 88),Z4931,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5964,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R Z2888 u88 88),Z6632,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z513,(R Z4206 u91 91),Z513,Z513⟩,⟨Z1337,Z5096,Z1337,Z1337⟩,⟨Z2241,Z6128,Z2241,Z2241⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z6951 u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R Z7437 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),(R Z4490 u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),Z5317,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,Z3858,Z7549,Z188⟩,⟨Z1005,Z4800,Z1005,Z1005⟩,⟨(R u103 Z1808 103),Z5532,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2688 49),Z6524,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z357,Z4079,Z357,Z357⟩,⟨(R Z1196 u88 88),Z4969,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2055 u39 39),Z6006,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u60 Z2961 60),Z6694,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z547,Z4260,Z547,Z547⟩,⟨Z1376,(R Z5127 u91 91),Z1376,Z1376⟩,⟨Z2275,Z6164,Z2275,Z2275⟩,⟨Z3331,(R (R Z7080 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R (R Z7459 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z906,Z4535,Z906,Z906⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5359 u91 91),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2552 113),Z6364,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3885,Z7616,Z261⟩,⟨(R Z1037 u88 88),Z4833,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1829,Z5602,Z1829,Z1829⟩,⟨(R u102 Z2779 102),Z6558,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1214 24),Z5006,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u106 Z2182 106),(R (R Z6044 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z6786 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z579,(R Z4321 u91 91),Z579,Z579⟩,⟨Z1424,Z5194,Z1424,Z1424⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z6208,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3388,(R (R Z7199 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z944,Z4740,Z944,Z944⟩,⟨(R (R Z1658 u80 80) u88 88),Z5426,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6406,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3994,(R Z7740 u64 64),Z290⟩,⟨Z1095,Z4906,Z1095,Z1095⟩,⟨Z1853,(R Z5693 u91 91),Z1853,Z1853⟩,⟨Z2840,Z6594,Z2840,Z2840⟩⟩,⟨⟨(R u106 Z489 106),Z4166,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1286 93),Z5067,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2214,Z6080,Z2214,Z2214⟩,⟨(R (R u60 Z3075 60) u64 64),Z6849,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z611,Z4356,Z611,Z611⟩,⟨(R Z1465 u124 124),Z5222,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6256,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3460,Z7311,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7330,(R u1 Z4 1)⟩,⟨(R Z616 u80 80),(R Z4376 u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),Z5230,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6268,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z148,Z3762,(R (R (R Z7487 u16 16) u64 64) u80 80),Z148⟩,⟨Z959,Z4751,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z6416,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z4005,Z7749,Z300⟩,⟨Z1105,Z4911,Z1105,Z1105⟩,⟨Z1864,Z5713,Z1864,Z1864⟩,⟨(R u24 Z2847 24),(R Z6604 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z497,Z4172,Z497,Z497⟩,⟨Z1316,(R Z5076 u91 91),Z1316,Z1316⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6886 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z31 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4447,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1497 93),Z5264,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,Z3813,Z7522,Z177⟩,⟨(R u24 Z994 24),Z4779,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨Z2661,Z6494,Z2661,Z2661⟩⟩,⟨⟨Z340,Z4058,Z7849,Z340⟩,⟨(R u24 Z1155 24),Z4946,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5978,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u49 Z2895 49),Z6648,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4214,Z522,Z522⟩,⟨Z1353,Z5104,Z1353,Z1353⟩,⟨(R u60 Z2250 60),(R Z6140 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7442 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4495 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5328 u91 91),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z193,Z3868,(R Z7556 u64 64),Z193⟩,⟨Z1017,Z4809,Z1017,Z1017⟩,⟨Z1818,Z5546,Z1818,Z1818⟩,⟨(R u62 Z2736 62),Z6534,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,⟨(R u24 Z1203 24),Z4980,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z6712 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z561 u91 91),Z4274,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1385,Z5138,Z1385,Z1385⟩,⟨(R Z2293 u124 124),Z6178,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3352,Z7086,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z100 1)⟩,⟨Z923,Z4569,Z923,Z923⟩,⟨(R u93 Z1582 93),Z5376,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3978,Z7690,(R Z273 u38 38)⟩,⟨Z1042,(R Z4844 u91 91),Z1042,Z1042⟩,⟨Z1834,Z5613,Z1834,Z1834⟩,⟨(R u63 Z2802 63),(R Z6570 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1219 24),Z5017,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6058,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3055 60),Z6799,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4328,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1431 60),Z5202,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2383 45),Z6220,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R Z7291 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z7400 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4400,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5237,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2467,Z6278,Z2467,Z2467⟩⟩,⟨⟨Z161,Z3767,Z7492,Z161⟩,⟨Z969,Z4757,Z969,Z969⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5448 u91 91),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2614 113),Z6424,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,Z4028,(R Z7769 u104 104),Z321⟩,⟨Z1127,Z4921,Z1127,Z1127⟩,⟨(R Z1869 u104 104),Z5774,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u24 Z2856 24),(R Z6614 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u106 Z501 106),Z4194,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1323,Z5083,Z1323,Z1323⟩,⟨Z2234,Z6106,Z2234,Z2234⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6935 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z7419 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z4452,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z181,Z3821,Z7532,Z181⟩,⟨Z998,(R Z4787 u91 91),Z998,Z998⟩,⟨Z1789,Z5515,Z1789,Z1789⟩,⟨(R Z2675 u124 124),(R Z6504 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4066,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5990,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2942,Z6662,Z2942,Z2942⟩⟩,⟨⟨Z530,Z4232,Z530,Z530⟩,⟨Z1357,Z5111,Z1357,Z1357⟩,⟨Z2260,Z6148,Z2260,Z2260⟩,⟨Z3320,(R (R Z7071 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7446 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4513,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5335,Z1553,Z1553⟩,⟨(R u49 Z2529 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3876,Z7581,(R u1 Z207 1)⟩,⟨Z1024,Z4816,Z1024,Z1024⟩,⟨Z1822,Z5577,Z1822,Z1822⟩,⟨(R u62 Z2752 62),Z6542,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z380,Z4106,Z380,Z380⟩,⟨(R u24 Z1207 24),Z4987,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u106 Z2166 106),(R Z6026 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6764 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z565,Z4298,Z565,Z565⟩,⟨Z1416,Z5151,Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6190,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3372,Z7092,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R (R Z7469 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z931,Z4677,Z931,Z931⟩,⟨Z1639,Z5404,Z1639,Z1639⟩,⟨(R u49 Z2577 49),Z6388,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3983,Z7724,(R u102 Z282 102)⟩,⟨(R u29 Z1057 29),Z4855,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,(R Z5653 u91 91),Z1838,Z1838⟩,⟨Z2817,Z6578,Z2817,Z2817⟩⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,⟨(R u24 Z1224 24),Z5057,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2198,Z6066,Z2198,Z2198⟩,⟨(R u60 Z3062 60),Z6812,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z595,Z4347,Z595,Z595⟩,⟨Z1451,Z5209,Z1451,Z1451⟩,⟨(R u45 Z2395 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,(R (R Z7298 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R (R Z7404 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4405,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5247 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6288,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z165,Z3774,Z7499,Z165⟩,⟨Z985,Z4768,Z985,Z985⟩,⟨(R (R Z1737 u38 38) u42 42),Z5458,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2626,Z6434,Z2626,Z2626⟩⟩,⟨⟨Z328,Z4033,(R Z7786 u64 64),Z328⟩,⟨(R Z1142 u88 88),(R Z4925 u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z5956,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨Z2868,(R Z6624 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u106 Z505 106),Z4202,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1330,(R Z5090 u91 91),Z1330,Z1330⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6943 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R (R Z7434 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z749 u16 16),(R Z4474 u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1505 29),Z5314,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3827,Z7537,Z185⟩,⟨(R u24 Z1002 24),Z4794,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z1798 103),(R Z5526 u91 91),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u124 124),Z6516,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z353,(R Z4074 u91 91),Z353,Z353⟩,⟨Z1193,Z4966,Z1193,Z1193⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z5998 u104 104),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u62 Z2953 62),Z6680,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z542,Z4254,Z542,Z542⟩,⟨Z1369,Z5121,Z1369,Z1369⟩,⟨(R u106 Z2270 106),Z6158,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3327,(R (R Z7076 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z71 65)⟩,⟨Z894,Z4530,Z894,Z894⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5353 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2549 113),Z6358,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3881,Z7590,Z247⟩,⟨Z1031,(R Z4826 u91 91),Z1031,Z1031⟩,⟨Z1826,(R Z5593 u91 91),Z1826,Z1826⟩,⟨(R u102 Z2770 102),Z6552,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4124,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1211 24),(R Z4997 u91 91),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u106 Z2176 106),Z6036,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3018 63),(R (R Z6783 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z573,Z4316,Z573,Z573⟩,⟨(R u60 Z1420 60),Z5179,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),Z6200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R (R Z7189 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z936,Z4735,Z936,Z936⟩,⟨(R Z1655 u80 80),Z5420,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z287,Z3990,(R Z7733 u104 104),Z287⟩,⟨(R u93 Z1077 93),Z4894,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5666 u91 91),Z1847,Z1847⟩,⟨(R u103 Z2829 103),Z6588,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z483 u42 42),Z4151,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1255 29),(R Z5061 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨(R u60 Z3072 60),Z6841,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z605,Z4351,Z605,Z605⟩,⟨(R (R Z1462 u91 91) u124 124),Z5216,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2412 109),Z6242,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3454,Z7307,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R (R Z7408 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z4426,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5254 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z173,Z3795,Z7516,Z173⟩,⟨(R u24 Z990 24),(R Z4772 u91 91),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 Z1753 106),Z5468,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u60 Z2646 60),Z6442,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z333 103),Z4051,(R Z7799 u104 104),(R u103 Z333 103)⟩,⟨(R Z1147 u88 88),Z4932,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z5970 u16 16) u80 80),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6636,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z516,(R Z4207 u91 91),Z516,Z516⟩,⟨Z1344,Z5097,Z1344,Z1344⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6952,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R Z7438 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),(R Z4491 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5321,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2521 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,Z3859,Z7550,Z189⟩,⟨(R u24 Z1006 24),(R Z4801 u91 91),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z1809 103),Z5536,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2693 49),Z6526,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4082,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1197 u88 88),Z4973,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6008,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u62 Z2964 62),Z6696,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z551,Z4262,Z551,Z551⟩,⟨Z1380,(R Z5128 u91 91),Z1380,Z1380⟩,⟨Z2277,(R Z6166 u64 64),Z2277,Z2277⟩,⟨Z3333,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z907,Z4536,Z907,Z907⟩,⟨(R u29 Z1567 29),Z5363,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6366,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z264,Z3886,(R Z7622 u64 64),Z264⟩,⟨(R Z1038 u88 88),Z4834,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,Z5603,Z1830,Z1830⟩,⟨(R Z2782 u126 126),Z6560,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1215 24),Z5007,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6046,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z6787 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z580,(R Z4322 u91 91),Z580,Z580⟩,⟨Z1425,Z5195,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6210,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3390,(R (R Z7200 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R (R Z7480 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z945,Z4741,Z945,Z945⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5427,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z6408,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3996,(R Z7741 u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z1096 24),Z4907,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1854,(R Z5694 u91 91),Z1854,Z1854⟩,⟨Z2841,Z6596,Z2841,Z2841⟩⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,⟨(R u93 Z1287 93),Z5068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z6084,Z2215,Z2215⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6855 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4370,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5223 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z6258,Z2435,Z2435⟩,⟨Z3462,Z7313,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7381,(R u1 Z8 1)⟩,⟨(R Z617 u80 80),Z4378,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z5231,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6270,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z158,Z3763,(R (R (R Z7488 u16 16) u64 64) u80 80),Z158⟩,⟨Z960,Z4752,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5439,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6418 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z4006,Z7750,Z308⟩,⟨(R u24 Z1107 24),Z4915,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1865 u104 104),Z5738,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u24 Z2850 24),(R Z6606 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u106 Z498 106),Z4174,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1317,Z5077,Z1317,Z1317⟩,⟨Z2225,Z6094,Z2225,Z2225⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6918,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7416 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4449,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1498 93),Z5271,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3817,Z7524,Z178⟩,⟨(R u24 Z995 24),Z4780,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1786 u39 39),(R Z5509 u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2664,Z6496,Z2664,Z2664⟩⟩,⟨⟨(R u103 Z341 103),Z4062,(R Z7852 u64 64),(R u103 Z341 103)⟩,⟨(R u24 Z1158 24),Z4947,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5980,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z4215,Z524,Z524⟩,⟨Z1354,Z5105,Z1354,Z1354⟩,⟨Z2251,Z6142,Z2251,Z2251⟩,⟨Z3317,Z7054,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4496 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z5329,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3873,Z7564,Z194⟩,⟨Z1018,Z4813,Z1018,Z1018⟩,⟨Z1819,Z5547,Z1819,Z1819⟩,⟨(R u62 Z2743 62),Z6536,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u24 Z369 24),Z4101,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1204 24),Z4981,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2128 109),Z6020,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6716 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z562 u91 91),Z4292,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z7088,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨Z926,Z4571,Z926,Z926⟩,⟨(R u93 Z1593 93),Z5377,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z6380,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3979,(R Z7705 u104 104),Z276⟩,⟨(R u29 Z1044 29),(R Z4845 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z5638,Z1835,Z1835⟩,⟨(R u63 Z2805 63),(R Z6572 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z455,(R Z4142 u91 91),Z455,Z455⟩,⟨(R u24 Z1220 24),Z5042,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨(R u60 Z3056 60),Z6803,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4330,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1432 60),Z5203,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6224,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3424,(R (R Z7293 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R (R Z7401 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4402,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5241,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6280,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z162,Z3769,Z7494,Z162⟩,⟨Z981,Z4758,Z981,Z981⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5449 u91 91),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2615 113),Z6426,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4029,(R (R Z7775 u64 64) u104 104),(R Z322 u39 39)⟩,⟨Z1128,Z4922,Z1128,Z1128⟩,⟨(R Z1870 u104 104),Z5775,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u24 Z2859 24),(R Z6616 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z502,Z4196,Z502,Z502⟩,⟨Z1327,Z5084,Z1327,Z1327⟩,⟨Z2235,Z6108,Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R (R Z7420 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4454,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5299,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3823,Z7533,Z182⟩,⟨Z999,Z4788,Z999,Z999⟩,⟨(R Z1791 u39 39),Z5516,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2676 u124 124),Z6508,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4070,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,Z4956,Z1186,Z1186⟩,⟨Z2047,Z5992,Z2047,Z2047⟩,⟨Z2946,Z6664,Z2946,Z2946⟩⟩,⟨⟨Z531,Z4235,Z531,Z531⟩,⟨Z1358,(R Z5115 u91 91),Z1358,Z1358⟩,⟨(R u60 Z2261 60),Z6152,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3321,(R (R Z7073 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7447 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5336,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,Z7582,(R u65 Z221 65)⟩,⟨Z1025,Z4820,Z1025,Z1025⟩,⟨Z1823,(R Z5587 u91 91),Z1823,Z1823⟩,⟨(R Z2757 u38 38),Z6544,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4108,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1208 24),(R Z4991 u91 91),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u106 Z2170 106),(R Z6028 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3009 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,Z4300,Z567,Z567⟩,⟨(R u60 Z1417 60),Z5152,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6192,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3373,Z7093,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R (R Z7470 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z932,Z4680,Z932,Z932⟩,⟨Z1645,Z5408,Z1645,Z1645⟩,⟨(R u49 Z2578 49),Z6390,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3984,Z7730,(R u102 Z283 102)⟩,⟨Z1065,Z4862,Z1065,Z1065⟩,⟨Z1840,(R Z5657 u91 91),Z1840,Z1840⟩,⟨(R u103 Z2819 103),Z6580,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z470,Z4147,Z470,Z470⟩,⟨(R u24 Z1226 24),Z5058,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2199,Z6068,Z2199,Z2199⟩,⟨(R u60 Z3066 60),Z6815,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z599,Z4348,Z599,Z599⟩,⟨Z1453,(R Z5210 u91 91),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6236 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3437,(R (R Z7304 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R (R Z7405 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z671,Z4406,Z671,Z671⟩,⟨(R u93 Z1490 93),(R Z5248 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z166,Z3787,(R Z7500 u64 64),Z166⟩,⟨(R Z986 u91 91),Z4769,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5459,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2628,Z6436,Z2628,Z2628⟩⟩,⟨⟨Z329,Z4034,Z7794,Z329⟩,⟨(R Z1143 u88 88),Z4926,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z5958,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨Z2871,(R (R Z6628 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z506,Z4203,Z506,Z506⟩,⟨Z1333,Z5091,Z1333,Z1333⟩,⟨Z2239,Z6116,Z2239,Z2239⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6944 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R (R Z7435 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z750,(R Z4476 u91 91),Z750,Z750⟩,⟨(R u29 Z1506 29),(R Z5315 u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3830,Z7546,Z186⟩,⟨Z1003,Z4795,Z1003,Z1003⟩,⟨Z1799,(R Z5527 u91 91),Z1799,Z1799⟩,⟨(R Z2680 u124 124),Z6518,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z354,(R Z4075 u91 91),Z354,Z354⟩,⟨Z1194,(R Z4967 u91 91),Z1194,Z1194⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z6000 u104 104),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6690,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z543,Z4256,Z543,Z543⟩,⟨Z1370,Z5122,Z1370,Z1370⟩,⟨(R u106 Z2272 106),Z6160,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3328,(R (R Z7077 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R (R Z7454 u16 16) u80 80),Z87⟩,⟨Z904,Z4531,Z904,Z904⟩,⟨(R u29 Z1564 29),(R Z5357 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6360,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3882,(R Z7605 u104 104),Z249⟩,⟨Z1035,Z4827,Z1035,Z1035⟩,⟨Z1827,(R Z5594 u91 91),Z1827,Z1827⟩,⟨(R u102 Z2772 102),Z6554,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4126,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1212 24),(R Z4998 u91 91),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 Z2177 106),Z6038,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4317,Z574,Z574⟩,⟨(R u60 Z1422 60),Z5183,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),(R Z6202 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,(R (R Z7197 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R (R Z7476 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z941,Z4737,Z941,Z941⟩,⟨(R (R Z1656 u80 80) u88 88),Z5421,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R Z6398 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3991,Z7734,(R u102 Z288 102)⟩,⟨(R u93 Z1082 93),Z4904,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5667 u91 91),Z1848,Z1848⟩,⟨(R u103 Z2832 103),Z6590,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,⟨(R u29 Z1261 29),Z5062,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2211,Z6076,Z2211,Z2211⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6847 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z606,Z4353,Z606,Z606⟩,⟨(R (R Z1463 u91 91) u124 124),Z5217,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6252,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3456,Z7309,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R (R Z7409 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z696,Z4428,Z696,Z696⟩,⟨(R u93 Z1494 93),Z5258,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2500 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z174,Z3799,Z7519,Z174⟩,⟨Z991,Z4773,Z991,Z991⟩,⟨Z1754,Z5469,Z1754,Z1754⟩,⟨(R u60 Z2648 60),Z6444,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z334,Z4052,(R Z7801 u104 104),Z334⟩,⟨Z1148,Z4933,Z1148,Z1148⟩,⟨(R u103 Z2021 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6638,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z517,Z4210,Z517,Z517⟩,⟨Z1347,Z5098,Z1347,Z1347⟩,⟨Z2247,Z6134,Z2247,Z2247⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6953,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R Z7439 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),(R Z4492 u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5322,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2522,(R (R Z6332 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z190,Z3860,Z7552,Z190⟩,⟨(R u24 Z1007 24),Z4802,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1810 103),Z5537,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2708 113),Z6528,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z4083,Z360,Z360⟩,⟨(R Z1198 u88 88),Z4974,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6012,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2982 106),(R Z6698 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z556,Z4264,Z556,Z556⟩,⟨Z1382,(R Z5132 u91 91),Z1382,Z1382⟩,⟨(R u106 Z2279 106),Z6170,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3337,Z7082,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z91 1)⟩,⟨Z908,Z4538,Z908,Z908⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5367,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2554 113),Z6368,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3974,Z7630,(R Z270 u38 38)⟩,⟨Z1039,(R Z4838 u91 91),Z1039,Z1039⟩,⟨Z1831,Z5604,Z1831,Z1831⟩,⟨Z2787,Z6562,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1216 24),Z5008,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6048,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z6790 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z581,(R Z4324 u91 91),Z581,Z581⟩,⟨(R u60 Z1426 60),(R Z5196 u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),Z6212,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3395,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z7481 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z954,Z4745,Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2600,Z6410,Z2600,Z2600⟩⟩,⟨⟨(R u102 Z292 102),Z3998,(R Z7742 u104 104),(R u102 Z292 102)⟩,⟨(R u24 Z1098 24),Z4908,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1858,(R Z5698 u91 91),Z1858,Z1858⟩,⟨Z2843,(R Z6598 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u106 Z492 106),Z4168,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1299 93),Z5069,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2217,Z6086,Z2217,Z2217⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6856 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4373 u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),Z5224,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2446,Z6260,Z2446,Z2446⟩,⟨Z3463,Z7314,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7397 u64 64),(R u1 Z12 1)⟩,⟨Z618,Z4380,Z618,Z618⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5235 u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6272,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z159,Z3764,Z7490,Z159⟩,⟨Z962,Z4754,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5443 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6420 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z4007,(R Z7753 u64 64),Z314⟩,⟨(R u24 Z1108 24),Z4916,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1866 u104 104),Z5739,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2852,(R Z6608 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z499,Z4176,Z499,Z499⟩,⟨Z1321,Z5078,Z1321,Z1321⟩,⟨Z2230,Z6096,Z2230,Z2230⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6932 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R Z7417 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z722 u110 110),Z4450,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1499 93),Z5272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3818,Z7528,Z179⟩,⟨(R u24 Z996 24),Z4784,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1787 u39 39),Z5510,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2667,Z6500,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z342 103),Z4063,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1160,Z4952,Z1160,Z1160⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5986,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u113 Z2927 113),Z6658,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,Z4216,Z525,Z525⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u60 Z2252 60),Z6144,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,(R (R Z7068 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R (R Z7444 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4498 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5330,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R Z7565 u64 64),(R u1 Z195 1)⟩,⟨Z1019,(R Z4814 u91 91),Z1019,Z1019⟩,⟨Z1820,Z5572,Z1820,Z1820⟩,⟨(R u62 Z2745 62),(R Z6538 u104 104),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u24 Z372 24),Z4102,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1205 24),Z4985,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2164 106),Z6022,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6733 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z563 u91 91),Z4295,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1414,Z5143,Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6182,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z7089,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z927,Z4574,Z927,Z927⟩,⟨Z1606,Z5378,Z1606,Z1606⟩,⟨Z2575,Z6384,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z277 102),Z3980,(R Z7706 u104 104),(R u102 Z277 102)⟩,⟨(R u29 Z1050 29),Z4849,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1836,Z5639,Z1836,Z1836⟩,⟨(R Z2810 u39 39),Z6574,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,(R Z4143 u91 91),Z459,Z459⟩,⟨(R u24 Z1221 24),Z5043,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2193,Z6062,Z2193,Z2193⟩,⟨(R u60 Z3060 60),(R Z6805 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z593,Z4332,Z593,Z593⟩,⟨(R u60 Z1433 60),Z5204,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2386 45),Z6228,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3427,(R (R Z7294 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R (R Z7402 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4403,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5242,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6284,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z163,Z3771,Z7495,Z163⟩,⟨(R Z983 u91 91),Z4763,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1735 u38 38),(R Z5450 u91 91),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4030,Z7776,(R Z323 u39 39)⟩,⟨Z1131,Z4923,Z1131,Z1131⟩,⟨(R (R Z1894 u38 38) u39 39),Z5853,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2861 u64 64),(R Z6620 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u106 Z503 106),Z4198,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1328,Z5088,Z1328,Z1328⟩,⟨Z2236,(R (R Z6110 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6939 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R (R Z7421 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R Z4470 u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5303,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z183,Z3824,Z7534,Z183⟩,⟨(R u24 Z1000 24),Z4789,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z1796 103),(R Z5521 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2677,Z6510,Z2677,Z2677⟩⟩,⟨⟨(R u103 Z346 103),Z4071,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,Z4960,Z1187,Z1187⟩,⟨Z2048,Z5994,Z2048,Z2048⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6668,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z536,Z4237,Z536,Z536⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨(R u60 Z2262 60),Z6154,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3323,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R (R Z7451 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4515,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5342,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6350,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7586,(R u65 Z232 65)⟩,⟨Z1029,Z4821,Z1029,Z1029⟩,⟨Z1824,(R Z5588 u91 91),Z1824,Z1824⟩,⟨(R u102 Z2763 102),Z6546,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4122,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1209 24),(R Z4992 u91 91),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u106 Z2171 106),Z6030,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3011 63),(R (R Z6780 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z568,Z4313,Z568,Z568⟩,⟨Z1418,Z5153,Z1418,Z1418⟩,⟨(R u109 Z2318 109),Z6194,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R Z7106 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R (R Z7471 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z933,Z4733,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),Z5418,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6392,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z3986,(R Z7731 u64 64),Z285⟩,⟨(R u93 Z1070 93),Z4863,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1844,(R Z5658 u91 91),Z1844,Z1844⟩,⟨Z2820,Z6584,Z2820,Z2820⟩⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,⟨(R u24 Z1227 24),Z5059,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2205,(R Z6070 u104 104),Z2205,Z2205⟩,⟨(R u60 Z3067 60),Z6839,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z600,Z4349,Z600,Z600⟩,⟨Z1456,Z5211,Z1456,Z1456⟩,⟨(R u109 Z2409 109),Z6238,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,(R (R Z7305 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R Z7406 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),Z4408,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5252 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z167,Z3793,Z7513,Z167⟩,⟨(R Z988 u91 91),Z4770,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u102 Z1750 102),Z5460,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u60 Z2633 60),Z6438,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u103 Z330 103),Z4036,(R Z7797 u104 104),(R u103 Z330 103)⟩,⟨(R Z1144 u88 88),Z4927,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z5962,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨Z2877,Z6630,Z2877,Z2877⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨Z1335,Z5092,Z1335,Z1335⟩,⟨Z2240,Z6118,Z2240,Z2240⟩,⟨Z3310,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),(R Z4489 u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5316,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2518 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3854,Z7548,Z187⟩,⟨Z1004,Z4799,Z1004,Z1004⟩,⟨Z1800,(R Z5528 u91 91),Z1800,Z1800⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4078,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1195 u88 88),Z4968,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2054 u38 38) u39 39),Z6004,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6692,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z545,Z4258,Z545,Z545⟩,⟨Z1375,Z5123,Z1375,Z1375⟩,⟨Z2273,Z6162,Z2273,Z2273⟩,⟨Z3329,(R (R Z7078 u16 16) u80 80),Z3329,Z3329⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R (R Z7455 u16 16) u80 80),Z88⟩,⟨Z905,Z4534,Z905,Z905⟩,⟨(R u29 Z1565 29),(R Z5358 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z6362,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z3883,Z7612,Z255⟩,⟨(R Z1036 u88 88),Z4828,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R u102 Z2776 102),Z6556,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4130,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1213 24),Z5002,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u106 Z2178 106),(R (R Z6042 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4318,Z575,Z575⟩,⟨(R u60 Z1423 60),Z5193,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),Z6206,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R (R Z7198 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R (R Z7477 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z943,Z4738,Z943,Z943⟩,⟨(R (R Z1657 u80 80) u88 88),Z5425,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z6400 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3992,Z7735,(R u102 Z289 102)⟩,⟨(R u93 Z1083 93),Z4905,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R Z5668 u91 91),Z1852,Z1852⟩,⟨(R Z2835 u127 127),Z6592,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z488,Z4165,Z488,Z488⟩,⟨Z1278,Z5063,Z1278,Z1278⟩,⟨Z2212,Z6078,Z2212,Z2212⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6848 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z607,Z4354,Z607,Z607⟩,⟨(R (R Z1464 u91 91) u124 124),Z5218,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2421 109),Z6254,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,Z7310,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z714,Z4430,Z714,Z714⟩,⟨(R u93 Z1495 93),Z5262,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3800,Z7520,Z175⟩,⟨Z992,Z4774,Z992,Z992⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5494,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2651,(R Z6446 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z335 103),Z4054,(R (R Z7802 u64 64) u104 104),(R u103 Z335 103)⟩,⟨(R u24 Z1149 24),Z4941,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2022 103),Z5974,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6640,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z518,Z4211,Z518,Z518⟩,⟨Z1348,Z5102,Z1348,Z1348⟩,⟨(R u60 Z2248 60),Z6136,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6956,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z61,Z3618,(R (R Z7440 u16 16) u80 80),Z61⟩,⟨Z776,(R Z4493 u91 91),Z776,Z776⟩,⟨(R u93 Z1527 93),Z5323,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3861,Z7554,Z191⟩,⟨(R u24 Z1008 24),Z4803,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1811,Z5538,Z1811,Z1811⟩,⟨(R Z2731 u101 101),(R Z6530 u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u24 Z363 24),Z4084,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1199 u88 88),Z4975,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6014,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2992 106),Z6704,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4266 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1383,(R Z5133 u91 91),Z1383,Z1383⟩,⟨(R u106 Z2281 106),Z6172,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3339,Z7084,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z92 1)⟩,⟨Z920,Z4567,Z920,Z920⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5368,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2555 113),Z6374,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3975,(R Z7631 u64 64),(R Z271 u38 38)⟩,⟨(R Z1040 u88 88),(R Z4839 u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,Z5611,Z1832,Z1832⟩,⟨(R u63 Z2789 63),Z6564,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1217 24),Z5015,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6050,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z6791 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z585,Z4325,Z585,Z585⟩,⟨(R u60 Z1428 60),Z5197,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6216,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3413,Z7206,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R Z7484 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z957,Z4746,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5433,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6412,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4000,(R (R Z7747 u64 64) u104 104),(R u102 Z293 102)⟩,⟨(R u24 Z1099 24),(R Z4909 u91 91),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1859,Z5711,Z1859,Z1859⟩,⟨(R u24 Z2844 24),(R Z6600 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u106 Z495 106),Z4170,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨Z2220,Z6088,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6863,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4374 u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),Z5225,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),(R Z6262 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,Z7316,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40057 ok40057)
