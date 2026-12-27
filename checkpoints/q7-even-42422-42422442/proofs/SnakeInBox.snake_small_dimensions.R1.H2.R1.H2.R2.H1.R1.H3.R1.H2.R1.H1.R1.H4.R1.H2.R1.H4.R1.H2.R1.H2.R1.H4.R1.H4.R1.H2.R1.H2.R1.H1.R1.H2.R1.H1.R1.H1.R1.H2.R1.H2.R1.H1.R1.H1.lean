import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 135249326424076) (lf 57349)) (node (lf 6715398561535624495238) (lf 13087703092) (lf 972885277557686320) (lf 6715398561535624495238)) (node (lf 4362543153) (lf 6641539521041959993372) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 138550545711156) (lf 1990887) (lf 1990887))) (node (node (lf 112710479126669) (lf 3506553) (lf 15838576688) (lf 112710479126669)) (node (lf 61026184060967) (lf 1135030262339436640) (lf 1153040265150922822) (lf 61026184060967)) (node (lf 59928551710789) (lf 6420223629252828135454) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 14362001480) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 107212584894488) (lf 936825693676109836) (lf 1237015)) (node (lf 31339772698647) (lf 864785696119324716) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 6641602578033813061672) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908754100) (lf 698136016963354636) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 8117414155484147122316) (lf 1008913529518686238) (lf 1153055654958497812) (lf 8117414155484147122316)) (node (lf 833265998702641304) (lf 6641539518842936737816) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810643) (lf 11543412780) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 140754334040102) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 108861583835156) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 105558753960000) (lf 1099005860212703280) (lf 101716168335525)) (node (lf 1663171) (lf 8264898035527627112476) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 963870381587415094) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 107212853870620) (lf 118760409858116) (lf 87420906365067)) (node (lf 35737416622125) (lf 864774701003046936) (lf 9076897081329353392216) (lf 35737416622125)) (node (lf 130306155323533) (lf 7084333437505344225310) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 14362001492) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782161559) (lf 774708756574732316) (lf 1153055654421626892) (lf 118209782161559)) (node (lf 135802505339063) (lf 98965710815284) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 8264961092519480180776) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913369) (lf 137998239137806) (lf 7986913369) (lf 7986913369))) (node (node (lf 6509797401) (lf 918841537642201128) (lf 1153055655092715542) (lf 6509797401)) (node (lf 1564827) (lf 7084324427007554584600) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 8265006131814288850990) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 1130517868027969592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 134150485868566) (lf 4764852231)) (node (lf 15772016811) (lf 123158389325896) (lf 8560226100085774745656) (lf 15772016811)) (node (lf 47834058006599) (lf 819740898920677404) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 918839882334961728) (lf 7047274567) (lf 7047274567))) (node (node (lf 114358941237388) (lf 9664266307) (lf 127557308317776) (lf 114358941237388)) (node (lf 12282388627) (lf 85771571281948) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 8264961087021922041886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960209) (lf 11007123492) (lf 16040960209) (lf 16040960209))) (node (node (lf 31337759301653) (lf 89620667334684) (lf 8560262105793049591822) (lf 31337759301653)) (node (lf 31339772813337) (lf 1135012668878323776) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288983) (lf 123156577386536) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 1130534358286712852) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414894044227608610) (lf 918841537910636588) (lf 8560262117887677497380) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 810731501447970840) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 11677630510) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 1130537660042870852) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 101166210285606) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 123151745400899) (lf 8707800059272789360708) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 918820091528314908) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 117660629778496) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 1179715) (lf 130857722298476) (lf 46732801155093)) (node (lf 101716973740181) (lf 1008893187614048286) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 112160789856286) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 13959913552) (lf 16443662547) (lf 16443662547))) (node (node (lf 118759605084308) (lf 810734798842003486) (lf 9002758786880050085908) (lf 118759605084308)) (node (lf 4362543129) (lf 123154966773844) (lf 4362543129) (lf 4362543129)) (node (lf 15034163414) (lf 864785691690139692) (lf 15034163414) (lf 15034163414)) (node (lf 141304224555201) (lf 1062939682415673380) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526040113556504708) (lf 1008901980485607470) (lf 1153029267886997542) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 10201137176) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 9298023803242437673012) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178809) (lf 1130537662458789992) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 9529851918) (lf 1204357)) (node (lf 8486322024707295297670) (lf 100061195821110) (lf 140750776483888) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 711654508266242076) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 864791189650931766) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3375485) (lf 2097200) (lf 112711552835717)) (node (lf 91277957943850287122169894) (lf 15033172035) (lf 1153055658313941062) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 8264898036627138740254) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930162339885) (lf 13690847308) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 30238650327047) (lf 1008895936929988632) (lf 8707691942095406694412) (lf 30238650327047)) (node (lf 65425170161703) (lf 1135001673762045996) (lf 65425170161703) (lf 65425170161703)) (node (lf 103366625961301253300994070) (lf 94569274638376) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 882790748511567884) (lf 2023543) (lf 2023543))) (node (node (lf 855771350710796430) (lf 1135014319085289502) (lf 747680004737122326) (lf 855771350710796430)) (node (lf 1007677) (lf 711652309645639704) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 138550008840236) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 138001997414448) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 129752305074196) (lf 2483200005)) (node (lf 101166412513444) (lf 1008913531800387648) (lf 140753461166128) (lf 101166412513444)) (node (lf 46734143692805) (lf 7527046286976412385308) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241477) (lf 12214501430) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 107213659177000) (lf 134153572876356) (lf 96217938927759)) (node (lf 1369121227842879528) (lf 83572548075544) (lf 1153055660595642472) (lf 1369121227842879528)) (node (lf 130306960629901) (lf 8264925058224903012382) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 9298167937122211463254) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488007) (lf 810737553593761820) (lf 7969741115451901263886) (lf 100615985488007)) (node (lf 100617327796375) (lf 864791193677463606) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 7896071247040891846696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986683961) (lf 1130512367651176462) (lf 7986683961) (lf 7986683961))) (node (node (lf 303139) (lf 1135014319756378152) (lf 1153012775078117412) (lf 303139)) (node (lf 2056371) (lf 8264916047727113371672) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 95663149350958) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 1098979472403497016) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 101166076067876) (lf 10134610055)) (node (lf 26941055131661) (lf 112161125417036) (lf 9002983986652628320312) (lf 26941055131661)) (node (lf 98531217821732469624815622) (lf 864776895194464284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 9298077853035035983936) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 9664315459) (lf 135253889826896) (lf 1543675923)) (node (lf 1482805) (lf 10470162460) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 864777995108745246) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248919785) (lf 393243) (lf 17248919785) (lf 17248919785))) (node (node (lf 3825410069) (lf 1008913529384468508) (lf 9003056021156922195982) (lf 3825410069)) (node (lf 4362543159) (lf 9664364616) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 8264925065921484406828) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675347516) (lf 882787998591647766) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413531813) (lf 1008900885470511148) (lf 9076897052742051069988) (lf 99517413531813)) (node (lf 12953559221) (lf 7084369463003828371480) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 9298167915131978907694) (lf 6376054863) (lf 6376054863)) (node (lf 3326257) (lf 1130533262130511942) (lf 3326257) (lf 3326257)))) (node (node (node (lf 42334217674757) (lf 3244397) (lf 118758396592166) (lf 42334217674757)) (node (lf 103915460010125) (lf 1597518) (lf 9076770969544670511172) (lf 103915460010125)) (node (lf 57730333745221) (lf 963856087936253980) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274537) (lf 112155421147208) (lf 7047274537) (lf 7047274537))) (node (node (lf 99516071190675) (lf 734173610880778264) (lf 17181818990) (lf 99516071190675)) (node (lf 101716973625493) (lf 783718703803252776) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 1134993975838097438) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 15570526312) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286299) (lf 86866250981406) (lf 7305739396888977145876) (lf 1286299)) (node (lf 101717107974313) (lf 1135030261064368224) (lf 101717107974313) (lf 101717107974313)) (node (lf 123159866687640) (lf 105564659515436) (lf 123159866687640) (lf 123159866687640)) (node (lf 3187075) (lf 1130537657895387172) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 864790088998453300) (lf 9076843010646034153510) (lf 88859811084653856798556166)) (node (lf 4228309023) (lf 963853888912998424) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 1008905279020531764) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473723) (lf 140754334613612) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 129751902421006) (lf 1204359)) (node (lf 57727112241189) (lf 12214362166) (lf 1107999865461932080) (lf 57727112241189)) (node (lf 140750441922744) (lf 9297870667660967264284) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 100061195862070) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 118759604551736) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 16913031292) (lf 1153049061915164752) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 6641602572536254922782) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429720636300764741676) (lf 9298167931624653324364) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87421443301523) (lf 1135014318682636312) (lf 9002902897670079692812) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 95667175931950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 7084360464600666636328) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 1130533258238197772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140077751713934) (lf 774711505823563816) (lf 7969822184643240591382) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 86871619387416) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 819750794525327406) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 129752774836272) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 91269531746326) (lf 11074117765)) (node (lf 127555698237606) (lf 12886237248) (lf 9002893914660080746552) (lf 127555698237606)) (node (lf 97926681115943859833552900) (lf 94568469331996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 123157516910646) (lf 15906676901) (lf 15906676901))) (node (node (lf 711647915559436422) (lf 95668451541038) (lf 118760544075846) (lf 711647915559436422)) (node (lf 1466419) (lf 711654512695427100) (lf 1153056760912593012) (lf 1466419)) (node (lf 8707854109071898132620) (lf 810734799177547806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076637231) (lf 10403020812) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 6715326495144419672198) (lf 864780749122306076) (lf 140747018207246) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 1008906381753581622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 963862685005971496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7047159865) (lf 1130533258372415502) (lf 7047159865) (lf 7047159865))) (node (node (lf 1368227) (lf 810742501865848876) (lf 1044925280483147812) (lf 1368227)) (node (lf 9224227824150015983770) (lf 7895990173451506008088) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 7896125293534955274286) (lf 8389369885) (lf 8389369885)) (node (lf 3375405) (lf 891820486613844036) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 118758262374436) (lf 13355901063)) (node (lf 26941055082509) (lf 1008918473160097859) (lf 9076843020541638803512) (lf 26941055082509)) (node (lf 117661100425350) (lf 7896071240443822080028) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040927463) (lf 1135012667535769664) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 13087408212) (lf 130856380121176) (lf 14161191059)) (node (lf 64325255864341) (lf 810734804009386014) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513254010252525640) (lf 9298023791147809767454) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140753462198504) (lf 12349300792) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 101715094462613) (lf 10469269532) (lf 9076897040647423164430) (lf 101715094462613)) (node (lf 35737953542185) (lf 1179720) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 8264952087519248678956) (lf 5973385289) (lf 5973385289)) (node (lf 139104127525053) (lf 90170355744804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125906229469349) (lf 1135001672419401772) (lf 972868784883105830) (lf 125906229469349)) (node (lf 12685058221) (lf 864774696171208728) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 819754093060210740) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 1130533262801600592) (lf 3424565) (lf 3424565)))) (node (node (node (lf 95117487743115) (lf 3244399) (lf 135251071254566) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 138546787287107) (lf 1153051260133146692) (lf 1062952877763674276)) (node (lf 5302231115) (lf 1134992876326518812) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 13690830920) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516071190661) (lf 878296495538143256) (lf 1153002877862707212) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 92368640999464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 10603888670) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 15973179502) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 918841536971112478) (lf 1153029266679037972) (lf 1286173)) (node (lf 101717107875993) (lf 6198808653873847435288) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 11543314476) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 1130504672680280102) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 107214463991860) (lf 9076897053841562697766) (lf 96218610196615)) (node (lf 12953575583) (lf 1134990677303263256) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214430691536) (lf 12080234548) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375425) (lf 1130538762775740532) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 82473304375316) (lf 1335435)) (node (lf 31339370061861) (lf 918839882200670272) (lf 1071975465952673840) (lf 31339370061861)) (node (lf 614467) (lf 6641584557038233780252) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 918834384776822838) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 89620399390744) (lf 135252279214136) (lf 1171471)) (node (lf 1071961176664260750) (lf 774702708455473176) (lf 9003056061838852423768) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 7895981169550786134046) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 14362001486) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985504407) (lf 734173611149213724) (lf 9076770938758344933388) (lf 100615985504407)) (node (lf 101717107957911) (lf 819754097892048948) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 9297969753449839362088) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 738675560569667598) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 4362330137) (lf 819747502097350696) (lf 9076770944255903072278) (lf 4362330137)) (node (lf 1548443) (lf 8264898033328603856920) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 100067235512366) (lf 1663131) (lf 1663131)) (node (lf 3277089) (lf 138005084799024) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 114359276273686) (lf 13221798021)) (node (lf 11745468587) (lf 13086867528) (lf 7969885253729721565240) (lf 11745468587)) (node (lf 1026932878448541828) (lf 810733700068573212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041038983332) (lf 105558754000960) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 105564056191040) (lf 134153707094086) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 810733704497758236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523106831) (lf 8264952079822667284510) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 10403086356) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551489900678) (lf 918820090991370268) (lf 8560117990604973473806) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 918839886764146752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 11274928168) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338057388088) (lf 140747018821646) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 29140078370853) (lf 864785690951942188) (lf 8560118002699601379364) (lf 29140078370853)) (node (lf 4362575901) (lf 7084360455804573614104) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1008901980485697582) (lf 16980353229) (lf 16980353229)) (node (lf 3506477) (lf 1130522266879852612) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3195235) (lf 134151425392676) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 13691543628) (lf 1153055657374416952) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 85767544700956) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1135012667535818816) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 138549405024380) (lf 129757942218856) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 918821195066474526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 918821191039942686) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753327947984) (lf 13288128539) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 101165338640532) (lf 756694358199435294) (lf 8560027921910960783380) (lf 101165338640532)) (node (lf 3825639465) (lf 9664364622) (lf 3825639465) (lf 3825639465)) (node (lf 53332287234073) (lf 819749695013699628) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872513899808129212) (lf 891802896575283236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6641602578041397330052) (lf 819750800632234030) (lf 8707691956389057855526) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 105563317338136) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 7527136372163099492404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 1130534362850115672) (lf 3359031) (lf 3359031)))) (node (node (node (lf 86321394720901) (lf 3252619) (lf 13288128560) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 1597524) (lf 9002947965552190685254) (lf 1062952877763625100)) (node (lf 13758980235) (lf 117658213859356) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 138546787287112) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733705035423890) (lf 864780748853870616) (lf 8707601870102859120652) (lf 810733705035423890)) (node (lf 9002857884217955877012) (lf 1134999474738790440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 9298167906335885885470) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664576181) (lf 16510050422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 846763051944411276) (lf 86867056287774) (lf 9003056024455457079316) (lf 846763051944411276)) (node (lf 106115288604825) (lf 7895909108658213191704) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007699) (lf 11543363628) (lf 1007699) (lf 1007699)) (node (lf 3244301) (lf 1130533259983028262) (lf 3244301) (lf 3244301))) (node (node (lf 127004935774343) (lf 1135006070465912884) (lf 1062950674377408560) (lf 127004935774343)) (node (lf 864796144030826654) (lf 123155503644696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990885) (lf 9298122882434240004148) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 9395634188) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 17181016076) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 864791194952532022) (lf 1098986069003108400) (lf 8486322024707362447522)) (node (lf 11806208975238779568176) (lf 7084261378811794538524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 864791188845625398) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3539321) (lf 15972810800) (lf 112711552868493)) (node (lf 61026184060943) (lf 1135030259721961539) (lf 1153049061244076102) (lf 61026184060943)) (node (lf 59928820162629) (lf 6641584558137745408030) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1135030259721961544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650343447) (lf 89620398899224) (lf 972854491231944716) (lf 30238650343447)) (node (lf 65424767508519) (lf 918828891647868972) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 7084324435803647606824) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416615604) (lf 738675560435449868) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302559) (lf 1134993975837745182) (lf 8707601875600417259542) (lf 1302559)) (node (lf 864792845495894168) (lf 7084261376612771282968) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 117659287601196) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 101163324604464) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3440975) (lf 114359142055956) (lf 1089541)) (node (lf 128104447402149) (lf 107215269298240) (lf 140753058463792) (lf 128104447402149)) (node (lf 1728707) (lf 9297915703657241051164) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 12214452278) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387275) (lf 89620802043934) (lf 127556503011396) (lf 96216999387275)) (node (lf 35737416622121) (lf 83572547977240) (lf 1153055659521900632) (lf 35737416622121)) (node (lf 130306960629957) (lf 7527055295275178770462) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 1135030259721961556) (lf 16980484301) (lf 16980484301))) (node (node (lf 100615985488019) (lf 878296495806578716) (lf 7969669057857863204878) (lf 100615985488019)) (node (lf 101717107859607) (lf 98965710864436) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 100066832859176) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 882790748645785614) (lf 7986913337) (lf 7986913337))) (node (node (lf 6510092317) (lf 92369916117032) (lf 747687701318516772) (lf 6510092317)) (node (lf 2056383) (lf 774702704026288152) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 105564793733166) (lf 8389402717) (lf 8389402717)) (node (lf 3326245) (lf 1130522266074546232) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 17181098006) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 138551552344136) (lf 8781587028970692018232) (lf 8633859947400709554314)) (node (lf 56630151028807) (lf 7527091322972686172188) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274535) (lf 918839882737614912) (lf 7047274535) (lf 7047274535))) (node (node (lf 13959831694) (lf 13087408200) (lf 129756331606096) (lf 13959831694)) (node (lf 16308953267) (lf 85771571331100) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 100066161770526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936169) (lf 16845668388) (lf 17248936169) (lf 17248936169))) (node (node (lf 48929945346069) (lf 85767544659996) (lf 8781623034677966864398) (lf 48929945346069)) (node (lf 3825655861) (lf 12886081600) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 138549740404776) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 1098963531162615828) (lf 2056427) (lf 2056427))) (node (node (lf 88255274378863047984037892) (lf 107213927071788) (lf 8707836070477622345764) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 8264952076524132401176) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 8265105211006091182126) (lf 6510338135) (lf 6510338135)) (node (lf 3211569) (lf 1107993270875504708) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7453250302387237781643) (lf 3211625) (lf 107763280150566) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 138546787237955) (lf 9002947964452679057476) (lf 95119232770189)) (node (lf 57730333745223) (lf 7896125283639350624284) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 9298167925027583557696) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 1597584) (lf 134156257230956) (lf 46732801187861)) (node (lf 134702322573477) (lf 1134993977180651550) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718215763) (lf 86867056377886) (lf 7718215763) (lf 7718215763)) (node (lf 16443662515) (lf 16846028880) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 878300893987373086) (lf 1062930883168043028) (lf 237595)) (node (lf 3825541145) (lf 138548129792084) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687640) (lf 864785692092792876) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248821441) (lf 1130533259848810532) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368103) (lf 11678277678) (lf 9076734924254977064998) (lf 1368103)) (node (lf 4362592303) (lf 918817892505059352) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 105565196386356) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227961) (lf 1130538761970434152) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 101164599672846) (lf 1335429)) (node (lf 1384489) (lf 1008906383028650038) (lf 1044949469739221040) (lf 1384489)) (node (lf 1153027620231151800) (lf 711654508668895260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 8265006136212335362102) (lf 1925283) (lf 1925283))) (node (node (lf 112711552966797) (lf 3391869) (lf 107764488110136) (lf 112711552966797)) (node (lf 96218744414351) (lf 15033983072) (lf 1153056757825585222) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 9297915704756752678942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1135019264605585484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 1008913529116033048) (lf 1153022669072302092) (lf 47832447049751)) (node (lf 65424633159703) (lf 11543904300) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 6715398561528040243240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 936833944040112140) (lf 7986667575) (lf 7986667575))) (node (node (lf 999886538786652302) (lf 10940039198) (lf 828744798566744086) (lf 999886538786652302)) (node (lf 516147) (lf 7895918115857467949080) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 810743595270570030) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 138002668585008) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 134150351650836) (lf 4630683653)) (node (lf 1044936279962468516) (lf 1135012670153392192) (lf 1108019656671526960) (lf 1044936279962468516)) (node (lf 55531042086981) (lf 774704903049543708) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 8265105215404137693238) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 94568939913260) (lf 135253084520516) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 1008889889079164952) (lf 1153056760107286632) (lf 1369129474381430828)) (node (lf 8707854109071898132676) (lf 95668115193886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 123159664394326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532423) (lf 878300893853155356) (lf 1153012773601722382) (lf 118208171532423)) (node (lf 105015642742935) (lf 100065222393910) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 8265006128515753967656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597337) (lf 1130517865209397262) (lf 7852597337) (lf 7852597337))) (node (node (lf 319523) (lf 11275624488) (lf 828752495148138532) (lf 319523)) (node (lf 1400987) (lf 9297933715856727310360) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 963865983540854830) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 1130537659237564472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 107763145932836) (lf 11208351879)) (node (lf 59926672416811) (lf 112163272900684) (lf 9076770962947600744504) (lf 59926672416811)) (node (lf 98531217821735768159698950) (lf 7527136358968959959068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 112163071557696) (lf 7986798663) (lf 7986798663))) (node (node (lf 3422740499) (lf 13087408206) (lf 17181573200) (lf 3422740499)) (node (lf 29140480991253) (lf 756691608480841758) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 864777995511398430) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906709713) (lf 1269808) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893717) (lf 1134996726765027356) (lf 9076842997451894620174) (lf 5972893717)) (node (lf 31339772715033) (lf 117657408553032) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287332425) (lf 7084360466799689891884) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675216444) (lf 1130534358420930582) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 95119098552453) (lf 1008900880973979692) (lf 1153055656032239652) (lf 95119098552453)) (node (lf 12953559213) (lf 819738700300075032) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 123156980039726) (lf 6376054815) (lf 6376054815)) (node (lf 3162419) (lf 1130534361642156102) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217805837) (lf 3309933) (lf 127554489745446) (lf 42334217805837)) (node (lf 130304812884133) (lf 117660831105108) (lf 1153040265016705092) (lf 130304812884133)) (node (lf 57730333810761) (lf 10469621788) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047028777) (lf 112155823800392) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339626131) (lf 878288798956634136) (lf 17181868148) (lf 99516339626131)) (node (lf 134702591025317) (lf 810740301567524904) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 10603839518) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 16846225512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 107212987498526) (lf 7674674278363839266836) (lf 1302683)) (node (lf 101717107974297) (lf 15033565280) (lf 101717107974297) (lf 101717107974297)) (node (lf 15034163352) (lf 918828887084433452) (lf 15034163352) (lf 15034163352)) (node (lf 3293443) (lf 1130538757407031332) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 918833290969448500) (lf 1153049059096592422) (lf 88859811120682653817520134)) (node (lf 4228243487) (lf 1134990677303214104) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 1135006070465953844) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506491) (lf 1130537662861443182) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 134149948997646) (lf 1335431)) (node (lf 31339370061863) (lf 13087719478) (lf 140751447654448) (lf 31339370061863)) (node (lf 140750441906360) (lf 86871887822876) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315726437) (lf 1008906378532159542) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 127555697705016) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 702645114417414168) (lf 9076870055333542608976) (lf 855780147877691534)) (node (lf 114912724082885) (lf 7084324430306089467934) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484331) (lf 123158993305676) (lf 16980484331) (lf 16980484331))) (node (node (lf 100615582834835) (lf 10939990040) (lf 1153030365653811212) (lf 100615582834835)) (node (lf 93696104703966975552176150) (lf 95667175981102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 810740296735686696) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 1130534357749841932) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 2080612377) (lf 878296496611885096) (lf 9076626829067826954262) (lf 2080612377)) (node (lf 1564861) (lf 6641584554839210524696) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 819750794927980590) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 138004547862576) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 10066722838) (lf 13221601413)) (node (lf 127555698237604) (lf 12885450816) (lf 9076680890955053170744) (lf 127555698237604)) (node (lf 125907840311429) (lf 7084333436405832597532) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 138550679928886) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 98966986424372) (lf 127556637229126) (lf 783705509597364358)) (node (lf 3691421747) (lf 756690508969213980) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 810734799580200990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61029808201775) (lf 16845471756) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7895918115861830975622) (lf 878307490923020316) (lf 7305739393590442262542) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 1135007171320184886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1008898681950765096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862825560) (lf 1071941932995690510) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1400995) (lf 810742495423397932) (lf 1098968476816900132) (lf 1400995)) (node (lf 1548349) (lf 8264925054926368129048) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 8265060175009817395246) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 1130512371275055172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 127554355527716) (lf 13356032135)) (node (lf 59926672416805) (lf 1008918479804039244) (lf 9003074058645175894072) (lf 59926672416805)) (node (lf 126457193447558) (lf 8265006121918684200988) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577798375) (lf 12885540928) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 117660831580246) (lf 134154915053656) (lf 12013723795)) (node (lf 64324987297813) (lf 819742003264143390) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791076940) (lf 105563719991326) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 130857723298000) (lf 16845832248) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 119307280507029) (lf 10940022812) (lf 6125057704176870785044) (lf 119307280507029)) (node (lf 35737953542169) (lf 112159850397772) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 9297969755648862617644) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513900345131228) (lf 90168208261156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413499013) (lf 11544059948) (lf 1098969576328527910) (lf 99517413499013)) (node (lf 12685058205) (lf 864774696573861912) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 8264961099116549947444) (lf 14967038111) (lf 14967038111)) (node (lf 3473717) (lf 1130534362313244752) (lf 3473717) (lf 3473717)))) (node (node (node (lf 112709673787531) (lf 3285391) (lf 17181229094) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 138551552344148) (lf 9003083072441500418116) (lf 1062944631225090188)) (node (lf 7181279307) (lf 10469670940) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542568) (lf 639048) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626117) (lf 783715955561054232) (lf 6789140486433576091660) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 918826692624613416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 8265105202209998159902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 16846274670) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946329101) (lf 86866653634590) (lf 1153030366190682132) (lf 1946329101)) (node (lf 106115288703145) (lf 6641530511643681980440) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 8265060173910305767468) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 1130517866820010022) (lf 3482023) (lf 3482023))) (node (node (lf 127005338443943) (lf 1008905283517022260) (lf 1153055656166457382) (lf 127005338443943)) (node (lf 12819292335) (lf 10201235480) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1008905279020630068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 140753998143606) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 9932505108) (lf 1597579)) (node (lf 57727649128485) (lf 918841539252813888) (lf 1098997064119550000) (lf 57727649128485)) (node (lf 680003) (lf 6715371533333206204444) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 918834385179476022) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863667727) (lf 107212585435160) (lf 17181376568) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 783709907710230552) (lf 9076843038133824847960) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 8264916051025648255006) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 15033172046) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171548823) (lf 878288799225069596) (lf 1153049057351761932) (lf 118208171548823)) (node (lf 135802102669491) (lf 864790094165835828) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 98967321215016) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 1130493675953225742) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6509813785) (lf 864783498371137576) (lf 1153040261929697302) (lf 6509813785)) (node (lf 2056381) (lf 9297915701458217795608) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 7527136368864564609070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 138005219033136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 882795696851353733) (lf 3424599) (lf 118757322850326) (lf 882795696851353733)) (node (lf 11611234443) (lf 13086916680) (lf 8781541992974418231352) (lf 11611234443)) (node (lf 125357547602052) (lf 8264952078723155656732) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 1008911876090298432) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059469) (lf 107215269789760) (lf 135253218738246) (lf 114908697059469)) (node (lf 12282405043) (lf 864776900026302492) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 9297969747952281223198) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 16845537300) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 918841536836894748) (lf 8781478919489890746382) (lf 7896026205551422750854)) (node (lf 1515577) (lf 105562780581952) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1008898681950863400) (lf 5973401685) (lf 5973401685)) (node (lf 1693417238545760312) (lf 140754333843470) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 29139809902597) (lf 878307491996762156) (lf 8707691955289546227748) (lf 29139809902597)) (node (lf 8389140541) (lf 810731500642664472) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 11677581358) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 1130531062973005892) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476770955) (lf 3228003) (lf 135250937036836) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 13690830915) (lf 1153056756886061112) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 963856087936204828) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 12885590080) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801122323) (lf 138548129792067) (lf 134155988795496) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 86871082909726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027432081) (lf 7896125284738862252062) (lf 14027432081) (lf 14027432081)) (node (lf 1990771) (lf 13288824902) (lf 1990771) (lf 1990771))) (node (node (lf 118757524684948) (lf 774708756708950046) (lf 8707601874500905631764) (lf 118757524684948)) (node (lf 3825639449) (lf 123154966773838) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 8264961094718503436332) (lf 6510288921) (lf 6510288921)) (node (lf 9335178535360133824700) (lf 1130512369127571492) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113757855906) (lf 864786796906020910) (lf 9002839861568947552294) (lf 8412526040113757855906)) (node (lf 16980091037) (lf 83568521445400) (lf 16980091037) (lf 16980091037)) (node (lf 123710025179345) (lf 864790089736650804) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 1130533264412213352) (lf 3424567) (lf 3424567)))) (node (node (node (lf 95117487743109) (lf 3408249) (lf 13959299120) (lf 95117487743109)) (node (lf 1433647) (lf 14362632278) (lf 1153035867104346182) (lf 1433647)) (node (lf 1053954476615417994) (lf 123155772080156) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 688200) (lf 15906726059) (lf 15906726059))) (node (node (lf 810731505810817156) (lf 878307490654584856) (lf 9002749775282748817420) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 11275468840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 123155906297886) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 16846340214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990878240020267148) (lf 107212987596830) (lf 9003074038853966594068) (lf 990878240020267148)) (node (lf 7084382990303170461848) (lf 8264843990133075312664) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 679963) (lf 963864884029325356) (lf 679963) (lf 679963)) (node (lf 3244303) (lf 1071947981182058534) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360903) (lf 1135014320561684532) (lf 1098979471933243440) (lf 100617059360903)) (node (lf 1581121) (lf 138548666662936) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 117659824472116) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 127552744914956) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 90169483231246) (lf 1106053)) (node (lf 8486285992611741450374) (lf 107214598111286) (lf 1107993268392067120) (lf 8486285992611741450374)) (node (lf 141300197744825) (lf 711654507863588892) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 7527136373262611120182) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3187075) (lf 16375513136) (lf 95118293049477)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 9003074066341757288518) (lf 61026049777679)) (node (lf 44535388872717) (lf 6715371534432717832222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 15033172040) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 107212584943640) (lf 1098955282677366796) (lf 47830836387863)) (node (lf 65424767508503) (lf 94567664304172) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 774711499716657192) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 747682759690207244) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080563215) (lf 1134996726899245086) (lf 9002749780780306956310) (lf 2080563215)) (node (lf 864792845361676440) (lf 711652308840333336) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056413) (lf 9298167914032467279916) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 107762541953072) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 118757188632596) (lf 2483134469)) (node (lf 128105521160359) (lf 1008911880586788928) (lf 1099008059235991600) (lf 128105521160359)) (node (lf 1613893) (lf 92369446043676) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 963870381587464246) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 107212988088350) (lf 129755526299716) (lf 87420906365063)) (node (lf 35737416605737) (lf 918817896531591192) (lf 1153056759033544792) (lf 35737416605737)) (node (lf 121509793800333) (lf 783713201815928862) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 15033172052) (lf 16980484269) (lf 16980484269))) (node (node (lf 118208171532435) (lf 783715955829489692) (lf 1153003977508569102) (lf 118208171532435)) (node (lf 135802102669479) (lf 1135006071808557108) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 7527136365566029725736) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986815065) (lf 882783600545136654) (lf 7986815065) (lf 7986815065))) (node (node (lf 6510092313) (lf 1008898686447255592) (lf 6789149506826970382372) (lf 6510092313)) (node (lf 1466539) (lf 774702704428941336) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 918829986596061230) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 1130531062167699512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 91270471270436) (lf 4764917767)) (node (lf 1417261) (lf 589891) (lf 9002947957855609290808) (lf 1417261)) (node (lf 43435608825863) (lf 819740899323330588) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986864231) (lf 7896125303430559924288) (lf 7986864231) (lf 7986864231))) (node (node (lf 13959831692) (lf 112159850332227) (lf 130855843250256) (lf 13959831692)) (node (lf 16308920467) (lf 1008892088102420508) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 864777994706092062) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 11141341222) (lf 16040927441) (lf 16040927441))) (node (node (lf 3825410071) (lf 107212853379100) (lf 9076770939857856561166) (lf 3825410071)) (node (lf 35737953558569) (lf 112159850332232) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 7084333445201925619756) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 1130537656821645332) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 94563637682220) (lf 9002983975657512042532) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 9297969744653746339864) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 9298122879135705120814) (lf 6510338127) (lf 6510338127)) (node (lf 3244337) (lf 1130538759554515012) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155085) (lf 3228009) (lf 108862791794726) (lf 1155085)) (node (lf 130303739125925) (lf 138551552344142) (lf 1153035866970128452) (lf 130303739125925)) (node (lf 48933703852101) (lf 8265060165114212745244) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 123158187999296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840614172431630340) (lf 734172511369134104) (lf 135255768875116) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 10604380190) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 963857187447881758) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 14496784472) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 864780749256523806) (lf 1098959680723877908) (lf 253979)) (node (lf 94298575369917379513745432) (lf 1179732) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123159866687640) (lf 7896071249239915102252) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304157438144) (lf 1130534359360454692) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 30239724216359) (lf 819754099167117364) (lf 8781623047872106397734) (lf 30239724216359)) (node (lf 4362592287) (lf 9298077831044803428376) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 98961684234292) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 1130534364192292972) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 118756785979406) (lf 1597573)) (node (lf 26940786663461) (lf 1135007169977540662) (lf 1062963868517138480) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 7895918118056491204636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 105565330604086) (lf 1990851) (lf 1990851))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 108863999754296) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 16912769148) (lf 9076770976141740277840) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 92369580261406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590604) (lf 13690896460) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 47832446984199) (lf 1134996726496591896) (lf 1153029266142167052) (lf 47832446984199)) (node (lf 93694038668630720082395158) (lf 864786795630952494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 783718698971414568) (lf 119311441748167) (lf 119311441748167)) (node (lf 65427854778423) (lf 1130531059214909452) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 999903581552459926) (lf 10603749406) (lf 1107967979624464406) (lf 999903581552459926)) (node (lf 417835) (lf 8264852997332330070040) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 8264952088618760306734) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 138003205521456) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 17181081620) (lf 4630814725)) (node (lf 127554691580068) (lf 1135012667535679552) (lf 140753863868464) (lf 127554691580068)) (node (lf 97926681079912863791333380) (lf 7895981168451274506268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 9298122883533751631926) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 94567664214060) (lf 17181474884) (lf 96217938911367)) (node (lf 1369129474381430824) (lf 1134990678645768216) (lf 9076897093423981297774) (lf 1369129474381430824)) (node (lf 8117504253868195217548) (lf 6715425577628246376478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 138552827412566) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 819744752848519196) (lf 972855590743572494) (lf 118209782210711)) (node (lf 135801968320663) (lf 918834389206007862) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 9298023796645367906344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597305) (lf 1130531059349127182) (lf 7852597305) (lf 7852597305))) (node (node (lf 417827) (lf 783720904101576748) (lf 891802890870849572) (lf 417827)) (node (lf 2056363) (lf 94568200896536) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1008901980485648430) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 1130538758749208632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 108862657576996) (lf 13355835527)) (node (lf 24741897609229) (lf 112155823800387) (lf 1153040264211398712) (lf 24741897609229)) (node (lf 127008023044231) (lf 864776895597117468) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 963875879145553984) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 10939924564) (lf 127557845188696) (lf 10134659219)) (node (lf 31339638464533) (lf 774706006990356510) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 7896071241543333707806) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248919761) (lf 1007664) (lf 17248919761) (lf 17248919761))) (node (node (lf 5973155865) (lf 1134992876326379548) (lf 9076870019049658892302) (lf 5973155865)) (node (lf 3825655849) (lf 123154966773832) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 810742495758942252) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050138345532) (lf 747687708499165220) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692598437) (lf 1008913530458210348) (lf 828753594659766310) (lf 125905692598437)) (node (lf 12953559197) (lf 8264961083723387158552) (lf 12953559197) (lf 12953559197)) (node (lf 6375989279) (lf 138550143057966) (lf 6375989279) (lf 6375989279)) (node (lf 3375413) (lf 1130522267685158992) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9887797121270128132100) (lf 3342701) (lf 129753513033766) (lf 9887797121270128132100)) (node (lf 130303739076749) (lf 123151745450051) (lf 1153049061109858372) (lf 130303739076749)) (node (lf 12101532535098593321028) (lf 963856087936303132) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13282128667113555558440) (lf 963882476215304264) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657349) (lf 756694357796782104) (lf 17181884534) (lf 86321931657349)) (node (lf 134702591025301) (lf 819747500822282280) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 963857187447930910) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 15838961772) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 918823944785068062) (lf 8560117993903508357140) (lf 1269907)) (node (lf 106115288719529) (lf 16912613500) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 94563637723180) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 91269867372582) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952352403462) (lf 918833285130903604) (lf 9076870032243798425638) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 10201186328) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 12080185396) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522875) (lf 1130538762373087342) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 135249460641806) (lf 1597575)) (node (lf 57727649128487) (lf 105564055601216) (lf 1044953867785797680) (lf 57727649128487)) (node (lf 565315) (lf 6346436651858344083484) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1135007169977581622) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 129754720993336) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 711652313672171544) (lf 1153055658985029712) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 7527046288075924013086) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 138552156323916) (lf 15906726093) (lf 15906726093))) (node (node (lf 118207768879251) (lf 10201096216) (lf 8707800028486463782924) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 1008901983707070510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 810740297540993064) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259766) (lf 140754333827084) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 4362330141) (lf 783718705078321192) (lf 9076689879462610255894) (lf 4362330141)) (node (lf 1548467) (lf 6715371531134182948888) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 7896026214343152943150) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 130852286480432) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 107762206408726) (lf 11074183301)) (node (lf 1400875) (lf 13087801408) (lf 1153029269094957112) (lf 1400875)) (node (lf 125358017388738) (lf 95667980976156) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443547813) (lf 918839882200711232) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908618) (lf 98965710725172) (lf 129755660517446) (lf 783713206245908618)) (node (lf 3557187603) (lf 774704907478728732) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898083468) (lf 810734799982854174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 10403037198) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7896026205551489900690) (lf 85766739353628) (lf 7674674275065304383502) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 12214992950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 11274879016) (lf 1777753) (lf 1777753)) (node (lf 1693418338862694456) (lf 1130534357884059662) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1466531) (lf 819749701120606252) (lf 140748494602276) (lf 1466531)) (node (lf 4362575925) (lf 95667712540696) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 112161863598126) (lf 16980386013) (lf 16980386013)) (node (lf 3440941) (lf 936856485035114564) (lf 3440941) (lf 3440941)))) (node (node (node (lf 891803995751956615) (lf 3539297) (lf 129753378816036) (lf 891803995751956615)) (node (lf 59926672416781) (lf 1135019264605519939) (lf 9003083065844430651448) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 9298023790048298139676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 963875879145603136) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 123156242235488) (lf 135254426697816) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 864777999537930270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513262256791060552) (lf 10603790366) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140753462198480) (lf 13154607172) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 119309428007063) (lf 10469531676) (lf 738671705970737172) (lf 119309428007063)) (node (lf 4362543157) (lf 1135019265948090444) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 98967589650476) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131196) (lf 137999715532836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229502117) (lf 11543273516) (lf 1107976775717486630) (lf 125906229502117)) (node (lf 16980091061) (lf 7896071238244798824472) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 100067638165556) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 1130537660848177232) (lf 3506485) (lf 3506485)))) (node (node (node (lf 95118293049483) (lf 3342703) (lf 12348489776) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 1335380) (lf 1153055658179723332) (lf 1062952877763674252)) (node (lf 5167996939) (lf 8265105201110486532124) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 117653516222536) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 810737553325326360) (lf 7305649320498383061004) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 92368641097768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 9298122870339612098590) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 16375832692) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663780156267462668) (lf 107212987547678) (lf 1153035863748902932) (lf 85837127663780156267462668)) (node (lf 106115288703129) (lf 7084252369413516525592) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 112161729380396) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 1044926383417786406) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 1008905279020490804) (lf 936849882931986480) (lf 100616656707719)) (node (lf 12819292319) (lf 8265105198911463276568) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 12080283700) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 81373255860236) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 101165002326036) (lf 1335443)) (node (lf 57728185999397) (lf 107215269249088) (lf 1108004263508508720) (lf 57728185999397)) (node (lf 1614019) (lf 7084306414808068325404) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8265060179407863906358) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879698046982) (lf 89620667826204) (lf 108864805060676) (lf 9961448981879698046982)) (node (lf 8781505959233624260750) (lf 810731505474502680) (lf 1153049062452035672) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 9297933719155262193694) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 16912449614) (lf 16980484325) (lf 16980484325))) (node (node (lf 100615582834823) (lf 756694358065217564) (lf 9003074034455920082956) (lf 100615582834823)) (node (lf 105015777091751) (lf 98965710766132) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 7084369471799921393704) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 747682759824424974) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6510092319) (lf 107213658587176) (lf 9003056025554968707094) (lf 6510092319)) (node (lf 1564851) (lf 92369177608216) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 864786791201767470) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 17181925424) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3473751) (lf 127553416003606) (lf 1105927)) (node (lf 15772000427) (lf 117660831105096) (lf 9076689898154307928120) (lf 15772000427)) (node (lf 1026932878448541828) (lf 9297969746852769595420) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 1135012667535720512) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731948684) (lf 9664266275) (lf 17181491270) (lf 9731948684)) (node (lf 12148170899) (lf 85771571232796) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 98966650126366) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960233) (lf 10403102742) (lf 16040960233) (lf 16040960233))) (node (node (lf 1253401) (lf 85767142006812) (lf 9002839848374808018958) (lf 1253401)) (node (lf 35737953558581) (lf 105562780631104) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 1134999473396285480) (lf 48934106603545) (lf 48934106603545)) (node (lf 1024123) (lf 137998641790996) (lf 1024123) (lf 1024123))) (node (node (lf 55528894308389) (lf 107213927022636) (lf 9002893903664964468772) (lf 55528894308389)) (node (lf 4094074925) (lf 7527082313574408159256) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 963865983540953134) (lf 16980353181) (lf 16980353181)) (node (lf 3457327) (lf 1130533261996294212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624254603) (lf 3309923) (lf 17181212708) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 13691805772) (lf 7674737355146901635140) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 1008892084880998428) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8265105220901695832128) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 138551552508028) (lf 135255500439656) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 86871082958878) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206673) (lf 8265060166213724373022) (lf 15101206673) (lf 15101206673)) (node (lf 7986913395) (lf 13288562758) (lf 7986913395) (lf 7986913395))) (node (node (lf 972878684850667668) (lf 878296495940796446) (lf 9002749779680795328532) (lf 972878684850667668)) (node (lf 35737953443865) (lf 138548129792078) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973286937) (lf 100067101294636) (lf 5973286937) (lf 5973286937)) (node (lf 17249050849) (lf 1130522264732368932) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412490009117514285188) (lf 107214061289518) (lf 1153022670817132582) (lf 8412490009117514285188)) (node (lf 9298023808193998979228) (lf 963853888912949272) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490649) (lf 864790090139303988) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506487) (lf 1130534363923857512) (lf 3506487) (lf 3506487)))) (node (node (node (lf 112709673787525) (lf 3424633) (lf 14496235568) (lf 112709673787525)) (node (lf 26941189349415) (lf 14362001475) (lf 8560262136579375169606) (lf 26941189349415)) (node (lf 1679437) (lf 138548935098396) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1008923970718318664) (lf 16040943819) (lf 16040943819))) (node (node (lf 810733704834072708) (lf 107212584845336) (lf 828739301008605196) (lf 810733704834072708)) (node (lf 1499191) (lf 783720902826508332) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 138549069316126) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 2097307) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 990895282651873428) (lf 1008895937332641822) (lf 1153051256911921172) (lf 990895282651873428)) (node (lf 864792845495992488) (lf 85772107743256) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 104576584825608356753915930) (lf 1008900880974118956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3277077) (lf 1130534359494672422) (lf 3277077) (lf 3277077))) (node (node (lf 127005875364007) (lf 12080930868) (lf 1107986671322202160) (lf 127005875364007)) (node (lf 4362592305) (lf 6198817663272125448220) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 9298167918430513791028) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 129751768203276) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1138821) (lf 3342661) (lf 91268994875406) (lf 1138821)) (node (lf 8486322021408760414342) (lf 918834384642531382) (lf 1062958370958917680) (lf 8486322021408760414342)) (node (lf 141300197728441) (lf 7526983236581629083676) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 864791189248278582) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3219847) (lf 16509747248) (lf 112710479093893)) (node (lf 91276186993368266130636814) (lf 15033720928) (lf 9076897071433748742214) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 7084306415907579953182) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 16912449608) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47832447000599) (lf 963877532842246168) (lf 1107962482066325516) (lf 47832447000599)) (node (lf 65424633258007) (lf 94567664353324) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 8264916056523206393896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138554908639412) (lf 85221546786828) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 86441664369572064459407374) (lf 1134993975838007326) (lf 1153011674626949142) (lf 86441664369572064459407374)) (node (lf 499739) (lf 711652309242986520) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 123156845821996) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 138001863180336) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 127553281785876) (lf 4630618117)) (node (lf 128105521160357) (lf 1008911876090257472) (lf 1108016358136594480) (lf 128105521160357)) (node (lf 46734412161093) (lf 7084324429206577840156) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1008906378532257846) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 92369916657704) (lf 130855037943876) (lf 96216999387271)) (node (lf 11215908654132681343016) (lf 83572548026392) (lf 9076897090125446414440) (lf 11215908654132681343016)) (node (lf 130305886822541) (lf 783713202218582046) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 16912449620) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782145171) (lf 878297595318222876) (lf 1153011674090078222) (lf 118209782145171)) (node (lf 135802102669463) (lf 12080775220) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 864783493069537320) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815033) (lf 1130511268139532302) (lf 7986815033) (lf 7986815033))) (node (node (lf 1297089473536049176) (lf 1134999476013858856) (lf 8560036937906308562980) (lf 1297089473536049176)) (node (lf 1466523) (lf 7895981166252251250712) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 95662746697774) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 1098979471933243419) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 11006246948) (lf 4765048839)) (node (lf 26941055131685) (lf 1597512) (lf 8560262128882793775160) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 100066027552796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 8265060184905422045248) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 112163273441356) (lf 134154378182736) (lf 1204243)) (node (lf 8929043885775664726162) (lf 1134992877669023772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 7527136360068471586846) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248936145) (lf 16845684774) (lf 17248936145) (lf 17248936145))) (node (node (lf 5972893719) (lf 1008895937198424092) (lf 1153040261392826382) (lf 5972893719)) (node (lf 35737953558553) (lf 9664315464) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 7527055302971760164908) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050675347548) (lf 1130504671606538262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274414894044026257412) (lf 107213927120940) (lf 1153049058962374692) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 98966247473176) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 117659421818926) (lf 6510338079) (lf 6510338079)) (node (lf 3260721) (lf 1130517868967493702) (lf 3260721) (lf 3260721)))) (node (node (node (lf 42334217674763) (lf 3195245) (lf 114360350015526) (lf 42334217674763)) (node (lf 130303739125901) (lf 639043) (lf 9002983993249698086980) (lf 130303739125901)) (node (lf 57729796874309) (lf 112160655638556) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 138551351017536) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 17181802604) (lf 86321931657363)) (node (lf 103916265447573) (lf 774711504548495400) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1008893184392675358) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 16846094424) (lf 16577880243) (lf 16577880243))) (node (node (lf 221195) (lf 878307491057238046) (lf 1107966880112836628) (lf 221195)) (node (lf 106115288719541) (lf 14362476630) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564376728) (lf 8265006130714777223212) (lf 14564376728) (lf 14564376728)) (node (lf 3162371) (lf 1098968477287219236) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952419553314) (lf 864790095440904244) (lf 9076770953051996094502) (lf 88859811120685952419553314)) (node (lf 4228309039) (lf 112160387203096) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191888) (lf 963869282075738164) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440955) (lf 1130537662727225452) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 127552879132686) (lf 1138823)) (node (lf 31338833174565) (lf 12215148598) (lf 1098992666072973360) (lf 31338833174565)) (node (lf 140750441922748) (lf 8264852999531353325596) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 918834384642572342) (lf 1990819) (lf 1990819))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 114361557975096) (lf 7526974222789667537028)) (node (lf 131403384971407) (lf 16912449603) (lf 1153040265822011472) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 6420241643651337650206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845590572) (lf 117661435084876) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84023517546404981246148614) (lf 1134990677303123992) (lf 8707754992490189996044) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 95667175882798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 8264925063722461151272) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 1062934733606715404) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581552459918) (lf 13087522846) (lf 7305739397988488773654) (lf 999903581552459918)) (node (lf 1007667) (lf 9297870665461944008728) (lf 1007667) (lf 1007667)) (node (lf 1826971) (lf 98967723868206) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 138004279394352) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 90170020102166) (lf 10000375941)) (node (lf 1044936279962468516) (lf 1135014321366990912) (lf 140753998102576) (lf 1044936279962468516)) (node (lf 97926681115941660810297348) (lf 9297933718055750565916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 117659958689846) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 107213927612460) (lf 114362497499206) (lf 6420178585566483398790)) (node (lf 1369129474381414440) (lf 10201727000) (lf 1153056760509939822) (lf 1369129474381414440)) (node (lf 8707800064226900869260) (lf 7084360459103108497438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 138553498501216) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145159) (lf 878301993364799516) (lf 1098956382188994574) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 100065222443062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 105564391079976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852466233) (lf 1062927584632987662) (lf 7852466233) (lf 7852466233))) (node (node (lf 1351843) (lf 878297596391964716) (lf 972867685371478052) (lf 1351843)) (node (lf 2056347) (lf 783709903281045528) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 11677532206) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 140754334187576) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 114360215797796) (lf 11208417415)) (node (lf 59926403964965) (lf 112163272949836) (lf 9003056044246666379320) (lf 59926403964965)) (node (lf 126458200121538) (lf 864776895999770652) (lf 126458200121538) (lf 126458200121538)) (node (lf 6912794663) (lf 1008911876090347584) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 9664364611) (lf 129756868477016) (lf 12013707411)) (node (lf 64325255864357) (lf 783713206245113886) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632502292552) (lf 8265006123018195828766) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248886993) (lf 2056240) (lf 17248886993) (lf 17248886993))) (node (node (lf 10330573028832560988180) (lf 1135014318951071772) (lf 1153052356020912142) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 138548129792072) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 810742496564248620) (lf 53332287332377) (lf 53332287332377)) (node (lf 114852565098911132447113276) (lf 1130494776941264932) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517145063557) (lf 1135001675037114412) (lf 936839987327270950) (lf 99517145063557)) (node (lf 16980123837) (lf 100065759117336) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 7084369478396991160372) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 1130531063778312272) (lf 3391797) (lf 3391797)))) (node (node (node (lf 86321394720907) (lf 3162479) (lf 134151559610406) (lf 86321394720907)) (node (lf 846771849111306380) (lf 123158389325908) (lf 9003074065242245660740) (lf 846771849111306380)) (node (lf 1663051) (lf 1008892084881096732) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1008918473160097864) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516339658901) (lf 774708756306296856) (lf 8707529812508821061644) (lf 99516339658901)) (node (lf 134702322458773) (lf 864783497096069160) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 1134993975838146590) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 16846258284) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269899) (lf 918821190502998046) (lf 9002839851673342902292) (lf 1269899)) (node (lf 106115288719513) (lf 5829873772398985314328) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 963864884029227052) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 137999849750566) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 98966985932852) (lf 1153052357631524902) (lf 100617059377319)) (node (lf 12953575599) (lf 1008889885857841176) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564909264) (lf 112162266251316) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 1108019659154571380) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 17181032462) (lf 1204363)) (node (lf 57728185999399) (lf 107215269199936) (lf 1062968266563715120) (lf 57728185999399)) (node (lf 581699) (lf 6420223628153316507676) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 12214403126) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980976582788) (lf 3383707) (lf 134152767569976) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 756688309945958424) (lf 1153056758496673872) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 774706002963824670) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 688206) (lf 15906726061) (lf 15906726061))) (node (node (lf 87421443301511) (lf 13087473688) (lf 8707836057283482812428) (lf 87421443301511)) (node (lf 101717107957927) (lf 11678122030) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 8264952085320225423400) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 698139315632504846) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6509813789) (lf 810740302842593320) (lf 9002983967960930648086) (lf 6509813789)) (node (lf 1548459) (lf 7084306412609045069848) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 8264961095818015064110) (lf 2056395) (lf 2056395)) (node (lf 3244321) (lf 138004682096688) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 108861718052886) (lf 13221666949)) (node (lf 3154485291) (lf 112163272884296) (lf 7674737348549831868472) (lf 3154485291)) (node (lf 112163408068740) (lf 810733699665920028) (lf 112163408068740) (lf 112163408068740)) (node (lf 15369543845) (lf 105558351347776) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908614) (lf 107214464483380) (lf 130855172161606) (lf 783713206245908614)) (node (lf 7717953587) (lf 783712106733486108) (lf 7717953587) (lf 7717953587)) (node (lf 61028331806791) (lf 7896017198347805163550) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 16845488142) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026202252887867526) (lf 107212853280796) (lf 7969822180245194080270) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 105562780532800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 112161460944936) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872483031964266987576) (lf 140747018035214) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1351717) (lf 819749694678155308) (lf 7231952429390097743908) (lf 1351717)) (node (lf 4362575917) (lf 6715425574329711493144) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 963865983540903982) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 1130517868833275972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006739467) (lf 3162467) (lf 130852890460196) (lf 1006739467)) (node (lf 59926403915789) (lf 1135019269370642508) (lf 9076897063737167347768) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 105563585773596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1008911876090396736) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 123154966773827) (lf 17181638744) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 86871082860574) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 918821190637289502) (lf 15101206733) (lf 15101206733)) (node (lf 140753462165712) (lf 16845930564) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 119309428007061) (lf 13087506460) (lf 6789140490831622602772) (lf 119309428007061)) (node (lf 31339638497305) (lf 13691387980) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 7084369473998944649260) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 1130511269615927332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692565637) (lf 13087637548) (lf 140748628820006) (lf 125905692565637)) (node (lf 12684992669) (lf 8265006119719660945432) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 864790089333997620) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 1130538760359821392) (lf 3522869) (lf 3522869)))) (node (node (node (lf 112710479093899) (lf 3482023) (lf 13153894448) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 688195) (lf 8560226107782356140102) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 9298122869240100470812) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 123151745450056) (lf 16040960235) (lf 16040960235))) (node (node (lf 702645114753925252) (lf 819744752580083736) (lf 7969732107153134878732) (lf 702645114753925252)) (node (lf 9002839869819446395028) (lf 1008898685172187176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 117658348077086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 16846323828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 89620801552414) (lf 9002983966861419020308) (lf 103914386137229)) (node (lf 101716973658265) (lf 702645109585575960) (lf 101716973658265) (lf 101716973658265)) (node (lf 680011) (lf 1008900880974069804) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 1130531060959739942) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 1135006073083625524) (lf 972878680487821360) (lf 127005875314855)) (node (lf 12819226783) (lf 117657945423896) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 8265105214304626065460) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 91268860657676) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 107762072190996) (lf 1597587)) (node (lf 57728186064937) (lf 105564055699520) (lf 140751984590896) (lf 57728186064937)) (node (lf 1630403) (lf 756690504942682140) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 112162400469046) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961593105863866925062) (lf 85771571191836) (lf 114362363281476) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 819738704729260056) (lf 9076870059731589120088) (lf 26941189365801)) (node (lf 114912724033677) (lf 94568603549726) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1135024762163740756) (lf 15906676941) (lf 15906676941))) (node (node (lf 118207768879239) (lf 878294296783290396) (lf 1153051256375050252) (lf 118207768879239)) (node (lf 105015777091735) (lf 918833289694380084) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 819747495990444072) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 85221681004558) (lf 7986913385) (lf 7986913385))) (node (node (lf 4362313753) (lf 918826693899681832) (lf 9076897045045469675542) (lf 4362313753)) (node (lf 1564843) (lf 6641602569237720039448) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 864786791604420654) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 1130511270958104632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 129752439291926) (lf 2617368583)) (node (lf 11745452171) (lf 123156241842248) (lf 1153030368606601272) (lf 11745452171)) (node (lf 1630279) (lf 98966515908636) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 12885491776) (lf 7986815079) (lf 7986815079))) (node (node (lf 114358941237388) (lf 10939924552) (lf 118761215164496) (lf 114358941237388)) (node (lf 16308936883) (lf 918820095554846748) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465414) (lf 7084369466302363254814) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248936173) (lf 16845553686) (lf 17248936173) (lf 17248936173))) (node (node (lf 1677910037) (lf 107212853329948) (lf 9076626824669780443150) (lf 1677910037)) (node (lf 31339772813353) (lf 1008911879311720512) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 117659019165736) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 1130531059751780372) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 918828892922937388) (lf 8707755005684329529380) (lf 88253503491431971867082756)) (node (lf 4094074909) (lf 810731501045317656) (lf 4094074909) (lf 4094074909)) (node (lf 1135030266232406172) (lf 1008901980485746734) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3506479) (lf 1130534361507938372) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11476787339) (lf 3342691) (lf 11140464678) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 117653516173379) (lf 1153030369411907652) (lf 90673421238057828838834188)) (node (lf 48933703852103) (lf 10469572636) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 9298122889031309770816) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 1335440) (lf 17181769832) (lf 46731190542357)) (node (lf 101716973740197) (lf 963857191340261406) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 9298077834343338311710) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577896691) (lf 16845946950) (lf 16577896691) (lf 16577896691))) (node (node (lf 118759605084310) (lf 810737553727979550) (lf 1153011674492731412) (lf 118759605084310)) (node (lf 4362543145) (lf 1179726) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509721) (lf 7527136367765052981292) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249050817) (lf 1130531060825522212) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412526037914533249156) (lf 1008901984982138926) (lf 9002893904764476096550) (lf 8412526037914533249156)) (node (lf 1564735) (lf 1008889885857742872) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 8265006135112823734324) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522871) (lf 1099005862830047336) (lf 3522871) (lf 3522871)))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 15570108464) (lf 95118293082253)) (node (lf 26941189316623) (lf 14362894422) (lf 9076770970644182138950) (lf 26941189316623)) (node (lf 44535388921925) (lf 6346436652957855711262) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 1135024762163740744) (lf 16040943787) (lf 16040943787))) (node (node (lf 810733705035423876) (lf 918841536568459288) (lf 891789696731316236) (lf 810733705035423876)) (node (lf 31339772796951) (lf 810742500590780460) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 6420241649148895789096) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 2097403) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 990895282651873420) (lf 1008893184392585246) (lf 1153052356423565332) (lf 990895282651873420)) (node (lf 864792845495992472) (lf 6198817661073102192664) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 1135001672419541036) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 1130537658029604902) (lf 3277079) (lf 3277079))) (node (node (lf 127005338427527) (lf 12080144436) (lf 140749836845104) (lf 127005338427527)) (node (lf 4362575921) (lf 6420178592157042720796) (lf 4362575921) (lf 4362575921)) (node (lf 1925351) (lf 123157382692916) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 134149814779916) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p35396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14742cd54038242057a371c6e307615006253843890b3221c42c85f2840f06c410353ff8caa4ff63148672a7f70c94103513982a244e29fcc06501894fce20e93f2a7ef06ac326830b03d54fd636f8712a7e700dc21d53f18356193c0f553618cae4d829f7c41d0c5210ea325c4170c9613fc22453ed89fa1c5a965c005002a4b2a9f5c2ed01f54fa642487aca7cf162c25553e58c0e1aea28ac51527c714442cd53e1850207a2298c4150c4213b4217452f8a5e162429853df806e05629eec05326914f6e36f86330c214f66277842ea7af107496553d586164f3a19bc64b0a0a112219ac335073a0cda9e9c6270ce54f4637e82bf0e014f3e0d5877e813b06ac13f81e9013a1dee3d488790ef51eae004800502611dfe321804303d5113e20f844e88a71eac439877e85f7013422942f785f60e5417b533380a64cca9e6c11b0ba614b29e5c517089d352e09c8de1078a352a09cc3bb076a0edc6a941358272004409a53c9835e00c40ec53c786c60d7c5dc4707819a03d2380c7070bf21c029e2c01700ee4b529e1c75d0bd94f0644887b790ee1eda9dfc6f30dea39629dec17b019a4b52190c63703c1063e1cc83930ba2063a18dc32106360ec29ddc3f3065d070e0d4802504ae070a9dcc0cd01f54ede02c80b2a76b0164048471b8e7e1d9238bc7170c021c6a9bfc39126fe2222978c16b25e2166a104c661041117c61f79340887b10742d9843c8bdf17c42bf85ee8fdb0e443fd87ec8fb721fc3ed53b38e162f3a9d8c41d0c6610f29d7c3270a5505fe0b4817ea75b17442f453ab80b2023a9d4c16f02d2023a9d3c05901614846908920aa74b06cc11d8020a7474afc1bc80f4a7430fbc204539f802618429cec64f088f105c223539ba7361cb4395924aa737495c39892a0a733105c0238448a72f0aec1d852478e461c849235395806e03da9c9c0d50a2213a29c8d391164a1bc459153918de61bd45b147c590f21f129c7c66d03d24e3605b88608f8322143e0538b9012209a9c4c21520e14e1e2308edea70b08e4149538389e64e06447882f90fe20ba908d20f0e3e4842372c6110e821b942cd537f912e1f923d0c1a90f42071a9bec3e3080521f644787350ee31dc443e537b8b461d1a216c415085920264428808a6f306a40e15377989230140cc8b768e931cf43a452d7a5ae2cda9baca9706c22bba9b9ca95032a2a829b8c18515951d1e39e8746a6df3af409f8eb8a6d31d049b4536d882a185c233842ca6d708e41d853698dc2166a04bc4710b421232049c093000e025a966c3f525994d9e1e2868b0e9920ee42888530fed06360b5818c8eb3167c2a585d8882720ec3c840ff8b721d6207cc0f9001203fa208c413072610429b2c037086d125602e849501214d8e3148434a6c306c41918225040d452e30c81c288ab107c22a514585860ec28a0c03701f544fe1ea83d903c144e60668136a26f44dc8a591450e6244fa89bd13922821c9c89b51398e521c9489c4451883e11429afc41d035e00e4010535d8c5e128c21a4f35847209ba437c88510dd3cce79a8f330b354d6e31b80390871201642488048f3b221c3ce44518a3211429acc65526a9115628c8454a65b033c1d847a38a2e1c623b7c76f0f45018e0b780628f1b4cb43c65357883e11429aac41f08a54d4e32d93518cc60a529a4c41f26914d3e0e58020a69b13049a5c7730f254d263318452a68f19841035345836208229a1c0cd02611e262db8788a68308e414c4457883e115a99fc41f0cc6115a995c16926554cf60d8866304114cee1e6840ea67320043bcc8790ef14ca61e7840e903f05a49944803912e207a3bec80310e61df2434c87910d11f5e36f86fc8eef1ddc3eb53378b6a0f5499ac73f0eb11ffe44387fea667198c103483790d221e44004825912e20da3b9c77310491ece44687b2a663222c426532f906e4cb644b888890771dc441d483f907e214c3ee532182d24c82995c5bb26530f340bf47a1900a21243d052b98b764ae2993c7d110fe1e1a990c5bd26414c963ff888710c54c8e0b5816f01614c861ed817ea63f1bcc1e0874aa63b0d3469a531b8fa221fc447531984720a5298bc5f50e294c563ba8892a627196438a5311845a34d2987c3cb08114bee1df92faa61b0f2c985c37908114c261ba92bca60f021c0bf5305836606d41d85303847209d2980c3551bd94bfe23c859aa59f1cf496752fd809202c297dc73d0b621bcc3a552f987c24b4a3c2c88d0f094bde96e8402a5eb07241e8826ea5e702b40c752f181aa0632977c7f30f9f22343e752ed8842108c2cd52eb918622fc01052e98a76138427b52e789c2142a972c08903a609da971c2bb25c308e41e883b0a5bf1cf41aa86f308061d2496ec88b0fe54b6e1e980ef02f94b665a3809b15ad4b5e551819f15794b560bf817b07a603ea969c2b306214b461b8815ea59f16c43a552cd82d604640c652cb8c6610ea42bc79b016f22143d240b5816a003c05b47f98eee1fe23b4c76910ae17ca964c11d02bd1ef643b87bc8f77225c3dd52c7819a0082962c16b031d222e446888aa587225c3c6479590a61e52960c06504e94afe1b992bd8792102295dc3d104e14ae60b4808b0f130f5c0bf47758eea1e2295bc6070bee0f6c2de817d0eb603bc381417d82d205f295ac47709554ace34183ab0b35) (ReplayFast.packedGroup 6 0x1c0aa61c6190c7a522ca4f54c1819a0ba407d54bf807210eaa5ec5130a1a166aa5dc6370efd52e6314877ea96f00e4a4154b5806e4f5a3bfc0330efd520e1119482a7c319249f054b3844e18aca58c2e903bd52be0289358a95b188c216468388ee1a0aa55c2bb066552a632a82faa94f18ac33954a58cc60812a51c2c9038d5286230866ca64b10b4992866ca93f00941289378a93b20bc2be549b8c6a077aa4cc57f0a59525e2fa9354a92b17d40ee549387a24c0aa48c083095d523e08a80d6a91b18ac0ee548b8f3a218c33654858b1217a2403c02d0c46521416688070ede0712a44c1731569521e023864f27c15216277842ea907195c3158207040a077c97181dca90318dc0ef547f85422a62a3ec3cb081251ee1cf8274a8f318dc0ee538d81de0f4c2dd817c896b190c9c644af895e160c25a48118c9e011c14084b7102151de35386d2a8eb0a4432e9344a48f0a4492353bda77a4bcaa35c36f081119ee133867b28d5102e1f6840aa8e703348a0547185760bc2a37c2410c21518e4049462a8db19fca35c05b048551a623f87eaa7170fc420753398c3a015c013825500da4ce421644cfa73a4e2c26754678b6a1d4aa32c39702fd518e430931ea71b4e349b354618b6612aa979c02725e550e636f9438a8bf188421741eb83d64fa4224545d84fe07a2a2dc393067151663148438a8af162c2f6545584fe027aa29c6530ce551461e6817ca89f0fc40c4544d857a035a9c7c4ef271d50563299414a8972c841aa8b3aa8930b0406b51a5a34a08548d5543f8b7605ea9f5c58b0bd120064148800a7b717440c553d988f2018a7accf591eb6166a9ded325263d4e369c6931ea71f4c7c30b802b10c61ffc2174bdd8a82156c5ee536d8c82111a9b3c03f04fe190c0f4531f8c2e19b2983c65b08ad4be69f493f0a5e712149b6481190224e7296ac62f08714ade0378020a5671d8c20851b18ba24b123bdc5b702f5027e04f877b03d1204640887af03d1469e8d88213234d491e32e8204971b2f5c5c6819516f5452e33a8874813b00fc04e489782d24ef2446c16925a92216321938e90ff184ca1f48798e864aca43bc743256d1dfe20e877e90e7055c9f5485f883a4f6a19bc047066d217638f924690b706a48a548538e7a4d9a04bc4c9012d21462dd93068e9f1cf43a741c1835207020e3c1a9038d06fe0d481be838b06a40e2417582c605d2218c4150861212619e92f8830f05940c341ed835607b2224c417089107a60d581e883cf06ac0f3484787ee4bca422c73d263d1d2e39e874a8897105c225474d8e7a1d323fdc46927b11f7e3fd87de8f171fec3c547e990a61fa2419c85310a1207642988328fdf214c40e476d8fde1db23e4c7ef0f911dae424876a901f2124407481b90ee206a409c87f10251f4643f87d08fcf22343f34817911a205a3f5c8970fd51f6644b87d88f3321cc3cc482990f220a23cbc8790f2d0ae644282b88007221400145f390be17ca421c85d0be5210642d85f28afb21142be47eb908215f23f4c8470af91f9e421857c87231fac1c847cb8fce0e423b3c7e907210ae63e582b880071d9c001476b8ed6000a3b6c76d0005511e32d844ea88b16dc9d653f1808e4fc217dc41f05f50c860d783208387187c0e1539388464e4a9cec047273903fe39f80fea6cb10749b2544387de4c3a228c05108a144fe0d7913ea6bb10749ae5363883a4d8a22ac05108a91e260b4878881af05b406b46eb8e821baa121c1b3048508160d88204840706c4101447b884211ea0bcc16902f105ee0b4817a830305a40c041e1835e07820efc1af03bd076e0d781da83bb06bc0ee42018362080221bc41d086d1a0e3a186828eaf1cfc3ab47558e7e1d523a9c73f0ea50b1e0da82c689d3108c27441d9835e07620c5c16b031506460b58190831305ac0c4475b8e7e1d6a967c3c7259d10e620e8438886b107421a5347809e4d1a9b0c04f26c14cf6029933ca6b710749ad477f893e10e2229c3a5073e0cc213cc111004109ce139839704f1043e02181ab021e114c3bf53d980564f629c7c215271d510632d9354a80318bca0052e387e64b8a3d7c7ef0f5d50fe10f866ca87b11e4258543b862e0ec2a1cc6590e254fb617e93eca71f06ac140938ea86f01840595435800e02ca9a3c1b1065a4d1aa19c325070550c60d883250cc2080a9e2c5bb27894fee0d893faa797197c9e5542f909a20b6446882ca7b3105430b93d8a85b014c99f542b81a2166aa14c1ab050a07a2217c415085d07ae0d581ea8413013c0d8832d04114f860d593e0a84f4f7419a533383620c949995425809a115aa02c6170c7a19b29fdc66127f5043e0648143021d148e2919404a81b1ebc2f987ef10bd221e028940c90cf221c433487190f221c2a11c2550c3a1224a0754218f4a0aa23e0c1ab0f8121d635a87af0fde21d29f9c62927e51f9644b87e50721507e32986730bf21c52a0ec3d105f10b462fc867281cb0b4427880e4a83706c4999443b883a10eaa0cc3a505251f060f482ad0f4b1f043d2541782421c4aa0ac6730bf21c4aa09c3ed065e0e542045401883a5002a08c2ed0e050b8617382e10761503e33a8690a81b195422a540b8c061814010540986320ec219bc41706160cdc9f893e9a7d2203aa03c41f0c4a50060199400894b129424c859aa80b)) (q (ReplayFast.packedGroup 6 0x1762ad0c6350c621d6a3e6c081265515ee16c87cd0faa1f9440e857b09ed567e2a684f6ab3b06e416b559b8d1616b43a7559987b64cd2acbc5ad10a556563e887b4ab270dc41144247871a091c16b559181b213d2ac7c471091d5636270853b0a15562e2b395858b9e17b2abbc5ed2aeb17bc2e78566aaaf1ddc44154d9905e13daa35c1fb27754d2e38092a28d2f1a8434b86109baf0d449be41bb8376335262dc3ed28d52d2e44a9522968b1bccaba4abd8de22af49bd4af186da1022440c83311012b5e0e482bd05e12af64478893105e20cc27b85730bb106ee9a581bb1c7d23061ec8dd68edb01ec3b648bfa48e0cd245ec1c905e11db603880208e6f162c25846698566316a23ac7eb105e11ce23f84f2856f4b0c0c342b58a761c0492441bd8c5e10ea0ddce13157a0f5c95c8c5d1a6616dc56b88bf11862d140be95852aee03645a483b50b4e1bd40dd8b2b05660cf4a6c82d90202047c3e68b4b0fb21c2c42441bb957a31746998ad72b0a0f5c2db817d16921bd495c8b450b4e22fc4619577007a0ed406c88c1117a059408e94d9071e0adc15a95570a6a157c5a585cb09c20d5427b882b106a20b43f5877710f611d423982dd036e06ec57881f5066a08bc38486670e6d06ee10581bb037a1db42f9863b0cd2425c9e99092aaaf4b2456b5541a5ee1d2aa6cc15f076a14d42af8b4b09c21bd41aa84f705b23a0e3bb883498bb06747424b3783ea0cba55ed34b166e0cec55e9541032a0674a6c8c5d2aae2f7c1eb817f264205e473b859d1d0603640778de92b130accac3c6f72acd54162d487352a0a1d2aac2c3d71a6616dc0be80ef1639560e20192dd0e995366aa08b511a66384a62dc3e90a6a157c62d8c590b96042c38584e129b156062c884b0aaff16d43ab557d81060312abdc471091555e62db95778f1205f4017807501ce0082abac2b32acf0f04ab352eb87d2172c085870b030e0c443ed87909cdf157c2f74dd78b6a375a5e8c65d04052d360258298957b4d2c71f8bd10676065456b83e5033a2af45a68b2b07ae16dc3c4808500ea2d241b8836b02fa2bc458e80d901ce0ed437a92eb1bae2d3c3808b85111e22543e887f905ba100c10682a320de07ec5874d3387ae34ca5e8d34b17a238fc1eb8e1297a34d2c59b8bd11cde5502ab9c0a7052555c641a877705b955069a58e3eaa731e2c41a4e6f9a66384e0ca8c5e9baf1d74aa04dad8eba5552699c5b729ed2f4662e83d71a662f440ce8bde98bb54e4624819d18b934cea9c8d331bae06747018dad1891375e7098c5d1b5b0dc41b595429a6754e411c8dd71c2638ec62e95571b5a0dc41b583e525724c840bc8d331bd239dc73787011d064d9415183b50de24414901848925bd375ea9c819d1c0631241b594f700fe375c71c85bd02f24efc2a6870102ae434aaa1c07f2a8555b60b2873d0b460f043f28889108955a61868185050d550e0bc827504de03b4ab5534b96a2550c1e595691d0e55b4742934b0b624acc19d836f06ea385c6f682b30ec6103c1cf95311cf555be2e6809b030d55b6ab48e870796065c2d18c5f00fe39ec0bc80d901de37b41e086f70e96223c3e8956d08120e7c1f6826f1c2e06dc15982daaadb0cec1b782d90566385aab5c63103bd55a6ab48e85032e557c62f5569879616d43b09540aacf0b643e8888f0e95559607782f4aac7072417955618796546aaafc07f2641557637a8734aab7384c0cb8c40aab301fc0bc555798ba01fc5a6555589ba17baa99c5b12a65554e2e7855f0bd55546041954f89b20312aa6c4710985552e9f584b0aa93012c01055478de21bcc6f2554584fa0c3aaa1cb3717c155063529334aa7f224c9bbc8330bb12cde09e81990326066c5a89377166d54f6353808304e92e162d48844966f2e1459b85b71c754dde9a58e84a68701449a1534b98be01fca754cc5a696130a59bccc5170a53dc59b8ad795ae06645514cc587960f5c5c2d377198a067c0ca8b84998b2f440c98cc4aa7717449665539832e065471d550d87ee5432a9bc65f089d54d69b48702aa670acca98c3c10dee038c16c87d50fa21dd444781750e9e01943428274a69b17340858441269a061aa97c0e3230154b698d82d8aa57222c422552985f20e94138552780ca05d2a92c5a90de21d2aa91c6f1259d548608f8020aa3f20bc279551d884e14e4934551b87de103aa8cc54524fd545e1f78298aa2b16dca28551385661f92a88c3bd0b4e01aca87c0e302e9543605491b0aa170de4208550981520a62a83c657040554163b8888eaa071fbc44955018c6a076aa7fc88f29fb1dc439d54fb88f6166aa7cc8911036123aa7bc07f02fd53d61f68367257953ce01a81d8a9e307bc14954ef8d16447aa76c62b03b553ae2db881ea9d316dc0bf54e780a24d5aa72c3ed06de103214ec3f328760a72818d4e5008e011481854e5a0ca010c81b52c780924b1aa71c0cf058d51d60259474a9c3174c0c654df809a5102a6ec0310189517e278945e83d713f417e81eaa48f012c92354db879a1022166c03103b906fe16681bea97f18dca5f54d9862220fc28554d78ba64b12a6ac00503bd534e11181dea9a3013c1918206a99f00d431a82ef03bd533641c8506a99700cc21b45258a4a115aa4fc619293d53261f69308a98f090c1d8467f8cfe090aa62c6070bee) (q (ReplayFast.packedGroup 6 0x3c660b7816d083a00849af83a12b763c6413f95c4abb705bc0b6841d004226449af95d38d8a08b2a45c16d02de06c40108eed0b0e166420e84b32ba5216e10d948b10b5574e20e8eb104aa27042448ed4ab8b05b40b789af135a008234fc2531e051a5634a869f0c2156ee0d981b1052556de990802f1ab156d6092812b004156ce0fb822cab330bbc709558f883a108425555738b42563aab6c6f90df61842ab2c3f50ba604b40c6555d8b863982aadc6010bea1c0a9d8d3210b7a0f6c0be802f08724ec434e875aa9f30fd408c8188907b174c08d818a8ee713043b9883ca637174c08d818ca6030fd40948188a5d71a8c25952df810e060255dcabb032e2b525fac5570a8a2fd289ec45921193d4e23390de8f6317d42ff86ad0da504e666a87b1033204e45f04e7f8cf211ea62ec3db0ead07462d694f92b3504e60e88cd50272317471f4e758b7a56626acc5bd1ab139b607782f68fb70edc15087da9c6f0e5c1c981f12ae5385698d82dc8e0b181c3824e138c6a07826c5c5bd1b1538460f882289b570dc40fa82288537132471b429785360e7c14b485387a65712334c5a12a7e214a09cc1d119aa19a409c4d6f853e1f6e11b825c88ff1a8c255413983a204e471f42b589c21faa0ddc1ef066904e65a881bb19aa317c2db8d6f1a2637440b28e111ae237b474083b70b9604e46ac8dab01b239c473d85a70dea138429d84f7105620d43bb82d9071e1fac2388e72827316dc6b78d131d0237446f681391c223a1c379847f056a39ea23fc1bb027233546b78dd11bda3a1c37987db0b6e344c74085cb1ae20edc70881650a6a39ec38085a909c254949228889111e1fac41780c509e6020423f8e709c2337449804e0f8042182c23d445383de114c14a4de78c560782130c3552ab904e60e88cd5027209846e8c5b725b5362e0778d588273074466a81391c7e06546b78d8a9b572d4462f8d9181024c826c5c5b50eba17bc0ab8d5918bd35be26e8b509ab30f6c0be4d4d87b64c8425080fe8273074409c8e3e8f63074471f41398f620dc419d81bb02723a1c0dd8d7119aa0f946a68403054a34d26a6c7f31116549473d47b183a233540dd87b09a6302040bd4d1f81760a623d8c33b04c22d442db84dd0186031404c80810fb638fc09c8d131a3e1ec46f58e7f1ea638523d8cded1c2e0f940b282b325d61ec47364d138b9e157c2f447b18de61a2cacd92df1112223c3f287d1048d09861308669832a38fa130ce131891074666a81bb2b6e074413087b1079a0f3c1e487631a620dbc5a8833b09ba17bc2af815702aa1c0406180c501324f246898d1f0cd237946f58de71ba21bc408590408cd3157c0dc8e790cd246148ae80e31c22042c73a4d3199aa06ecadb92b304c1310604d913c8f6356dc0dd8cd504c21ec41ba92b28f63383c0dd8cd52b6e09840e88b510ec6546c26e8c5b2566103c2f7833b02ae0f7c2af80c3018a026403293c91a26347c69887b1188134c66c58d911ea636aa68fcd591a9a3d4c6b74d139a26347c6988f5385664baa3d8c23702ca0a7c6f683c303723d4c8aa825901c61ec4a898e10a63b16d4add4c41986e19a63348c409c1f56dc0dd8cd503a234d40dd8cd52b6e09840e885b702fa4acc1b787632a36055c2f784dd01da53ac26b8091001e08042f585cf02a2385c740810b2b651d9e1f7829484c3574c1308d7103a2316c3b3841106760dd4ada476798b6576c1f784051d0a0e743b3931d1656556c70a8d1f1b221f341e285a306b208dc14f8e0f1bda214c34580ef11220bc43db81b704b51d9e62d95db07de1014742839d2ada37b43b38b2b2ab603bcab2817905e201e431a81dc8ecf316c69a87db1d0e36bc1e28237053e0794aef8767239a0c1c100804f2315577e14f81e523fa4734aeec6610405576e62d840926120cecadacded1d0a55b61de8e792ada2cacaad8e151a3e1f342d181b91c1e1d2c345888f11221f443db95b4ab8301940bc556d9cf20ef4159956d05ae06e469a556d8fa2223c74395218b46211273cc6f30dea39e2130cd7103a257043af841106ea0f3ca8d8c5b0b7a4c840be933500ca03643428daf1bda385c69a829f04c107460e88d709bd351d406141d186f255b4aec95a503a20f341e48de883a30de4204839d1bda5704077956502f20bc40d781cf03a21bf43068b5100de05840ac8561022a5482ab6d56d2bb31d8ca8555d78dee0b62ab6ce852ba60de4ab683df081155b6ae883792b4a316c7438daf1c2e08dc159956cabab139c06b55d3879a5702ae8c3ef2615573e1e7876129c94cd61e79334ab9b0f241ba840cab97012c10054d9a9b2223aae4c7d105ad37a661b81971bd1571e1de81b906b20b72ae2c0ef02f1570e31881dcab83317c0cb8e84ab7f0fbc98455bd8786544437b878b112a566aaddc761266956de66a95b718be064c5f055b990fa4b3aadbccd52b6e2d442db876309ba55daadbce8503362f82adac2dd05ae03641c6817900ca097aab4c04f040109861de82b3067e06e416a959504c1076e31881da8fb71cf4743476787d205943e587670fb61ef4ab455b39ae256cc0f28daeab67462414f8daeab63079414342cb859605d2ad7d31b05ad56b6acd931502e9123e24785750bb156ae06c8178ab5307bc14a55a785660d0c16b55a58ebe1042ad1c59f0a9a) (ReplayFast.packedGroup 6 0x2c1425c82231dd211845a34003960601547658ab705063bc43258ee5082e3ac402b8023000a000c06486370875032621f869e8007008c0278ebd1d623b2c01e80051d82000c75c80c90d8a08ca064c16d02d2055c07b4003804a09440d4820b0192000c3cd8f0f037e3ba41128ed0960b3ac47658ec104a20e641d5826f01323b8405f84b916092c0e55b802300aa013c75e864b1dca02647588ecb07560e640b483a102d602f40c2937115620a7c1518173159a2b5475c826f1e46102255bc02300aa013c75e864b1dca02647588ecb07560e640b483a102d62adc0f88299160602f40c29371156230ac0b98ec11d723c8c2048ed108022b5234fced50d821b147768ee90ef21a7a7bac7791dd12c0e0118055009e3af404c816b1dc202fc25c8adf830a2b6a55bc02300aa013c75e880f813205ac05e8185159d1eb63f2884a80ab192c772843f01323b2c01183ab07423b14149805504fe3ac40b4816b017a2adc567817303263ae40a98a9a8c9702647588ecb004600141d58169074202f43d6804f1d8a0a4c13f864b156e3d3410a821302e63ba476894b31d711eb629a843f0b1e16540b58ebd0a5606142808ade8c97008c765864f1d62015c01e945d28aa1eb425c84bd101e3b847788b030892192c27e8ef90d8a3ba439594391de92c0e2318b029edb17ec2fe80209ec305a40b5895911da064c48e4d01921625240c98980859f0b3c680406d86ee08a2011c06d1dd2008c7a8c6c91df93c8e0b68169006a0ba40ab80f4815f00d4acc406d804602bc360806c8ef33b6c22e8ed480db008c05784431d9605b40b78f030c5e4d7c7588ec11dc20944012821b293e11843cf8edb0ef2537c75a806d08fa10d2057c44302da05bc79180af26be3c0e77084671da902be7918ecb02de05ac7588ef11d82094410d949f0f3e1f1478182a91d6a09ec06280ae9e473c640114f1f87560e840b7816b01724d4417d4f1d817202f278cc6cd1df93c5e02388849e1f086ca4f4f09864a1c52783c62f093a10e2782c467277930a64be8195144925760b6816f281521e62ff86ac80473b2c0118eec888705ac09c42ab8f8a0aba011cc2912ba0aac75880231dca3c1ca208edb088612247828ed50c3e00dc75c88790f3a218c3628ee904361904231866c88870aac4ae8399075609d47588c2928823b6c7728255004605bc0b58f091e0a3b5401b8eb910f21e7c3bc806d1d6a110c058406d80ae01b2784c5990b0e109422d84b31ad53c1e12a8399075609d42cc85871e0d30a61cc83ab04ea3ac412a85990b0e30a4783c4b11dc21f2624387c89ae7116476d4c2987320eac13a8eb104aa16642c38f07084a1224259816b192a05a461483990742065c0ca8d731abe17942074f0787320eac13a895d05563ac412a81691e0a3b5401b8eb902e6110c55a4c2b84362c0e3628ee890f3187c0db82550386071c1058f4d04360b4c32e8ee927a63bd2221d4411db606dc12a816902d604e40b980bd1e0e30ac13d8291088a110c7628f4d03d2215c0e147c9818a2c0a34fc489267110b6435880508590aae784820b07560e8434f82950b0e163c2cc859510f22574005800d074e0aac2128f05043608647748ed10cae18a49fd861127a61baa155ceb104aa0e641d582750d3e3bc42cc81690b0e05ac2598ed5284612244368c29192a1f2413d819505553c2634f827b12ba3bc47848eb09e171e743e14f0984aa0aa43e188670f3a508c0e18f059daa00e476049bf8f3e1f14154469f937e3b044df869f04163d3410d82050cae3ba234fceb1137e3bc434f81c30f3e21a43e28f03284605bc0b58f0501723c8a782c69f12ba00dc0b7816b01720e641d5827502d23c5c05e94889e070a0c1544f018cae08124dfc5870b3205bc0b6935f09660e641d582751d62095476a84891ae92576765895d26463bb24aec399075609d44df816f02da06bc01085fb03c23c640b483a102d625747da8922937f3c141cc83ab04ea05b41d0816f1e063c0434f89bf1e160a540d88021083a3bb47848169124605ac4ae88af09ba065c4e64f0b8d3e3bb4ae2816f02d602e40b6816f1e1606c4010841d1ee91a7e78e869f1e1d3c067818f0507320eac13a859902da0e842c3816f0966107401081b1052a3c1c78595c51e3a3c047874f1d84a209547b04f0b9e160a0c13f8f7a9e1716642c785870b2a3c741408f329e0f05bc0b580b89e073c141cc83ab04ea16640b683a10b0e05bc0b58f911e0e3e547a88f0304ae12cc20e802103620a547b695c5050a02e478f4f059e163b2a781cf5104ae05b40b789bf09123e1420e80210bfa10e2780cf051e023c0c13f82532b893c660b6816f1e313c2e7768f0b264709547584f0b87320eac13a948b02da05bc785820b1e9a3c660ee81af0bf60082785c399075609d4a458eed1e32161c2cc84b3137e3c240b68169074205bc0b58f0b035e00842fd895d1246264c0f08fb5a57e06544dd4f0b82da05bc78580212ba6264a785d5d3132126fe0b6816f137e27040104f099e16121c2418f089e173c2c2448fb49eeb05ac4e189c112ba026c79184891e013d36760820d1d893c661cc83ab04ea05bc0b6841d004217f4a4585990b0e10e42588f192bb6086c10686c51ee93c660b4816f02da1074010892102d6256c9af8f4d1e324c8c26c81971391)))) (q (q (ReplayFast.packedGroup 6 0x2f32654c3e307ca32a2abcd5b5031955ce23c9454aac707941a291cca8df0e941cb83ab28dd55261d2839705e553de0558020a9e303a401054d3831a4bc409b4c658b5a16c463254c3857a0082a59c6ed05f152b60758020a94b0a54a458298a91305f4a44817ea8df4c14a3783b0a94300c4a46549f80964feaa45c04b040d52260178090a8f305fc0be802f2769518e0e4822ca8bf0afc1d847198bf217d438c427784ee0be2a2ec8690f3d501e1e89406a8ab06349628049016550e600b8136a843017c121540b83a609caa03c27105bf0b7c1d853ed85d209ca9e5c3d7011609d29e2c7b70fb54ef62c884aa84ef0e9413b47b98fde1ee29cfc0ef07a606029cdc3d302f94e3e0e4823283ab0f440ea9373847209c235bc6b70d7218429a6c3e92699027e01f809e9c1f108470753718b3e567a123c3bd048d4d9e00393c49cfb170c73e4bf58aba2fd29afc0a701854d462649572a5d716e4975534987a2558a5eec21b29850ae62ab8bdc835b06b415c533f805a52b299cc02b28bd149632d8524a6530f14acd531d87ae53da973c62b29a54b6620f93caa01f0fc48d85007a7361c7c3938725249121460b48850908f05ac423426d8c6209b23bfc6330efd401601c94789f2b0f3c98e4c5d8b7a3172190c03906413e161f8931a9ef74d6ca00826e9edb05fcadb80909ea307bc9dd4f238b66135c2f34f1987ae55e2781c07f10a53be60f986b926313bc61cf839304e13b463af93289d83174475ec7630bd939f629b92e698570fcca784b4d82320fd41974ab7a58a04e24bec3a5072a07241384811852a0a6402c9548900f0eeca9247a98b7605fa251c6ab01fd09b6018826d03c10c5624b84a30b350c4e18a838b06251dce2e484e10ee614223bfc03708711de68039009042a403a2ebd007041a40122c7c55d0ab6152473e458782da05bc7c244b58a2e1c5a223c19303362b12221c2c90e010e8600293548553012405c40039dda0eac1d0877900063b2c77285871d6a175c77082a908863b6ca038ed508ca111c762829304fe369c25d858e888f1de477285d71dc20aa40018eed08863b6ca038ed508ca107c7b68ab71f2a00bc7608eb9100e2d3476844438bae1de47728ee108be110a154c5d71dc2161c75a87791dca000c7b68eed1dd211ac1548edb097201043209401088e518c76a42a98ef23b942eb8ee11dd211ac76585871d6a000c7b68eed02d205bc20f877f156e3b1413f84b526ce3b543d484a70f8a025412282a88eff3b947708ee908d63b2c001800500663b5425a8f228baf3bb42c383ab0742175c36082988baf3bb436585d70b0e3ad43bc8ee51d96000c7b68eed1dd23dec77882830c7a204476d841f156e1dfc0178ed51d7211a49c7481188c612f46d345d78b0e3ad43bc8ee51dda3b1401f8ec500063b2c3bf86c11daa3bc42eb86cb1dd1175e30b84691109163e35e8ef08b0f000c7768587000a163c05d8c2a8b1f161c0268edb0ef23b940258ec51d963db47768ee108be204477886bf1df9161e001816b274e1de477280031eda163c2c3816b01763b842f485d712fa3b5423281389b270de4114497d82da05a40b7816b083a00cc9af8021036226944a3897d045206540c98a2506f224223bcc7791e063ba4a548eed0ef23c0c77486cb1dc2221c75e8ecb083e0eac1d083a71d6a1af4778829909760a0c9ac93cb00a63be419c8d931d893c0e0018eed2802110c78c8f028ef33bb40b58f51000650043bc8138961f4b645874f519ea23ba2991c02d0c464de27a8cf511dd93ed6353808e9b270c2c6c94f9584463bd27c8c015273d2dbe0d1819d16dd2dd60cb8b74953b3e4454e80df15713e4607180e115252d362ca80051dda163c11293610d7a2d34296933e9f0b06bc01880208eff18bc3bf4f7b8d823bb27b6ceed1ea2082c0018ecb1dd23bd410d8ec09deb00c477a4b4d87560e84a188b4d27f53d367a68eca95bf12ec56f41e9806e07a2787cf0f1dd13c8e9a48ec49e1f3b141088ec09deb18c413681dc9d6325d40ca893e9a8f351c0ca819d1291351e4998197145126064b3891b03462602615c4a127512f4e0c98ada960b4dcc5494b0382da05bc7b64ab782da05bc0d88053004116662cc81690b0e05bc049808d006612aa04fc2850c9212ec04f485f8abe113a407c80f1992064c5e9480f833e06545c347c9800a02e23cdc197198d1a7e02580b88c972b840c98ac4896316c41e3874c866f014ca5241e982da05a407b40c984fe33fa02ac4891a8d000e011803d000a0eac1cc8ecb1d62000c75a804b00aa07a413a8eed04aa03243618efc81933b1476583ab07423bc414a82810192082c0df41e99ea201520dfc28128424f8202ac02300063ad40268edb00963b1432780491d7a3ac4765803d00263ba410a805505023bc40df8ee108c20cdc9de8ef91daa19640f4867710be3bd430a94a110c202dc40493f127da11220f4c1bf1dc23b2c758859907560e642c382751dda12c412a87c8837f008c0018eb500963b147658eb100aa0a0477886c71df9015675a804b1d8a3b2c7748215009a3b6c327803d000a07a43d487c500aa3bb42218edb08c21de47838ee0819352347a68cfe8007008c0018edb00a23af476580531d8a09fc1d0809907560a4c407405584aa0aa2001c09900aa2c0c0018ee1017e) (ReplayFast.packedGroup 6 0x18042fa86fcac1706bc0da960a9713156c2a68b88ae13153467757078cd61cea036c1c900d95c165678ad505462b2a3d4c0810f51582e30785fd2c15097611b86f10d160972b81cc8719420a7c6495701959a0a845674ecda206095c8d7430f87c20c3a71cc5570a9a38e2764cecd1d921f92b7fc29f15dd323e2d185a10b3e3a2a640cc8f19015bd62c080d6991f066c0d28ad499032a540ce8aa098ff323c64082a118fd323e15182a5191d2bb61ae834715d92bf6b7a8afd054a2ba2b7ec349153d153e2a78b48adf71b3c11656f98b86141ab7bc34f165150e6007943883a31a2c1e281d0adeb0a841518ae6ade70a7c58056f1878a5412b77c011000a03f2b76c5cb0216061ab75c60d0bf61c0ab74c06b04b95b9e13a80352ad5076e80281db279212bab72cbf92dc733ec0c98c7aadc31c046fe922cada74f24a7981789d4718d437f4dfdada63a8c6fe56d38de65b4a1a8c3511a42345c19e8d2aadbf02140768178ac9b001cb2656dd800e001405856db8dce0b1aa87c3bf2a1d5b660dc8d2aaa1f16aca87540d8b7603b4a06467f822619fab6bc3bb067a2e1496ed2dd26f95b5608f815eaaf3174cabc569981ba5a62b69c6f11be55406a8081db0ea95b46032932084b71edc12d56cf850a475ab66c3b505b15b2e0808848ad9300d4137540d810e05ea0f3c1ab281a079ab63c033276954b6a9696b4ad8b41f483f846320f15b0e27380d70752166a372c65f0dc95b064128508ad7f138421384f2aae7162cab956bd86f25692b5dc3e91c615ae62d68844ad6f0f349c556b587821d3ab59c63104654f9630093e4ad63001c00b80faad5f3564adb80fa89470f6425156ad83de0dc45a656ab839a09caaa2d5450fc95aa63198702ac1319c4b0456a78e1614ec39a56a5802e0044059431186820c42751c6f51d45544e1f395128dd31ba427382c6acff5a94b3f8ddead4b0d541a18e0aad470b0c19856a185660b5ab4fc1ef07e64c62b4ed31b0e2d0b163a082c507615a6e37b85a901c2559a578c3ed15e15a660708c6ea62b4c545c25697839608ca115c1af036208aab33c0e32ccd5a560e5808904e54c2e1f8930aad270fc4b48c3cb081d5a3e3518752ad1b0f8471855c9ab921f2a975c41d084239dc9755657872e595ab45c7172cba47f2b44c0e32d0f1bd416c56858caa1842b41c39506655a0627084f484c314ec130567f8692374ab1cc3f52c7159f61f88ed0acf70a541b883a51ea119fe1608f50851f0a3c33f567986da1042b3bc397081158c6a7c81192c622d32b3ac239260659ce1389671806259be31581deabaf038caeb566d8cae522aac3c5b101c6561aa40c039290159ae3c387d105a959a631386fe86a359a46e983511c1559a619f83451bbd599e99382d8accb00c4a4d5663806200bc178566187aa1da4206565f9c6259763858eaaacb70fbc76856598e164872affd5e72bfe0242b2bc299052a012c9d355e7801e00140484e778036003404641cf839e579a166c3d301de0b344294bdf97be15742aa8e7697bf2fbc2a88bdeab33595cacc8e0aacaf39941a38bf8a7b30f249d04749847e01dc9ec424f849e1d22441c62b0c4e0bda3efc7df110559560278296aca706cc0d88294a1fb47e48d5825721f94f069e0825e83e707cc14b5635ac6a0a5ab28c12902460082b27d64f009e0a4aa2fc74128bd593e14c82930cba081ab26c005016558b67188d4103ca372a3b4d62d18b919fe02f867e8ddf1bbc3b452df8b760f4c96f564b8dbe4c5c37e4307860e1cd2af5c4e70b3552b61e980f32bd50bd61e981690b764e344289367295a4e6a166c2f5059a0bc2b24c8892a490bd6178863505e9591e0288136966f15dc279425d878a09749e0874e8f2b0fd459b43918f2a0e42b22c3c52a49590e2dc86a30eb557a607895e8ac8304b4b0a563f809204c2b1ec5d3032158ee1f892c4ac0b581412c56398ba604b40c852bd87e24af2b1bc3e71c61142e38584e10a76042c28556358cc21c52b19c3f1261158c6b038332ac5f4184822821d20d558b61768d58ac5716f46ac82ed0eb557d6b15907e979b57d45e68d2aac0b06dcb02546b823a51aa171c3a505c609c2b15d0470422417ab14c43926b600cc13755fb87a2074cafd562787e210325e6c34d06c62f32b12c00f0401588e3af86a50da158862c5807500c5587e1099062ac3b08ac3648410ac37437c10d905ca9a35344a458188ac3311748575617a0e6422410a90deac2b0aec197561383ca417a7dacfb504dd58460c680492589583e1e880f3010a05e2b06cecf1da6087c775560b8dfa0bcab04c66f0c21581e330804b0409581606c82f0ac07194c38a4b4b8f162d2ab00c4e90b3557fe0048136abfb0fbc95f4b3782522cda0eac6a103a957ee042826eabf3001410055ddabba4cf4100804f0a5d57de095818aabeb57d41ae83471a4157d65e68345173157ce1dd874aabe3072413955ef8d0a0972af6c6a704e557ae0e782f0abd3073c17b55e781e20bc207fc6a301fd57960aa818cabc74f7429755e183fa4c6239bc57f0e6d577e3a1823d076109e608b8278a5c305b415e92e0a9ef02b4a7b55db83a603c417b55058de21554a8252df81e64b7aae2c1b705e156ee0e993aa906f4b1402c94548d2320dc348559f81d603cc010559b8dfa0bdaaccc3610692)) (q (ReplayFast.packedGroup 6 0x7aa502c321007300e41d6839b14093a8e3a0873f05d63a8a7a3c1eb044e3baa783c743075a0e8c32d94df05261aea502d4bb1e0e09d228dc7410e261c5427e82fd25f24e620f5d7a11da63d1c0d78eeb0c56146cbc881eb1dad146e7638ecf075a0e8c1d486530ca20cc477d82952f3e3bca0f5c4252d0a3b7c76387430e8218445028efb03d6580c28d871283d7193c023820b0e821c4c0f58714940b3b1c1d183a90e120c0c1988a051dbe116477197a78d9e3bfab42c7430e82107cb4257a58e86165c1d7858d0b0a3f147d9841f0dc95e8e3968ef6af43199c1184f47846219bc7a3579f86063ee61408d989e8f06bc1d483a3065e08c43158fb90e861d0430883a907460cbc7638efb14260c0c1858f46ac073b9c76b845b1dbd3ee63a096029f5b5e7c7dc84671f993eae7d58fad0e5a3fc27d5c7271f555e7e234846b1f6d5e767eb8fa18e4e3e82bcdc7271f3d2b1655d8ae1167e06545624b8d96de2e34bcd81990326314abcdcccf033e303abccd79908c2119c7d957999f8e11747db57978cbe0beabcacbe1033e317abc9c5f50e255e463a18741035e107431b86109ee309ec35d41e7850219d40f3487f90fe3dc47cf8643263d21fe20f87430b2e1d041d7858d0b0a06bc43f86e50c22196cbc887271f895e46a0287271fd95e3e7f294051f7921fe318863510fe190c3968f7e90ff21fc3968fe69f571c7c7d5578d8c2e18547e05777879e5ddabc5c4dd09ae024c3639002af13094c9bc5113a226117488650f784a643da785cf0b055d5e1e1e68178af0b063409c57838ba20fc40c647a18c461e82b32c2eb2cc95e06916821323e51e9685e90d708b642b2153c04705024f843d282a6aeff02042575423808e06fa9ccc64f273110b62448027085a508abbed07708b641e2bbdd055212a083c83647a18f4210c2bbcc3cf0ea955e61f89578aeef1d843ab57758b6e0602af9c5b10bb24cc49674747879e1d84207448190fa57ca1c3c54d0de216b439e84e10b86568c425884d105a222c279874b0e8e0e1c24087eaaee70f2c62d5771879e1d7c07f54d9867a100a34cc655089d1a0e34c8682a9ab2e1437b94d89e03012c7804203840608042fa94d48a17172c2854f1fa9be3c7a9b3c16926cd5bb61f496ec8cff0dc433f55e986ee57a2b13c3cd2c4d31962d18c648a4b0144292576f8756000c342839904e954c62d495309023594c408554387ae550a162c16d05894146828907caedb5db448d81a111d55db60cb819b11cd5d0e60981a11721450e8a18b7f03422ff290cc3e307c236628f2c41f03625d0a8e8d0bf2142119c8665143832e066c5b8512d85e652d41785129a3a244a48a18281225947468f2921923a15dae1e2874a843f087c10c9052aa530e4c1994965aa522592535ca6b147a14dc51d51a783a6469abb4c00f000a0252535c53f0a9629aaa47c0e9291d5176314945caecf2514378894eac3f587c84557658b8e2b92bb1d597160155261fc83b08eff1dfcaa45761801e001404645598cc618422a7c5590a9d5d7e845845d211909de13b8436ae9b4284ba690ccaebb433410a9068aeb741fc83b845d20f15d660778160aeaf005c0048090aeab034407b5753841a419aba7c1af2e9d56ee1e882712b7609d2551c5bd0eb5111e2ea84468a9f153c55157298846183430187150a515c66acf817cabb75ca4b8c47c185021f02a2ec03308751a3ea2e868e85c70f440e995db05c60bc2ba8c4230c1a180c38a8532ae9f06cc138574d88ba42c2ba5c5a10b3e390aba4d4bf095d15662ac854b15515d1e5ab84cd16a15d163428002a91f139ca4757438cc61a5288ac25304a24452ba0d35b086a4d9431982f6ae7f16f499080591ed95cf6313862b05e51f0632487c0ae5b5cb421b573b86e61d92b9cc70b23315cde40e87f695632c2c58b82a116852a4e2d285a10b3e318213bc03904ed111e2238a9503422ac2223c447032e2a4a676c5410a9a33b2b9acae52e67066c55742e387a20b8ab98c5a10b3e293ab97c5410a9a3a82b96c3d301e600cc0bc572ba8be1bf2b94d729042a087c8305729a0d6084c84957278b7212aab00c2bd07520afcb005051a0d2083482857258b7612aab91c2090a512e0e0d78b82916322c415088aaacc7598c04a572180fa0082b8fc5fd0c161ab2a47c2bd291d21e62fa8878ae3b04d406b57038b4616845aa496592ca065c4985529833a068c48c54f18b4616942cf8c70980700bca784b83836208a23cdcb830f36312a5c1c19d0346301a5bac3d12a512dbe5b78b7516de2e0c0d08c0296df06945b74b7583362dd2b17c62f086946e61ce839305f131fe63f9702a34f03c401d51a58046166a617c3b9076e0eec61742e5967a1bc45a042df85ca0b7a5cacb9506922e5a10bd1a7042e4694108962e842f469c10b962ea34f469c849820f2c5d469e8d391b8ae034334828821120d109de1e88033006e09da56ad70115a95c6e1d2839705f125f64be837726915c6682f907f042e41d272ac5410a9a3952b8bc60109d15c4e15e9712ae2b1bc4adc571381d2035ab88c62b28a55856024804b2c292aee55d81a3033a2ac2b79c5a30b42337a57ecafd2de55c3e2d185a11c915c361e9816929874c14a6183b0adff15342ab8b48ade72c34b7996ff1a054796141827f23c948661429218ae17) (q (ReplayFast.packedGroup 6 0xfdc9624d0d8b66563a348c6750d2121d6023828110ea4f8260cc41f083a260484e845f213d2606232845b215d221615d83d1117921fe1fb818c90c31bc4af9480da4c6179493a48098bc2177497647fd8792103a3fdd61f20ed1ebe7c880b28e5b13c42184727863a50ea377c0e101ba307a372cd151832037c5c9466d879a546a330c5d10bd51966a9d969c8c2706540cf8b7e89a3086c26845598c3e0102298d35b01064012268c4b5043a47d225ad2410432482a217cd47130107b6016842e83d716d4bbb404184a608649bc4001a97e000201ccfc9096e3f92000c04103da010476f800103d606bc25a80391dde3b5c77a86310a623acc2ac8ecf0c7a13447634531883e00040f587430e8206bc77a86310ab2184431d865b1e263e5c7be84d1842a3c1201cc4b5083e000426297a1007207ac3a183ad0e820e8c0d78fdb1f763bd43188f0d0ab218447c784851eee196c7ee82950502369225ac4b5083e1d0c3a081af1dd63bcc32d86110c6a3bdc38f872b1df6185477344b580021abc34284c50da5000602080011dd607b6a438ede800300040f68ef30d8e3bfa000c0011d9d009eb068d3480033b5c0f684b5004e184c01c81eb085a134475996651dee00043ff8863280a02dc38f851b1df5000601c81eb26723aeca5887af0a621c7c0008efb110a4ccc76344d18cce5e4225ac0411dbd009e0208edf290e3bac20f87430e8206bc013865b0c2218c43638fe8875f4f747834027804e4f7476780b7842a3b1a013c027008206bc7de86310e4e5e92013c41f00721d0c2cb83af0b1a16140d78027016e5e3ca0286310ab21b9443f8fed1d464f3a05bc039280a3e5a013c0271f261b347ce402790c202dc43187ff083e00e40f587430b2e0ebc2c68585035e12d47f28ef50c623c4c2ac86e5004e3df47f693d51e9611447ec87fb0a623e0225ad3dd075a0e8c14a84b50d9a3bba25ac03903d634320f6c0411f8e521c7e781ed00823f1ca438fcf083e1d0c2cb83af0b1a16140d786350dca3a8cbce41ed9faa1c7c3958fd70c2a3f32020c04103da3b8a020c4b500821b0c77f4041896a3b5c020848503d6134477a86bf1e29134676b804109063bba020ceeb096a00e426880411d6d13460f592471d8e5c1410a8ece808312e4020880d1052134225acef3096a3b5c0f58ef50cb212147594659896e07b4bd080391cd112d60f697a11dae1b4c25b87430e8206bc31584b514d2184225ac4b70cae00e41d683a31cd2120c24284b51ef23e4c14a82811b4d12d60f58ef50969010602084b926d912d63648f1483db5e9c32c8fbb096a00e439f94cf1fc239e439784ed0e4237947d28fe305d207b479f4659896a1cac32c44b5896a1964bd586610e5a3e8a330d7ab0cb212d433084b525f119863968fae8cb3533c77b44b5af465e9c01c8ea3096a3f847f886412f1a146c7bf865910c219b410a8f988cb3146c7bf80470c821d04404844909fa1c4c32c8feb1e2e3e6225ad7a31df65e9c25a8eea83db3eec310851b1eee011c32781ab082e1cfc27893390ffa02dc40497ad27324e7432c84fd1fba1c5c17e81ed0d621bbc75344b5896a3b1c28dc7410cc23c2225acea32f1a00e40f58eff0d8e5ebc76782151e2e146c7df85f5096a52c47a057af8b1a0e8c3fe8809273213f438b83272f095eb63a087130e2a13f419293991eed5e8ebd197ab1d4652eabd5d7a71dd5533e31a94ceaf475e9cbc8d60d2e0b00e40f58d34a96300d4a5854cf8e821cfc37e4f819fd6533c7a04d0d9f022aae1408d0c807300e4555935b2e0a5e9c685cee308b23b5a555c0391a1607ac1d6839b0b1a0e8cbd190052f22195c3288aab2a7a52e414a8837016a3b7c1d683a3052a3b8c7798ecf1d8e3adc1409602af531b3c20757a380725e9cbd0c1eb0b2e16142568ef509552aae0f585970b0a2aac80284ad0d9612ca555c3ad07361a9c13a403980723baa325cedf08ba3b5a223c4470c962aaabcfc6cd081d4e1e9c38ee28073342c9c3970508ba00e476b57059a163b7a7e0d7991f81580e25c8b10a9830614b824fc19f7611647e74f9f8602100468e47278e4e1c7c7cf8ea31f814f3e38f8fea9a17342c9e7403980723b8aa5dc71f1ded00e60f580392009342ea5d81af298215642348ec70e821d0c20f86110cb616342c28597075e1b9477d8ee703d60e8c1d484511d7e0ce41858ef31d8e0eb41d182951d9e085468554c1a97611a43d7c6350c6217d430b841505f6525c01e805100a63afc7638ee71dde3bdc75b86431e0e3bcc33a82850be6185477d45f383561b7418585f30f5e07b2a5dceeb290f06bc31596849a170a0468547a38e82197c3d145598e861d0420f855883d707ac1118eeb04423b4c3a0873f290e1cb437e8ef6a90f07ac1118eeb04423b4c31a97a2a79f52fc76b52f987360e8c7a3c5e508121c6a0f5c1eb1d8d281601a94c08c2b1d04b0144b588ba4ce20f5c61510c202dc0f58ecf1e8e082c7518ef70e3e1cac77d8ee7096a0bf419393cf1d7d12d63a084b526263b7ca438ef28c2b07ac7a3864304161d0c2cb83af0b1a161439f81af25f23b5c20e86371d463bdc30a871f0e5619b477d8ee71dfe1b949c38ee30bca5cec50252f99e8e190c97c8ef70e563b9c3a0871f1df652ec22e8edf2c07197c28b8712a977082c98f52f99d46) (ReplayFast.packedGroup 6 0x1b0436286c7085e219451a84c5033a24144b58f6d148628dc51d8387147924162fd860d0dfe175420e868f0ac23db45178feb12c625ec37988bb884e49d2432ce75120a219444dc1a312ad2196006801b012a107c20e8a1b126626ec0358a172226446a251ca9114022e1453c447f8cda1aea217c42f1446238a217c42f08fe1b1c25144b5a15a268485e442f8baa255c0d0842f09b6229445d889b11863e147ec442f9f2243fc3618fe321fe1b0c20e8f9112ae068c43284af2b1e12d44ce81a1085e229445d8e77113644fe1e5930a885f175421784b2896b107425781a11f2217ec006820b096a413c0ee81df0106229445d9633113512d686084b5041617ec00a860d043608448e793fb0dfa484287fcf912195219623e86090c0617ec20f800d083a1a9c35f86c10d7a499493d9213252243fc3209123209e0774105931f10ca1f147b882aca247185c016821b264910be2bf819700ca175430486030d762624217911f815234d24c4c3ef2b7e447c4c4897b12c64c54a87511f81524b127c8cf91098a238c4f889569f23238c4fd84c50c12180c35d80a9018527ee0cb898e93e3108420e89f0935323fc4fd49a188ba437a4c9c37929b5246e4c989a10cd226a2475cf9111d6246a45dc1a31175445e509870b14fd44360008270a1ff107c20e926524f611749484f539fc63d4c85650f18c963baa50eca1d1521401600083ad073609c2468c54d11a13fb6082912293e316ec4f848a59142065c4524feb943606744b84a2f931206745174fe3883a3f8c860845d213d3f8e20f841d24ba586493b44bf888212fa7f0c56b0d1d3f662b0868e920b5bac3aa44a394de128c97544d18ab6153448244b589a212d27eac5a30b4228bc5378a1a9f9b1764a95884c9f7f1a8c73a4a578b46168452b440d86ce10327ddc5a50b4224ea483c55b0a82241a7d7c75f18ba17ec3068d59282210427d2c07f12ce05e27d1c5fb0c1a1bf27b6c41f0ba6046cab297509a8f01fc0604d318b562a1637a92e894a716f41ed8e7501fe294a3aac3d90d4a1d52539c1b9054a46aa537c4db08ff16e423f4a538d4a3db2527d75f212528a6159954484fb09f43f2408b88421074353808a939b007c00683d71399288e210841d0b76136c4f8c0810959273603f89c781f605e24b3d3ed28f9253e3af86a5266925261b9841083030f6c0c04945a0f641dc241908088170d9c205492f8c0617ec335867321b924ae2dd8d30924f1bc4488491f86ea1042488c3bb2a81242e1e092f7170923fe37889f091f70aec1b388f187da0cba473c6090bf6003400d88e711fe242c0b988fb012a1ab488f891f034223c43458910923f2a1434589cc921725244a788c71246351c49f8901899219a247fc8e70c1217ec47f894f118e1ab4491868b22f923fe473800d003623ec4e3809503423e9487848e794a624ec0d088fe918f340447d969311ce3efc4a447519f3a107c00f800d083a03dc48f917322e21d447dd88fb0bbe16cc8ba8459118e04e2475cf9112ce067c47548c7a2ea231c47d841f22e6182430196932a1a240425b86bb22fd231e20e9171001a006c04790f1090a231a47dcd0111f6242c0cf9693145123ee0d181a12d2623ea3a8c91f003e003407b8927128a239c4958d011292069449983f12ece1d442074927803e003407b801b124e24ac51188f10de224442dc892f11fd288e0d089c70b721bc454249c7939a003400d8a53125f025403590f0925710748b886090bf6177c2da85b322ea1ab48be84830de2295a493c41d22e218242fd8905034229bc2ef85b50b6645d43568a4f090645f248fc6090bf6003400d8a23123e05cc49384f1120a271c0d08a6f0b6a16cc3568a73149e0254a774927923e05cc006841d0036443404a85b30b723e8c0d08faf1209247e30485fb083a2514473892309e2052407092351256247c49981a5129216d42d9894f0d5a24ec3459270923f180c00a841d0792546c1b98367124e247c103892f03ca4782511ca231f77239c7dd8d0112925a4c7dfc1a512653eee2da97669447288c06f8fbf11f6068c7dd890a9f7f5a4c6808fbb8b6a3ebe378891094472514482819f0326288cb49897a9f4b01ac4784fa394de037c48547518b7217ec006801b227e0f643a883d51246025449580e122be45f412b90f09f3b3bfc77e92ec93e31bcc4f84a4185f2055c17944b391fa24dc0d08a40811716ec04584b288ff108420e847e9f233e4447d819312653e460cc819511cd3a8e2da873f0842108c7514f81802a00349d48022943b2974acb89d6920328740cf89009e2300047b18fdb1fca3c445ee8f929eff173c2944ea382d63a8a7bec2b32b0d3d2e2e7852a9e831a3c5234f3f87e2535a78bd207235a095c87f4f15873e09ba789c3ef27093c3620e8f0d08b6118c9364f0d883e107492f846925053c262e88f078b6e17aa782c61f2f113aee25b867510e9179e2da85cf0bcd3a8e2e8859a9b4f0fdc98d48758c8e21d23cfc57f02f90aae3cf819f05553406bb68d009833094488b468f9832369c3678ea31d75010630e802d04a61a3c0204ea3883e10747518da588b6118c8514c19983236923d0c02d0f4127ee53986f513f53aee20f841d2e993a8e84e8e6988d242ca6d3c41f083a1e926d2c41f083a42848588459217d351e2e2893e9a6b))))) (q (q (q (ReplayFast.packedGroup 6 0x136c00f86090bf60054006801b0da21ab47d7965b095110be04684db002a003400d842f079e1d7c7d7965b271612a604a8f1c885f17ec301808d0ce611fc545886509b61314523868f0a6a246c301860d0e2617ec335892f222e53241b786ff21b61c8c8494423879210bc5204421922e06844ab408d811a2704523868f08fe2a2c3209771002a107400d84212b1e12bc2bf80650ac215ac7c280c30172255c0cb898888430234062868508fe2a2c52384210996000c320842309521d3497648cbad06316a3a6c47f15162704523868f127e065c4ba85d30ac1108634280031382291c347853508fe2a2c32097710846108425492ed0b822a442d1953f0e9910864e08a470d1e14d423f8a8b0c825dc4210841d095a167443285d9109a222c548874d8e9a12c41e28922811b27045238641001a107400d808d119612ba4e0c641148e108420e972513e2232e23f8a8b1382132c46549c193823f8a3d7c3cd18b5190623f8a8b11ce1ebc861864113831b2486547af93ae2974342801f0daa1a2c3af8a908d23095c128920c85170a2c3934641803e18242fd86d70da61d7c356442388463d02259c0011eba3d5c2768f68884716342c284b308461b3c7ce442389660e6c1d1979f084611f420f841d0f5e43c423e8001083a19047c38f5704a626f2320c001003e107c34886411f963d6c7c4863d22451a4630e80011fba3d7c7c7933f04a61a42320c6411d9e00048918ec2935f000476147af8002007c20f841d1f263f247f28f631f7a3f6c10d8647005a188c22e9324884712cc304873f0bf61ab421189c10f5e26bc39f841f083a43c44e1ca37137a1a2c52149c187360e8cbd449af935e1b3c7f449af883a3ef420f8fc9003e3f6c22e8f108f5f003400d80bb0121108e39f84230c1217ec35680010f5e26bc4e189dd097a3c6c4e08f2093bb000400f8f651f2e270612989d6935f007c1d683a305323f947988f93097a0a0c4ee47af883e26ba211c41f08461ebc4d7cfc9083e00047ad8f29003e3f2c1d683a305323e241298283135d108e25989c10846007c210858d0b0a3ccc323841d1e4e11f479d80011e361b3c7968f2108ba448a4e0ca69003e12f477947af89660e6c1d1979e8967007c20f8a4b1fa63f1c2598f2b097a29a2259c41f14963f1c20e89c10f5e342c25947af883e3f1c00f8fd30c8e10747db8001209e18242fd8585084212ac23e839b0c06183400d87af2a361b247c58fcf1f82448a525c9c108fe2a2c53484cb118612ce511839b074611fc20481390b1a0e8caf284b2938311fc54586090e7e17ec356801f083e35cc4e18a4b1382299473b82531f1212dc7cb4e77800216342c2801f083e10842118f65096e3d62532c001209e094c7c54a4b89923b8a4e1ca6514961a2c4e14d7391ce3f4223fc76308fd286e1d6910c88ff3d0400a801b08fe177c4718a1b2ac25a4c4dd4a1b88fe16d42fd801f1e82177c2d9860914353406230909c88ff11fc26e88e288ff29a42f685cf0c06183423f87131a1a445c6804d0d86de4aca680c01f083e4a5c95784b7251511fe760847f122e255c0c9898e94af107c20e8ee11ae63b52482cd0b1dbd11fe0b48f41003e18242fd8faf08fe4bb42ed89051a6627c450dc6ad0da924160b4847f25da17447a085db0b9e19b41e68603083e0054306840f07da1c4c9a291172176005400d80b9003e241491391ed229a4a4c13f9602920b005400d80b9202a12f446548ffa09e5d4c83d447f879a0e8c207401f8c12180c00f8a8b120a23fc3b1847e91ff28d400f8a8b120a16dc0b48d0125da23fc7ce801f151624142db839b02fe286c00083ad001a006c36386bf04e2343404848ff94ae23fc48b4d0191fe245c00f8a8b0ba228d452bc199131d28f62d484e101c2535247fc01f151624146e896eb148e28f462e8a91148e007c5458f41120a16dc51e88ff0bb63e7251ec905003e2a2c0b48f41083e107436190f1101123fe00f8a8b120a3744b75841f083a23fc49dd275252a11649444905920a007c54584d71a1a1a9c35f841d084216cc2568e7714361af47a98138920b241449d801f15161d8c7a084dd0bbe176c7c092ed07460e6c2074a3b841a086c8354a2f8de2447249dc01f151624143b186090c06003400d86bb2ac2025406288e2920b28d4471893b143604e400f8a8b09ba241250ec4dd018524ee471893b1437007c54586090c06543435d497194ba291c2638a68927704e475884c7127606544b849bb8172030a4d0c42710192676054963892f7295c7dd8faf1fa925ae2ec81390a6a1a3a4b1c36f288510be1ce9308803f10bc52e801f148e1334482cfe30d86432a473ca5d099229a200fc01f10cb1714534401f885e239c51a801f0d8e1b0443286c5120a213444581a3034a238c4ab89171cea3c0c50e4905898a17647868a4691cf007c1e488e688170f24205486594ae39d47dd401f90ca007c48b81a51469007e43286c7085e1044482838111ce0f3c00f48e78d8e1824301951b0d75007e20885d5003e00341c983cd2746134447349058baa007c00683ed1da2103c1e680f51a02239cab2890690cb1b0436286c710ca2414b759778926746d48e38215235124162fd860d0dfe0034208837903be0dbc4d48603002a081c20f841d255249d494491f323961174108899c90cb) (ReplayFast.packedGroup 6 0x8b2064ceeb000212ac761821b27ba3adc00083ad074608b414980c91d8d13b625580010e861d0439f862f28021ab435f91e5045a3bac1d683a3052a3b1c10a800109da165e76182511d6513b667f82811de512ae00083ad073609bca008a1a888712cc77584431dc507b60f68ef288873bfc2218ed708ce07b435f8ef283db0004761821b005a185c3a1873f0c7a5014891886308fa1ffc3ce81ed2646071412286ad0c5a1bd477b44439dae12cc22185850b2e12ac00083ad073609c431d84ed0c7e190c30a885b090635ac1298f6b0a363d3a42dcfd70a363dca30ac4672f323eb430a8fd68c7700041d6839b04e212cc7af88a51f9d13b627684671dc513b60008ec30c3a00b4129885a8887000439f8fd11ec63f6c01686230436119c276863b263e218c3ce8443038918ee31f864321ca146c7bc44ed801a3f6c00087430e8218e47f384ed0c76190c30881b11ef113b60008f630c4600b498f88630ffe1e740f686f5038912ce0068eff0e861d042c683a3096606c432b93610c2218a4367978509da342c9ee8fb289db3b8c22c93dd1dbd12ce77f88650d861b3c32a85970b0a22bc45493ff0d924f4c25584b31f1a3e2c7c98f871f32120c23284ed1cd512ce9ff83ad07460a54000839b04e23b5c77984b31dce119477144b3916e12cc129889b15563de2259c0011e9e12cc1408da8916f34146b6889b096522a600083ad07360e8c364829504e23b3c77980011d8e3b0c777828104a626b445448af875a0e8c30a82951d9e0ea41d1888706723b1c45b88af1df522de4438ebe915f3bcc1858fb8915319c4b4248a584a6120c6ba48a184a606fa432ceff1dbe1b3c36186c9000221947678ec31137083476348659dc63b1c7678ef31d763bba404c7410e7e189c37e47519cf2551c6f540d181a24bc41c9817c8e9b05ac2db944527c6063238ec00d04ea09c402c934e8ddf0f1c03595ac8dcb0e941cb82f08d1f003403997208c83003403c92b68c1b42348498461211d18263048b9706aa2e4a304c35b06c23442301c6ef0dc9161e5bf8b97032a2dc2250c00d0b0e008a20ec6df2d45006e07788bc801b0034301860d0c1205a400d8f410abe16dc6e896eb0e261074a9d85d11d46445c97689a91fe1107600d81390c1200346e896eb1e8210744718a791402288c37a8a5d12e2268200dc4a1151606744c7800d1eda29fc00d853714f1006e30488e314465cc443288e70bb22134445882d0c1212840068a79003613846c58d591402036437a93708c1318245458f410a6a00342af84a112ae29e40ca898f2a763a8c509911715220d24b8a4609913612822fdd5911ab1134605494f8883f20bc40c400d801a238a01cc0a907ee4d0200fc3f72a11006e53c8807152100562e9911e801b291c7f08f4109ba003400f80150036295c4044015802a285c47e819f126d007e3ae8f4109ba05a46998a231012006c30485fb0d5a007c20f8a39138600e47e8401b883e1074482400d89ba3d0400685b72b150036006801b0952134453788c1012913467a080150bf6183447585d10dfa1d4487544a989ba0312250c015146911fe1e38174885b0fb42544423a2625b3c914408d87de4c6200ac01511c5022e1e595d0802b022c04683cb003e180c62d801507de08e4ae894a4802b180c306808d0796022c62d8715084617ec00a800d268a10b41f88f8526164c2488b81df2dd626a4046824507f6007c20f9287255a47c48e4922b041a0a9a216c08d002a006c21680b900fe02f2216c95708fe27ec5454423811602343af8755123e5baa210c07f04dd022e471847f1516108c046801f0c06107c306841d0842022c03f881f1f462734a7a857f0e2a3f8425084d12e52445c94f9269243a4a8495291190c4210b487286cd11ce4a32268c47f0ad5128620f85350941108623f84211515108e046847f1f5e1d7c463408d811a255c23f8a8b0342108c48b44a986ce52aa046cfaf0952108c23f8fe11516023426287cd137a219451b8a4309a219a2254c42308fe3f8446144a1ae52241a211c4a90c0618342508f8508461c4c320442389423e14301860d08461c4c34744238c0600342fd84a903ba108c38e88a90ce6085a38ec4a11f0a445c301860d0e3a108c00a801b06ea1d3405988a12dd62294950965b135122962508f8508fe1582450cf8508fe29ac545474d9f0a11fc545944f02aa29ac86a468f86de046419a464187e2180c00a820706de046446544a1801a17ec25481dd08460234262847f151619042508fa30d1e26a446e85a3115e5dac4498833131e171c46885d88d1f0dd4736464188461902254c4a9084602342fd800d00361d3404888530d1d1d36254808d0bf600349c6868f83c20de420886cf046512861e68423011a003400d93210b7a362c04884a12dd61d6a320c47f114a2a2a254c4a9084611fc54583f1114912a61bc8423011a131423f8a8b257e10241e788a51f0a228446e88b711a61bcc2e185412be5128e2d1842f908a1504a9f4423811a17ec00684232a160de43678233085e56fc0f0442f88460de430185fb002a0034119823103c253249a244238bf60234262847f15160fec301860d09b621944bd8673085e3e14254875f12d6213444584a30d1e1bf421144a3937a28dcacb8a42884717ec00681dd0846128a254cf85011a)) (q (ReplayFast.packedGroup 6 0x41645259084914f17f430786ff14d2300c4d5474f88220f341e4860b0bfa183c4a386ff0e9e24a444e89211296300c48e836d114e248c35690e2914f24b44728013003a04c448c810320811d3e1e48947003a0f3400580f508220cec1d981b1035e229c116836d11da22cc4e788f5121a26f447b85b10e9e0acc44787d12bae240a47ac1b10366004c00c819311ea5c7c36586bd0b660a5476080b90186228a47ac0dd0bfa183c37f800b003245ec8b18a5714f2094453f48b38bfa183c37f800b0c16006445989f7136223d40c9895f12461ab404a89eb00d628bc4f748ed803a002c07a860b0bfa06bc00c89a7032623b44af88b31362248c356809513d601ac87c49a7835e17f430786ff137a472a476c5fd0c1e1bfc0d780dd22ba456c52b8a792e3d229e1e485fd0c0a229c33981b1035e2a2c51d95f4914f265c4d38991114e2adc4764a8b879217f430786ff003a0f3400580f5035e2a2c4cb89a711da0374379915c95170f242fe860f0dfe00741e6800b01ea06bc5559059137a037454549f381520a4a4a3c41106760f341e483b30bfa183c37f8b7f06da251c5488bdd21d5251e4f9890914ba251c5408a0b01ba16c4159952c96ff183c2fe83c90dfe2dfa548ca9112512dfe1e68b7f07922e5c6148a8b17ba300a614c91d034223b2601c1af17252f764de81a112952e5e0d789f314ba26945c9c1b920b12dfe49089c9034223ba5b8d16122ca08548bc4ab7832603742d886f312b21bbc491899e955706c40d7915522a608548ac4933836206bc4994a91834223d2545c3c913f9273e49089cf135a26d42d882b30de654b253fc09521dd29e60c981a114ba248c379898494df119c9924a6ba37647e41289108932b10444ca81b1035e085c36491bb23b208348fc4995882217f40d881b30c1e265c4d386ff0de6476c8fd92530d7e0a5492a8281132923c61ad834311da26644789417066129a60d881af1b25252e379894a94cb06cc0da83cb2e9e5d141d84a5d93e61bcc5404a5791b21bcc4594a01836206bc1158a0092cb25946148946949708348374a43948623d2523ca47034a06844984a47928e067c5124a4381c623920a5ca430296053480e4a43a12205248124a399472409409f903a9473052c0a39018946f0f2c00581b3035e00647da974e928303744a04a358ba2004c00c93db031a0fdc0594a2387ae024250dc5b32a9523c60d881b511e1285e1f2898a9427037c07089289403085c4cb49fba042407c22c902293e327c41a0833d11f127c647a834713cd27760b4873f07b64c124ebc9c313f92736302801326aa14ba4e1c6f3151927064d886f3139d26f647a86f3121926b64d888ef01ba24824d4c5c70b9a3a6a197c393065d0c4615983109343072c114498f8caa5092430c54d10c1262656d84c915b125ee6d2909c92eb0a64b2986b692e300041d68a1b04de1a5635f869492d7003c002808e92af0fc43a3493f82160d0c38583e925a5239e007800511cd24de2209518925f12342bb84f492471744452491b87ee46c2341c2410d05245e1fb80a90311241e1fb88ca920b154421385a709f523f6150937c91d7169c213849091cf174413c80a50315238e5c293312b45237631387d691a30f342db94e911a205f2469c6f509ed2346bc188c7201d211e2e88846919717448d8800d03191e46417879084cb099413583b0860b0c1418091d4860746341819188918f0164017800c91874b1445ec39302fd22de2da85d107b605f4a7495b72362063402c800c915f01349ab48a989c2170c28448a58b6613642f648658226047434748638cf2017423d400d801a4b1a42dc00d2af12046006971890130034a6147ff801a5c323d1c00d18051db6006959e8e630034b284279801a09e217ac00d05e91ade00694f68d2f0034a374695801a2042325c00d1e3118fe00686968c7b003435b4617801a56d2308c00d0d29146e006956c896700343b643a9801a4e92153c00d0c210086006802083db089cb8840c9806a520a013ceff019207b415384b3004e4be41d444ab82a651ca1d4d38708a24e1c1d183a9065e1e8c28d84ab0c2e3f5c2338fc48c2f185c2338fa08c2f12acbcd451ba70e0e8c1d4832f0f463eaa276d5650acd12ce77f80c903da0a9c9ee839b0746009c7a39386804f07b433380c9000208cc01343af89c20b3e2d494d4854f07b40648ed30e623b9a0f6ceeb01923bfc0008743075a1d041cd873f03da59a43648271059e0a9c76742cf801a2e0cb0442a7854e00047698ec30c2e0b3c77b42a780023b4c10c8ec283db00041cd83a910120bca064c0c909663baa064c2a71dfe12cc0648ecf03da0ebc1d683a3052a02dc000839b1d8e08b477982810d9a09c430b8cfe854f3bfc06484ed1d9e07b405b8edf0d8e146c2f286cd0e360fec7638ef30c2e0a9a28dc4631dcd13b676781ed016e12cc27641ed9d9e146c9ee8efb0c7a0004761858d07465e1455b832328ea3bcc5ee8eb30c7e07b4a008ed68c7f00041d6839b04e2185c6b8463d8c9612aca5d463b8002086c761459780023d52276c001262112ae3a0873f0c661bf2064c0c91d9d110e10d820d1eed032622184ab096603242768eeb270e35c2276c0010c2e50042cb40c9888612cc77f84ed0192185e0008ec304a63bba064c4ed0192537c3694615a7ba) (q (ReplayFast.packedGroup 6 0x3c41714277ac5e09da408c3d310211f1e1d396008d2f1894b594443878e575a16fc00105bd073e1bb81ce87ff0eb434b43fd87da3b4213ec2c30dd503de4e9879901ee274c1fe83cb07ae06d413e88b9113a03d40d188d487fb0ff40d981af04de01fc46f43fdae9e1a9c0d981af04de002c00c808f045606d413ec7ed08862592115c00b003a278ca8d83ef12e2240a0dac92513b6068c07a89de81ef06bc0d989d311be108448c81b50bfa06c430780f711ca1e643e3895307fa0ffc1518163034608ac5408b830e7a0ddc1b889fd0dfe297450592fb23e60acc13e88888f8f24744e9479987b2243221ec0832bd903de0d781b313a6237c2108919036a18142fe800b0026183c46080f509ba28ac2f780f711d2157c37e8457143e285421d86f1127503de4e9891911be13740d781b30842230407a85d50c0a17f400581830ba217b421e80f70416265a07bc9d3036a287c0d781b311be108449889190016007415787c30f8e1e743cc81a7027a037c07b915f264645c248cc91911bd24760da8a30923306bc0d98421036a24741ec8918923b06bc0d98421036a243448cc765088703d4518422b933624740d189a4836b06c40d981af07965d3c34280030d4e237c21089290ec61b240da83f112b62614221822d1346267c26489a4836b06c40d981b5035e009c1d884050456085c48c4929835e06cc46f84212d2626641058928933324a430285fd132f19cc49949858362256c20786bf0d9a3f4c1408f7285070a0c8a7827f23dd25de1bb960a88430f5c210496d8b7a1d6c2fe860f2c561c0a499c1b1126625b48eb8211244525b6106821b23d523e60d18a8691cb239452388f891d328c4474895292bf4124106906092b7299418149299316254c4d581932a16244a490c33d05665b32486c6a52e9d240e1f78a6491ef06d41f083e314165ab44ef48f385da0dfa477c3e313c5226627494fa8e9f0fcc19c43dd8d820a5a1dcc15507050c16ba786c9125103d61dc889901ea17f4005801d0c1e06bc07b959a85e70fd4b2040f585e622641dc895307f617f4005801d0c1e1bfc07a83dd11de0c144eb874f1e863d1498283f511d10bce1dc892112a60fec17988f3060a559447448f391320f44b0542f3951a22641dc895305e623be2fe800b003a183c37f80f513ae266244cc33b077224844a983fb0bfa002c00e860f033e23a4ab2890d11ee22642d883e1002a23cc1bf80f70dfa240c4cb86f111de0a8448848a3836206bcae943b99242157c302860f077254ec08d871513990ee64a9819512420ee430585fd0c1e261445185b109ba344c2d989770dfa548c37888930eea256c35693f9036a06bca87817512be0364a0e495b92da002c00c89a712b60254345806b2239269e0d981af257609cc4af80652a1d23a60cf819511d126663a7916e932f06d40d7941c9147065445142f38b620ee40d981b5035e0f4417982f10dda03643a588930eea549c137492192a624840cf8195122654ec4c5492192420d245074921951a29ec507870b132229d2330c5d1001606cc00e80190cc24eb449086c7132b25d4a2a49918b521bc429d8480924313749d648ef91de067c49048e5948e23940d1890892970accb4d45498a921c2c39a494193920a844ef492d8d9208b23f6c1b103660fdc4f947cb914e48923a7c74f1486240a3a7ca13128227ba0c0c5bd03010c164f889e514060d4c47b43038fda1f2c3a783ef07da0fc41c9860500260074307871513a6262c4f1892d060604c41ba84110ebe582a181c1b106060dcc1ba89ab060a244a496c29f13560dcc5c1430583ca040c8c44303925a0c14181918a860b0c2c18291cc925b47f4182918c8fdb1d3c1f68a0e8f971d3c1f783ed0bfa183c0d7892d12961d143e586ff0fda26d44f289d91332256614f81b923651fb63e5874f07de27f44e989e312b226aa3e5c74f07da283c4c8816512961cf4496874f07de0f7c4fe89d313c60f04159823706861fb43e588df112a1f44534932905b2244c52c80dd0f9a254a4c8c74f07e2262a4a5c74f07e2262c3a783ef07da27f454689d3141e278c4a5895914d226aa4acc1b1035e0a7c0f281b92345252e489801d03265abc4a946af83720a7c8da42838d5e108c14182812255251e11b937e925b27f437a8a748e9f009c3a74929836206bc2218f8f1eaa08447b74443836206bc05b84431ebd1d3e3a789dd0016006400981b3036a0f3c1d880232ee2025248cc91d12b2065c4d248f5a20a05cc8b248ed841623b2453c8a704ae09548d948a7a1f6094c882474f8e9e229c48c8411079a0f2447a89290bfa06c430781af0dfe22cc4c8922d04a6472a494c1af125123d62fe800b003a183c0d78a6927461bfc47a892993824224129905c91eb06bc91691cb11ea460248cc8a7081d23d612989ac914f06cc0da88a70762229c20481af03623d340b4816b0bfa183c47a8f6112b224744c88375032e1bfc3b18b9691eb229c204816902d6002c009801d14d20db49d1813126de244a453c407114e06bc0d888f1842e2e0c476c6050bfa19ca453c407170626aa3a7c003260a0f243a78407170626545c188a711da18140d8860f036a23c2453c1b1035e229c10b48ed836206bc5008997114f1b24bbd474f87921d3c4fe89c30bfa183c37f8a69036206bc45389911167) (ReplayFast.packedGroup 6 0x13e627c856f09f51e5613182de86d30aec1b494ad0f2a0082432c239072a0b0413893030062008242dc41908361f9a408c3d700fe4c0a3ffc349069e0d0c5dc47ed8c7a51940314691a22a1a423e5c0e70c791e8e2e887998bfa0632229c3f306da114a068c16901a2166a3b6c3db2e7d13fe28184ff231d1d361eb817e8e630cfcac4471d81520a5a371d18f232613fc8c846b78d6e1b8c5bb80e317b51b8e06e80e118b11ade61b8bbb01be3792005c00b118d1a3e00588e68cc3002c432464b8016241a321c00b1195190600588d08c7f002c38e463d8016190230bc00b0d1d0036005800c8c23002c42d460f80162042305c00b0f451816005876c8bfb002c3984279801609e217ac00b05e916e600586b68b2f002c31f451b801618f2259c00b0c2d0c260058610860b002c28d4303801612ca153c00b0c9506c600582a68043002c01041af80864fda07bc6e30ead004e59c8abf032a2b62005c1b1001606bc478800b041618142fe8673001606bc0d8801301ee57d2009ca310026002c18183cb060a004c202895a85a705e40bd8393036b15fc0c640f780160a9407b41b38b725a3a07ac21304324112009c00b11da24ca005c9ab01ea0c2446f8013001500762d185570b8a132c7e6400b8016175416989ab01ea06d43b2908880170c244d580f5036a007400588d5036606bc21087ed0b2d002e18489ab01ea002c009c1b50fda03dc51882a113c5002e18489ab01ea002c2db8169137a135c51a89bf00263c240a98027003314542b34013836206bcb7d400b935603d418485b7288a002c330839302fa055c5c1400b935603d40da830901ee09140d8800b0366004c0d780190c1e5594013822906fe1ffc1fb860a8c1f03d418485672889182e4588a30803b0b4c4d580f50f3216dc305801d170603d40be85fd0c1e5044169908511b21bc4466401d8c1626ac18485d1001606cc00e80190726190c45189948c8717f4169860f135603d418483d30dfe0f5c30585d10b6e06c40d785ed0c861d340bb822d0d9222ac52b87ca8e9b17f430783d30dfe275c8b2464381ea16dc18485d10bda17f4169860f07a61bfc1c9860b0362002c0d9801d035e006406c877b137e11f43a68863093251544eb89752366474c907922524061b0c014861f2442190c537474d8b6e17441cd839302d20074307859b0e9a13a2305c9ab01ea0c242e885b70c1618142fe81b1001606bc3f684dd288a17b44728393031a1aec11680c50d92221c04084391171239600580f50f5217f421c830913560b4c2db81b3035e108430586ad0ba213742f686050362004c11686c326aa22e64a2908320f241ec25b8a488cc317440d881af0cc257941144799836a17f4307879912ee1d9437f8a5d24591e660da856b121228fc2ae8765243d0b4e4d580f5036206bc1ed82d312da08a2169c9ab01ea0c244ee83f5036206bc169822c8b2f250451242d385a635640da81b1035e1b2462e88f304510c264d580f50612165c2fe82d30c1e25dc37f89d721d50c264d58b83135603d40da86050bfa06c400580130c1e06bc2cb82d306ee1d9437f85b713ae0c240be815702a208b436186cf0d9204e421d8d1321a6115c4c0903124e649bc8de91df1142480a184c1b50b2e0ddc16983d707260cec0d881af061208b43618a312ca6278c4fe8a7513a62a34150890a8b2f06d451889130332262a169c5fd0362183c0d78d8b0e06266c4968c5c845716dc68941b58bfa0c0c3cc860f036a0dcc37f81b3035e108412280f70456295c916422b8bfa183c37f81b3035e0c0c21084051386295c7cc41b586060f2cba781b1035e587207ac0f5036a1e642cb41b581ea06d445c8a37060506d607a89ab036206bc0da822b126228ac47488ef04520ddc501833b13ce0accac38a1e845726ac18183cb045609ec0d781b304e206d40d88013003208b436589ba836b26ac0d881af036a0c0c1f8895b2d2624b480241b5946203d616989ab07f6237c47b895301ea068c4b288e515021fb45c183770b6206d452e833b12220a8407b48f791ee254a477c9ab036206bc47748f7832a262c46f89db11f10b4e1698303061123beac988e88b2f0c0c51843099462285c47787ed11bd0b4e4d588f714621e6412283df0c0a17f40d8800b003a183c4ad92bf079610241b693a30dfe03dc38a8f3d1f32165c7b78f9b05a60c244f248f78f320fec4a980f512ca23940d188f693bf0cec5a649db8ba227662da84dd2785273e82a90d9042241b24e6c1b905b927261e987a8938705a41eb93049383168ca9f8b84937f16dc005801902fa288c3bd49bd8016004c00e801909ae383a4dad3930b3525de1e9897693630d5448841cd839a4dca33bc5b90eb50cae36b86770db10ca6195832907611e7e3cf818c935b00dca2c49a79e0a094c4df49a58b56038c27b49a3800a4d5a4cfc5a30de621f4422499b87b62a8a4ccc6270c4a1d4a45ec18b031215fc45e499785d6526a4c2c009000a04da4b8c2730c27520425745878b0e25c45fe8613190d25c60c9819918391a46348910092773c0caa148a98a6e22a2132c00104c91bbe2d786ee81930004064492981c634c2396c02b0e5924962339618923b0004a5b48b793ba22da48cc15114090ffe1cf83fe921b013478f48638936218a481d61129a52276a1c95fe85c7)))) (q (q (ReplayFast.packedGroup 6 0xf5c3c888390a120404169893d12c11e4620a841b105a222c27986f713da565c4d9442d80ca01fc52d89d5082a106446f438984f223a216dc89f1272105420d841702ca172c21688e512b625343c8881512d2295416d978700ca0e242848839102e025c531438982161ebc50642db882a106c20c80d901de13d447689f9106220d41c4838f10361ddc48786f50ade122c12b82da92d323944ad841508364c846ac93b101b21f2c27a8969105520564a68939113e23944ad842d082a10645388a4d264235649d880650f9625a440a84910d0a1d7c73a49698b96059420d8417083220943f588ab0a111e46216879114e2557c4e2479191ca256c21685cb02ca105420d84170f224c846ac93b101b21f2c27a88ed11565b044154791882a106c4e8807f0f5e02f4bc38a0d01320364b76879109e9253649c889f11ca25344adc59f0b4229324a6c89f12722394216894d1056256c20a841b1ab2036427a819d14412536472842d0b96059420d8417083220943f5850912d225340ce8a1892d34c844ad494d929a35644ad494d80ca03643e588ab2762243c2b78a70921f132453148ab882a105c45548e5885a172c0b28539082a106c20b8419150629b452893211ab24ec42d387cb01b213d441588250fd61424455cfb1030a0134792442d8b96059429c84150836106439e88ab25b6214c781859d00ca1fac42d88e5102a22243848101021610b44a6819d1396243c528494d882a10644dc890f143110b62168a072b2e26da455c7450e7a172c0b2841b083215f4647894d0fd62394415810b11561ebc504457d8a7229b42be89f49273227c29c85bb11c21f3404092db264224aca0680e711e225a44bf8a83127229b44fa81650af925a606c896912e62a3a478c17f072625dc0c488c3022e23c413c4977814a25da4c0d4f9126a25de050802092e7106c4bc82cf12c125a62e1894d12b70674516494d82ca0674510857d13d1250e1fb85b9031124f62d48906927314e42e48a608afb1cf420a841b083216a437b857c91db105420d84190b3e23b244fc89f122924d60529300913f227c53b490f8d161242484c0a5018523c62c587ec91d30fc40da945091b320b4ac848d5899225ca44fc5391512105420d84170b8606942cf895511c228cc3e68a5b14ce13242ec884b109a20944168509027e13d2189c1e506251dce544853991e214e447488d914ee25542db94eb28a20f3403280d90ade296c3d488e08adf105420d8419131514e644f85390b961dcc2b788d5020a245246ac8d90a721dcc2e5856f021628441f6810114ee16ac0b1895b06de5394ae78395151e2354199456f94ee16ac0b188d9082a106c20b850911ca20e439e882d151e15bc27947738a7629da29cca770a7225a429d87728a7329dc29c898d0ee723a446c8a77082e10648079783013204043b98a6691d323643b18a45098a17bc29a88d914ee23a42f685c10ba2299c4c684c702ca296cbb888b1151d23a62d98a67098e296a46ac73d0e12216e20d841710b5227e53e8a7711b2242446a89392d26227c49e855f0a6a23a448780df151e275437886ee91ab29dc44f89090abe14d4474890f128623544c3490f91aa243a474c935127a173c2da88e9098a17b24a1c193113d24f647085cf1272229452d493994ee24d644f890911b21d8429a88d5151d227e46c85cf1272227c26288d90b9e24d42db8ebc926b227c49a84c71279227e4848535082a10644bb89811286227c47485a7129a20c440d848d09ba4fe24c0c8d9121214d420a841b083216dca75945100ca03644c088cf1317169c20fc48d083e13d24c0c8d90ec616dc2e784dd0bd925de46c85cf127324e42db8977118a137475e497791b216dc2e78976927323642e78939113e1d8c452494d91562532474c5a711b2242429a8415083610647ca81eb0d0a1bb447449778ec625b626b85ec9157105420d88aa821f0c2c087495b8ec62362484c8d90ec624224a9c5cf1289236651988d9148a25540ca88e1131a276c4a98a8e91cb106c20b88e491b3291446c895392a629da46cc95b11b1259637a84f892b7256c3ae8a8e92b73efc54748d991b2296a4a9c551117125162d984d70bd1250601993d6926716cc26b93ac9263009c2cd492da6ca532cbba4909921217ba489d7970a55242626e88e091b3236453b48f787ae1e2403a817d010a192a477c5b511ed236647888d90eba23c447748d991b211f420a841724d64a0421b8435000a525a483c41508362e1447cc6f7270523c64788a7691ef1d742f548f18aa2291246cc4150836106429a88f712aa29dc2d388f1131a066448a8dd113fe22e437a8a8f09e61d7473a932110621a1403288d891e323dc4aa88f108fa174453b8a7d0a6a105445c8567151e37449668d59276227fc508871702ae0d54385923291ef238429a8a7711722a3c4ed81951319216e42d94cc91e323842e7853514ee2764477c8b9151d1d4e21a962f0c661d4a476d49d09e923a6245841f09e5239e4d1843691cb216c41c850891bf565c345889111b3206c24848d58b62105420d95230de24e0a468c7632d2123362e885b70bd9228e2d4853b1145232e342899a918f1facb2448b9882a106c37885a92706201a458c5a9114522ae37885a909e5228e20a841b08321cf4378857daa3e15f22b7c6ed03d5) (q (ReplayFast.packedGroup 6 0x2a6a224c6972e6a268c4388449134622ac5b2869715ca171c95c974716da238c593444981de0dd4a47885300ea008408f81588857171426495a2812f171c0b2809b099211c4ad1884b109a200c3f588170986130427180970d661ac4215842710b2202c22449b78b8a13244e049a38d2e2d0c4a5c19d15c920de2648b3a8d2f174c4d183d70d2e0fdc11c92c5031a02ac25980852d9205e234bc9a30d2e174c1f8818d024a3cfc7c288371296243a41bc3f12c2202cc41b8007136703ecbc3494b8ba60fc40c681252c2205acb0783a9106e207cbc3858505c11a5e34b88bb968621de0d28aae8d530acc19e956686830d044a54697a6360e744d18939107a046c95c83d72aca174c2ea86970d520df42b68d8b25b603bc42987650b0201d401084df009a14ccb2582f91dea07b436c46a98236268c4d9883d2aca1a5cae589a30baa4c6c1cf811b0ba61aa443b87648d531aa438088ba936703bc0ac48bba72249648d091f3245a5e047cf46979346175495c931b073e0e7449c95650ba62d5c5b2869706ee2c9c43b86f50eca1c045a8843711751a5e00d88770eca1c0434b8b3316522c64379835524b121de95c83d702d61a942de9321133621dc13880750c6a11eca9a46a982d616f49908e7518ba218c354953480370f5c00d46978d2e1c049c8922d24b210041a18b1a8d2f05ac2de93211cea317443186972a69268e4d189b1968626ae0d18ac893473e144cacac9131b0684557498b8022001407d40cf802e033ca6349879c2609b44cd497f80ee1d74529474f83fa1d3a4bcc15327b525d66a685ee92e7154437a873a916f0fdc45b483190620a4a4b7c54d1af525a6042802091471554451469b8d521a6c0d8494387e656a23cfc3f704720f5c49c879f128616e413c962125891e7e08880e70f3d25864b593a692b70e4c41b4955884e12324a6c9430b12039ca24493d9bf61bdc75048df87c6237a49cc3d72dbd17ce2f9940e871301d41c449158b764caca06945100ee039c13c8942921f0fc4a6d487181da0214bc348418d6a21c442048f78e824512434c5b711ed17ce434884085b70b6c2f941e785b6079a420c2db1081210e16d884290b30b6c42c476b85b61daa483c227294d24061f783cb04725024a2148f18792546a476c3f702d61a9c1e8823903aa524ca2f90050112146c970897491cb532c9b2877a91c30f4c45c48df87c2365246dc3e31b8d23662e28be891af0dcc9c748d58b8a3a62469c6f31361233e15d963091930e54b1848c5ab960804027944e917b0fdc48d818d022216e245cc5b729d205f401788b587ea1e8c02c91b09163540c9a848658b2e2192456c3ed06da536a455c5bd129d22a63b4841091470384469485b8b66135c760483181a620c241ccd5901ce4c84adb894300ee09e2418c04f026d1dce3b1866c883718cc21a42db85b61dcc0d18a3310620b6c3b981a10b4a058c1f88839122a4c6c53e841b0a82228c38b8a110e16216c3af8ff291471dcc16d81a1122a20e444fc3cf0ebe539241cc83107e20b6c3b981a102c62a3c48a931b14fa106c4518a7690630b6c3b981971319106e20d87728a73136cabe42db8a720b6c544441787e2174c20b8f3e8323174c259819090334bbc49042db90320b6a410c077010e008240cc54d14ed106e2e1841a8f7324ac04085bb281a039c47845fb81de523c429863d0ae3047c0ad42d385a620f407680e712ed10661eb955885a7046c98d883d05a60e741c980a502fa5bd431e44158ba625dc0c587b911850b6e29c8a8905b6167c53b42db85b625542b88a8f0bf6255420a8418902b174c79f83f12642356420bc00b0319105620a89150336263420b88e0882b356406c9321082a3e144c68a7702ca171c47688e10f9a20543e544198bf62554519819d034a23846c8881912de25e446a841890334c8403795b71ab2174c2598915031602943e54815a762047c4558f488f7301bc25945fb85b629f22b8c57114f915f62e289008ae31dcc2b8898d0b46238420b8a33117229da20bc7cd082e296a2b8c1650b8e22c453b441b8b8a297a20bc5391512105420d85d307e23cfc0c6961114ce026453b81250c7a132420b978711b220822b7d59705424b722b6c4e7024a03aca2644198b42105420c856d2da212322b6c4150836206441785fa882f105c20c85098b8a130216dc9550ee6227c49c82db0a1223142b88d5901b2233cb68856e8a13236c284856d0afa170c4628571082a10642ec8669109a22b440b83d72b8212322bec53911ad15c626488c88adb236c0778509119e241c45a45098a72168c2d68a50885b044c08e863c85b7227c49c82db085a14243b98a771ab2036420a841b09ea20c440d932100ca1054533809714b5142629c895b14da169c528442d8a7210b42ce856d0ae2323c96d857d150510b6547850901b2105420d8a7709ea20ac412842d01de14e43dc893d13e91ee607780e701da036420b88a9020225cc3c8c9771179142629c841b082e1e445368a7112f229342e1842d02f20b4c1eb8101138a142499795968f2314e43c88a8314a225fc40a807900de1ee41c48a26902b14e420a841b10a605e44fa83d70dee272c279938126511ee629c84150832019403c806f00fe09e44e589170d16278424887b90fb51e4654785c30836105c216885302f2) (ReplayFast.packedGroup 6 0x5e1c0cd8b3312ce1a1455e84c919d52af65c480d90b4233f455e8cf09667066c5c48ceb14af16842e284c90bb221344458b328ccb112403f97872aca53d4456898b16ee08ec78e452183360684224812b079617545c185bf18260eb60b583f10ba658440c68f3f081204944bb830315060e0452b81d304de09cc1d68a950d7e1b242cd84e50a3e14843328596971f066c0d08c129707066c0d0956518252dfe4c580fb002e3c725bbc3cd00fe1084b73978696df0e7c7684b638ab62e3a5aacb6d2b2e2c2a5a9ccfd2b2e327a599ccfd108a32f2541c1cb137f26fc062469b86660cd41d282c1058607dc0fa85971505075e181869b04ea09cc11e83a903ae06c256bcbe1084e2fca104c2090a51294e564806b161528de01b8a5293d30ea451b42db800a27a2072c16d2d8500ae01580e48087010c16d45d78bae402253cca792bb929a62648a68930f00c44c34a3d87a22b5a00dc37700351e8e1fa87a28a7b14f451e4a33876a28ca396c23918551886310872c94c70dcc380464da88608e41f7976f0796298a16dc64d05b5079e32481e696474014a034549869e1522301c13d0c052c6610a81be959f0f64352875a956f0f8c1f28caa955701ec062412b95563a24555812b099639c2555c12b099a13247394aa3a7ca1c0a54ec4c917d90a6e14d8e41099638d214dc4cd05350a2614484bb050d2a6e2e28cea952b08ec11e847a951f16842cf8be291fb12cc0c6471b979e2f1c5f98bad0dee0acc1eb807f2b56559a20ac3b711f904ae095819d034a2e4409581a5151e1754ab28415152a26ec3ff837f0eca1c6c38092590de61bc45e04a9588922a6c54f8a99154a2ab4548c3490add1c6e38085d5178a2fc437a854d0ad6492220ac5d5155e1c6c20a4a8f82562a360d28a8b83462df22b7c3bb0add2a2640393310855271670689c51ccd2a1e18192f49377174c2b689bb00f201bc4bb84b3031526ee2e9856d150e1e44259897713752a0e1818274825704acab28a2d97b227fe0cd8cd2938b396c1a08de2825704ac5ec819b03422d0c66985d50e36315a095cbd916862a0c725970f033606840958b6f197e3344664834f0ab617142ec8669109a324c416888b07ae01fc4ff81791996036437884f926f6122434295f10706442a095d70f1ca628b462b8e670b8a1764334884d1ad2222c98e807f138a160c2b6960f0f2225dc0954a8787a603cc0bc4a8397b22d0c0cd81a119a6315c20ac5d30e7e39d42de93212b6e218c06884148e37174c0b487650e3616f49908d592b6e105407580d109ce2a0643189f4906f20dc59c49bba58a0e7c4dd88c28303078401a8031030129fe6178a331a95219611c8864941b2c5c572809b16bd084e506821294af572c52b4a7da00e4a6253dc6f116c929e619b9431064614ba52bd6392c4a295a53bd33d2e4529d61e58af094e3262c9a24a6f8e1e5a8a31dd35b1ef609c2110cef9047208840f88f3526e625a41628596884718ec76742838506108a536c3cb0d4a588c113827094ab29542974a698b8a5532327c6710361112e327844a94cf0de4118486583f6219425083b08be308e41e585f11e261afc110827093d300240e589e890cb0b0c0fe886494cb1bd46774a6385be09ba530c57f27cd297e1d280d70751297627283148eff4d6c3bf4a5b87e23e14ab28381081129662fc931694af58e4afc819094ab139438a4a53a5aa52d43ad427d89ca09f2104c2090a5509f6387827c94a31b0c118463f875218fa526c5a51497167c6394a35ace609d2109d08f042641ea374c3b10dd25b6c29645958b2a28d2524c16d2659291e2d185a117c90cae36b832b0d7518ee31d8eea948b3fec10a8ff68427084c8334a43a0f6419c10a90c0947f16044ee93430a5118c613a863104dd1ba62c986e9076128de010896900c528d627286e92bbe06c2519c3c1077e3152518d5af2d6928be234909e945b156c5ec4a2b9c1238142138e02944f0f449724a258b024ef2511c2a3162d09de21a863304ed28861f18dba8983171423884c90981287e2658b5094330e7c98d4a178de637d24b8d4bf04e5244e08d85d312264f32044c0892d2a25c250ac16d2bd5284e01b815a942337b462f80e31cf5283e54e8ac3155203745914a0d8d9e576a505cb5d09922d52504d6fd1541281e1b096f6940b09d413980350751280e1eb817c93eb53144cd467d8cfa27c6030847a8fff27d43ff89f0940315346cf49ff995e211466849fd8e0227bc95149f58ffe27d24fcc12f024e00824fbc1c9257527d61b08355176d27c65e4835b1b9d27be9df8de10de237724f6c34f1a3927ae2ad8a9493d30b1c300820693cf2d4c2648b5893cb0f5c0b483b12bbe08e435d49e3967a2d045c28b1a93c317145af49dd8b0252624ebcb4316da201c5b249d585760ce24e9c5a30b3e2d8a4e8c6f109ed272e8608925213d04ae09584b30752018a4dec0751379270e4e18bcf067a2f1a4e2cde32a42399a4e1c34706a637524dfc6cd04e526f604284b29377160c03149b9931650d407d46eb89ca1baa273c01709ce53ea405c23925ea268cafd880a93470ddc0e48e108d67047c359496980ea25a2471c54d0ab62fca405c07500411a5e2e983f7258a063409285b888931a5c0cb844915911a5e34b8ae48fd713343ac46b3822a0082358cacf0336))) (q (ReplayFast.packedGroup 6 0x96ca7a84091aea387c19d884493d704ac0838e8f0a7a3a32206c3c90819271608381a118cd246670384411c0511d64448475111d096e1eb807f04b5232e37688cb26a11fa61b3947088e711cc3f447ef89920e1a38dc23f1775156e1db83b51aa9096eb0787ef02f1041e0d2825b1686096c2ad8b0b02561c6c5b385430b86066c0838b6d2e8e19a22adc12b0e362d9c4558b6d16ca5d1c1c343198e16348a083d3210b7a0f34a44805b2eae579c3b6873f02562d9c0b485d50ebe159408383f1289e589c1d883192871041e3af854302660ff48cd810715a515261f8807f263a5e1c2bf94db2c2244e40c64521815226fa12dc12b04b61484730855b1ca6150caae85a109921764426884f102e1dc44f58e0d12324c8403293510d0a266c37685489233399c2be8d6907ae01fc0bc8919138927ae2ea89eb1ad215f473389f58e7e033e99095b7019e01bc2fe8916937f0fd44df818893d7557c1eb807f0eca05e42b289fd1233583c3f7c0eb12ee02f22adc19b04b6334a290c25b0342315a12dc521079a066c095825b0442596c9d0833b0d26156c3f78cfd1986327c4228cf08fdf150c34983cd2a36596c110819b0baa53d445696d30fde32ec6458c9d037224644f5904e92331b3c09c85690cd647023f7c2210a86295c64f4693879a4e84a8d80a9223e245c2bf89bf28a21a4c89c455bacb608840cd8c9919ea156c2be8ce484b7066c2d0825b0b86150c4fa967d12321fbc54e8e9d1c661324083870b0bb2212c412958d1d4d2a761f894db067624642a18a9d099215f41c38d80953b388c74b8d79108b1c2cb7847ef8a861754a7a88ad0aca1c044228dcd1b1238047538d430dea1fba422c5430b8616844228893106617642648df10a7a3a5a4fac543033617544fa8717026a330c083870b0aca46624fac19b07da53d47688cfd197a14f4678425b99ee59f448c825a939b02a4b2789168a43066c0d0812b139a596c4fa8543171e17c429049f5981a31dc2f8855b18d215f461649cd834216844e685c30a862e3cb3e83f1186a14846358c7d0796132420485d90676212c42687d91116548461f94f5257e311c61281070e160c4a4e6c1a118f126fe49a81230c7a02f24c4ce512b2e3582349c04f0c1f29c406140cfa64201bc6ac83db0b7a05a41fa89350c7a183c067869313e9096e6c18e9904b63ab248cc3f129b65adc03f931d2f0e15fc0c68919137d0416083810519852406a2f851a8be3245c88f858d01520fdc0b5969328863c4c9a089010be2013c35c820691ab170c46a412b8a9e2f9c095854f131200545ab49898a9e066c670454f8a9e2a74557454f931204ac34b8a9d08921c6cadb854e869f0d3c1de82b301c25a1a120c67d048211ea1adc35b077a273255ec5c51ca52a764c485d3223e04aa4c4ca9d13122e4254ed735033a26240958a9d2cb62f6254ec989153a2af42e38989175a2fec4718668957b06744c4812b17b2088455e46338c5e18ccbbc4bdb942a5aba0f9c6b903e52f060f7822e93ff5d8c5a0498993fe1124095819b1902596c4c44bbb87e64e5a0ffc1ff052d2ede1eb823900fe18c2210c23908412a8e1f9816907ae08e403f93030c6223dc2cb851b2bc127fe0d28aa313fd0906120829496ff028c053802090cb00044324b638c120d5c9e34b5384722dda551c12b171e596c0cd8b53044308e453b8b7707de536c99d83cd1022088435f808c908b565c4228d5494ef01fc3264a718d8e0a5a40ad4ff1089096e2ad857c83a31bcc0e8412b84b604ac5f381a10336319c6708b57102a26ecab28e951bde387c1a08e8c8fdf0a7c90d448f8b4220cc3f7848e84b7096c58b825b025617545388a7715462ed253bd56514ee5ada551c19b04b632aa538cbb514db068461a475596e6065c5c046658a96270212dc12b04b659f4332471b83422b22332d7350e3604ac12d875f1da210441f68665157918d63af83cf0eaa1a9413a82712cca18d41758aa314d91c6eb9a812b04b61d7c768841107da2e3c332ce7518ba356499087690d2601bcaad8a7113161aec05c8282875b066c609425b82560eb412d871b0cca0fc499d8b7e8ccb04ac38d825b075a06841f8933b0cc91c6e5b1871a97130a7c917425b84b61c6e1d68bad17f6565c449883317e610ac5f6425b82561c6c1d685d504b62d8c53b854f8a9e2db4585857d16bd29de1f885d3031a0494b08963b079a26ec4bb863d14b65e1c40f80350b020314367856b14ee08b25b1c19b075a2d4e64f8b8919fa295e2be8cea93d71324674425b83361c6c1d6825b025526264f5976515c62b344c4866884b7559445694f514ae327c5a98cbd191a08dc34583c511220a7c0dc825a94af2d8c52b8ce88e370eb438d8b7f97da2eb45fd8b7d1163565c345806b11612cce0cb8b908e370684332c55b0a4331f4635857d18610eb60958449075a5a4cb488411073e148403f84212f0e00d41748b7e8a435a4c2089691073e2af42248b8f00fe108459982e92f0d0eb60958521075a1994224807f2f0e1c6c4b38b978d9a031238dc449048a16845fd8bc7179e0d0c38d4b83847602e21d6c521089204ac1e585d5170616fc1d68abc97071484ab28abd9722065c5be4a838aae1762290c44902560f2c290931d00fe15fcbc38abd07e226ec0c68a5b15064ee255ec44900fe) (q (ReplayFast.packedGroup 6 0x33961ed87a91442339473243fd87fa35ea539c4db14e535ee7328d7b1b27233c5fc4d7b87b6033c6bd4d0f854a0a846874c2b83de02a438e8935122e30ac091823f004202f406180312ba535ee3d48d4d944233960cc8cfa94e70fd449a818914e6030264ed3c90179322668b82b31a412d365a68b9891471f542bd881d0af2228a5a6cc8903263082543c0e30dea55c44944a738246185a538c1b91911286608b8111130f185c05e493792523a0c6a542d585b20b540dc86f51a750a361d8828d0671233e0cf8c7a8a17506419c418187b616f4ad0818083af37fc0eb8cfa83ef36ac11d8bea83af24d415d836b07ea233c0eb81f71699104e28584132dd91a6e489883c84c31a6c5ee81f12abe339463d83d90d4a33ec7188ea5199209840328eab143209d234dcbdd03e213bc0ca869a840b081419c469b876a0b241ec8dcb19f64b34ab283550afe3aac567869b1a820a8c9be87f3105a24a4752469b87ea559408c83710d36556c9fa44efaabe31ea12cd51101c659aa0f8cd8717ba09644c381f11a9a24dc6ff8e31069238c403583dd19f635046d3891707ee273415287172cba044408b823f23fa441c5f5802102aa459c019921d1d4a13bc90243dd9c620ddc1ee493797ba06546a64703993a3a6a0f8cd8703e20b24b3f870306fa24dc7188cfb1a82369c152968a926f060c51e470383e20b24b3f8703032a38c467d8da7122e02a474d8eab2cba1c5c08b815503e6115c49b8e848e07065471883dd99f6369c48b80a91d363aacb2e8717022e07cc22b923d08823a120f8c2c92cfe31ecadb932103e201bc1be83dd04f2245a1eec2c907b64ec4b69813907ba109c5398d3a87bb1c0c8db41f18b7a0f6c0be93210f96029c538935f03e20f7473a498797ba09644c384d1147b065467d49879b0e31ec2de83db02fa4c846c589870f96029c0fd8dab01860a5c6a086c5054a57d212ccdcb17ba28f4543825898530ddc8fe42599bfe361c6c58c7b00d616bc718819519f630a46a081e504b132764aa8e8484b30d241ea823705420edc1f184150fe21fcc3fa87bb0fb21e143d98771050e05d412c809901b206dc41e8eab2cba3a94b538c9d061d30a66c58c7b07c6361c1508e31069201ac2d783d5046e0edc1bb8f83082a058c3f887f30fca1e143d982b118512a1e6c38a3d150e38c40358cc91d4935b60dc8d20950f31ec71885bd07b605f419e8ea501b22a1c6b5c7cf1ad928f65ee8a3d1ad637fc1b5819519f624d408c94f91ae702845f581589ad735ac6c34d6d8fe610526b5c19519f65594755806b1a163a9251ecbdd147a2f746a6cc7b1b1637fa51ecd8718f60b242de83db02fa4c8403289870f9636ac4f4c23705420ed41aa84150fe61ecc12c87038372350234ec69d0e050b361b582cc8f2301fc4bb8791022e27a2074c37701d1268e1eb893900fe05e405e80e716fd20fe076817a85e310b40ac40e9934603a451e41d786e20f640e482bb26920bc437c80e903ad0c4e385834d0216142c41f83129a970efcb444d31877e543c37a96669a3b3974685d50f2a7224a2682c917015233fe088811706070c0c05e49a183de19fc396837113410b3615d82cc99cb065463d49a1814e028c4d08020999331dc993950e84c31c2c130955718ed268e11c89a2993b0ac4a59415d8ac2057263bc0e3150d2fc63c796ec97d703a40788020950f1bd449049a393462a1a5f4c0e900412f7656b8aae966f00bc46081eb2eae21cc9594ad794422fe45ee84dd0ec6173c2f685b713b22b5c601950d166e2f9a56bc4dd0ec62f8c09c8be70b9e27643b1841109ba2fa4ab08bf317f62b5c5f686f1098e498c531832bae164f4c1954be989ba1d8c2e785ed0b6e276459b88f117e12f765fc8a21175f1d8c2b39554966f2ed45fd8bad17e21a2c4a48b37053e2e725d1c5b50ec217b259bc5ad17e62eb45da8b7d0de208dcb7449d189c22742463c4e1118d23ae2138551166e23aa510cbd914422aba5c7c4b5027128865f38bf914422fcc5f48d3316fa2fb463b8be094432fe45c7950d176a2e3c51089db17f62eb4345959711221edc3ed806b16f92e1e3458c9d2b2d28860c1950d13b613744668a21175a2fcc5fd8bdd17c2169c213868b1122131c40d957a94432ebc5d18a2117d60a842d6856f11a60d245df83d3170d32fe152835f08052e3e5f68bad171e2fecacb868b0b5a224440d813915ae131cabd4c9da78a2242643c82d125131de2d786f10aa2201c213888f112220bc40d84fb02e6255215ac5c9056911ce0b285cb0a7613842394c698ff210524aac5a708e2131c4aa4c5986aa105262ad2bf073e27da61bc3592b3912fe2e48471098e12fa617c065092123f62e988fc94e3029c9af81f114e130b636380c2985358140ba4c038ec65a4a5fec36d25652fc65d68bfb178e2df4ade8bf297d323045fd4bd197a21b5a5f2c397047e522254bc2a5152d27f64fe844e97c758bc9b186d897bb1d74acb8bfa97970f4c9cd80eb0c7a05fa5c7c75d09ba55d44ec4b87970e22e45e54ad38a5614bc27293132c692a7617d80c293fb22bc4f5497b92f65d324f5c65b27ba0a5a304c60906b24f1a4e2c70b133d21160838845034a066c725967d19c1033e39f955f019d21160d289c5020e04ac7478e4b1d2a0f344f58def033633845ab8e8d07e2) (ReplayFast.packedGroup 6 0x136c1f892bf173a53d45e781e50a722eb414f91cf09962f82305c70b1c650a260d08bec810b02141448d8e89df0d245524085851202143c881a31be2171455484ef0c1630fc6f78dfb087a27d42d084c90a8235546ea85d9069231a442a4aa983461ee461f4791851206945e34735908a2f1a305c4ef0b8a30fc6f78dfb1c0210f42648d550cd214fc6f644ef85a630fa21ec419263a24e407385830f210a260428289034610f45568c34887b2a9c4e481a318690a261448084868b15042be4289887a0ff455683fb0baa0d140d18c67188e16841a48aa918f21c5c2e185410e160a2461883d118d613242ec884f0ee21cd43768c6d0eca1a9456784ef07ba182a636d25b245e0ddc1518c24851310f41fe8aad068a068c6238c670b422aa463c85c3051231aa554caad0e064c6c55487f71a3e31ac1ce83930a6a30c40e78d4c985315042a68c6c9497360c3858d5c868b10f41fe8aad0346292c5568c6b068a30c468f8d73051331e42a082a1188e1c5c1a4870b051230a46124d7389b61c0c03e80c49a9b0a24612443d9ae63534aaf8d1d1a9a35cc3528083087a136cba44d4d9ae617546a6812b108a068c5d68b7d17ee0a844fa85410e2e2f3c2b296589af713242ec4d739a9a21145f38bed17f62a245f94d4d93922a3268fc5c518d523662e188d89a3b2114545460b80e2182a3fbc3d10e064c6c03d81d31e290d1604183d10d4e13ba144c23705420f8c1a281e5082a1fc43fb87bb10660a242ec4cc989b6030a556d2db10a601e4037860a95531c0c078811b02b502160428b16954f21145da4aa58e162642042cb27010a21dc6c589aa953f21145574a918a822d9a53dc5570a9a39ea042c3e313562a4454f938d010a5c0c19d837716da29ec1518afa94f729ec4884a9f955a069495c8aa715522a245524a91953e4e3496d857f259a2a445b64c9b85422c1a54fc3fb07c62ab42d181a5154e51fc55486f115122444552835f26ea0d2417a9367153e00441b44aad834a2ab2548cb0b166a2a445ab408581de214c042807504f205622f9c6750be5184e26d80830d4e184c21e47078e0e2dbe01780bc836f0b5c16c81b701b208cc0b086670a6a1cea56bc0c3017a136c04a498187de542cae880c3017a0e5c3638d1e859716c439e83bd00d628f4acb888911261f943ba82ca91d7136c04080c08fa7056407380ed1301093e1f5956e84970acc1de87f3049e1f3cb5042498b4e092412582470fa61f5440d881d11d51f7e49f87df2d4d29c626d8a5f8102031251ec68b00d64f04acb4a2f879a5b4a127c73d0fe21fcc3f2888b049d27ae26d81da923f2e1437b80e31c291e661fa8798918f16a4463421184224162454c8a923a1233e1ca945a8423436c108906e915322a451790c09153119423590a29147430485f8463215d1f2664d8a7119711c1600387c88d5b18b438286ac90f737f492c46ab819a4e521eec07b281507c609e8b8c83af0f740f881d7027a557c45143dd9cca075c1ee88ce82bb05d406c815c8c6b057c176815a89df09cc13a81d3073e08ec13c818d031216240528beb14bd075e0eb81f11cca596c130c75f08222dbc31a4259aaae25ca0ebc1f10a7207c412c81d707f62b5c3528e931c62341413083491bfe3a94277807100f6182c3558703907a523c4bb46ab9c621aac755460b84f216042bf818d03160e7405289770c16035a355c1f100ca3a4c56786ed2d4e21ec40b870289df07c46828dcb1c620f6413982752be2074c1cf823b1a8258b413c931b0546062438b965d2b9647520ebc25903e2075c04186ab09b61cdc9668bf883af07c412c818307f62b5c26881d71d25096651e825883af09840eb43ddaabe07c212cc4ef03e307c4bb88e6504b2364446742599b0e247c0c1825907aa07c4b2186ed2ee23a947328bf907fa5a34718834907ba1fc43fa87bb0ee25a9c755931b1b4e523c41e839d1b960264454897687bb07c4bb882591cca38c41a4968d076e32fc20a8d4107ba372a48fc25907aa07c43d497711af522a60e78237054258b4143434f8ebe247a0f8c25903e21d7c454891f17ba59f4b7141f19cca07c41a7819f027a09647498c7b019e26ec71887171d56597475285652762547474243fda9f2046449a836b1ae50d3e7328d1d1a99096612c8d86865f27ac9aa42d5872a0cba12cc34f05aa0ff43af83cf08225dc462d950b067637fc63d83bd1c623a947498d41056606e412c43fd9bfe39941a782d507fa31ec09e8e311d4a07c466484db27f10ff66ff834f07fa364c2688dca93d3154471d43fd85aa0d3c09e8d9302324b34ab281f10d46136c39b80651b3e27a41fe4d9f8ac24b426c9c2d51af739946b7ca3d18f5347609e81f087fb395c68e8c5285ab0d3c2de83db1ab24c8406c806507fa1d7c20896bd266a546c62d8c5d06761a1437682d51bfd28860f2829f23a90b566e583bd14420acc16a87d30f6e35bc6a04a21877a3484ae395951add0ff61a7813d1b2207c673281f11d250d3e6c383fd14420d3c451d67d2dc90d3ebb88bdd0ebe4cec2de94510cda317420883df01b21bb419d8dff1b963a9474983bd056608dc1a785a70aaa228a1fec3fd1c6128867328a211b2533961508dca9443361c6ac95b719ca28849dc8916944337fc73283fd07b61ea451095991d4a372c7188d6b069d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac11c81d507a2240401c45b98baa159415c92a483ff1ae40ff430581520c143b2456d874a20c22a7ca550a550c1626d83d50d46590c37d86f90a361a0c14b86d30cae0c12183d147250212e4947419187ee15b496f85b90e920642083c097010a041c1838b9109fa0ae42ea856529ea123e09a8717179e042cb9c4307972209760ce8bd8820f066c42281070342123c0cd8ae4820f06940cd85d519020d140838cc6812f021412e8097060e2d9c3df8cf7032e31e2183cb6702120c1c0cd819716f10c1e5c581a1181904263e68a2103362fda04bc25d0e6a0c1c41b847d0a9e2204a6483c906ea0d3c2048989073e1ce40cb895118fa311c6358c730e7a1684378842b10962134961888b049e4dec08486852582025a4c4c47d0a9e1ce40cb898891030f2423e854f06ea065c224888104bf0fac0b28ac9161603bc429823700ca097a440c19708fa153c6c58ac8906f021441b847d0a9e0d3c4408791953633f4678879119d5220623e854f06ea1ce46094837810a2b9212fcb6d16aa1cf41e2868b04bd0c1e12e8735060e20dc0cb888118ce0dd439c8b5691035dc49c6819707922204a649309073e54f44c4cc7305ff31ac6188c7d05fe311a440d38d159121860cb8ac88e7303bc39c88528d671acc0ac4837860e0974b998197033604ac3e68b7c860f0974042830719c24e341a7813919fa1ede54d8c1319d633c426588608f37002c0af430784ba02141838ae4891f1f34609430782561f34ba1425f911222443f287b70562571412f425d84ba0c1c39a80850f3620dc440819d16ce068c6068f031b16214c64c848f19e92206083819d171520de042830704ba1e6c41b8ccd16ce220472f819718a23c0c6b28e550afa3932440cd8b032e314241bc10717a91e6e12e8307010a336c0ce8e44891f01945c3425d84ba06742474209a67a0822247c25d0b8e0c1c042819718ae04ac1e980ef02f21e6c4408acd07a604ac07781791b165d2ca47848f0bf618f429a811f02720564266833b06ee19a42ec8d031ac6213c33586f129f9123e0328b01167a27fc345854d112620dc247488187a604ac07781792e96523c7218b390a9a1bc4781863d1abe047c71a976b02b2223c19d83770ee21cec3358d248f370f4c09580ef02f201946c58b411c9239647818139099a1d644268817111625544c4425d91020c1c39a8085034631a45ff96f304ba302c3cd425d82560f4c077817915b20974566c07f089109761e980ef02f201941f1948f04ba18f408f815906760ddc2b78c7f124e325a12ecad515ba09745664ad987a603bc0bc948f19b22b644038f030c7a225464a811f0ff2056419d84149817302c5448c0898d333f45ffcaa71b1604aa536c237053e56c2183ca6d010a2ffa17fc3c5046e1cf41f581650a9a54943788889111e4b0c3f28771049e0bfc1834bff94022d2e0cb8b0d833a315a567c54d1b012aee2ab8e3c94db02145368cd2954f068c6094a6d834628046094a21908a2e2a500c9c919024e3455d48c9833a304a440c08519a51cd60ae8d8e85e303bc178885282bb05740428735162e32ac0cb8c350f7f0dd42ea87bf0ac25d623dfc37501de5e1c39cc15900de01e435947358e6a05740428739033a068c5ff938d194e328c5448ca48e7332840cb8c33161a0f4c3d48f031402366c6a2857d1b391cd60ae80851b9a32ac0cb8d8b18691ac65f5816082bb363c042815d176a1ac442287cd033606845ff415d810a057455385d5068b27245c6415d99020216042815d068a363cb198da28787220439c434582ba0d146c78aa7176a2724536434582ba2c5a163c71725490a260d08c3e82bb0b1c39a8289010a057429c8de31f0a5a4c1e5913f18b6231438b8dfb1be237bc68d8dd509921c2c0f291e323aa1b3c9c491e882bb1cd414487bf1f0a59f40ae8d551bf637c470083451bdd057616387bf2cfa1cd47c283f1051217543e68d551c0230fc1e185a302ba28841b788c918b528866fd87171baa1c2c510415d8f9a30fcb3e8e0102ba2d2c6fa4a219baa346c4628a2082bb136c7c2837919920314050806500fa09e40ae49d3801e00140528ad68e6b0a244e982c70f7e0a243e6873493a730fc0d08bc6858f0a245934265858e09923fbc70b1ba91efe14480851bc50506821909b028240b23c8c4c910c10a2604282890f2258cc1fe8e0d0f7e39847298abd155a315c3fb84cb1c7d1fde706870b0a8216942ec884b1cb620942a084e12df2110471f47bf9ca60f9c5568c570e064c6c41e839d0726026471f81cf1a5e07943df87f71ad11efe2d28237053e0a1c3df883315491e4614480852c662d0a2a1c70b16690a2604282890a86274c5be89d30f2221141f892bf184a31ac26d94f5188e23140f2853918620a7c8e784cb18bd2aa63788c1e93a71e444dd87cd108a2fb45f98bf717ce1324b3e838717f51e465ec88451392315a2a1c289010a150c5a183f10f222df43af96608f232d0c2a197711089150e5a18543155d105e20b812a8a8721142a192b91591150e42283c90a86105c5644543908a2d9c2a18ac90b76514406c8b0b16da274c5b283c513a24e04a9244178b76514420b817e85130a244c6808503421e445ec4aa58b8a132c541479187e24afc2ea8b9d29ea2f3c46281e50f2204ac5fb87170a821c2c2b491e68f23) (ReplayFast.packedGroup 6 0x1d5a4c4c9b11f0a2d9c04289890b861d5c264857b165d26262bd8b2c928f13d44c389b11f0a2d9c27086fb02122c9c07182cf128e2db24c3c4f51591251e27a965b136122ee2a0887c8df301ac15983431a6113d627a86f9034622ec72d8f851d4122ee37c81a309ea0c1427e87f79d1a396c6c0972f1d2e15f4b3e8ea68df331cc27ac305152613d40d186f90fee22ec7c288d51b063a3c74c951109921e14426972f0bb122ee7c281091bf51d5e29b87568fef1fdc07184e10a6e0b3c7c288d5190e21342ec88bb099259f474e48bbacfa3a523fbc5371f0a235404289170152134408080c3098a176442588251cfa04243fb46f98212392c6b48de32a222af472987850992213471c85d889eb0c1427a8f8518f214dc6338c3118d615f4b3e8c7c8b831c2c62344f5860a2a4c37c84f52aca31e496685c1021230fc29b8c671862315c6358c350f0f13242ec88550ff2316227ac30515261be468f8109187e15346338c31188e315c6358c35067a132427a84148df30c146d380a918f2347c5498537018602f426280650bb2213440b83ff98ce31ac4aa8c5e860b29341ff81a3060a1be437d8b3d1f0a2a4237dc53716ce3e144d846f9860a2d941ff830502121be44d88f8516ce138459380e3059e2db237cd77113610ffe564830587fe1bec18280851f0a1754bb886f90f0e3a84753972f1c5221f61a189c48f0f038cb9787871c5e3ab441dc3432b111e1e07184e1059e15ec71947578bb2321c42646fb87fe0c140428f850baa5dc461486f918e617ec61846f9860a3e141f8836f0232316c1ca8d9f2c6117ee63c8c7d188e1bdc1a1870b02b90ffe18283ff010a17ec0d18da30df2396cab281a301c6399c73083af8a6e0eba37cc0851466068c72d81631cce38346b4873d170a0f9c15989468bf7315c1ff8305010a30d41f18c7d18620a8446945798a6e27021ffc30507fe068c2bc457b85660d0c49b4579810a0efc26d86a30af24b34ab289350232162439b8a6100ca185c21282c101ae036472a81750f0e20bc72d96811cc115e60428da3077e396c7068d6901c60f9c15982370bf6398498d83932c861bb471c83431a9615ec3ea8579103a26922fdc4db018a019468544f5907617621ffc305010a04241ff92cd2aca24d408c83f50b12162c26d86a30e6e5c9c30b842506420b0406b8c290bf658c427a8c1d02ae309c619829f037246ba27ad56501b253e404c84f48bf70dc49f9823289eb31cc6188c3518f208dc15083e30a6e138427a882b106a1eec3fc8287082a078c4ef43ff98ae0c141ff440d85420a8c60a43ff810a0ed490c8c31188e30d411b82b3067a0a842018ec90fe10d3e1ba93a0860b245c0548a188213097c084834f117504261a78109060a21145c882c9069e041c182812b0baa447c48b80a90afe0ffc5e582b90aca1df406186c721ad0ffe1a7884504be34745ec430795162f62182c2c9069e041c12f85d5068a272400a89170152136c18285690572539c1838a8d1ca50d3e206834f0592021448b8111022e02a44c3834f059210340428aad07ee4c6c12f83ff0bf6068c61445fb859202141fb931b1ca90ffe164840d010a0d3c1fb931b11aa02a4556825f018613141ff85fb0df2068c63e866918cd1be673386691c9517ee6b481a318610ffe164840d010a0d3c1fb931b0152030c48b94e7017a447c2bf8aad04be17541ea85610eae1be437d94cb0a36007c38e83ff0cae1d2471f81a318bd1036084834f10fa103429a85fb19d91036206887d271a362c0848cfd19c2042452b487d8212097c310caa719a50d3e1a792db0afe4e346c5825f059221f404283f726361884af28a910baa1d944c49747251d26262ea84de8c430d3c164887d010a4b6c2bf83f7258a4c6c2ea85610c4122060198736891f0edc65f434f9362097e164834f020e123c12f80150d260d3c164810704be123c00a94f5122e02a44c282f5a8722b5a12fc48f05920d3c08383ef2bfa0f242ea8881082e596c9ec82b90aca097c557884505ea16ec05681ff28a25344174905115f522061a78994891f0d3c084887d091e1f343dfc84517211ede2658138891f0d3c0849742869f0f241648375091e21f43df834f02121edc09c487d82122b92247d3a101090d3eb198109069e33f2206c109193d057643e976a821305744c48109030628040ce8e671ad2392c71c857d1ca50bfe30b80c482bb2d2c084c98905fe066c0c182c90baa0574083825f2e6a1f3409582b90aca123c084425f87de0d9c440840c82bb1efc16485d513fe05749c683750792065c12f8b5685ff066c0cb8b7d079226242ea89ff18b628840cb898905920bfc0ae4a21832e31ca4ffc375110210424c4c989033a066c4ff8d8b17b127fe5a5898985920d3cb2d810692f70a94612471b87a60ddc38d800128e125be426888b19fa565c670471b86ee0f4c15d867f0e3651aca56802085e30dac17849518a8225ba480c6f1189d22069ec87648efb0124b2a475b8b8e2a6a38dc16f0e351ac633587328c4302ac05686b0805718843be802a8eaf1d5c366875a83f70fcc0fd89d4906f07f44ea4063847e028c23c807300c520c606180c5014e185a0f3c61b03cd1d26ba6897b1b4a39a239cd35328491a0e2c095808b73586c8444207809e081a0eac4fd0e2e4ecc2dc403987ee)) (q (ReplayFast.packedGroup 6 0x387c4568d368aeb1f3467045738212019c3e68dee891b0c14084848d08ea15cc2ba819719e115d60cb857519ea336ca9084db11261dd49fc950e8aeb065c07183af19f915ce6398c7902120c14033848d08ea15d41b78c7d18ce0ebc26d80d90ae603122bad4f10bf515ce3308158891b019c1828109079e5dc43af8c5b2a1637bc2468197188631843d98c62891b301c66d848d19b113ae49f8e2889231ecc623448d8dea038c49488350eee571c646448b877a15ec54381b9190911d665e8445832e30fa0c0c2b30e7a0ef45c286f71112223c3f287d1046e0cfc60b406780ce06046b442d98dea168439e952108ea27020c0c06703020b642a68b3c85b3019c0c082d91682111459c857d16750b66222806703021e1c99083051ab22ce459e80d900ca107c09c418180ce0c140c082d9027238e4acb88911036224c419868b0aea133433485c7199509362bb81652b2e224440d888f0fa2222434583c50e7a0fa41a182b32b12569c3f284eb049a124216cc18100ce111418281090272376400e8e4083030c1403382d919a2171c0c085a10212175409c8abb099a17644268817105a39646f084270dea1c042798577091a122c12b876524ea0c848e542d98302019c3c383051ab24c8406c80650ae604e20c0c067088a1e1c1828109198e376472485c7077a06046ac93212e96390c71c80d90f9604e437a82591a4a36ac702834305660b643ea88330536176212cc6f506b219ac12c95c68f671bd41a187de8ed71bd4b5f4573883e396a29fc4cd0a7e19a219fc3bd03720cfa033c19d0f720674182806715c910ae09092d080cf067418287b300ce10ac09c8509803a338a215c3050ed6019cacb88931066224440d868b0aea04e2033c7b30ae61dac222830502121c04b848cef0dea04e42138067299642a2033c4cd1306168405e809919d211c4215884b109a200c40b882d0a1229a432380668fbb23e4acb4575899a168421387eb0aea122a2b9c19d0f0e3564990806501b21dac1828cf119aa107e2d084cd084e152c3ee884d0bb215d42b9841e8fbb205c416892e8ed70674222830519c10f8640c83e129b11a262b0815e8d0f0dc45e044fbaa4a32ea19fc33f2d41138e1c99656888b11145a18305033a2b94222ca710f0d036e37b8b85270213ea034c67f1061019e23886f5084e25544828445091613cc034806701b61dac343868909c6210a3e7cc3f037230923dcc305193d1ece18287b28b8b17146bd47b3821232f23c3c3050f0e315c0cb8cd28f0f0674310475781fa05b4a1546a99966065c61c458b922658e22adc1091aa914de5298b5683a311c40e842cb846e058c16544f7a6ee1f7219ec8bb1c350c162c58b650b16156c354833d0b160c145b385c30a6e13dc04287572e8e1a523abc3050b160cf45b38d5901b213dc04285370df7170c2cf97470fde176227bc4e10a6e170c2cf97470bb2213441684f70b7a1a564e08b6c8b7b04246aa8df11bde15f470044f787ee35642de95b726420f6c06c80e7291213dc11f86ed18ba1a544cd455b867a162c18286fb16ce20f46d395650eda02141fd855b16d91bee1fd833d0b3e162c18285c30a6e1d5cba385d9109a222c4eb85370b3e170cba385d9109a20b46ac80d91509156e58b8ab12dae2cd219ec58b067a156c354cf851685156e19e83050b1616ec5b3972f09c21e1c042855b16da1ecc5a1455baee22d0a19ec3050b1616ec2cf855b2636369cab28393010a05f40bf80d900ca0cf45b68b350dee1aa219ecb0b162e0cf459a455b87f60c142c5859f16ce1bec042855b01b2356458b83e316da2ac4469455b8ab60f8c58b455b8212156c1fd859f15620d54542973708051bee182858b2e5e2d9ca0688390df61d5c5b6887d16691ecea2880d9059d1e1e48a8b428eaf042459346fba59a04644a6458b8b161d5c18287b905a61fda2c5c1090f0e1c043ab83050f720b4cb97858b1b063ab474c857d1d1d162e2c580850f721bec3d98e531d3a21f43d78e228f671f3c2c580850f7204243d989b71cce1bd41e6930b2da625646a146fb9c9635d474a8e8910fa1ebc37d47cf8b161ee416987ed1b8d1e1e3ab83050b16021416987b91ab256dc99080d901ce01bc4bb8279289e167c7308e4b0fe6394a3abc30505a61ee43ab87871d4e360474b8e8d2e5e15f23c3c3050b161d5c6e080851ab24c8406c806513ea360419e8e288eaf0c142c5808505a61ee43c389510eae1ecc6bc4757860a0b4c3c389510b3e162c04288d50f72356499080d900ca27d46ae8d790eae35d23c3c7cf060a162c04282d30f7220fc46a972f05420f8c2cf889f0f0e234c74e47878b3e1e1a44fc8d31d2920fe3e783050b16021416987b91ab24c8406c806513ea0cf4717859f1c46387c3f9c42b0fdf50bc54247cf860a162c16987b90f9e1fb46db8db1151237123f6cdbb1b6a1fbc6e647cf860a162c04282d311aa1ee46ac932101b201944fa8dc70b3e14dc6dd8db50eae36623d9cd89136e35d23abc4c90bb221343e788171196248237dce1f0afa38ca19ec23705420ed419e8d6b082a24843f986ed0f6657bc4cd458ba23e245c054857f0b16045c088863d0fda20fc01044f587c630d20ddc37103750c1627a8b6509ea0c1454989870df626c47c28b670b8613844a3808501c60b3c4c4889f1416) (q (ReplayFast.packedGroup 6 0x31426283d702f203643d4955f1e060c3c7008df50eb221346f7882d0de22412187c0970b8e019c045807f018a13141878665003a3a5a187c0970b8e019c045807f018a13141eb817901b21ea4aaf8ea70eb221344168e950a9604362138964812f019c045843d0272019c045807f018a13141eb817901b21ea4aaf8f03087a025c3ad8cbd0cca142204bccbb19be33a4b848cef09d61bd4426882d1209022e62f80670a72319c086857d00ce025c0458b0d1825025e2d0810d0afa019c61a8c6b18262324552809b18ae212cbb983792586311cad296ed18fa025c00e8c3e821b317c033853918ce155c2ea857d0b3e019c19f85391a0a44fc68f84730b4213342ec8c5718d6311c425884d10aa13d41da8355003a200c3ec88170ff2100c63e83d90d4a043463c931b18e60e7c96083fe821b0acc26685a109ee0f0c38584bf021a2c64187459faaca04646cf457d98be019c29c857d0b3e232462b8c6b2b7e596c61f801d18f9167e633813900ce168426688c9186a315c6358c2518265dcc3358aa508e2026c623884f269a0d343b88097187e25cc639457d98be019c29c8c6700ce14e42be859f1f0a315a2cfc067067e347c2d084cd18ae59f463e842f18f115f60338d05067e347c63385a1099a2a0c42a87f9186a30941da82a31bad15d652784012eb515cea85933b073e24ea1e1c5410e160f0c27544f78e16150427b884881b716a406d453f8b8614fa1dfc3bf123d156e1e28a3c8a9b450c5a645278b52274227dc5a92b1113ae2d085c489cf03bc38d44cb87ce29b220bc3cd082d0b6e53b8b5283a7074c16d449191c62f7a246ca8f17b9122e5238bdc88eb1cd46c64473848a019a083c2c9020d025e1648096888b04f442243eb8afe28fa1dec16d09cd03de3a080f6867f34140424305aee231f212cc691209d04560dc8c8c80cf04546c081151616153419f8067022a09641de83eb0f9a171c1828d891aea270420fc4cd02710fae0cb8c30877b045456780670ebe104412c8115032e1234618433f822a156a16bc3592e0d09663dc8115822a2d9408a8b51022a1534182810904b20cfc16b85c70d2a132c5af42d78b3e2c949c8976b112620cc5528b2084b3019c16b81150212356499080d900ca107cb5e9771163e0964579433f95a22b8c00e8ada867b5dc43af863308690b5e08a830510c22b92126c5270e9109261248ecd04aa43da124d1c31832485a0dbc0c5018606063cd8160822b29ec2398067060a04543e687af191e06042e3824d077a09243799521111e224c3e887711066176409c84cb099a0b5c1bc81b71c310b5ea90888f0fa21bcc69b833f1c3d092603381150f9a09340c085c702ca11cc3d783cd02121c041248379132657441ef83bd1d2a38cc7538e871b9a0d0c15986f50fd608dc7d487ac8493019c08a87cd049a060423987af02121c041828a2f077a05946a18e951c663a9c0dc835907d20acc37a8f67236657241248138849b045403384730f9a16f20c0c067022a1f34239830519fa295c670411580ce11cc12694f1022a0de40c085c707d604841f68af102b20e5406c83330e120cf40cb8c7d0de6548444788930ee220cc39985d918e60b5c62f43eb8302065c239806703020cf424883bd022a0de4a7886f30e96223c3e88771188e06de1a182b3036d0cf62228181822a019c1bc847329e209341828109197a0ef40c0812102b204e406c8cfd18261bcca90801d0dde224c3ba817500ca031426d8cd6830353c41828c1319fa33c466180e3107504562398067049a0c1408a836f02420fb462d839507660ccc3848181067a12444cf8359032e309219ec30508e6019c08a83ed049a04841b78c5b07660e541998709088a0606084833d03010b5e23380da8303320c65d8cb5196213ec378888f0ee21ac208ac473060a11d42458491022a065c0c09521111e1f44379833f18490606621857d18890456239830508ea122c248816502121c0412684db13d604543798197186a0fac4ac8180822b20c408a86f32a42223c3e88197184a0ef40dc83592b8e0b5c06c82b12ba912460cb8c7c89170c14239847529e2042470083c50b8e0c14084848b109a222ca928df4891717643db86a888eb53c408484751979060660f8c230302306a23accfd182633c46618c8d01c61cc2239c067060a04241e797712cb61d7c62d84112a165404246847508e6065c61a86af184911ce2398ce0888b04242224473982633c437c8cc2867b304c6788c8d19aa038c12c424d80ce042419e85a1091615cc2e385fb0f5e11cc3c3857d0cd213ac49e8ea102ca12441268e2089d7565c44487d902ca15d427547879d5a1dde75387b31c6511ce2e385a11c02565c334888f112620bc6fd84731be917ee245833d0ae6065c2e385a118fa19a46399597111e20bc449847318f115d627084908ae7122c19e85a108fa0c144b785c519d511ce39e86f108e51246acb88890e7a51a43ee448b80ce0c141e7965b0ebe316c208950b0676122c246cd5902ae435a245c109091a122c0cb8c7909222882245ccf119ee122c609448d8e2e1cd42228cad190632dc3858b88867b019c1828109091a1f342b987af1bde33847478575067a3a2a2bac7b31c3d15ce033848d1ab203643e683050ae615d474787cd1d1a1f342cf86f50f662a1441a87772b8e) (ReplayFast.packedGroup 6 0x33e00e8e64812f025c7298e9d079a13f4990875f0eda5d5caf394e5027628346758e230216449204bc09711563a7204bce51003a2304732408b8f6a20bc5424085803a393a033c01d1c621ecc67d401d811602140678067003a06940ce81a316fa2e445fb8307139224acab28bfb178e03645f98bcf138613ea045c12b010b007443b806780ce007404589aa80cf021400e808b00ce06743cf8ae4810b041c04b8085003a022c033844916ce068c56492b916ca5d1c25f4107812e021400e808b00ce11245b381a316da2b246ac92b901b25bfc37d8b64812f0074045894a803b025c0d08107033600740ea8107032e025a00ec107012e06840b882b9003a04220cdc09702e22654083c10700ce1504adf8963011611245b3810903362c9a083c107010a150403383cb18b6022c2248b670212066e45d8b34820f041c04b4109812e04244c680cf03420b640cd41d5802a04ac5fb419b812e06840848bd8832f06845994109812e022c0338541020e5a4c3af8b6c820f022c0cb8ae4812f13d404b8109020e26540ea8015025631e2083cb7d033626541878085020d07561d68b7c8213025c27a81d50962130422292b902122c9c26084f7088a16eca2880d90962105c5b383af16c9075620f844507120e1c0ea8b42883f025c5ec4389871212c45af8a1f071212c427a8097083e105c5b389e10946021227bc19b09622b92260c4b1155d107e258973487130e1c042809709ea2f642608e612aca396c1a084f6870f28b404bc09701162b2204bc541011613d4033844916ce24e495c83870a1202141c480d9075e279c2d1808b00ce112404b438987125e1a1c3c0672572022c5ab841f00ce4ae40458b5701162d9427a8067011611241c38b668a83022c5a1453f87260632284c79f00cd13d628484f5019e0c1cbb88c568a132db45648b4311565dc40338a9e89ef383459a84b1188d13d673384b118f913ae39f8bda899b05a4077836b28e200045dd44c984720fcc47b851b03fb08e41f988f7263207f4432859704e1105e7c28416898304ac0d28b42897f170c2bc4097812e2d9a258c7cd019d12361c084108917195c19a44738b8231e2217d3c929e605ea201c3f129c10ffeaad93d287b3065467843c3872a54a208ac115193d0d1614f81e523450cfe3858e0c860b4d5ca73804d03110a2613c818a84bf4d5c02680bc84bb15fc0bf412b82560c1412e80cf033606940d081070f9a27246574107819e022c2ea8b8d1802097c083425d819e0c14042825d02120754144812a860b0c14095853d034a0cfc06787cd1cb50cfe095830503420c3e2d19521112620cc6358aa518bd0c1e6c880ce860b04ac0d080cf060e1f34182430782560694733812b034206940678d9118ad0b66bb88bfa84bb02a426d8083017d075605488ea8257033c045812b03aa1f3412e82b90eaa097e12f80830c990ae608383c3032e2dca12ec08b0256075404285f1097d0756067808b0baa07541a28b81033a2ee20eac0cf09b6022c04280a911d603042018083021104ae095808b003b2fb400e8be0825704ac067977101162fea095c12b0baa1d9427e808b17f60b242ea87010572159437992a28257022c0678d91060d033e045844502562fdc12e844501160c3c19f822102122f1c0458445019e075412e830f067e0884084812b07b20974187833f044204241e68af1145e022c22280cf03aa2f9c2e38165025617542a087010aca2fcc27086f505b247145d581b917350cfe222808b067e2f9a1ecd3b30e2e175438082b90aca1ddc37992a0867f022c0838445178e022c0ea8472861f033c0cb830e83ab022c095844517ee022c12e8ed107da1d7c22281d484bb022c222825d019f033c258808b088a122cb3e83c3088a12345f3812b088a23641ec40cf8962022c09580cf223e02a448b857f067e26fc98e898502124ee46ac842e819f0cfc0458107088a0f0c067812b088a175415c85650eca1c0495186f317f5033eaaf808b0256111406783fe897f04245e344b181161efa245d65b011604ac22285f10d2604242458bc516e62ef45df88b1173d122eb2d844501162f9c04584738256111446c848b07b32fb426483d8885f022c2228bfb17ce022c222812b175a2fdc29f8be088072dcc0d18bb887ff041c3ff871706fe17542b482b923ee492c9d98bb117aa0a845d343d9825611145fb842f17f50f0e083808517010cfe0458445061e068c5ec430f811611145be429b91161e141e384b102ea1a14032947c84c3368c1f38e0c821b09e415440978b8610ba045c067012e022c68281388117025c09c806701160984bb98097067e3e147438e1711763a02045c0970116068c71f4097812e019c08685390116065c3c88ce0821b025c04581a300ce0cfc1648539021a3e1455e829b061d0436033833f0a72025c04581a3021a0f6404c83c31d12007474a43c391aa169426683c30b4a155c2ec884d11164bec74e43d999fe513a1e1c01d154a212c40184c108823ab2086c8d50b4a0a6c72a85d9109a222c97d8e66812f019c29c808b032e068c04b8d052cb6334a04bc06704c2022c0868097067d04360cb81710c41025e04581a30b4a59f455e829b1c721764426882d1c96396c071810c8117019c045843d012e04e2187ce671cb619946f14097812e171c033808b00fe)))) (q (q (ReplayFast.packedGroup 6 0x105e1c784c102760e3c60984dd06aa0edc1f284e5186a31ac63984bf082e242c23882a518ce01a461244e586aa0a844858c7289630134983438f871e30fa1dac01d1add0a6600e8c7a827712c414c813b1d5a00747558c7925f6065444787d119ee54ec7178c771d4104ee00e829902763abc09d84b1053231f41da84e3aa7638cc2bd8ea6876b065467e413b896204ec97d888f105e24a41da84cd803a3a921dac13b25f6223c4178929112a1fe444481630e7a1334a86953b0fb20d541da8dc11c5248649be870b1451133609d84c1a5f60654447882f125233c225fcc7309de311a09dcc3118e614e42d4853b0276201c633888f105e1dac50844b1853238046fd801d1bfe30fc1c7953b070d11266de8dc51efa36521c7c19519790c1e63c819519ed0ad60b18cf119d6338449485ab126e11c4415838f05690a766cc857b1b810a6600e81d71182276c14c41b38d4606cc53089410e6d0a6664f8195186109360338b67107a0c1c98d41f3803a35446c28b851af9016e0ff806716ce04ac2af85cf0b6e016c41e931b07262514a3c405b80ce2d9c095855f0b9e16dc2f5805b1a2607fc4a286cf0d8e51e447280b507260e5c14a93dd03a9025e04b8cb50de232ea04bc6f314c9016e0338b670256157c4a9805b025616dc0338b671a26157c2e786cf0bd5016e224812b00ce2d9c2af85cf0b6e17ac68981ff0e022394363805b03e605443bd817d09c6025a0f9c4a3049a04e202dc12b0b6e019c5b38d130abe173c2f586c7089207fc02d94e907260e5c14c80978e024e44558908480b704ac0338b670abe056c076815f0b6e344c2e785eb0d8e009c0ff81692bce05dc24a80910b36016c272829d06fa025c0f9935515a50a76224812b0e0216dc01381ff02d20dc4393829d085e2bf484295f503f9128e2518a7d200e493c39492a689471bb442e900725361cbc928444980ce2d9c09585cf0abe23ba222c01d13d2395a20fc49f29950d3e00e870110f50c6e00e8d672db2377a166c01d0f910a9e00e8e8483ff014c0338b670256157c2e785b70ec617aa0fec1fd1a7a1bcc68a41fd8de21bd468c41f9803a085c6a041978d9228d2029c3d700ce2d9c0b4812b0abe173c15392b9023e065c11c879f00a60134b6a852f0a56164c18d854f0bea194cb1481d58e9204e2029c1970256019c5b385cf0b6e157c2f582a7023e344c36381ff03fa0a5c029854e832f019c5b3812b054e0f5c95c85b702fa173c2af85eb032e344c36786c7125a075406c81f9009a5b543a4833b163a2d245a784fb165507e60cb83d70256019c5b385cf0b6e157c2f582a72572344c36786c7125a075401386cd0e02047c008878902d220f41fc815f06fa1ba41318a950c7208b42cd81f90b2907562af953b016a1c0408f939125920dc453c81d5059a107c587834f0cd62b2a20fc77915f50d3e04d8b0f0cd62ba2166d149244253048ce41d596222d645a385512251065e460812a81ef0074b70406781ee0f4c033834f01ee374420f81d5088a019c0cb84e70599111620f80f71ba20f4c0338239099a065c0ea441f9b1603de07b8b268573174445e40f781ee019c3b9812a81ef03dc5a1841f057204ac0338b6d116e2b9220fc41f01ef2d0c095953b15ca04ac07b83e506aa019c1f985b716ca04ec403899101b22254384817d0ff20e541eb8b0b091e2bec0f78371066103de033812b07e603dc5b641fd82d20f5c3c4807503f9042637386b90e2503de2db816907b62304084875d17ca03dc62e869d1ce9107e59a87b316c9105e2e581650e7a231a1f0c01d1d5d0ebe00e8d40875b007467d4391803a361a1c4c1ef2cf50e1e6fa84ef1ba9019e0958dd100ce2c9a167c53b2702149a0eac01d16d1065e00e8b3f032e2d820d0c01d1bfd065e00e84ef1661019e0cb8dc1032e0e1c0ea8067034204aca9d828901b2326c167438780ce04ac3208e5b032f019c09581a1032e0a22187d3db031a0c1e1c99478851316dc2e8877b12b605f20eac067034204ac2db86412a7617443a282c907ae0a9c49c817d001e045c144804b009a075415cc2b916c90b3e1e086f307c238a215cc54306aa26420eac4fd0e2e1c044f7833f23e2467c94385012542055c48c830124ad069600e8e3083471c5c0cd922e8343019c09585d10b6e2db41ed8d5902122304477947912f106760b283c10e7a0acc1c896ec80cf0684033819d156e16dc1aa83fb16ca04ec48580d914062ac20d0c01d15c2019c0ce801d05921d143808dfd19522c545b083550f66242c59882a315ee02d45ad8371188106760338b4302560f343b194e509fa1c5c16487450e02150c5b280b50dee28348a84115803a04520cdc01d2cbd065e06c813b89c214ec167408b803a372a033cb1716da04ac03381090eba23049908d591cea019406c868516ae2c2c5b287db0b4e022a095c01d16d504566b68d5a82131d747df4097a9c65522033c09702122db42dd945101ce5034033876103d625d4439841080cf007475287af00cd0426733801d012e0f6c732897f29d1041e00e8e9a812f007404b85c9016a2d0c1e681071d5e33f474a8ea7141a1d8c0b284710b4e138479c94e50fce2fc47194107879a02d416484fd26423564adb80e70ebe5af445594e503b2579c09d8a0d224e4494083810b0229041e6ae81b91a45) (ReplayFast.packedGroup 6 0xb061cc825d8ec6546a121cf0f29023dd2104c02309420eac1cc80030d0a09c42cc420587de0e6420441f79e9a59bc7748ec5042a3b2a006c641025600341f885d3031a0494b088f3f2aca3e1432083cd002a26ec4bb863d267605e40bf80c5006a16043678a5b0ad6082411640d38c4217641a08474801b1c6c1e6800d01a608140bf857f259a07da006c00d04ba513c47480a50f96090a12ec00d00de01e413c8243018607de0fb96b6848700342a480a9121e029405d87cd0d4a19042b2858f04b900361f883cd02f205fc2bf963b031a028400680ed1309081606280d3926a14841e68af107e201e431e807f00de17f406982c10486181c2ff8713040909761f887cd0c820f340cd8717251a097403c863d00de034c33d824328da43942fb85ff253e10e49a2845724d2479c93f848308b212dc267425d82f205fc89c81b483ef190434987cd0d4a0fc41e685690b1e127c0cd81f7289e063405d825c893f243c32081d706ce1a8438090d283ef0fc4a1c81f728a25e1c2bf963b017651520fbc7170c8250e44c286cf019a07dcb23857f103e127c35287278ad2163c86a471b8c8204aa24fc49f0ad21c3e3a482a683ef0fc4b1d800d0319034e1f883cd02d207dcb1d818d01a600341d8858528a107de1f883cd0afe16345249450839f07dc0e481cf110a01c46d58be88df31be429340f78eca03da37dc06701de2d9c09081588df30d8406746ef8c5218bc36c46eb80f6469a374d70b27a51b9e1c381e50b8d1ae648386d28d670fcc3888836803b0074b4c46b1803a3222357c01d1a1d1aa600e962c83af00740eb46a5803a2f721a8c01d06a11a8600e8dfc8d3b0074b5d4695803a5a32348c01d2cfd19a600e8bcc8ccb0074b1b44cf803a133a326c01d175118e600e8d488c6700745d94621803a37222fdc01d1d21135600e84d48bb300746cb45d5803a374a2e5c01d1c39171e00e8e0a8b8b00745f745c3803a389a2e0c01d1cad16f600e8dbe8b57007472e45a5803a3aaa0d3c01d034d168e00e8c0e8b43007466e459f803a33022cbc01d1971165600e8cce8b2700745eb457d803a398a2bdc01d1c8d15e600e8d508aaf00745e1454b803a37ca2a0c01d1bbd149e00e8bf88a3700745bd4509803a356a283c01d1aed13de00e8d6689eb00746be44e7803a2e62272c01d1a2d138e00e8d0689bf007469044d3803a34aa264c01d18a5130600e8c3a890f00746374449803a34ea20ec01d1841105e00e84d287a300746d943b5803a36e21c3c01d1b410b0e00e8ce68363007467c4133803a3a4a058c0050022271a047d391141e4602009c1ef07e6023cbb782392d3e073428d88f7002609ac35e822c80271cb405880ab2d3e0fcc77c808f039a06c428d82c313ca028cbb7823911ee0f2c1c3837125ea005c139800f002607bca6f935b02721d24099870f0acd04ce16188cf02661c0437543878e5a5a7c047823925ea073428d83f31df206c416189e52ede23dc1e58273016202ac051801303de08c2009c1ef07e6089c362841d14de537c9ad8b6716a24e441c3944b088244449429279090e004a058c08f04e6072cb4f81cd0a360b0c39681ef0162089c36293bb018a0ed2058c1ef04620074047827303960fccbb782392d3e073428d88f707963be40d882c313ca1cb41b88bdd01621b643b287a3018a09a2058c0b101521e8c26f40b18d8e02c426e8b8c816302c4026935b096a4b5a1dac5fd25f9073635096aa811f1cb402c808f02d20f5c1da81cd099109a65a1819915c9023e00e969f011e09a41e883cb072a1cb40f7844927562584019802f045a5ab436186c517ba537c20b84c125ae27ec86580dd1bb6131c6ec44c18982312220bc4bf082d13068658abf098e2b0220bcc6b18ce105c62f44bf803a067c5ee4449803a5a7c047826907961cb40f780a9134202ec5ee822d0d8611240cf8199180a301c20b8c088893315c00e8bdd0272064c4078cc7082f131c86542c59cce06640cf8c10811f1cb402c969f04720fcc1da8271039a00c428d808f058a2dfa1dac6850d42000c264438f8b6e4b6c02d4387a46244f492241b18e821d0c0d8434b95da0d2c59441f783920f4497a81f728e10b8e1c9947a857f1a9cb4a41cf87a20ddcb4b82e3039e19bc15f8596869f007471883431bfd0af61bc8011023e03f40ac407580ea1aca00dc1ff00360af4405430794d6094c12a90f285af16dc9cd429d8276033a143c575027104ee00e813b050e0a740eb8df718ea3aa41aa92fb111222543ec87f9032a10546798dc309a2245c715819b2d950a76143813b053a31e44ed950d2a7637ec1aa816311be0edc22482a1046e10543f882d72a261cf475642d79c5a242c712429d860e0a1e00e828703ae04ec3b283b503420a7426882b583361c5c876429d803a0d540eb829d069e03dc1b88d0e853b00740cd871719ca48ba143c28702760ad4a86953b24320b5c14e89db09c616c4469429daa1a0a8414e42d7897e276c63e42b5850e54ec4ed83871c010a1e09d838f082e0a1c1aa84dd032a33f44ec875d03660ad2143cc1318fa1d746d6853518e61bd42708c6b18be11041aa87b3188e0a1c61a89fd247e48241b8897a850f11042e583e506aa0a8411b841501361fc43fa92c30f7620943b8824f050e141c16b810103c61c2461283710669)) (q (ReplayFast.packedGroup 6 0x8b49ee872f02710ade61880dd03263242031c3ef081e03842468e3705220e54a8682b7059a018c2d984d9114a0084ac285892e390b3621b82b7806612a2148c3ef26761ff407c415d8dea31c20a1c5f92f2503860a192b302860fbc468833b02860adc14883ef0e8e0384384815d1862362437995b90a6a1d8caaa415d85220c9c379833b0286137407087090ec617bc29a815d0b3a0b32193c29129ea050c1b684dd030a0384193836f056e0fbc3a38d4303720ccc3b1918701f204fc8af42cd82860dbc166433386de050c26e86a50b660b363b19576856f1dcc0a142918522050ca7a8773187d0a46a7a82910286543415b836f17020cec1f7874719760f1c07087092a0a32d2148c2b706de0a4215bd2b302850a46a7a8193178d050ea7a81a129ea0adc166861302860a443b683af07220a640dc83bf09990b36099876d2d720a2c0a182cd2ee60b7635282db875a064c14c42cd859a0e42145c2b701c20fbc145967705b50b360a182b70eda223c3e883c10de60ebc14c87b303720b3216dc917268e27ca166c38d0ab5050e15b82910eda038438494f507de1f341e687af29b60b6cb6986a5064e0ebc1c881a102660ccc2d695970de6223c0ae87d102860d6a15bd67906da07bc1f78409072e0ada148c3ef067610442048397052207bc15bca512b510a46a7a81a106b20eba070c29103ae03841f0429187de1d1c15b82910ee631f2148c2b707de1d1ca868cfd03260a441b783ef0e8e0adc5fd428b8152513c1668323072e1c74616951a83e741cc844820d20b9038607081710e8a0a441b794f501f21c040f9828b056e1a8419c82dd0a950ce6a7a87450d421c040b8836f01f2037c8c042cd87e602a4a27832313e50ade14581f329ea1d14148870101c205c41b780f92a1a0adc16682dd81ba4602166c7450e02460406f819319690adea86828b01c253d43a28193012d0a2e0f994f5052203841b786a5051613642d9957685171d14380817101f21a842ab952f0b8907cea7a874505221c04070817106de03e41b6833b07e6101c3b186a1259e223c3e881f309ce155c2e283bf01c6110c0dc8f431e8a0ac49b5864c83e70a44070876329ea1d1435092cf111e1dc4380817106de0db419d80f90ad6124439d91770c0619ac35b40e181c21d8c33694f5187e53d4148836d01c2558426e81850cda30c43e787450de61c048e54185a7920312070c0e10cda0a62070c291080e1d141b6836f29ea0adc0808185053205a416d87cd145e1a94350870101c206845c983ae81c31d1438086a106760fcc2bc84e303e613d41e0888f0aaa5a6c07087d10ee21cec15882dd04360ce48978f99051506160808917059a06142d142cd8522040404c84d5122e0db41b794f505b61f3451786a5059a15acaf142cd8e021a842c78565030a0b348e242b785221d141b794f507160adc04c82990f9a1a941e783b30d421c042c78565232d0f3e04c8291079e0c8c0978127052e18f436380c0879f53d43a286a10e0241021d9c3230c1d0e2e2908298856f0adc14843338e8a06841d7839102661bcc0dc868b230a1ab48c142b786da0ceca7a829905b61f341d681a1075e0e4409986f313520f040dc868b0b5a4ca4518888907160ada148c3f329b61044148876305310a469d083cf08220a443b183e08523142c14893a1072e545c04c83f3072a0ccc080801f07661044a2184530ec60eb437992fb1112223c96187d10f6a0e2c3d947b59352061a3d9c3af186e0e42285c4110ec653d40d0429185221042198c30721f90a469d083f3072a0cc41488c2c89ab0fcc2854485890a4bcc40084d48f6319543d847ad8c9250a2035c06b160d1e7e0cf8b428c9f19bc327479b8bbe14523c8d39123011e2638080f9141e4e448b74347868e0d4c2ea457d8a8215f42e083410b8d16f62b584910eca1a849a540d38c66034c2de478781be152a3c2c73d07c11dde8ed9255050247ea320c6410a351db60eb83e08ed7078c4f9476181f20e148b6475b8eb211848664759914611ac22f90b28eab033c3a5c19f05311d0e04b819913dd1cc63988c07033e331a3a0cc090332313239bc58129091cd61b089ec8e670be415d838286530cdc194853289ff13fc91e472f8e5e272c4928d0086330c6469f47318332064c625441d89a6067c20e472f9396428c22c90b28e5b026c662824e8cef06f421b93d70ced160e2c194568e5304ec4f7471b8b064faa349c9dd1a250ca619495688d1f3744320c9c90d49188614c85270bfb067c0674599aefa41f219fc33f1cc11526aa786a489d7447c2bf931c81db1a3c2e885b70f9603b44bb88c2899f1c2c70b448d8ffa1232250c0330189127eb178970807702ec01d94ed044e10442f2814a890326ec2db85d10e7e3644b5784eb26422a041de44758de216a424044478b9e1d8c2d9896c88731bcc3788d4e858306e40d0425d89ae1b62121c243040a05b41cc816b16fe029c0118af1005e185cb1f936f0d49090e102816d073205a40b583ef04862dfc0538023081200bc30b86a526de3ae4b1f8367064607dc3014243840a0e6412e816902d6111a0fbcf4d03ee00142504205840a0de41b783ab02d60fbc1218295294a012ca0d895d0cae008c0198f750271090e0b5820506f20b041f78399081e0dbca3a94df02720dd43618243075d) (q (ReplayFast.packedGroup 6 0x132406e8303193a0c6c8ab4189aa1a027408b80a914e61a94290874a813b045ca86809d0a4d045e00a89172a1a02a4088811705690276a8680cf2a1a0d1c19983bb027a02a431088eb09d60e44099809d054a0ce20b3c0a92a1a0cec0c4820b18560ccc213844d08a623ac27586a506b6033c1c8809d8152543434a833303ae1e1448b8101002a060c0d085a5034a04cc15983390d16565c44487d906220d64186870d0fca078c0b3871d013a3cdc35f8f2e88a754342138620889b005448b950d031230ac2138985287202a40eb80392e76066c38b8ad702e219042b2858f2549109e0c48015122e54340548111022e0ddc15ac0bd0c7a0a720c4c0152a1a075c3b282b50152543429084d10312030a203c139017a00cc2b4874887cf0aec2b643cf8a6252841c4c72f02710d4e3a4813886871b3c3a442a7884e04e212ec81f00b5074e2ae813983a638fc153813907e209741a989570ec61ff4380834301f21d44815425d83a60e22125c6a704b9074e5a882a7049604e40e9855f107a137439b891284975e5409c82a7049654345a8424b83a604e415383fb2aca385c1a48b511a660b4c4dd848106fe1c043a88fa71b5e37b46b8824b1d0d0f061e792a907824ac21e7c3cf0e3e1cac95243cfa5561c8494e43c18e4a4a8a1a1c0d92a2a1ada0e9c34317c20a9c0e98c5f033e38fc5d78b5087531d8c2b385ee86870d0c1a9c139054e00344ab83f118be3a1c468876310b635c4ae68e711cf656f46f643439d0238fc15381390ba254ec5a88e1713b23a1c2778e7a83a73a0415385b706a6385c0e983a900ce4b6c6f68139068600342e88e3f1cf614ec23a89d91d0d0ea615385b7027217445a884dd0ace17a21c4ce3f001a04e21a9ce81054e0d4c15383db117204e21a9ce87027254ec4708be11bda14f473d434f86c21a3a15ec4350876220479142b1889e18042ff82b080ab4804894824900aa485a158d357001e004444c429b83421334071829884e30d5c58d424384860d741ab85408487134c1a984e4803b007428d855701c6171200ec01d0f0e130211acccd03263142102d4bf2259014e6998dd100a507de3cf8ac883bf155459e41d581862b120e9c4cf1d0106260eb80e10eca136c35286f907e62e34054899d0ad2163c926841d03120c8c38e86c52c2d065e1f983888217075c3b240ef8d421c048754075825601d4b1995bf06ea5dcc07788d7075a06941d781070116026c1a695db2b96402a077c07526120e7c1e59773066658ccadf837507821b2436186cf05c6315413880c303be01c4154815905de06941d7808b099a0d34378877680eb5dcc03a83c1079603bc98793a1073e0f7c1f881d50a720ccc6328299075a26a40cb81cb03a61b2436782e3018601c404c80b905520af40ac80d905361e3c0c381a5021616920e9c3cb07825dcc07793a1261e0e7c0ea8539032e299c99e863b069e293c1534197832e080c0e941df818a030c038869e83ab03bc987839f079609c49d0977307821b2436682330186572c0e9d5db075d03be01383c1080a03bc11c83cb03a609c436680c3013201d4199833b040a07da0e9c00101de0de41e084052ee607540e986c71bd1074e00082390796545ca5282430bea0ec40e981de840b0ac41d882051d690756077823900ea0ccc1bc83c1080a0cec1e581d507620ac40fbc299034254c426641d583ee0eba077c0ef00ca0ccc03a853918ca075c14c83c70d424b3c449877502ea133407181a081df0f041e580ef172e09d2077d773066601d41e081d705320de411a80ef018a02f436795cb0ac2055c1e381630f0a0de47c283ad0e021a8434e92cf11121f9435888f516e205cc52240ef84760de41e080ef1f0a031436686cf04e6520405e81d50172113417d40ef818a0f041bc86cd0d9e097c13994810e1d01d61e083cb25720034438807500fe03140bc80bd01ce03bc1bc815712760ea402686cf086e0752077c07500fe03141e086cd28f901d643881ff00ce03bc429837500ea2d9a1e0c3c10ae604aa1e0c12b079653940d283cb081e10441ba833b073e075c14c81a107c20efea9984cc87670f243f443958eba179a1c6c55f02b50e2e1f789cc858f0ccc310812b0e8a05c44dd86410b1e15943b2819b058d0d6e1dd83c509ed0d6611a838d046e022c18683f70ed50ce62d686952b061a2c1c84115822a1752199c29107c10c9e2e98d34859b09ec15182012ac50a4e2e980a52bed0a460eb812a84970f9c1258414826315f42c940e58de214ecadc40d786d61bea051d28d2536118493f406391461d643ad90b080770fbc20783952a1a0384148848d1c6e018c01d85b309b22294ac285830b1204d425680d70c2d00ee1f7840f072e03842468e3701460adcab0806307360e64208933b2a1a00ec09a87ab0262005c04a80bd171e0894120879b0f4a04e201dc3ef01461a94070848d0522103c1cb84111472177c2ed82cd044a00ec14a829316fe19f40728566859b0fbc207839701c2123471b82b700c654345c742b7a6a64d5201dc06301c20fbc2468291081e0e5c3fe84112ac2089401d829281471a9403183ef081e03842468e3705220e5c3fe84112ac24ceca8680c30146031404a87ab00620b341129359052a1af409c89fb027e0adc81f903304a640ba166c0c50186028c04a80312a1a) (ReplayFast.packedGroup 6 0x15fc2c084d28a770aec3b2867307920d9cb9e45278a4e078ca7a87648a4f102c06b95651719035e2db94f503c6035c248856b0eca435a27bc5c1054e15ea269d3af0a510e1e1af838709ee0a7c26940df8b2616ac06f85c089970d0c8ff401d8e02007407c917687c7171437886a507f60f8c37c8911054214e432642d9935e226c76741db8dbe5aa20cecaaf00770b64293819d17221a94491875d17f600545da803b17b2076c5d682a107c6020403e88b516fa2f3c2d88349124e2fca16cc5490a4d076e29395510d490676352819d16fa29c4557419d807606545ec403b8d4a0b6401d8bb50a8a2eb429386a50ec6135c0ce8bcf08162f1c5fe8b9d03b606e614f81b8833b149c3b1803b176a2fb429d8b91013615145d682370d4a111c5fb96ed033a1e4c5e387bd1292132c5ce403b8a4e00ec55745458d4a149caa88aae8a77149c42d86a48a4b12dc25c913a837306e48234521890a0624858451b9a4e1bc46964511a1be11a4856406780ce2d9a285d69107960e7c51a435ba156116485d42bda172116486341bb846208cca16835a832f511c1c44109832e06ec0848f50850b100419f41c3aa1e4c9c2214057a0f60e2c83b403f807e015a04fd07b08be41e202bd07908be015a01fc03f27fe027a01fd0470416089482f803f013f41dc1c58057a0f61b3c844403f838641ec02b9401210252a4804803f21061b0c844403f8976192401f82852295015e0e1865505f63fe483d8629201202fc02b812b013e420c36186bd0579070ea5c94a90d8a1b2c7fc9009210642040e18857007d140602c93a70d2e02ca27fc2910fad13d6002843a89df22bc06140df81be0b3a275c6e309d648e4282924a89d7140427f44e383262b22268c5b700ce554c5b344cf87164242167c2cf2a490cde19b950707110f161e383c5186113262f586c70bd1131e4ee9552869b0d3456e44b5896a11d455984c1832a2bba25ac47515950b9625a819505c912d61a686f1158d096612c824908be0642236c765050504e6236813888d311a409c4429885204e224fc4c70271121e2a8813888cf119c09c44858a8e04e2240c5450271118e231813888c3118409c445f88be04e222ec45d0271116e22d813888b3116409c446b88d604e223ac66b027111962af869287d3173439641cf86e2073a0cec3e9033902c61eb80b08697082c1a5445384722f9212ed39f04b90bc6233848481af0bc406b444da996127a076c13d16c5039e07380ec82770fec09d403f807e1eb2220c1530d55006e4d1801a84c34864130442793b2075a204cdad03ad028e0518290880f276c0eb43e7aee22cda1ddc5a70fb90a361f9828c8483018412043b1827216649b196c48717119409c43638b5216c4243435f8d5e18e415184e286b752fc1c443598aa604e21a6cac3032a2cf21a3cac9032a2d0a1a1c2910ec90ce6a7586a501022aba193c38929be1b5a07fc13916c60e1407f431b9a4e30740718d10829705840a586a4856b00d415a8b6e8623218c23d80610179030603080c0861b556c9aa4307931e030a181c6630cae0e2217ac8c103ad0ae607f8138802f005c00880b8856b01ec15a41818302031215acf350e090a2e454813883c716d41484189888204e206ac59d0b6216bc4a785fa815b1bc450b403b8ec600ea055c54316cd022609c83f7011206242d984d7015a0354055856683233c5c0c890f504a6443a0c8c25104aa46fa0b3ca5d0611045e129942281570fdc0c484d7011216cc76080ad06fe064400a80aa81ab24cc0c440ad8ba257949d64089802a04ac26b85b3015a0fdc00a808926363b045b386590a86421c2008b42815b022400a81890b66135c76080a8815707dc55740898312078c2e885b30bda005409581e302ce02b4145935901fe1b24361802701560fdc0b585d10b663b049d6818d27e60ad41cb8295123a022408b877b094a035441040898b6617441fb88ed011209cc47e82b90932240a15ac16703c60a2c056935901fe16cc9d693f31d82174436486c3004e0fdc0be811711da4c64b3a822326e5045e07f9075002a045c5b387170a86426208bc3f7031a00540b58da70d2e14440198116851702b41fb860d29be0c1415b86d30ba60e5c351818d081211444a2876483c7135c0c4c0150255059e1fb91b1002a0c9c0b38b6713fa0ccc3a2819b0e2e1d949458441020d059e00a900f025504a6094836306be0d345e441298e6a2e5207fc0ff211d045ea5f8315060e2ad454c819f160103fe89e908a8153281c50440a387aa1d7407f409d827212d49ad85b880c7018c09c40398dde10ea00fc58f0a4d0056a868039002a245c05480c3017a007c26d94cb072e04e4a73856106864e2a00fd50d00720a2c48b809d002a17c400680a90186539c00f838b0d8a0de420382f4813b543401c828b002a02a438b819b07ee4b1448b840908220e5c00f838b0a4a1b1c3618981027215a45fa80a28073543406780152a1a02a401c94f902ce075c3b2819b0e2e48bc200909a8073027401c80150152245c0949439130a2b5c08b83f70152245c00a809d07ce059c962858d0afe05ac4e483d327362f2c1d8877f00a21df406186c50aea04e2094d50d015229cc35285210e96045ea8680ce813b059c48b950d0152045c04e8521185604a40918a730e0e1a9412181890a82))))) (q (q (q (ReplayFast.packedGroup 6 0x39e2b1843b06a5007e1fa8053025626fc49a80a1003e2f2c1b481230369007e006956501ca038c3a287010eca1a8400f8565254503961fa81192636039c072805300ce0dc43e940e787fa04aa072c0e506de046434440e5853a04aa071c12b080e0f82069c4012111034622d90d6803b1a842b2801f0039033627c84f301b215dc617817881231a443a286a105320d8c04880cd0b82171c07182b3158a070c22180650faa031440e84db088a13dc27c40cd87b2038c5a281950b3d02462a081950b2d022626d82fe810f17042e385ab0e160392037cb5702561d8c208876906762db45b286f100dd01de0cc8b4280df04ac16b972d054e422c17690a880bb1bc4571405381ee014c006824700ba4e3402d405d80a6091c95c85bb001a017442894e9117205f403b864b07062bf4094907480bb014c12385d10726063cb08805d010e208445a80892d49017602984d707a6014ca1f83930ba2063406691412c220f6c0c78397048e16ec9d688cd059a1c04ab2813680a7003402e80f700a617442db824d01ce1dec0be807900de09e429f405d81ee034416b80eb01e601744bb8a1c80bb04c406882d701e623841e994e90b6e1a94006816901a603fc1879479012222741ae91b100ba0e8c28a413181a223842dc40ff95fa4ed448d40d181ee03fc25480f701fe01e4037814f001a22d41bd8261002a034c2db842f0ba21a9407684dd018625dc09880d110c64252098d5cb01da257c098414f8b6e0e8c1cd864302f904c668480ed04a6412207fc0d301ee0c3c08085b70d4a00340988afd116e246c42383f708a60adc13883b102ee2d9c242814f2d8e0e1407f85e521210d2e1aa90c2829f1214138877b01b20d2c0a787811116278c1528b09160e14f457f4177801a1a9409880d304e203dc57e88b72aca0dec0bb43b1801a04c43528271070a426a138c40104e22bba1a5c3bb076105de3809391212d04c606980f7061e1064024834b0b6e51e40bb86a5001a0e14098441981a603dc2db818f02fa5ac4a44430f8b6e1744187435f870a163a1a5c0f70ef603341a5835f21110eee57a82a715e50ec657a84e115e62b9c57c83bb15d50d7e07b877b29d20e4c1cb85d10b6e230c13089b922821b3c07b85e5056e0d4a1aed075029a41f21a5c0f70ef60334a748397072617442db88c326420984069800d275a23348a08701026e559416686a501fe55949d6888709621b4c43c9424859b12bc25686c92ae61ce41c44137826e1464160d3910579098600680f704c222e41bd87a90d4a16dc0be94e90582030c0059075028a40ca160c4dd01ed098607b800d04c2063c05095650f4601e406284d9115e115c1d8426186f6137412386a5018a05dc098d0750292406a07bc0d3026204ac13083d3002a0d7c0eb800d01ed0986069813102561ea400a81d704c21a941f08391075e022c099835d0add098600a835f155a5b4c12dd04704870e4416083ae81a70d2c069812a8263003406740d3a5720f5c0068419263a01fc21e80d90afe1674352825b0486262cb5881310eda034c27284df09f61122098c3f52aca1e640048037140a03143658563060a0d4a069c25b002a10f40eb8419001a1db44c5824304c20dec09880d305460b3448885d50dee170a1a5cd3307ae22e42e4800d2572014c352834b0b8a0e0c83a45c99a662bea2e2cd3315f600344348d3314462d0a2dcc00d070516a62d9943c8a47148c869445ba17a116c8564523a152116c85c444b8cea0a0432486b4808f011c2254513a13e42bc22d90be891f144c22744578bca422202ac5232a6d00fe01f8055220510562fa8a9c87cb178c49843b783a60ea6379881485570aac6184355a16a1164852424789b2297a0b2c165048e398426e813d07510d3e2c490ca85431b5c2588388848f067434782a1095201e4254808109ba16dc98e834f06aa379c0618247076e356420487cb02ae012c11443b789ba16dc98e82470eba0ffc62e42479bf21c0474f86f5048d0d5604084dd0b6e4c740618389064e013425884570eba1ec21a7c4dd0952020429342a189ba1a3c2db931d0e8a24f438080c50102091e0618527057a013425887b108ad05962db931d1b06059467b8015080e236c6e38ead05423a842d488d3124e0d3c6fd4165848e37ec0cc803b06aa3a840b28ead0eba35642048157213505962db931d1b0613742d496450de2222444788950fa21fe450e81651bf6091e0cc868e82cb0f942478d3f0e7a05941db835511a6105412381991b8e1f9401d80a70566031431e867f1c5d16be0cc819c8b4f33d400a8dc4846b08d40cc819f1819168e39983848b33409c23090208b1f423c845846721250c6e2db8bca859f349c6948c1d1a163442108c9ef0e020844694831b059e349a2c6c4812e01162685e8459215910b60a9842d0ef515f623390c28af335946b18d571926340c1898d4482bb057461e45759cce34943458d028ae7436485a8463219d15b686790a508d243622b4d0b5219e116c852456191060bdcb8586728abb187c31192608ab7413c016909e857b0af4854455785161aac0a545538b92231a2a8d029027e40fa2a5ccf10326066462745498d6602e22a3c80f0e81149ea6580c480af015c83e40d781ae157c090836b02bd035e095852701ae0a64a6483fd0a8b0eb40ca80ce89a7) (ReplayFast.packedGroup 6 0x27409080ff06860dbc3af80f7020e17d429d86a1057a4b64a1341078ce6514c24540ff81ce157c04e812106e203dc1a180ff28264f7415e40ff87da1d7c98486a081ef4fcc0ac40e78242039c0af836f09a6344c1a140ef88be0e2c84e40e98da6135435d40e782424f74073833506de233c4ee956508ca056c077828b0caa03a2077c09d0eca590c51b40e78a3a162c38893550242039c074c2fb02be2a741b5836f00b60752073c1210456344c0ad80d72ddd03961c590a8813b039407387010eba0272073c0e50abe048431a40e5813a04ac0eb870129921d9204ec09d025603941b5809d03ae1c02072c09d0256075c38082bb0242004c072833507864f74102834e81cb13fc46e862d0db10276072836b013a1c02072c55f280503560c98ae481a712849f740bd84e62c2a04ec5b52aa501be04d81830026027403780bd0ee6283204ec09b09ae01b43528193013a1d8c00984c507da53d4468840f0e8e0f345638abf15822ae40e88c3080df026c26b806d0d4a064c0098ac901a6026c26b8183002653aca8a877300de0f9c05a93910e02404a069c09b09ae01b435281930ec6060c00980bb017a1dcc78380b50b9e2d9c09a8fec817b004c04d84d700da138c35240bb890a0d645b385cf1e0e2b0a04ec09b00ca53ac26b806d0d4a004c271406d8136135c04e80130ec6134429b809b2bb24acc1b787632ac20dd404e8065079623441cf826f04060b8c3608183002602d405d84d700da0a0c574409d81364accaec837500261d8c26b809d017601b457d40bb8d96142a04ec09b0ec6004c26884d70126400a04dc013025502462d0801d0b9502161da80150585006e1c882cb0341004e26e84db0266137419985ad098a004c1c8868b2b2e224440d84cd054e006a022d5970265006eabd8106802f4f7400d4013808a024404284dd171a026c11c8091010a005c9ee801309b613741eb881113462a8c05d863b0d9619a4845828709ed026e26e8013002e0214048809b1e0202f403f809c813713740428013002e024404d809d808a2e3204dd3dd02d201fc1eb931d02f202f42c0857f0b0a0ad4b03869f00be24ec318832901cd0246042801309ba136c0298755008a1a92042c01700261374042801d0119021604284dd00ea136c048807f04420352048c07505b9021626d84dd00ea1a941e5801727ba004ca7a80850d9a02347d282da811b00544624085a9ea01d41e595612716541cae580bd00fe02742a64017811a004c26e8091008a034c03f8053010a0394bc380bd0922005c83e975d0d96259a042c08d09ba022c04884db09ba021482f82a3089a13dc8314085898a137426d8091008a1a94069801300a6021422680eb20ed021615180850136165206ac0bd002f0f5c03f8705002e271a04dc5cd054615ec238809b042a0a0426183e91046051c40984f70271034e26284dd09b6075c0468091008a034c06a84dd00261aa206ac09120e61b3c23a906a81a7007406981a1171a102c1b3821281a7007414c86a506ae034c06a8193036211d41db40d3803a2e32022c4dd00ea075c3b280448123137400983ae811b004c26e83af011a558404880150026136c26e80450d4a576c05d81f0811b1b1c366808c817701fc1eb8421176e52c40bc40918d961b14046d319052e02ec171406d813a4f74b0b404589ba01d402289a30532005426e8544808b137400983af09ba01d404590890546033a00dd35b06a5004e00d86c70d82137426d801300ea0f2c9c5840f0d4a0234171401389ba006c3608013008a048c14c404583ae01fcaf885bc8027006c36384dd03ae004c03680ee80274f7400d86c70d82137426d804503ae197400993e50d7617dc11e86fd13ee03fa009c1d70026005407480910665011600d86c70215006e00d80f709ba075c3b280d3019d006e08c80f709ba075c3b2801b09b643a484d844d211242f4105824501a242b40aa845d2086437c0228225037e41ca08cc4dd02320a6407b812389b617f4352411981ee13740eb87650036042e26d844d09ba075c068856b1e0603ba07fc6a121d503de26e80f706e601d40eb80e50e021a8424890d281ef136c26e80750d4a1044366930f28fa0fc4046c07f05b5006e26e93dd011a006c11894a901ed006e07f93dd09ba006ca3181c900da1b2ca548699295e09cc778963d00fe2e3200dc0ff011a4f7426e81d709b6006c00e801306e2022c08586552b661b4423681cb04d609b400b80fb02f22e32085d3dd05f611b200dc0ff09ba0dfc00d810b0115006e199801b002a0242085c4dd004e02349ee81d709b609ec23694a905f622bc48686d1045a18042ff83110396042c2e982d312ee16fc50a410b87f2005c13240ff811a137426d807507960db49c586a505b60f2c26e807500fe4c740bc80e504be02f4bcb83ea811b4f743679463046208b40e580ff27ba137426d8075011a1a94045810b0506101405e807f00e20b6c30883048217137426d80750d4a0f2c05d804d115e042c366938b05b6005c4d9410b879609d431f823b0c22005a07fc4dd021503de14b8283011503ae26682a70265039603a856a81c737440ff40df8b6211fc3c588950d424b3a00fc0090111007606f801f01ca038c3a295650039037e071801f05320d8c07294f502560054ab2812b078e037c0cf83e30c65)) (q (ReplayFast.packedGroup 6 0x2e8c00d41d79806006a0eac9450035074642d801a8397234400d41c9919a006a0e1c8ef003506fe50d801a8373248c00d41b5914a006a0d8c91b00350696784801a8347203400d41a1af16006a0cdd5150035063ebc1801a830f07ac00d4185a01e006a0c1cf23003505f6760801a82f3217c00d41779ba2006a0b8cd130035053e8d8801a828f54ec00d41399a66006a09bd3db003504ce959801a82631dec00d412ba75a006a091c5cf003504562ee801a8223176c00d410d8abe006a085c75d0035040e2e8801a82031d8c00d40f589ae006a075c5ef003503862f6801a81bf17a400d40dd8bca006a06dc5e30035033e2f0801a819b177c00d40c98b6e006a05bc5b3003502c683e846920ed029632a93dd05f60a5a048cf7f0035023685590c908ce4372045c461219101fe55984c1159501d654c8a97154101c65b381350e2e13aa022c773003500760229047003a41d2022c0f512bd0076107905e8037006c0228193025600ec04580450d3a01c403a8333003616c4095801306ea030c04c89a9099a548c444889325861dd40c3810102b2036400e4075803605c414d83330256004c0d085b102564bec4498775003b4fe423f401b853201c409587cd0666006c01d8075003a223c448882f1036023200dc08b02560ccc00981a500360eb4081869d00e204ac3e689a900360eb409580c3018a026403f81870f1a0072046c12b0f9a04cc2d683cd00ea0e4426680eb0d161bc424380cc811701c4a7a808b0532068400d829102560eb41f0819325f600ec447882f00b6169449484cc811701c409580e1011602341e688ad2da606841d781b90721023604680cf29ea024409580a514ea006c07083ad025614e435280130036064c14c807f1a8e2ddc0588b82814b024404682910df2164c3b2808d0522399c00d85950a82064c14c83d7025601fc3798013263a05e42e087010b3a03642aa80db22424a5417883a881230234bb980ce811b0fec038408980960322043c0130db2030c06294010541021632a8a9c80f7004c061407180f604aa022c01b0759007e04f907c803b01141c8401b803a006c00f83430df20b1c1bf909a803f04ac04282930036004c00e83330e7a005400684031e7e0a64045812502c60f1c2d881a512ee007c06286a500ca021c11b807101ba544c3c1847e80e301c41f892bf0341021e0958013010a3cfc201812512ee2aac1c84085803a006c0ce871703361c9a00dc12b003601ee00980c30686042a00dc0710256004c06280650186029400e8333002a0a4400683f1257e4c341bc82990116199406f80d902b20444044801b026501c61d780870256004c038807b030a00740468085029e0e441218344810b04ac009807100f6061400e8015022a1764823829f0a1101ee038808700ea04c2038c3af0256021c95e801d011a0fc40b5808500e208ec03d83dd0c221c5c0cd80a10f2a024482d820d20e1028600980c480f701c4042812b0026099c0624071810a021c1f8812b0ffa4af41e4801d011a004c484816b05be2c8c13780910d9201ec03880b7101102160958013002a0314050867b010902860918085803a04ac043808d021a02440b582d907e2004c06280c3014224241e4880900fa060c04288ff093e04ca091c12b0026030c00a9421051e17dc2ff8122816f02dc77540858256021414f8506824719cc369410d8256021c95e83f1002605ac16f80c50256004c00a8ef5294251b43694091810e0fc409587fd003a02340098909002a060c08684031e7e04944bb84a12bea23fc04486c9210241dc24180912c260f42086c01d0e2e066c84340878256004c00a8087070e048c00e812b002a04dc029808713a608041c383af0256004c06280c3021a25dc018834303e5043600e948f0686068a043c3af026e014c14c812b0026007419980150272051c381814f018a030c03880a5021a2fac0ac833b0686021c38b819b054648ba0a7c12b002a022a0a3c4a10dd504e609b812b003a014c14c8351053a4c6c1c9839f003a0ccc0d283bf034104de0298137083a139a09bc01d070619a402982990256005409b819f0c660a8c2654137803a0e0c334812b00260054373813906862f4409b4139803a04ac00a86e70cd20e0ca83813786864772098c01d07e20e049874123830a096a07ec459206d039e119822d06fe07bc0fa93b681cb125428a40d788d641ea04ec38b20960834831409b81ca431a02dc05b0136039a02dc13101ae039c2f1855f0b9e54ec013809d0242057c215815b06d60dbc367812300b65bbc09c944126aa04dc2fa85ff29620ef43ae86cd01fa00bcb6e8273052e2bf49c884b5244104e62af815b0b9e3d2c1a9859114261d5a09bc4d701cd04c600980e681af039c00981210256157c2689553098e0e340af84d301ae1c44b77935482470c94af141198a22435a073c0e71cde039c09580c30217031407b80ff806600e207bc34f29520c9a073c0e70abe03dc1b7834281ef039c2af834301ee039c090810b0246046407f41238216039c2af807501ee04840918119a7ba0e249ef843a8217039c2af807501ee04840858119024723ec11783350642145c1c44119a7ba0e24a5f82328217039c2af80f701fe4f741c4862f0da617dc2fa86bb01c204aa07fc55f02420cd428b8389297e07e207bc0e70abe) (q (ReplayFast.packedGroup 6 0x16220e3c013021a0aec22c8013021a00b418390bc813f422c22c908c805b004c06194a90026034c06186c3004a09f40168459214e19d425b8647013e412c0d4861f038e0ffc0858101057a07f44f78219041a0a8c84590631082527c36e835a838f1b0c853820b10ea418c112908b02160404200870113de0af204fc013018a59c4a6e92e7041621d4831402d8026034c84e801301a609f406286c3004a187424190b70216040438082bd13de1004846809f0d7204ac826940f005a21ac43688050ede10c437a81c6813f195c33790652ce2027c0fe427da0ee116483c41918512423a0b9c27303222c2a012c27d004a06bc1a580d3004a06bc1a5827d216a430c9f990e70d86438425b945d20523ff4098817284fb06bc01290b52186118486c417382e62b020f0c0f5019a04440868435086e17e42fb8007001211ec2748930838b03d4086841f05ad06be07a802503c215cc2b494b91ffa004c9ad9055210209cc1288b0a829726b40a54025804a10940d7856d038a078606e90e6838b06bc012857d21b106be32a94af05f6439c0d790110d8604dc06190c3207e2b7c87041af8d9e439a087c1e10e0208a413e837e804b009485290d900ab18a427a9358804b3bb433390a51dde009404b90cf08d6430c0d790e3296a40a420d80b7092601549ee90e520da071427e8123297e166c4e7851f021e40fa02ac0b7092601520e2cb6729ce140c81f41af804a1cac867402585da146401293650aa20b92012c2ed297e415430c8519207e145c872850d02463bbc3338eed094a3ff49ee802520da273c0d787a70f3a0714164871f21c64b2c18642eda6ae0bb422742f1821a05e49ab82ed8bea13d2172c6a5021a239a008d357089e0044b8b429f802613ba13dc3850c121d848b5846122d1092e2cc90228117022c85d423581ba43b2117d0bb08c64372100c35b2191060608682ba82bb4a1c04592a6829b52fc3158388825741e485a8253209902b61c289d50705025e00980970185027e106904c812f025c00980eb0942031402c9401013604ac176806328b211f4361809f002642fc83e90cf21a242c433a8647096e105c413886f08961ad4834827b0d3d027e00980eb0202031404b84a101360bb403194590106020406f81230256500404f814d02ba413c8618253015905760a68013012e031404d82ed01d6018c08084a128b2020406f8123025614c41138181215e08d40ce414d8026025c062809b05da027c07581010942018ca2c80830102037c091812b2802117c85a80ad04a641342988227030242340a6819c815b30c42408d65032a326204ec013215d026e05b94ca812f0b94009820101d61b2411e80970d4a074c042824a812f004c07581010812080c07780c3060e08bc115809d1226026c14f8097032a02b40ae42ed8026037c09184ee85cb004c145422f802608bc46e862702461bf437094af0a590b7e74482a71d2d0b760868712858b0b14378854a85af10d421b85f90bee002427482d685b7037416942d7822203340038005004e11ec8d242d3a17a437c22e90ac846b08d40c48546859b394c165c19919d50b1e304835e8513052481140c18512037436480c12c5e0e2215bc19f15910306060845105110a6603382c30155062e0c5805c81830a2406086a5056e58bc14c42b592d64d5a14cc0dd05321b240338101056a0b0e0a3829a856f0a2406086a501ba0a64277828901ba58bc364838881830adc14480dd019e1b24b1782c307121a140018027018252f2161c2b72c5e1b2414480dd057713bc1c442b7ac5e1b241448115019e0374013838905660a2409e8567020204f40db86c92c5e0a2406e8027019e04543428003071252f433c8e7f10c60ef4003888c856b1c5c055808c8183218c0608e7e856705ac09b818d009a22bc1fb94372979068e37a82a703450a2636686c9051102c6058907e851358bc1454269a6c610d421b85f50742018a077c51301de092e28990a108b242c20dbc269160905c650680b5226d05865ab834d054e1c04149939124cd054609984b4824314bc32981230a9d02760908655021a0274339837702a10276090805b021a189c314809b0ce2506c315822f0456080c34d828900af015c47f809d20a10546a57815e8243048c08682030a52048452c8123021a080c294865302a219cc1bb816082a308ac086812301e2080c0b8852b0a52078c08d815111ba4fbc29181b700b9048608681210406092a0b7c0b702de4bfa150d08f099e422a14fc70113de026e04d90d2853b0434145429b868e2b9214cc29926ba05c214cc10d01d61b24145405d85ca01741a64293890e0d32144c51b05122aa437883d8851f31fc0ca828f054a30c2148c481031211d493e428f832a103460b428999160654611401b9a1a006a05dc0bb00350a1e2d4801a81c7038c00d428387ca006a13ac30f003509c699b801a84df519c00d426b885a006a0b2c1650035099e18d801a84cb0e3400d42618992006a12fc4d10035096eaec801a849b131c00d424b9e96006a123c38f0035091619c801a8487111c00d423da8c2006a11dd57f003508e6125801a845708ac00d422f872a006a110c46500350856ac2801a8427238400d420f8b06006a101c7370035080638d801a83ff0b5c00d41f98512006a0f9cbfd003507c6472801a83d7) (ReplayFast.packedGroup 6 0x3d40ab8133021a5c2c9fa844f0532080403994bf12824f5c37482bf020e2c2a0abc0f5016e042c0a9c1b301c105460648101042904fe1158066809f092c09f804e829b57d451d904d08c2414a098c459203d013e027903681fb03f481c412f87e204d2093c027297904767748ee508d23b5204dc06f15c9013e81e8461207100de08e804f0136048c0978127006e0534064802703e20544098414d823a026c027813d0a3204bc0938037049604b408694bf141e0ecc0db4037a6ca110425580370c0a20840a6409b827a013c2b38155023a1144a5f809a82a300cc24c843b160617e44da409b95f6085c196809a829b06f4143409b80e6006c14c404f8136146405c809b0a320434027813d023a52fc067814d27ae054c44b844105ee05420a9c10107710536067809b0a320434013804f027a04743d5816b0a2a05340be83b8829b014c01b8123029a05460998a0f04f505360b58037297e5d0417b86e50866125c513814d02520cc4585409b827a04742b382f1013505360f583f107925caa04dcb670e2e150c039404f827a0474a5f809b00665004a658941093210ec2fc85f5272611540138151009e129408181150e3204d4137815502a60bdc0a68207042d05360fe831902b9013e21d94bf02d60e9c0b48399160604d433b8a41009e05540a64151887652fc086851502d60e9c0b4839903d22c0c33b82f9009e0e040a6c21703fa05447ef413d823a031407fc033087617e49c994cb0186009c0248b03094a045407f413b89da0e0a08ec451071103f607e9034811b1a64a9b808c82270b6c1c44109846a080206ac0d51591041e800905b04a2421a06cc3830252426a05cd0cb21be118485e409fa11e423423090928133004c01ec27d20f500b60128389209e41ec2ad90c50352157412986450be6503c36d86dd10da0af43b7862729461bfa015c02d0266004c086802b060e034c01e827d013e100419f871706b500ae086802b005a00f404c801301861c5c05c84a1037a1b4ca6f94752bb60c6403940b98e2e004c1c4808d285a1fec18c4099802606ea01ec02d007a02e411994bf013102e601e80b90132032e00984a1087502e601e802d021a004c06280c302860aec00985270c5e198445f86d2815f078c0858998807b004c086830701a600b4099814700560314061827d013e0164200803d02b203640838109017207d46d5833505aa032c17a810b015e08ea065c66f0416004c18380d304fa027c20080c500ca030c09982fd027a399c46e873d057a27bc1648177039e585438983652ed224041e283df0db61f843f1847d02c616c43cb87c5105205d40d382af055a105c3c1823725861f9412780cb0359041e08386250c4e053415e80c70a36042c137403d8026034c015810d060e09f4016809f08020314061805900ca04cc0a9811d04d6044c0108031007a031c167947107aa1582063c219209500f600980c5023a030c02c8113004200c40a3822903de1a7a016c013007a149c0868087060e031c1bb802c818f004c01e8527021a021c18380c7027605dc1b5858904fa004c08586e90e2e0af41ad833f063211cc151819502ae060467b80151b8d0606378870b1c51055e30585a6810f004c0618389010e537c06086d28277004c01e8527021a0c1c016c2d7005a1622063c013007a149c061810d02020a24193403d8026031403e803d018e00e600981010071031e01e80130186022e08080f6807b004c062807d0106022ca5f803d2b860ddc136408b8116004c0629401021a026418382e48133004c0c0408b8026031403e808302ae24ac061810d007a4fbc044813b01160dc404386d30216491c53f82111ccd022e009837d045a51d436940898026031403e843b0bea4fbc04180c3021a0ddc1b5871929160bb4044833f063257d41528a4a8113004c039c08b21b901062cd87c707320be201ec013018a01f404181571256030c0aa810d047a289410784ef071209f4016837706d65c4c4188977051e505419f835a80570434009842508b2031c14f80892efe12bca488a2500fa00ac0aa80c304fa071cb89837506ee0dac4188977079e0a3c09585788057004c21280c7011208f4107846f095e01f403994912efe0bfc086829f08b200941c4827d038e423436182c9080242dc33a802b02660102015c675211a100430e842500260e240a6948d0416088c83281ab0c920a043e082ad007a1f0c5f5886710b200ac34686db057a1d1437e40419dba3b64826812b0f4201046b28d61078a154a044c10d053e1094009838905fe043414f8459002603140448157204202642128031044e265c15e84f11d190266044815708b2031c086829f05fe10940958d7505ea071c1bb86e916e9022617f8459018e043414f8025084a09f484681330802390c2148089209a04ac2ac82191e15022617f8459021a0a7c212827d026642342008e450026031406180591db600c404c8159206e09e451583010112419213cc459021a0a7c17f80130186031402c842504fa04cc84684011c8a00c404c814d020e04241118d9b20ca0a0485b86c30b1102667218099009209e40108cc70226104c51542ff818e120c01240c78026043427782fe8057408400980c3018a11f409e8159211a012401580c70c2d0bfe212801307120b96364858885af03042c44289860e)))) (q (q (ReplayFast.packedGroup 6 0xba430a8352802f08cc00b82308033006400480f50d4a004c0fb405d8b22040c004806113e219f473f86070bee17fc36882fb0ce60174059945500920fd438a8533015643b202ec9f10d0219f41fb824112860894054909a8033010408180f500260404208818507e2103c1cb839b00ba006403089f10cfa515473f85f70bfe1d9c36882250ce501765ab83f102021ff40eb809300121a9407c8a0f204a3fd41ac806b01750066020818f02d6002406680188087048c4fe40418026002407a86a5008201bc03b404180262b9201fc269051500862b38096803700240ce4011897644ca007c4b7097a44d2004c0090042004c0078b670042006c36580f5002600fc9ad94b9090209cc008403f801e008400d86990d9e034200dc041001e008401f95370026006c14c848121a9006e0078021007e22bca73813700824d5c0029447285a004c080825b00de006c368956b0b1a2b2a020c021001e004c5b3403f8042004c007803f028e2d9c38b8543008500fe01080f506a64d6c007801316ce0104021805d007e0a445af405d801e004c5b3854300261a1c1b88170808708bc86a4041801e008407a8353028610d201fc00f0042004c0338acb156601b4260402180120084075804101de018c36481bf26b600fa020c00f0d32003c00480210516239c0df9357000a06f201fc09704b202f201cc1010dad00d615e93ef0067436c85c8461218d0086004802080570ffc05186e880430084077945d00c50086007809700ce008404b976126ad0086007809700ce0084a23869928ed008604b82b4801f048c08681d5001e07c400784352996106c9b1805b021a29641e084a30202008413b81cd06f9008602d800f086a2964007841b26c60434b1794cb26ca4d6c0ad811b0782040404b829300230924585400f821a048c0e18011021a0d4c00787012e1604349aa811f0c69006e1ba8132801f004408680b1001e03d400d81af01820044086811880370434008835327ba047400780f5012e048c342801b0056537c17d804d0da217fc06d810113e2009c1238a150506147c132815f00663ffc522803500421d5c02f837705c256ec03f83f715f900d60788035045a07f2019c02f0a0100ae342802b0022003c0868097107a00cc12f8101048d00ce1a980f5012e25aca2086d102020a6a015c01b0d0a0044007810d012e3ffc41e9391005605dc0d0805d02021b42015c10d012e038c17181cb00b9006e34282550036019400780f5021a025c41e8b571616122407182e303960a4c02e926680370194008810d023a0d4c00780f5012e048ca6f82fb009a1b442ff80db020227c4013859b04ba285428f8b0b04ca057c1718a0505ce4c6c0b04011821a003c36780d1021a025c00786cf04be1b1436580f527ba52a49ac94af014a25ac126826502be07b4b77837506ee09cc57e803e801f043414e80ef26b252bc115805b021a08842b8815f2dde0ddca0f40098056002407a801b0216010a004c02b021a00cc01c8069001e044ca5f8437086a106c9b28007001217e42fb847b09d20a640a180730222033401381e100824e447f7400f821a019c228817905e24d5ca9b88af002217fc0078137053211ec5ab834d011a0a9c08880cd1f8624c2034c10d03c6042c3a9806907120a6404640698216078c3a9873f021a019c088806908a254dc15982b105322d5c1a682a71f8501a608581e30ea60b4a01cc033021a00ac080803900d2065c36b4069826605540c7809a8067043401593630d3200cc12d813306ea0ffc0aa8187031e026c1604033821a00ac14c869926c600cc0844043805602dc0a9801a807300ac19e81c500362f8a019c06705861c5a016c103053500ae00980330056042c0d984268057004c08684ef00260314019807d021a00ac069843b028600b4039402b807200cc00980c3018a0164015810d057a02641c4802d0402194c38b941505ba0bf40a380690416181c36d86bb0d3e0d3c36490c520ce079c0124039820e00ce009810d0a4e021c183803900660af201cc0390dda004c293810d010e0c1c04c80c500560d3c08581010d921ca4012813900f2379c8278253087235fc6ba81a31aa500e608680130a4e021c183834f02ee1bb408680130a4e021c06180c500b200ac08086c30d92431401286750c3600e4af4897d012900e60868013060e0264061802b282a080439182b902aa0dac07e833f2cda0c64151804320cd00ce08680130a4e021c06180c509de00cc085834e8067189c02c87010dd21bf49e8817706ee181c1a789f1019e0454364936907320eac4fb9662805b004c0158107218e004c08684ef0186031403e8033010214e423e802b0e461ca401694bf01a6022404f402d80260e2407b82b90d861b241bb83cf005900ce00980390115006e0868b6700660a64385801b166900ce07a8033011b0434178808c806703d4083810d027e00cc14d801b04b604cc38b8afb06ea08040399391297e4ff432b88b2806704345b3810701ea02dc081814701c21c5c1008073297e4fbc3648033004a09cc0b98b0b0312229c5ac86f116b9041e08680f502ae1c04b85844f27ea041c1bb836b0dd201cc1c48941018a02aa083c10d02ae5c2c9fa844f0e0203d423e8133020e00ac062894101320e2415c834f04021b0c364802d05de05643308284820f) (q (ReplayFast.packedGroup 6 0x52f2000d0432196437c00386550002005a003d0df000e432c00f90bd05f6437c01486bd21d2432c02d90168053437c00390cb003e42f49b190ad004a120c36a94df01862d5a00fc43f002f4d8c2c44007a1be006400b8efd2196009c05b8065003e162485e93f327fa001c00e8141205a089c287812302ce41742cd90e721121b5401484771ee2269a00fc019016e017200bd0df0032002482186a5016e000400b805d2179005e86f904300121a940008efd2196009c21f801d0b12048c0b3862927fa001c9f794bf28ba439c00b82bf20ba400c12b87d717562e9437890ea8003432c30086570ca21954329800120e643a485e90ed061612dc282801e800f015400e812302ce001c299406584160b44000405d891e038202dc4bb0029014628c82b2808f127c00a401d806600745b3403380120082018c20b001a1b0c36490c5032200941138225209e045c833402ba09e2284833401fa7e24fa4023401d83120052003d45d0d05000600380b7001a037c0048007003a025c08181b7000e00040068063041600ac00f80190d92194404b80ef002a4ae4a5f80508057003403193fd01dd0076003801d024604040c1401d800e025c0048001033a00542908b66800f00040038113001a082c0038037297e015c0048001016e0174211801d0056491c32e83090db20404061813707060e14a1981b7063a0c5c0b492b903fe0f4c0bf82e1051a51b2015c14d11fd007609180390da60e0c1c2862f06121a8c25381bd0d661bf496f80c52c9a062c019400780ae090c105800d0002001c361865127fa0d3a003c20b00b64ff4329865727de001400393f328ba015c091802b002a003401880090002008c16c801d11fe0e0c1c285a32e3646e44678295272604b41548315017e175c25c817280b7082c02b8123002a00340188009000200f403083030612289402d8383064a4d842994061807a23fc02f904d041a419202fc4b708b2429a02dc2b9018e08648278459209901460128b0b04a604ac82784b720ad00c601880b7001a009402b86c9042900c634280090002082c315800d00ae52fca298673024612bc11e8a250ca200c4a5084790a661b54259853904c64f2c08081b6809b0a5c1f98295074a08fc97e874e805f0c7c0978382800301449ee95db00020184028802f009a00c4050800500be016a01cc00d0071017eb6e818f08a2017a02dd3dd030a0cbc5068778809b0004028804d020208e2026c20b00c20004026802f03b20774ae182e90bea066c9aa9761001a12ba026c0132afa525454e4001841601840008051005e4f7402d80130012025c09e8057024614340b795db058e0e0cab2804c80b7014402d93dd2bb5016e028802f00b6015c02f405b8012048c105806100020e0c1c2805b0a3e04b40b781b725be27e202dc06100a200bc02f820b070a0ba4175838327ba4b64056805b07ea02d43bc8475214641ac86d902720fe09fc2788b12809b01ec17d804d0a91018602893dd2bea28ec23a905280b7016c1f980ac80bf003414540578012159a028c20b0caa19cc315800d005e02149ac865505f652bc34c93dd0416015c47f85d7001219cc9e992d90bee18944598015015e12ec9c88243003a082c1c180ad03f63bc435d8afd210500be10593ff27ba02dc01780130012025c16c806109320312017c02f093a125ca5f93dd05b202dcafa8a3b0012018402f9052805f00bc00686d2805f4f7410595db05b2196ca23944129be014403285f70c6e3c3cafa800d00121bbc0808383070a1aec07492e30a2e01d4585802f054a077a032c4f5288101862b394bf1e1e52f202fc02f08d6290a017d75d005e4852011c16d0046185c104405d80ba087c823821d20fd01768249093043641d2017c0d720f9005e137827103b5005600a80171d2e00bc6f8840b1c46017474c84110ffa23c41b983f11b7634e41898cea80bb01740918017002a00bc6f8840b1c463a5c0068411048607ac478837305be3a746dd832b066e34e437881e523bd00be004819d002e00bc006856702a231ac02f8451031e064c675405f80ba00241648017001a00bc2b3815118d63a5c0ce86f5057a064c380967d19d5017600b800d005e00242b381510246067400a8be303a206d402e40179ca6017c00a8b5f0372002400b405f802a003402f81c900120b34352405f98d6394c00484be80bb2f4c560404182ca2d9a017c0150033003407540158202002400c819d1ca606640cf836116be33ac635813914e200546bc8e890ade36ea00cc10b1d39005e1658bec801b010408180f50012004c00c80c900a6003401781a504c21b3c00b805d00be005c08183f52aca0634a73832306a64d6c116405d801a014c06481f903fe114c4a1837e805f00bc0098009008200640068053019203d406e805d03f2280c0bd81ff08a64ed401880e70d8a250c034405d81ba00bc009800900820064013800d0192040c0b580f500c259342b3887f00ba1452030c02f0026002402080190192040c07a806110fe063413a96a5073e1d344b4804b01f6010402989f70d96518a030c0c90016225a017c0130012010400c80c9020606c409b88c303f200bc03080650acd01a61bf87ff2135019601380c902d6004c4de80e480c301040a783f5002606c40fc8009001a014c07a81a50d9e005c02fc37f2e5a) (ReplayFast.packedGroup 5 0x1e0048013001a007cb1c83830252001c150401f8012004c0068f01003e0084094812127fe0a82010c33505e61c4407693fd0541007e004800d07060e141fa89d50e224ff417d80ee802b004c00a956500120e0c09481d321210056001800d00c62d9c24290bf002a511c45790d10976403200cc0030026005c00c8b67003a1214a7390b08033004c00b800900a6040c006812d070604a400c82a0800f003436193ff000d0066006800903aa052c2ab40178006042c0048053001a015c28c80372aca04941c1812905721e249ca94bf0ac10006004800d01d6000402b812d01b1004e0088101082200340048013048a05441e68041081e0fb401781052085004e00180d500350046004800f800a002e00185af168500165728003802e000c009800f0711000e019800502021b24001800f002600f406280c3004a016400c801100160ae4113801f004235d4129904f209a11648254021802604e47788aab11fa1cc200fc0030026003c04b8005018a030c008800b0572089c01086c9004a00f4080810b0d86033c338820b001255f404092b500fa0054327810f0592007c129861f05560702010c0050d92009400980c3018a003c01e81010d86000c004822504460ae4200800b0d4a55f400a8ba104a6007e827805f2099006600980c3018a003c001800908fa1a9400c82250572002e0a2814901fa002c810813120450066004847d0d4a001436480250026003c01e86c30006082c00c80fd2062051415c8227003e00ac862401f8906418c82588a1214d0066004847d0d4a004c06180c50016011c0078013007a00140018031013900160078013069d000e00b8003001e004c00286c3069d0016009800f002e0d3c0018019084e005c009800f0dd20af406180c5002a00f400486c90202009401080230d4a007c1628005014e012c09c948d00c231fc0cc8574804700840018101001e00240098083010252842c380610cae0192010c0970202015c00780090026559409d81290571007e3a182670589005e00980850007004c00783890186537c062809700ae0c9c36980cf0d0a0304001849b024d003e00780130a4d0046004803a801f00240ce8013018a020400c8027002e003c25080970012004425280ff2eaa013a008c013018600240f480110045006600481230041005e009841501950046024936e801f004c0694007802a001c91b800f2485001e29280112475000600680190002001c8658467215a199c05c80090ace145c87693552596005a003c0010032199c05c865f004e432c77e90ed08ce42b400380178e3e43aa003c5f50c020024aad86fd0ace10d40f18271092e))) (q (ReplayFast.packedGroup 4 0x4cc008800d01c2298c00480c906e603e40474005801206740058015001a002400280070ace037a003c0c9000d0016001801116da0054003800316ca002c001800d0192009c06f8535002a0d2417e80090de20d044038199164e223c00281ff0ee20144079873b006a199c479809e8023002c00681e302160382005c013001600040f980108027000c0918b668023000c00581230206150c008400b8006048c00580670059002e005810300090046008801b020a000c5b340118e2e002409a801d232a1a64a2380388003000c0008011008a04040048017081603e450780130e021e4200bc001002204041f780090919004e000965b00230044000800d0026018c01f804303a9004e008800d01d6080c00086c3014a03bc9fe86530cae0244009810303aa09a2009c0030002013400940118006002400881b70032015c0918009000200341fb818d2aca00dc1c1812905724d8c05b801701c1006602b81230002146443f800300220a6a009c0030012004a008c0530021004e1c1812900e10006009800d0012000408083f101d61234ab28056802b000c5a1400780060ada000c0030026006c0298103001a00240138001021600640038057019e0634ab28051073a0e4c1c18129057208143c440078006006400a800716ce007424286992161) (q (ReplayFast.packedGroup 1 0x2400081f3001e000c00380092aca2d9c0ce800b04262c9c29e8b648017000c004819d000207cc0fb4007800600445b640058016000c00281010002) (ReplayFast.packedGroup 0 0x18005166a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35396 : (runProg 6 (evenMask 217) (s35396,get4 s35396 0) p35396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h60 h63 h64 h68 h80 h88 h100 h103 h106 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R (R Z6729 u4 4) u68 68),(R u1 Z3 1)⟩,⟨Z983,(R (R Z4468 u63 63) u127 127),(R Z7645 u88 88),Z983⟩,⟨(R u16 Z1623 16),Z5060,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),(R (R Z5652 u63 63) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z288,Z3863,(R (R (R Z6824 u4 4) u68 68) u88 88),Z288⟩,⟨Z1155,Z4702,(R Z7781 u64 64),Z1155⟩,⟨Z1930,Z5194,Z1930,Z1930⟩,⟨(R u113 Z2726 113),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R Z4092 u103 103),(R Z6974 u88 88),Z512⟩,⟨Z1368,(R Z4802 u8 8),Z1368,Z1368⟩,⟨Z2198,Z5314,Z2198,Z2198⟩,⟨(R (R Z2995 u106 106) u124 124),Z6030,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z722,Z4236,(R Z7291 u64 64),Z722⟩,⟨(R Z1463 u124 124),Z4924,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2314 109),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3433,(R Z6448 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R (R Z6755 u4 4) u68 68),(R u65 Z34 65)⟩,⟨Z1017,(R Z4527 u106 106),(R Z7675 u88 88),Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5083,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5681 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,(R Z3980 u8 8),(R (R Z6841 u4 4) u68 68),Z328⟩,⟨Z1203,(R Z4740 u8 8),Z7830,Z1203⟩,⟨Z1966,Z5224,Z1966,Z1966⟩,⟨(R u120 Z2773 120),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z548,Z4130,(R Z7035 u64 64),Z548⟩,⟨Z1393,(R (R Z4830 u8 8) u103 103),Z1393,Z1393⟩,⟨Z2231,Z5358,Z2231,Z2231⟩,⟨(R u60 Z3055 60),(R Z6124 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z790 16),Z4280,(R Z7396 u64 64),(R u16 Z790 16)⟩,⟨(R u93 Z1491 93),Z4955,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z5537,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,Z6504,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R (R Z6776 u4 4) u68 68),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R Z4572 u100 100),Z7706,(R u93 Z1083 93)⟩,⟨Z1770,(R Z5128 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2578 49),(R Z5717 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4011 u8 8) u100 100),(R (R Z6857 u4 4) u68 68),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R (R Z4760 u8 8) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,Z5253,Z1999,Z1999⟩,⟨(R u120 Z2869 120),(R (R Z5974 u4 4) u68 68),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z568,(R Z4162 u106 106),Z7152,Z568⟩,⟨Z1416,(R Z4857 u8 8),Z1416,Z1416⟩,⟨(R u60 Z2248 60),(R (R Z5411 u63 63) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6220,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z905,Z4336,Z7546,Z905⟩,⟨(R u29 Z1507 29),(R Z4984 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R (R (R Z5571 u63 63) u106 106) u127 127),Z2382,Z2382⟩,⟨Z3545,Z6560,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,(R (R Z6807 u4 4) u68 68),(R u65 Z233 65)⟩,⟨Z1121,(R Z4631 u103 103),Z7743,Z1121⟩,⟨Z1824,(R Z5158 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R (R Z5742 u63 63) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,(R (R (R Z4047 u8 8) u63 63) u127 127),(R (R Z6874 u4 4) u68 68),Z475⟩,⟨Z1336,(R Z4779 u8 8),Z1336,Z1336⟩,⟨(R u45 Z2084 45),(R (R Z5284 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R (R Z5998 u4 4) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4203,Z7224,(R (R Z617 u68 68) u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z4884 u8 8) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z5456 u103 103),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3306,Z6382,Z3306,Z3306⟩⟩,⟨⟨Z934,Z4403,(R Z7596 u64 64),Z934⟩,⟨(R u29 Z1554 29),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,Z5606,Z2473,Z2473⟩,⟨Z3581,Z6664,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R (R Z6736 u4 4) u68 68) u88 88),(R u65 Z21 65)⟩,⟨Z988,(R Z4487 u106 106),(R (R Z7659 u64 64) u88 88),Z988⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5065 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z5656 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3873,(R (R (R (R Z6828 u4 4) u64 64) u68 68) u88 88),Z292⟩,⟨Z1170,(R (R Z4707 u63 63) u127 127),(R Z7795 u64 64),Z1170⟩,⟨Z1943,Z5203,Z1943,Z1943⟩,⟨Z2753,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2753,Z2753⟩⟩,⟨⟨Z529,Z4102,Z6987,Z529⟩,⟨Z1378,(R Z4811 u8 8),Z1378,Z1378⟩,⟨Z2211,(R (R Z5326 u63 63) u127 127),Z2211,Z2211⟩,⟨Z2999,Z6062,Z2999,Z2999⟩⟩,⟨⟨(R Z771 u80 80),Z4248,(R Z7320 u88 88),(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),(R Z4930 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R (R Z5508 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,(R Z6460 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R (R Z6759 u4 4) u68 68),(R u1 Z43 1)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4536,(R (R Z7684 u64 64) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1727,Z5093,Z1727,Z1727⟩,⟨(R u113 Z2551 113),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,(R Z3988 u8 8),(R (R Z6845 u4 4) u68 68),Z334⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4744 u8 8) u106 106),(R Z7841 u64 64),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1970,Z5230,Z1970,Z1970⟩,⟨Z2778,Z5855,Z2778,Z2778⟩⟩,⟨⟨Z555,Z4138,Z7100,Z555⟩,⟨Z1400,(R Z4838 u8 8),Z1400,Z1400⟩,⟨Z2236,Z5367,Z2236,Z2236⟩,⟨(R u60 Z3062 60),Z6136,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4308,(R Z7500 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z4961,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z5544 u100 100) u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3501,Z6523,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R (R Z6795 u4 4) u68 68),(R u65 Z125 65)⟩,⟨Z1098,(R Z4590 u103 103),Z7715,Z1098⟩,⟨Z1789,(R Z5138 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z5723,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4019 u8 8) u103 103),(R (R Z6861 u4 4) u68 68),(R u1 Z408 1)⟩,⟨Z1307,(R (R (R Z4767 u8 8) u63 63) u127 127),Z1307,Z1307⟩,⟨Z2032,(R Z5260 u103 103),Z2032,Z2032⟩,⟨(R u120 Z2877 120),(R (R (R Z5981 u4 4) u68 68) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4172,Z7160,(R u16 Z577 16)⟩,⟨(R u60 Z1420 60),(R (R (R Z4861 u8 8) u100 100) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),Z5426,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3180 u64 64),Z6255,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z920,Z4350,Z7564,Z920⟩,⟨(R u93 Z1527 93),Z4991,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z5579,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3551,Z6584,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z266,Z3813,(R (R Z6811 u4 4) u68 68),Z266⟩,⟨Z1138,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7752,Z1138⟩,⟨Z1832,(R Z5166 u103 103),Z1832,Z1832⟩,⟨(R u60 Z2637 60),(R (R Z5753 u100 100) u103 103),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z488,Z4054,(R (R (R Z6880 u4 4) u64 64) u68 68),Z488⟩,⟨Z1347,(R Z4785 u8 8),Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R Z5290 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2939 113),(R (R Z6006 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4215 u100 100),Z7239,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1441,(R Z4896 u8 8),Z1441,Z1441⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5463 u63 63) u127 127),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3318,Z6392,Z3318,Z3318⟩⟩,⟨⟨Z959,Z4427,Z7621,Z959⟩,⟨(R u29 Z1565 29),(R Z5030 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),(R Z5612 u100 100),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3594,(R Z6688 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z6743 u4 4) u68 68),(R u65 Z25 65)⟩,⟨Z993,(R (R Z4511 u63 63) u127 127),(R Z7665 u88 88),Z993⟩,⟨(R (R Z1657 u80 80) u88 88),Z5071,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R Z5665 u100 100) u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3877,(R (R Z6832 u4 4) u68 68),Z296⟩,⟨Z1193,(R (R Z4732 u63 63) u127 127),(R Z7807 u64 64),Z1193⟩,⟨Z1949,Z5209,Z1949,Z1949⟩,⟨(R Z2757 u56 56),Z5809,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z539,Z4116,Z7006,Z539⟩,⟨Z1383,(R (R Z4818 u8 8) u103 103),Z1383,Z1383⟩,⟨Z2219,Z5341,Z2219,Z2219⟩,⟨Z3045,Z6084,Z3045,Z3045⟩⟩,⟨⟨Z776,Z4254,Z7346,Z776⟩,⟨(R u29 Z1483 29),(R (R Z4936 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z5522 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z6474 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R (R Z6766 u4 4) u68 68),(R u65 Z67 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R Z4550 u63 63) u127 127),Z7694,(R (R Z1040 u68 68) u88 88)⟩,⟨Z1737,(R (R Z5101 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R (R Z5701 u63 63) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3994 u8 8),(R (R Z6849 u4 4) u68 68),(R Z348 u103 103)⟩,⟨Z1254,(R Z4751 u8 8),(R Z7852 u64 64),Z1254⟩,⟨Z1974,(R Z5237 u100 100),Z1974,Z1974⟩,⟨Z2803,(R (R Z5954 u4 4) u68 68),Z2803,Z2803⟩⟩,⟨⟨Z559,Z4146,(R (R Z7117 u64 64) u88 88),Z559⟩,⟨Z1408,(R Z4844 u8 8),Z1408,Z1408⟩,⟨Z2240,(R Z5376 u100 100),Z2240,Z2240⟩,⟨(R u60 Z3072 60),Z6152,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4318,(R Z7506 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z4973,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z5553,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3527,Z6535,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R (R Z6799 u4 4) u68 68),(R u65 Z129 65)⟩,⟨Z1107,Z4603,Z7721,Z1107⟩,⟨(R (R Z1813 u100 100) u103 103),Z5142,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),(R Z5730 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4024 u8 8) u106 106),(R (R Z6865 u4 4) u68 68),(R u65 Z441 65)⟩,⟨Z1323,(R Z4771 u8 8),Z1323,Z1323⟩,⟨(R (R Z2053 u8 8) u56 56),Z5266,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z5986 u4 4) u68 68),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z594,(R (R Z4185 u63 63) u127 127),Z7170,Z594⟩,⟨Z1424,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z1424,Z1424⟩,⟨(R u60 Z2256 60),Z5438,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3204,(R Z6354 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z924,Z4363,(R Z7571 u88 88),Z924⟩,⟨(R u93 Z1531 93),(R Z5002 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z5588 u100 100),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,Z6612,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z276,Z3821,(R (R Z6816 u4 4) u68 68),Z276⟩,⟨(R Z1143 u88 88),(R Z4667 u106 106),(R Z7762 u64 64),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5176 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2667 120),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z499,Z4064,(R Z6916 u64 64),Z499⟩,⟨Z1354,(R (R Z4789 u8 8) u100 100),Z1354,Z1354⟩,⟨Z2156,(R (R (R Z5297 u63 63) u106 106) u127 127),Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R (R Z6014 u4 4) u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z671,Z4220,(R Z7256 u64 64),Z671⟩,⟨Z1447,Z4905,Z1447,Z1447⟩,⟨(R u45 Z2301 45),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,Z6408,Z3333,Z3333⟩⟩,⟨⟨Z968,(R Z4444 u106 106),Z7630,Z968⟩,⟨(R u93 Z1582 93),(R Z5040 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2487 u80 80),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3614,Z6704,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R (R Z6748 u4 4) u68 68),(R u65 Z29 65)⟩,⟨Z1000,Z4519,(R Z7669 u88 88),Z1000⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5075,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R Z5672 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,(R Z3974 u8 8),(R (R Z6837 u4 4) u68 68),Z300⟩,⟨(R Z1198 u88 88),(R Z4736 u8 8),Z7820,(R Z1198 u88 88)⟩,⟨Z1957,Z5216,Z1957,Z1957⟩,⟨Z2768,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2768,Z2768⟩⟩,⟨⟨Z544,Z4122,Z7020,Z544⟩,⟨Z1389,(R Z4826 u8 8),Z1389,Z1389⟩,⟨Z2224,Z5350,Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z6114,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4266,Z7381,(R u16 Z783 16)⟩,⟨(R u93 Z1487 93),Z4947,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z5531 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3472,(R Z6484 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R (R Z6771 u4 4) u68 68),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z4560 u100 100) u103 103),Z7698,(R u93 Z1070 93)⟩,⟨(R Z1761 u100 100),(R Z5119 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2574,(R (R Z5710 u100 100) u106 106),Z2574,Z2574⟩⟩,⟨⟨(R Z352 u103 103),(R Z4006 u8 8),(R (R Z6853 u4 4) u68 68),(R Z352 u103 103)⟩,⟨Z1278,(R Z4755 u8 8),Z1278,Z1278⟩,⟨Z1984,Z5242,Z1984,Z1984⟩,⟨(R u120 Z2820 120),(R (R Z5962 u4 4) u68 68),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z563,Z4155,Z7122,Z563⟩,⟨Z1412,(R Z4850 u8 8),Z1412,Z1412⟩,⟨Z2244,(R (R (R Z5396 u63 63) u103 103) u127 127),Z2244,Z2244⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6167 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z894,Z4327,Z7516,Z894⟩,⟨(R u29 Z1503 29),Z4980,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R Z5561 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3533,Z6544,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3767,(R (R Z6803 u4 4) u68 68),(R u65 Z221 65)⟩,⟨Z1116,(R (R Z4618 u63 63) u127 127),(R Z7731 u64 64),Z1116⟩,⟨Z1819,(R (R Z5150 u100 100) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z5736 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,(R Z4042 u8 8),(R (R Z6869 u4 4) u68 68),Z459⟩,⟨Z1330,(R Z4775 u8 8),Z1330,Z1330⟩,⟨Z2071,(R Z5278 u106 106),Z2071,Z2071⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z5993 u4 4) u68 68),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4190,Z7209,(R (R Z612 u68 68) u80 80)⟩,⟨(R u60 Z1428 60),(R (R (R Z4876 u8 8) u103 103) u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2260,(R Z5444 u100 100),Z2260,Z2260⟩,⟨Z3208,Z6366,Z3208,Z3208⟩⟩,⟨⟨Z930,Z4374,Z7583,Z930⟩,⟨(R u93 Z1535 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2456 u64 64),Z5599,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,Z6640,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z284,Z3854,(R (R (R Z6820 u4 4) u68 68) u88 88),Z284⟩,⟨(R Z1147 u88 88),(R (R (R Z4672 u63 63) u106 106) u127 127),Z7773,(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5182 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R (R Z5772 u100 100) u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4078,Z6954,(R Z508 u106 106)⟩,⟨Z1358,(R Z4797 u8 8),Z1358,Z1358⟩,⟨Z2160,Z5305,Z2160,Z2160⟩,⟨Z2979,(R (R Z6022 u4 4) u68 68),Z2979,Z2979⟩⟩,⟨⟨(R Z718 u80 80),(R Z4227 u106 106),Z7280,(R Z718 u80 80)⟩,⟨Z1456,Z4915,Z1456,Z1456⟩,⟨(R u45 Z2307 45),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3375,Z6432,Z3375,Z3375⟩⟩,⟨⟨Z972,Z4463,(R Z7638 u88 88),Z972⟩,⟨(R Z1604 u127 127),(R (R Z5050 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2508 113),Z5641,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,(R (R (R Z6719 u4 4) u68 68) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R (R Z6730 u4 4) u64 64) u68 68),(R u1 Z18 1)⟩,⟨Z984,Z4470,(R Z7649 u88 88),Z984⟩,⟨(R Z1628 u64 64),Z5062,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R Z5653 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3864,(R (R (R Z6825 u4 4) u68 68) u88 88),Z289⟩,⟨Z1158,Z4703,(R Z7786 u64 64),Z1158⟩,⟨Z1936,Z5195,Z1936,Z1936⟩,⟨Z2731,(R Z5781 u100 100),Z2731,Z2731⟩⟩,⟨⟨Z518,(R Z4094 u106 106),(R Z6975 u88 88),Z518⟩,⟨Z1369,(R Z4804 u8 8),Z1369,Z1369⟩,⟨Z2199,Z5316,Z2199,Z2199⟩,⟨(R (R Z2996 u106 106) u124 124),Z6046,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z724,Z4245,Z7315,Z724⟩,⟨(R Z1464 u124 124),Z4926,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z5498 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R Z6451 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3683,(R (R Z6756 u4 4) u68 68),Z35⟩,⟨Z1019,(R Z4528 u106 106),(R (R Z7677 u64 64) u88 88),Z1019⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5086,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z329,(R Z3982 u8 8),(R (R Z6842 u4 4) u68 68),Z329⟩,⟨Z1206,(R (R Z4741 u8 8) u100 100),(R Z7831 u64 64),Z1206⟩,⟨Z1967,Z5226,Z1967,Z1967⟩,⟨(R u120 Z2774 120),(R Z5845 u106 106),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z550,Z4132,Z7061,Z550⟩,⟨Z1394,(R (R Z4831 u8 8) u106 106),Z1394,Z1394⟩,⟨Z2232,(R (R Z5362 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u60 Z3056 60),Z6130,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4282 u103 103),(R Z7489 u88 88),(R u16 Z793 16)⟩,⟨(R u93 Z1492 93),(R Z4958 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R (R Z5541 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3496,Z6508,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R (R Z6778 u4 4) u64 64) u68 68),(R u1 Z102 1)⟩,⟨Z1091,(R Z4584 u100 100),Z7708,Z1091⟩,⟨Z1771,Z5129,Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z5718 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z4012 u8 8) u100 100),(R (R Z6858 u4 4) u68 68),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R (R Z4761 u8 8) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,(R (R Z5257 u63 63) u127 127),Z2001,Z2001⟩,⟨(R u120 Z2871 120),(R (R Z5976 u4 4) u68 68),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z569,(R Z4163 u106 106),Z7154,Z569⟩,⟨(R u60 Z1417 60),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2249,(R (R Z5417 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6222,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z906,(R Z4340 u103 103),Z7547,Z906⟩,⟨(R u29 Z1508 29),Z4986,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z5572,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3546,Z6562,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z244,Z3794,(R (R Z6808 u4 4) u68 68),Z244⟩,⟨Z1127,(R Z4643 u103 103),Z7745,Z1127⟩,⟨Z1826,Z5159,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z5745,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R Z6875 u4 4) u68 68),Z478⟩,⟨Z1342,(R Z4782 u8 8),Z1342,Z1342⟩,⟨(R u45 Z2089 45),(R (R Z5285 u103 103) u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2928 113),(R (R Z6000 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4204,(R Z7233 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1433 60),(R (R Z4887 u8 8) u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5457 u106 106),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u120 Z3310 120),Z6384,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z936,(R (R Z4418 u63 63) u127 127),Z7610,Z936⟩,⟨(R u29 Z1555 29),(R Z5022 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,(R (R Z5607 u63 63) u127 127),Z2475,Z2475⟩,⟨Z3583,Z6668,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z6737 u4 4) u68 68),(R u65 Z22 65)⟩,⟨Z989,Z4494,(R Z7661 u88 88),Z989⟩,⟨(R Z1654 u88 88),(R Z5066 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z5658,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z293,Z3874,(R (R Z6829 u4 4) u68 68),Z293⟩,⟨Z1186,(R (R Z4708 u63 63) u127 127),(R Z7796 u64 64),Z1186⟩,⟨Z1945,Z5206,Z1945,Z1945⟩,⟨Z2754,(R Z5800 u106 106),Z2754,Z2754⟩⟩,⟨⟨Z531,Z4104,(R Z6991 u64 64),Z531⟩,⟨Z1380,(R (R (R Z4812 u8 8) u63 63) u127 127),Z1380,Z1380⟩,⟨Z2212,Z5328,Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z6070,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4250 u63 63) u127 127),(R Z7332 u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),Z4931,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5511 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,(R Z6464 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R (R Z6761 u4 4) u68 68),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),Z4546,(R Z7685 u88 88),(R Z1037 u88 88)⟩,⟨Z1729,(R Z5094 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z5693,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,(R Z3990 u8 8),(R (R Z6846 u4 4) u68 68),Z340⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4746 u8 8),(R Z7842 u64 64),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1971,(R (R Z5234 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2780,(R (R Z5856 u63 63) u127 127),Z2780,Z2780⟩⟩,⟨⟨Z556,Z4140,(R Z7106 u64 64),Z556⟩,⟨Z1403,(R (R Z4839 u8 8) u100 100),Z1403,Z1403⟩,⟨Z2237,Z5368,Z2237,Z2237⟩,⟨(R u60 Z3066 60),Z6140,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4310 u63 63) u127 127),(R Z7501 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z4964,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R Z5545 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3503,Z6524,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R (R Z6796 u4 4) u68 68),(R u65 Z126 65)⟩,⟨Z1099,(R Z4592 u103 103),Z7716,Z1099⟩,⟨Z1791,Z5139,Z1791,Z1791⟩,⟨(R u49 Z2589 49),(R (R Z5724 u63 63) u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4020 u8 8) u103 103),(R (R (R Z6862 u4 4) u64 64) u68 68),(R u1 Z420 1)⟩,⟨Z1315,(R Z4768 u8 8),Z1315,Z1315⟩,⟨Z2035,(R Z5261 u106 106),Z2035,Z2035⟩,⟨(R u120 Z2878 120),(R (R (R Z5982 u4 4) u68 68) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z578 16),Z4182,Z7161,(R u16 Z578 16)⟩,⟨Z1421,(R (R Z4862 u8 8) u100 100),Z1421,Z1421⟩,⟨Z2253,Z5432,Z2253,Z2253⟩,⟨(R Z3181 u64 64),Z6280,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z921,Z4351,(R Z7565 u64 64),Z921⟩,⟨(R u93 Z1528 93),(R Z4994 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z5580 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3553,Z6588,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z267,Z3816,(R (R Z6812 u4 4) u68 68),Z267⟩,⟨Z1139,(R Z4652 u106 106),(R Z7753 u64 64),Z1139⟩,⟨Z1835,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1835,Z1835⟩,⟨(R u60 Z2648 60),(R (R Z5754 u100 100) u106 106),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z491,Z4056,(R (R (R Z6882 u4 4) u64 64) u68 68),Z491⟩,⟨Z1348,(R Z4786 u8 8),Z1348,Z1348⟩,⟨Z2145,(R (R (R Z5291 u63 63) u103 103) u127 127),Z2145,Z2145⟩,⟨Z2942,(R (R Z6008 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4216 u100 100),Z7240,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1442,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1442,Z1442⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R Z5464 u100 100),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3325,Z6396,Z3325,Z3325⟩⟩,⟨⟨Z960,Z4434,(R Z7622 u64 64),Z960⟩,⟨(R u29 Z1567 29),(R Z5034 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R Z5615 u100 100),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3595,Z6692,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R (R Z6745 u4 4) u68 68),(R u65 Z26 65)⟩,⟨Z994,(R (R Z4512 u63 63) u127 127),(R (R Z7666 u64 64) u88 88),Z994⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5072 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z5667 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z297,Z3878,(R (R Z6833 u4 4) u68 68),Z297⟩,⟨(R Z1195 u88 88),(R Z4733 u8 8),Z7813,(R Z1195 u88 88)⟩,⟨Z1951,Z5211,Z1951,Z1951⟩,⟨(R u120 Z2762 120),(R (R Z5810 u63 63) u127 127),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z541,(R (R Z4118 u63 63) u127 127),(R Z7008 u64 64),Z541⟩,⟨Z1384,(R (R Z4819 u8 8) u106 106),Z1384,Z1384⟩,⟨Z2220,(R Z5342 u100 100),Z2220,Z2220⟩,⟨(R (R Z3046 u124 124) u127 127),Z6088,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),Z4256,Z7351,(R u16 Z778 16)⟩,⟨(R u93 Z1484 93),Z4939,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z5524 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,(R Z6476 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R (R (R Z6767 u4 4) u68 68) u88 88),(R u65 Z68 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z4551 u63 63) u127 127),Z7695,(R (R Z1041 u68 68) u88 88)⟩,⟨Z1757,Z5104,Z1757,Z1757⟩,⟨(R u113 Z2556 113),(R (R Z5707 u63 63) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3998 u8 8),(R (R Z6850 u4 4) u68 68),(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),(R Z4752 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,(R Z5239 u103 103),Z1975,Z1975⟩,⟨Z2806,(R (R Z5956 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨Z560,Z4148,Z7119,Z560⟩,⟨Z1409,(R Z4847 u8 8),Z1409,Z1409⟩,⟨Z2241,(R Z5377 u100 100),Z2241,Z2241⟩,⟨(R (R u60 Z3073 60) u64 64),Z6154,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4319,(R Z7509 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z4974,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z5554,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3528,Z6536,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R (R Z6800 u4 4) u68 68),(R u65 Z130 65)⟩,⟨Z1108,Z4604,Z7724,Z1108⟩,⟨(R (R Z1814 u100 100) u103 103),Z5143,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4028 u8 8),(R (R Z6866 u4 4) u68 68),(R u65 Z446 65)⟩,⟨Z1327,(R Z4772 u8 8),Z1327,Z1327⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5267 u63 63) u127 127),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z5988 u4 4) u68 68),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z595,(R (R Z4186 u63 63) u127 127),Z7202,Z595⟩,⟨Z1425,(R (R Z4869 u8 8) u106 106),Z1425,Z1425⟩,⟨Z2257,Z5441,Z2257,Z2257⟩,⟨Z3205,(R Z6355 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z926,(R (R Z4366 u63 63) u127 127),(R Z7575 u88 88),Z926⟩,⟨(R u93 Z1532 93),(R Z5004 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z5593,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3568,Z6616,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z277,Z3823,(R (R (R Z6817 u4 4) u64 64) u68 68),Z277⟩,⟨(R Z1144 u88 88),(R Z4668 u106 106),Z7763,(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z502,Z4066,Z6948,Z502⟩,⟨Z1355,(R Z4790 u8 8),Z1355,Z1355⟩,⟨Z2157,Z5298,Z2157,Z2157⟩,⟨(R u60 Z2959 60),(R (R Z6016 u4 4) u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4223 u103 103),(R Z7264 u64 64),(R u16 Z682 16)⟩,⟨Z1450,Z4908,Z1450,Z1450⟩,⟨(R u45 Z2302 45),Z5476,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,Z6420,Z3335,Z3335⟩⟩,⟨⟨Z969,Z4450,(R Z7631 u64 64),Z969⟩,⟨(R u93 Z1590 93),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z5633 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,(R Z6711 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R (R (R Z6752 u4 4) u68 68) u88 88),(R u65 Z30 65)⟩,⟨Z1002,Z4520,(R Z7670 u88 88),Z1002⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5076,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5673 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z320,(R Z3976 u8 8),(R (R (R Z6838 u4 4) u64 64) u68 68),Z320⟩,⟨(R Z1199 u88 88),(R Z4737 u8 8),Z7821,(R Z1199 u88 88)⟩,⟨Z1960,Z5217,Z1960,Z1960⟩,⟨Z2769,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2769,Z2769⟩⟩,⟨⟨Z545,Z4124,(R Z7026 u64 64),Z545⟩,⟨Z1390,(R Z4827 u8 8),Z1390,Z1390⟩,⟨Z2225,(R (R Z5351 u63 63) u127 127),Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),Z6116,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z784 16),Z4270,(R Z7382 u64 64),(R u16 Z784 16)⟩,⟨(R u93 Z1488 93),Z4950,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z5533,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,(R Z6488 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3719,(R (R Z6772 u4 4) u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1076 93),(R (R Z4564 u100 100) u106 106),Z7701,(R u93 Z1076 93)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5122,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2575,(R Z5712 u100 100),Z2575,Z2575⟩⟩,⟨⟨Z383,(R Z4008 u8 8),(R (R Z6854 u4 4) u68 68),Z383⟩,⟨(R u93 Z1281 93),(R Z4757 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,Z5245,Z1987,Z1987⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z5964 u4 4) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z564,Z4156,Z7124,Z564⟩,⟨Z1413,(R (R Z4851 u8 8) u103 103),Z1413,Z1413⟩,⟨(R u60 Z2245 60),(R Z5398 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6168 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z897,Z4328,Z7517,Z897⟩,⟨(R u29 Z1504 29),(R Z4981 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3536,Z6548,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3769,(R (R Z6804 u4 4) u68 68),(R u65 Z226 65)⟩,⟨Z1117,(R (R Z4619 u63 63) u127 127),(R Z7732 u64 64),Z1117⟩,⟨Z1820,(R Z5151 u100 100),Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z469,(R Z4043 u8 8),(R (R Z6871 u4 4) u68 68),Z469⟩,⟨Z1332,(R (R Z4776 u8 8) u103 103),Z1332,Z1332⟩,⟨(R u120 Z2072 120),Z5279,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2893,(R (R Z5994 u4 4) u68 68),Z2893,Z2893⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4194,Z7210,(R (R Z613 u68 68) u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z4878 u8 8) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2261 60),Z5449,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3209,Z6368,Z3209,Z3209⟩⟩,⟨⟨Z931,Z4378,Z7585,Z931⟩,⟨(R u93 Z1536 93),(R (R Z5014 u100 100) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2466,(R Z5600 u103 103),Z2466,Z2466⟩,⟨Z3575,Z6656,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z285,Z3859,(R (R (R Z6821 u4 4) u68 68) u88 88),Z285⟩,⟨Z1148,(R (R Z4690 u63 63) u127 127),(R Z7775 u64 64),Z1148⟩,⟨(R Z1920 u103 103),(R (R Z5186 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R (R Z5773 u63 63) u100 100) u106 106) u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4080,Z6956,(R Z509 u106 106)⟩,⟨Z1359,(R (R (R Z4798 u8 8) u63 63) u127 127),Z1359,Z1359⟩,⟨Z2162,(R (R Z5306 u63 63) u127 127),Z2162,Z2162⟩,⟨Z2990,(R (R Z6024 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨(R Z719 u80 80),(R Z4228 u106 106),Z7284,(R Z719 u80 80)⟩,⟨Z1460,Z4916,Z1460,Z1460⟩,⟨(R u45 Z2308 45),(R Z5488 u106 106),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3385,Z6434,Z3385,Z3385⟩⟩,⟨⟨Z979,Z4464,(R Z7640 u88 88),Z979⟩,⟨Z1606,(R (R Z5056 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R (R Z5642 u63 63) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R (R Z6725 u4 4) u68 68),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z6734 u4 4) u68 68),(R u65 Z19 65)⟩,⟨Z985,(R Z4476 u100 100),(R Z7650 u88 88),Z985⟩,⟨Z1639,(R Z5063 u100 100),Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z5654,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3866,(R (R (R Z6826 u4 4) u68 68) u88 88),Z290⟩,⟨Z1167,Z4704,Z7788,Z1167⟩,⟨Z1937,Z5196,Z1937,Z1937⟩,⟨Z2734,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2734,Z2734⟩⟩,⟨⟨Z519,(R Z4096 u106 106),(R Z6979 u88 88),Z519⟩,⟨Z1370,(R (R Z4805 u8 8) u103 103),Z1370,Z1370⟩,⟨Z2209,(R Z5317 u100 100),Z2209,Z2209⟩,⟨(R Z2997 u106 106),Z6050,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u16 Z729 16),Z4246,Z7317,(R u16 Z729 16)⟩,⟨(R Z1465 u124 124),(R Z4927 u100 100),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2316 109),Z5501,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,(R Z6454 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R (R Z6757 u4 4) u68 68),(R u1 Z41 1)⟩,⟨Z1024,Z4534,(R Z7679 u88 88),Z1024⟩,⟨Z1712,(R (R Z5087 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z5687 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,(R Z3984 u8 8),(R (R Z6843 u4 4) u68 68),Z331⟩,⟨Z1212,(R Z4742 u8 8),(R Z7832 u64 64),Z1212⟩,⟨Z1968,(R Z5227 u103 103),Z1968,Z1968⟩,⟨(R u120 Z2775 120),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z551,Z4134,(R Z7067 u64 64),Z551⟩,⟨Z1395,(R Z4836 u8 8),Z1395,Z1395⟩,⟨Z2233,Z5364,Z2233,Z2233⟩,⟨(R u60 Z3060 60),Z6131,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4294,Z7490,(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),(R Z4959 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z5542 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3498,Z6512,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R (R Z6793 u4 4) u68 68),(R u1 Z103 1)⟩,⟨Z1095,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7709,Z1095⟩,⟨Z1772,(R Z5130 u103 103),Z1772,Z1772⟩,⟨(R u49 Z2586 49),Z5719,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z4015 u8 8),(R (R Z6859 u4 4) u68 68),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1299 93),(R Z4763 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,(R Z5258 u100 100),Z2030,Z2030⟩,⟨(R u120 Z2872 120),(R (R Z5978 u4 4) u68 68),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4164 u106 106),Z7156,(R u16 Z571 16)⟩,⟨Z1418,(R (R Z4859 u8 8) u100 100),Z1418,Z1418⟩,⟨(R u60 Z2250 60),Z5420,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3158,Z6224,Z3158,Z3158⟩⟩,⟨⟨Z907,(R Z4343 u106 106),Z7549,Z907⟩,⟨(R u29 Z1509 29),Z4989,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),Z5575,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3547,Z6564,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z247,Z3795,(R (R Z6809 u4 4) u68 68),Z247⟩,⟨Z1128,(R Z4644 u103 103),(R Z7747 u64 64),Z1128⟩,⟨Z1829,Z5160,Z1829,Z1829⟩,⟨Z2626,(R (R Z5746 u63 63) u127 127),Z2626,Z2626⟩⟩,⟨⟨Z483,Z4050,(R (R Z6876 u4 4) u68 68),Z483⟩,⟨Z1344,(R (R (R Z4783 u8 8) u63 63) u127 127),Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R Z5286 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R (R Z6002 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4210,(R Z7235 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1434,(R (R (R (R Z4888 u8 8) u63 63) u106 106) u127 127),Z1434,Z1434⟩,⟨(R (R Z2291 u106 106) u124 124),Z5458,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6388,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z941,Z4422,Z7614,Z941⟩,⟨(R u29 Z1556 29),Z5027,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2478,(R (R Z5610 u100 100) u106 106),Z2478,Z2478⟩,⟨Z3589,Z6676,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z6741 u4 4) u68 68),(R u65 Z23 65)⟩,⟨Z990,Z4507,(R Z7662 u88 88),Z990⟩,⟨(R Z1655 u80 80),Z5067,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),(R (R Z5662 u63 63) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z294,Z3875,(R (R Z6830 u4 4) u68 68),Z294⟩,⟨Z1187,(R (R Z4730 u63 63) u127 127),Z7801,Z1187⟩,⟨Z1946,(R (R Z5207 u63 63) u127 127),Z1946,Z1946⟩,⟨(R Z2755 u56 56),(R (R (R Z5801 u63 63) u106 106) u127 127),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z532,Z4114,(R Z7000 u64 64),Z532⟩,⟨Z1381,(R Z4815 u8 8),Z1381,Z1381⟩,⟨Z2217,(R Z5330 u100 100),Z2217,Z2217⟩,⟨Z3019,Z6080,Z3019,Z3019⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4251 u63 63) u127 127),(R Z7341 u88 88),(R Z773 u80 80)⟩,⟨(R u29 Z1477 29),Z4932,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,(R Z6468 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R (R (R Z6763 u4 4) u64 64) u68 68),(R u1 Z45 1)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4547,(R (R Z7686 u64 64) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1735,Z5096,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z5696,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,(R Z3991 u8 8),(R (R (R Z6847 u4 4) u64 64) u68 68),Z343⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4749 u8 8),Z7849,(R (R Z1226 u8 8) u56 56)⟩,⟨Z1972,Z5235,Z1972,Z1972⟩,⟨Z2785,(R (R Z5862 u63 63) u127 127),Z2785,Z2785⟩⟩,⟨⟨Z557,Z4142,(R Z7111 u88 88),Z557⟩,⟨Z1406,(R Z4840 u8 8),Z1406,Z1406⟩,⟨Z2238,Z5371,Z2238,Z2238⟩,⟨(R u60 Z3067 60),Z6148,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4314,(R Z7503 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z4965 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R Z5546 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3505,Z6528,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R (R Z6797 u4 4) u68 68),(R u65 Z127 65)⟩,⟨Z1101,(R Z4595 u106 106),(R Z7717 u64 64),Z1101⟩,⟨Z1811,(R Z5140 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R Z5726 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4022 u8 8) u106 106),(R (R Z6863 u4 4) u68 68),(R u65 Z434 65)⟩,⟨Z1321,(R Z4769 u8 8),Z1321,Z1321⟩,⟨Z2041,Z5262,Z2041,Z2041⟩,⟨(R u120 Z2880 120),(R (R (R Z5983 u4 4) u68 68) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4183,Z7168,(R u16 Z584 16)⟩,⟨(R u60 Z1422 60),(R (R Z4863 u8 8) u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2254 60),(R Z5433 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3182 u64 64),Z6350,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z922,Z4352,(R Z7567 u88 88),Z922⟩,⟨(R u93 Z1529 93),Z4997,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2397 45),(R (R Z5586 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3563,Z6604,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3817,(R (R Z6813 u4 4) u68 68),(R Z270 u8 8)⟩,⟨Z1140,(R Z4655 u106 106),(R Z7758 u64 64),Z1140⟩,⟨(R Z1844 u4 4),(R Z5172 u106 106),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2651 u56 56),(R Z5755 u100 100),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z496,Z4058,(R (R (R Z6883 u4 4) u64 64) u68 68),Z496⟩,⟨Z1349,(R Z4787 u8 8),Z1349,Z1349⟩,⟨Z2150,(R Z5292 u106 106),Z2150,Z2150⟩,⟨Z2946,(R (R Z6010 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4218,Z7242,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1444,Z1444⟩,⟨(R u45 Z2297 45),(R (R Z5466 u100 100) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,(R Z6402 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z962,Z4435,Z7628,Z962⟩,⟨(R u93 Z1580 93),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3596,Z6696,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R (R Z6746 u4 4) u68 68),(R u65 Z27 65)⟩,⟨Z996,(R Z4514 u100 100),(R Z7667 u88 88),Z996⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5073,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5670 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3879,(R (R Z6834 u4 4) u68 68),Z298⟩,⟨(R Z1196 u88 88),(R Z4734 u8 8),(R Z7816 u64 64),(R Z1196 u88 88)⟩,⟨Z1954,Z5213,Z1954,Z1954⟩,⟨(R u120 Z2763 120),(R (R Z5816 u63 63) u127 127),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z542,(R (R Z4119 u63 63) u127 127),Z7011,Z542⟩,⟨Z1385,(R Z4821 u8 8),Z1385,Z1385⟩,⟨Z2222,(R Z5345 u106 106),Z2222,Z2222⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6100 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z780 16),Z4258,Z7368,(R u16 Z780 16)⟩,⟨(R u93 Z1485 93),Z4940,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z5526,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R Z6478 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z6769 u4 4) u68 68),(R u65 Z69 65)⟩,⟨Z1042,(R (R Z4552 u63 63) u127 127),(R Z7696 u64 64),Z1042⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5114 u63 63) u127 127),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2557 113),(R Z5708 u100 100),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z3999 u8 8),(R (R Z6851 u4 4) u68 68),(R Z350 u103 103)⟩,⟨(R u29 Z1260 29),(R Z4753 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1976,(R Z5240 u106 106),Z1976,Z1976⟩,⟨(R Z2810 u56 56),(R (R Z5958 u4 4) u68 68),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z561,(R Z4151 u100 100),Z7120,Z561⟩,⟨Z1410,(R (R (R Z4848 u8 8) u63 63) u127 127),Z1410,Z1410⟩,⟨Z2242,(R (R (R Z5381 u63 63) u100 100) u127 127),Z2242,Z2242⟩,⟨(R (R u60 Z3075 60) u64 64),Z6156,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4322,(R (R Z7511 u64 64) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z4978 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),(R (R Z5558 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3530,Z6538,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3764,(R (R Z6801 u4 4) u68 68),(R Z139 u68 68)⟩,⟨Z1111,Z4615,Z7727,Z1111⟩,⟨(R Z1815 u100 100),Z5146,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2604 113),(R Z5732 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u8 8),(R (R Z6867 u4 4) u68 68),(R u65 Z447 65)⟩,⟨Z1328,(R Z4773 u8 8),Z1328,Z1328⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z5276 u63 63) u100 100) u127 127),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z5990 u4 4) u68 68),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z601,(R (R Z4187 u63 63) u127 127),(R Z7203 u88 88),Z601⟩,⟨(R u60 Z1426 60),(R Z4874 u8 8),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2258 60),(R (R Z5442 u63 63) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3206,(R Z6356 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z927,(R (R Z4367 u63 63) u127 127),(R Z7576 u88 88),Z927⟩,⟨(R u93 Z1533 93),Z5006,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R (R Z5597 u63 63) u127 127),Z2435,Z2435⟩,⟨Z3569,Z6620,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z281,Z3825,(R (R (R Z6818 u4 4) u68 68) u88 88),Z281⟩,⟨(R Z1145 u88 88),(R (R (R Z4670 u63 63) u106 106) u127 127),(R Z7767 u64 64),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),Z5178,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,Z4070,Z6950,Z506⟩,⟨Z1356,(R (R Z4792 u8 8) u106 106),Z1356,Z1356⟩,⟨Z2158,Z5301,Z2158,Z2158⟩,⟨(R u60 Z2962 60),(R (R Z6018 u4 4) u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z696,(R Z4224 u103 103),(R Z7271 u64 64),Z696⟩,⟨Z1451,Z4910,Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R (R Z5480 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,Z6426,Z3337,Z3337⟩⟩,⟨⟨Z970,Z4451,(R Z7635 u88 88),Z970⟩,⟨(R u93 Z1591 93),Z5042,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R (R Z6714 u4 4) u68 68),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R (R Z6753 u4 4) u68 68),(R u65 Z31 65)⟩,⟨Z1004,(R Z4524 u103 103),(R Z7671 u88 88),Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5077,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z5675,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z3978 u8 8),(R (R Z6839 u4 4) u68 68),(R Z321 u8 8)⟩,⟨Z1200,(R Z4738 u8 8),(R Z7822 u64 64),Z1200⟩,⟨Z1962,Z5220,Z1962,Z1962⟩,⟨(R u120 Z2771 120),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z546,Z4126,Z7028,Z546⟩,⟨Z1391,(R (R Z4828 u8 8) u100 100),Z1391,Z1391⟩,⟨Z2229,Z5352,Z2229,Z2229⟩,⟨(R Z3051 u127 127),Z6118,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4276 u100 100),Z7385,(R u16 Z787 16)⟩,⟨(R u93 Z1489 93),(R (R Z4951 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z5534 u103 103),Z2329,Z2329⟩,⟨Z3489,(R (R Z6492 u64 64) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R (R Z6773 u4 4) u68 68),Z88⟩,⟨(R u93 Z1077 93),(R Z4568 u100 100),Z7703,(R u93 Z1077 93)⟩,⟨(R Z1763 u106 106),Z5125,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2576 49),(R Z5715 u100 100),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4009 u8 8) u100 100),(R (R (R Z6855 u4 4) u64 64) u68 68),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1286 93),(R (R Z4758 u8 8) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,(R (R Z5246 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u120 Z2867 120),(R (R Z5966 u4 4) u68 68),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z565,(R Z4159 u103 103),Z7125,Z565⟩,⟨Z1414,(R (R Z4852 u8 8) u106 106),Z1414,Z1414⟩,⟨Z2246,(R Z5401 u106 106),Z2246,Z2246⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6188 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z898,(R Z4332 u100 100),Z7528,Z898⟩,⟨(R u29 Z1505 29),Z4982,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),(R Z5566 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3540,Z6552,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3773,(R (R (R Z6805 u4 4) u64 64) u68 68),(R u65 Z227 65)⟩,⟨Z1119,(R (R Z4620 u63 63) u127 127),Z7733,Z1119⟩,⟨Z1821,(R Z5152 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z5738,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,(R Z4044 u8 8),(R (R Z6872 u4 4) u68 68),Z471⟩,⟨Z1333,(R (R Z4777 u8 8) u106 106),Z1333,Z1333⟩,⟨(R u120 Z2076 120),Z5280,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u49 Z2895 49),(R (R Z5995 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z614 u80 80),Z4196,Z7212,(R Z614 u80 80)⟩,⟨Z1430,(R (R Z4881 u8 8) u103 103),Z1430,Z1430⟩,⟨(R u60 Z2262 60),(R (R Z5453 u63 63) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u120 Z3304 120),Z6376,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z932,(R Z4392 u103 103),(R Z7587 u64 64),Z932⟩,⟨Z1552,(R Z5015 u100 100),Z1552,Z1552⟩,⟨Z2467,(R Z5601 u106 106),Z2467,Z2467⟩,⟨Z3578,Z6660,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z286,Z3860,(R (R (R Z6822 u4 4) u68 68) u88 88),Z286⟩,⟨Z1149,(R (R Z4691 u63 63) u127 127),Z7776,Z1149⟩,⟨Z1924,(R (R Z5192 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z5774 u100 100),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4084 u100 100),(R Z6971 u88 88),(R Z510 u106 106)⟩,⟨Z1360,(R Z4799 u8 8),Z1360,Z1360⟩,⟨Z2189,(R (R Z5312 u63 63) u127 127),Z2189,Z2189⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R (R Z6026 u4 4) u64 64) u68 68),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4234,(R Z7286 u64 64),(R Z720 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z4920 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2312 45),(R Z5489 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3417,Z6436,Z3417,Z3417⟩⟩,⟨⟨Z980,(R (R Z4466 u63 63) u127 127),(R Z7641 u88 88),Z980⟩,⟨(R u16 Z1614 16),Z5057,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2510 113),Z5645,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R (R Z6726 u4 4) u68 68),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z6735 u4 4) u68 68),(R u65 Z20 65)⟩,⟨Z986,Z4479,(R Z7655 u88 88),Z986⟩,⟨Z1645,Z5064,Z1645,Z1645⟩,⟨(R u113 Z2515 113),(R Z5655 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3868,(R (R (R Z6827 u4 4) u68 68) u88 88),Z291⟩,⟨Z1169,(R (R Z4706 u63 63) u127 127),Z7794,Z1169⟩,⟨Z1940,Z5197,Z1940,Z1940⟩,⟨Z2744,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2744,Z2744⟩⟩,⟨⟨Z522,Z4100,(R Z6980 u88 88),Z522⟩,⟨Z1376,(R (R Z4806 u8 8) u106 106),Z1376,Z1376⟩,⟨Z2210,Z5322,Z2210,Z2210⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6054 u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z750,Z4247,(R Z7319 u64 64),Z750⟩,⟨(R u29 Z1471 29),(R Z4929 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R (R Z5502 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,(R Z6456 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R (R Z6758 u4 4) u68 68),(R u1 Z42 1)⟩,⟨Z1030,Z4535,(R Z7683 u88 88),Z1030⟩,⟨Z1723,Z5091,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z5688 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,(R Z3986 u8 8),(R (R Z6844 u4 4) u68 68),Z332⟩,⟨(R Z1223 u56 56),(R (R Z4743 u8 8) u103 103),Z7840,(R Z1223 u56 56)⟩,⟨Z1969,(R Z5228 u106 106),Z1969,Z1969⟩,⟨(R u120 Z2776 120),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z554,Z4136,(R Z7094 u64 64),Z554⟩,⟨Z1396,(R (R (R Z4837 u8 8) u63 63) u127 127),Z1396,Z1396⟩,⟨Z2235,(R Z5366 u106 106),Z2235,Z2235⟩,⟨(R u60 Z3061 60),Z6132,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4306,Z7495,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1494 93),Z4960,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R (R Z5543 u100 100) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,Z6521,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R (R Z6794 u4 4) u68 68) u88 88),(R u1 Z104 1)⟩,⟨Z1096,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7712,Z1096⟩,⟨Z1788,(R (R Z5137 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2587 49),Z5720,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,(R Z4016 u8 8),(R (R Z6860 u4 4) u68 68),Z406⟩,⟨Z1304,(R Z4766 u8 8),Z1304,Z1304⟩,⟨Z2031,Z5259,Z2031,Z2031⟩,⟨(R u120 Z2874 120),(R (R Z5980 u4 4) u68 68),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z572 16),Z4170,(R Z7157 u64 64),(R u16 Z572 16)⟩,⟨Z1419,(R (R (R Z4860 u8 8) u100 100) u103 103),Z1419,Z1419⟩,⟨Z2251,Z5422,Z2251,Z2251⟩,⟨(R Z3179 u64 64),Z6252,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z908,(R Z4344 u106 106),(R Z7556 u64 64),Z908⟩,⟨(R u29 Z1510 29),(R (R Z4990 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),(R (R Z5576 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3548,Z6572,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z257,Z3811,(R (R Z6810 u4 4) u68 68),Z257⟩,⟨Z1131,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7751,Z1131⟩,⟨Z1830,(R (R Z5164 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2628,(R (R Z5752 u63 63) u127 127),Z2628,Z2628⟩⟩,⟨⟨Z486,Z4052,(R (R (R Z6877 u4 4) u64 64) u68 68),Z486⟩,⟨Z1345,(R Z4784 u8 8),Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R Z5287 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R (R Z6004 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4212,(R Z7236 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1440,(R (R (R Z4893 u8 8) u63 63) u127 127),Z1440,Z1440⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z5459,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3317,Z6391,Z3317,Z3317⟩⟩,⟨⟨Z958,Z4426,Z7616,Z958⟩,⟨(R u29 Z1564 29),(R (R Z5028 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2482,(R Z5611 u100 100),Z2482,Z2482⟩,⟨Z3593,Z6680,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R (R Z6742 u4 4) u68 68),(R u65 Z24 65)⟩,⟨Z991,(R (R Z4510 u63 63) u127 127),(R Z7664 u88 88),Z991⟩,⟨(R (R Z1656 u80 80) u88 88),Z5068,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z5663 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z295,Z3876,(R (R Z6831 u4 4) u68 68),Z295⟩,⟨Z1190,(R (R Z4731 u63 63) u127 127),(R Z7802 u64 64),Z1190⟩,⟨Z1948,Z5208,Z1948,Z1948⟩,⟨(R Z2756 u56 56),(R (R Z5806 u63 63) u127 127),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z536,Z4115,Z7004,Z536⟩,⟨Z1382,(R (R Z4816 u8 8) u100 100),Z1382,Z1382⟩,⟨Z2218,Z5335,Z2218,Z2218⟩,⟨Z3041,Z6082,Z3041,Z3041⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4252 u63 63) u127 127),Z7344,(R Z774 u80 80)⟩,⟨(R u29 Z1479 29),Z4935,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2321 109),(R (R Z5520 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R Z6472 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R Z6765 u4 4) u68 68),(R u65 Z66 65)⟩,⟨(R Z1039 u68 68),Z4548,(R (R Z7687 u64 64) u88 88),(R Z1039 u68 68)⟩,⟨Z1736,Z5100,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R (R Z5697 u63 63) u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,(R Z3992 u8 8),(R (R Z6848 u4 4) u68 68),Z347⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4750 u8 8) u63 63) u127 127),(R Z7851 u64 64),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1973,Z5236,Z1973,Z1973⟩,⟨Z2787,(R (R Z5868 u63 63) u127 127),Z2787,Z2787⟩⟩,⟨⟨Z558,Z4144,(R Z7115 u88 88),Z558⟩,⟨Z1407,(R (R Z4841 u8 8) u103 103),Z1407,Z1407⟩,⟨Z2239,(R (R Z5372 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u60 Z3068 60),Z6149,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4316,(R Z7505 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R Z4971 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3506,(R Z6532 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R (R Z6798 u4 4) u68 68),(R u65 Z128 65)⟩,⟨Z1102,(R Z4596 u106 106),Z7720,Z1102⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5141 u106 106),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),(R Z5727 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4023 u8 8) u106 106),(R (R Z6864 u4 4) u68 68),(R u65 Z440 65)⟩,⟨Z1322,(R Z4770 u8 8),Z1322,Z1322⟩,⟨(R Z2052 u8 8),Z5263,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u120 Z2883 120),(R (R (R Z5984 u4 4) u68 68) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z589 u4 4),Z4184,(R Z7169 u64 64),(R Z589 u4 4)⟩,⟨(R u60 Z1423 60),(R (R Z4866 u8 8) u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2255,(R Z5436 u106 106),Z2255,Z2255⟩,⟨Z3183,Z6352,Z3183,Z3183⟩⟩,⟨⟨Z923,Z4362,(R Z7570 u88 88),Z923⟩,⟨(R u93 Z1530 93),(R (R Z5001 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z5587,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,Z6608,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z275,Z3818,(R (R Z6815 u4 4) u68 68),Z275⟩,⟨(R Z1142 u88 88),(R Z4656 u106 106),Z7760,(R Z1142 u88 88)⟩,⟨Z1871,(R Z5173 u106 106),Z1871,Z1871⟩,⟨(R u120 Z2661 120),(R Z5756 u100 100),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z497,Z4062,Z6912,Z497⟩,⟨Z1353,(R Z4788 u8 8),Z1353,Z1353⟩,⟨Z2151,(R Z5296 u106 106),Z2151,Z2151⟩,⟨(R u60 Z2947 60),(R (R Z6012 u4 4) u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4219,Z7245,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z4904,Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R Z5467 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R Z6404 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z967,(R Z4442 u106 106),(R Z7629 u64 64),Z967⟩,⟨(R u93 Z1581 93),(R Z5037 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2486 u80 80),(R (R Z5624 u63 63) u127 127),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3613,Z6702,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R (R (R Z6747 u4 4) u64 64) u68 68),(R u65 Z28 65)⟩,⟨Z998,(R Z4516 u100 100),(R Z7668 u88 88),Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5074,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z299,Z3881,(R (R Z6836 u4 4) u68 68),Z299⟩,⟨(R Z1197 u88 88),(R Z4735 u8 8),(R Z7817 u64 64),(R Z1197 u88 88)⟩,⟨Z1956,(R Z5215 u106 106),Z1956,Z1956⟩,⟨(R u120 Z2764 120),(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z543,(R (R Z4120 u63 63) u127 127),Z7017,Z543⟩,⟨Z1388,(R (R (R Z4825 u8 8) u63 63) u127 127),Z1388,Z1388⟩,⟨Z2223,Z5347,Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),Z6102,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z781 16),Z4262,Z7380,(R u16 Z781 16)⟩,⟨(R u93 Z1486 93),Z4941,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z5527,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3471,(R Z6480 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R Z6770 u4 4) u68 68),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R Z4556 u100 100),Z7697,(R u29 Z1044 29)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5117 u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2558 113),(R (R Z5709 u100 100) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4000 u8 8),(R (R Z6852 u4 4) u68 68),(R Z351 u103 103)⟩,⟨(R u29 Z1261 29),(R Z4754 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1983,Z5241,Z1983,Z1983⟩,⟨(R u120 Z2817 120),(R (R Z5960 u4 4) u68 68),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z562,(R Z4152 u100 100),Z7121,Z562⟩,⟨Z1411,(R (R Z4849 u8 8) u100 100),Z1411,Z1411⟩,⟨Z2243,(R (R Z5389 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u60 Z3076 60),(R Z6165 u64 64),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z883,Z4323,Z7512,Z883⟩,⟨(R u29 Z1502 29),Z4979,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R Z5560 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3531,Z6540,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3765,(R (R Z6802 u4 4) u68 68),(R u1 Z195 1)⟩,⟨Z1114,Z4616,Z7730,Z1114⟩,⟨(R Z1817 u103 103),(R (R Z5147 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R Z5733 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,(R Z4031 u8 8),(R (R (R Z6868 u4 4) u64 64) u68 68),Z455⟩,⟨Z1329,(R (R Z4774 u8 8) u100 100),Z1329,Z1329⟩,⟨(R u120 Z2070 120),(R Z5277 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z5992 u4 4) u68 68),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z607,(R (R Z4188 u63 63) u127 127),Z7204,Z607⟩,⟨Z1427,(R (R (R Z4875 u8 8) u63 63) u127 127),Z1427,Z1427⟩,⟨(R u60 Z2259 60),Z5443,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,Z6364,Z3207,Z3207⟩⟩,⟨⟨Z928,(R (R Z4368 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),Z928⟩,⟨(R u93 Z1534 93),Z5007,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),(R Z5598 u100 100),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3570,Z6624,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z282,Z3830,(R (R (R Z6819 u4 4) u68 68) u88 88),Z282⟩,⟨Z1146,(R (R (R Z4671 u63 63) u106 106) u127 127),Z7770,Z1146⟩,⟨(R u109 Z1905 109),Z5181,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R (R Z5769 u100 100) u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4074,Z6952,(R Z507 u106 106)⟩,⟨Z1357,(R Z4794 u8 8),Z1357,Z1357⟩,⟨Z2159,(R (R Z5302 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2965,(R (R Z6020 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z714,(R Z4226 u106 106),Z7275,Z714⟩,⟨Z1453,(R Z4911 u100 100),Z1453,Z1453⟩,⟨(R u45 Z2306 45),(R Z5483 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,Z6428,Z3339,Z3339⟩⟩,⟨⟨Z971,Z4462,(R Z7636 u88 88),Z971⟩,⟨(R u93 Z1593 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z5638,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R (R Z6718 u4 4) u68 68),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z6754 u4 4) u68 68),(R u65 Z32 65)⟩,⟨Z1007,(R Z4526 u106 106),(R (R Z7672 u64 64) u88 88),Z1007⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5081 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z5679 u63 63) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u8 8),(R Z3979 u8 8),(R (R Z6840 u4 4) u68 68),(R Z323 u8 8)⟩,⟨Z1202,(R Z4739 u8 8),Z7828,Z1202⟩,⟨Z1963,(R (R Z5221 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u120 Z2772 120),(R Z5841 u106 106),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z547,Z4128,(R Z7030 u64 64),Z547⟩,⟨Z1392,(R Z4829 u8 8),Z1392,Z1392⟩,⟨Z2230,(R Z5353 u100 100),Z2230,Z2230⟩,⟨(R u60 Z3054 60),(R Z6122 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z789 16),Z4278,Z7395,(R u16 Z789 16)⟩,⟨(R u93 Z1490 93),Z4953,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z5535 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,Z6496,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R (R Z6774 u4 4) u68 68),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R Z4570 u100 100),(R Z7704 u64 64),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z5126 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4010 u8 8) u100 100),(R (R Z6856 u4 4) u68 68),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1287 93),(R Z4759 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1998,Z5247,Z1998,Z1998⟩,⟨(R u120 Z2868 120),(R (R Z5968 u4 4) u68 68),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4160 u103 103),Z7126,(R u16 Z566 16)⟩,⟨Z1415,(R Z4854 u8 8),Z1415,Z1415⟩,⟨Z2247,(R (R Z5407 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6212,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z904,Z4334,Z7534,Z904⟩,⟨(R u29 Z1506 29),(R Z4983 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2381 u106 106),(R Z5567 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3542,Z6556,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3774,(R (R (R Z6806 u4 4) u68 68) u88 88),(R u65 Z232 65)⟩,⟨Z1120,(R Z4627 u103 103),(R Z7740 u64 64),Z1120⟩,⟨Z1823,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z5741,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z472,(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R (R Z6873 u4 4) u64 64) u68 68),Z472⟩,⟨Z1335,(R Z4778 u8 8),Z1335,Z1335⟩,⟨(R (R Z2078 u100 100) u103 103),Z5283,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z5996 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4202,(R Z7214 u64 64),(R (R Z616 u68 68) u80 80)⟩,⟨(R u60 Z1431 60),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2275,Z5455,Z2275,Z2275⟩,⟨(R u120 Z3305 120),Z6380,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z933,Z4402,Z7594,Z933⟩,⟨Z1553,(R Z5016 u100 100),Z1553,Z1553⟩,⟨Z2472,Z5603,Z2472,Z2472⟩,⟨Z3579,Z6662,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z287,Z3861,(R (R (R Z6823 u4 4) u68 68) u88 88),Z287⟩,⟨Z1154,(R (R Z4692 u63 63) u127 127),Z7780,Z1154⟩,⟨Z1925,Z5193,Z1925,Z1925⟩,⟨(R u113 Z2720 113),(R Z5777 u100 100),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4088,(R Z6973 u88 88),(R Z511 u106 106)⟩,⟨Z1363,(R Z4800 u8 8),Z1363,Z1363⟩,⟨Z2197,Z5313,Z2197,Z2197⟩,⟨(R Z2994 u124 124),(R (R (R Z6028 u4 4) u64 64) u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4235,(R Z7289 u64 64),(R Z721 u80 80)⟩,⟨(R Z1462 u124 124),Z4921,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),(R Z5492 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,Z6440,Z3427,Z3427⟩⟩,⟨⟨Z981,(R (R Z4467 u63 63) u127 127),(R (R Z7642 u64 64) u88 88),Z981⟩,⟨(R u16 Z1620 16),Z5059,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2511 113),(R (R Z5646 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R (R Z6728 u4 4) u68 68),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35396 ok35396)
