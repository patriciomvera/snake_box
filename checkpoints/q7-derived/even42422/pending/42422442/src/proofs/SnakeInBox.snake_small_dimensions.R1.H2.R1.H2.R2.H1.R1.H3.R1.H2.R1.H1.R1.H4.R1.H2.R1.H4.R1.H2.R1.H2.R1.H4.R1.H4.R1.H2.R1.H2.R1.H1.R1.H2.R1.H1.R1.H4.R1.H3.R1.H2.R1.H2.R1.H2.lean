import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s28729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 6346436651858344083484) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728707) (lf 1130531060825522212) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 9076861025044543668262) (lf 15638257833) (lf 15638257833))) (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 6715425583125804515368) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 1130537660848177232) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 9076897092324469669996) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 963870386754863158) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 7896107283534492270646) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 9076689871766028861448) (lf 14967038151) (lf 14967038151)) (lf 3162371)) (node (node (lf 990878240020267148) (lf 11274977320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 1044920335231418382) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 828752495148040224) (lf 843843) (lf 843843)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 7527082315773431414812) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 1130533259983028262) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944845590604) (lf 1153056756886061112) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476770955) (lf 900805692213452828) (lf 11476770955) (lf 11476770955)) (node (lf 1433769) (lf 9298059825442386935848) (lf 1433769) (lf 1433769)) (node (lf 121510062301325) (lf 1108015261108060268) (lf 121510062301325) (lf 121510062301325)) (lf 7986896951)) (node (node (lf 47832447049751) (lf 112155823800355) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 1130481580922486792) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 140746883858444) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 53330676293663) (lf 105564793733166) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389107757) (lf 1130537656821645332) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 1044942872669356064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 9297915704756752678942) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1130534360702631992) (lf 57729796874249) (lf 57729796874249)) (node (lf 909359) (lf 1153055658179723332) (lf 909359) (lf 909359))) (node (node (lf 112710479093893) (lf 900827138461597726) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 9298023798844391161900) (lf 16308953267) (lf 16308953267)) (node (lf 1504246260973486094) (lf 7305586267904576503816) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 7986815033)) (node (node (lf 118208171532435) (lf 86871887822876) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 1044920334828765192) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 140747018076174) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 88255274414891845003001860) (lf 109963377180726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 532543) (lf 137999715434528) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 140753058463776) (lf 15906676933) (lf 15906676933)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (node (lf 11611234469) (lf 7379517371482252951582) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 936857579513495579) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105581) (lf 8781695128555888640080) (lf 2105581) (lf 2105581))) (node (node (lf 783713206178758790) (lf 918841537642201128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859493557) (lf 7527136372163099492404) (lf 134702859493557) (lf 134702859493557)) (node (lf 1089988771729391762) (lf 6789149491433807593480) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9445872513900345131228)) (node (node (lf 237595) (lf 98966650126366) (lf 237595) (lf 237595)) (node (lf 499755) (lf 1130504670935449612) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 7674737328758622568468) (lf 15101321431) (lf 15101321431)) (lf 3391789)) (node (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047702584) (lf 138005084799008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 7674737337554715590692) (lf 16040927463) (lf 16040927463)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 7527028272577902870556) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 1130534359360454692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 7305793459875714990136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9740205152082650513412) (lf 15033720928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328842320922066958) (lf 8264952085320225423400) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 1130533264412213352) (lf 59928820162573) (lf 59928820162573)) (lf 8389566517)) (node (node (lf 10182981059645083369476) (lf 105558753960000) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65425170161703) (lf 9298077853035035983936) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164759) (lf 9076734907762302648328) (lf 135804116164759) (lf 135804116164759)) (lf 3260675)) (node (node (lf 1302559) (lf 95669054717996) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 1071941932995690510) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 140748494503968) (lf 1925349) (lf 1925349)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 7527136358968959959068) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 140754334040102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900154029) (lf 9076689904751377694788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 963856087936163868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581229) (lf 9298167911833444024360) (lf 1581229) (lf 1581229)) (node (lf 8117504253868195217548) (lf 1130538762373087342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986896951)) (node (node (lf 10256777044238822162438) (lf 1135019264605519939) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 137997836353544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 9076626823570268815372) (lf 1810587) (lf 1810587)) (lf 3162383)) (node (node (lf 319523) (lf 117659421818926) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 1130504671606538262) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 936857579513495584) (lf 7047258181) (lf 7047258181)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 9297933719155262193694) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 891820483057057819) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960233) (lf 9002947965552190685254) (lf 16040960233) (lf 16040960233))) (node (node (lf 918820095354028164) (lf 963859941058854942) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638464533) (lf 7084369475098456277038) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 882780298318970888) (lf 5436448841) (lf 5436448841)) (lf 206715971502136)) (node (node (lf 7896026205551422750854) (lf 98966515908636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 1071941932593037320) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 8781587005880947834894) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 6641602578041397330052) (lf 123157516910646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 107762541953056) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 1108019656671526944) (lf 15369543845) (lf 15369543845)) (lf 3375445))) (node (node (node (lf 4764917767) (lf 13422362659) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 864777995511398430) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 1062958374113345606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908945) (lf 9076861048134287851600) (lf 1908945) (lf 1908945))) (node (node (lf 95668115988614) (lf 819750793317302307) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915996881045) (lf 900818887158333492) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 7231952413996934955016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9335178535360133824700)) (node (node (lf 1302683) (lf 112160789856286) (lf 1302683) (lf 1302683)) (node (lf 516123) (lf 1062934733606715404) (lf 516123) (lf 516123)) (node (lf 193520556802128) (lf 9076861015148939018260) (lf 193520556802128) (lf 193520556802128)) (lf 3522861)) (node (node (lf 100617059360903) (lf 138552156323916) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187618913452064) (lf 17180131355) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16577847527) (lf 9002947946860493013028) (lf 16577847527) (lf 16577847527)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 774704903452196892) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649893058) (lf 828753601303609382) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726059) (lf 8560181064089500958776) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 16912449603) (lf 13490004103) (lf 13490004103)) (node (lf 11745452175) (lf 8264961092519480180776) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 1130538761970434152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664461493)) (node (node (lf 10537312389) (lf 1135014321366990912) (lf 10537312389) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 9298077857433082495048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761481) (lf 1153049057083326472) (lf 1761481) (lf 1761481)) (lf 3449251)) (node (node (lf 10551816850382935736334) (lf 109962706092076) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 140754333843470) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 140748628738080) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 15637881001) (lf 900805693018800156) (lf 15637881001) (lf 15637881001)) (node (lf 57729259987013) (lf 1130512370469748792) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 9002947964452679057476) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1135014318951071772) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 810742496564248620) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1130538762775740532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805928259798)) (node (node (lf 14429642899) (lf 123151745450051) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 1130494775062216712) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 8707800028486463782924) (lf 1826971) (lf 1826971)) (lf 3162391)) (node (node (lf 1400995) (lf 105565196386356) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 1130531059885998102) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 1107994367903711264) (lf 7852564549) (lf 7852564549)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723173) (lf 783713202218582046) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 1062957274601717828) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958121) (lf 9076843028238220197958) (lf 1958121) (lf 1958121))) (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7896071250339426730030) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 1098953083653980168) (lf 14027432137) (lf 14027432137)) (lf 2072701)) (node (node (lf 1237129) (lf 112160655638556) (lf 1237129) (lf 1237129)) (node (lf 12416639145) (lf 140747891343368) (lf 12416639145) (lf 12416639145)) (node (lf 6241755165) (lf 828743699054985236) (lf 6241755165) (lf 6241755165)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 12885590080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 114359611818016) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 7674593222366639472676) (lf 7047274567) (lf 7047274567)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 13690830883) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 9298077834343338311710) (lf 12684992653) (lf 12684992653)) (node (lf 5167996939) (lf 1130538759688732742) (lf 5167996939) (lf 5167996939)) (node (lf 7986913395) (lf 1153055658985029712) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 107214463991860) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 1008905279020630068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509764628) (lf 1153022668803866632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 25636552766)) (node (node (lf 18143888187405) (lf 138549069316126) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548467) (lf 137998239006734) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 140747554947094) (lf 15101321425) (lf 15101321425)) (lf 3522863)) (node (node (lf 8486322024707362447522) (lf 123159664394326) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 1130494776941264932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 9076861023945032040484) (lf 16577781927) (lf 16577781927)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 7084333436405832597532) (lf 11342766217) (lf 11342766217)) (node (lf 1026932878448541828) (lf 1130517866820010022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 9076861034940148318264) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 774704902311346204) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040452239) (lf 7527172394363048755240) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 1099008059235991579) (lf 130305886871693) (lf 130305886871693)) (lf 134706416615604)) (node (node (lf 810733704834072708) (lf 963880277192015939) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 137997836312584) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 9076464693983683182604) (lf 680011) (lf 680011)) (lf 3178761)) (node (node (lf 999903581552459918) (lf 123156845821996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 1130531059751780372) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 1107986671322202144) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 10469531676) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 6715371534432717832222) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 1130531062167699512) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 9076843027138708570180) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 819741998096760862) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 7379517379178834346028) (lf 12282405043) (lf 12282405043)) (node (lf 7449747471) (lf 140753998102555) (lf 7449747471) (lf 7449747471)) (lf 135805122822326)) (node (node (lf 12282159239) (lf 1135024764781297750) (lf 12282159239) (lf 12282159239)) (node (lf 4362543159) (lf 891797947497889800) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 891790796242812942) (lf 2056395) (lf 2056395)) (lf 3391773)) (node (node (lf 55528357437477) (lf 117659824472116) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 1107970730551590934) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1107999865461932064) (lf 16443580645) (lf 16443580645)) (lf 3440973))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 7084360459103108497438) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027399365) (lf 1107993270875504708) (lf 14027399365) (lf 14027399365)) (node (lf 17248919785) (lf 9076897071433748742214) (lf 17248919785) (lf 17248919785))) (node (node (lf 3154370575) (lf 878301994170105896) (lf 3154370575) (lf 3154370575)) (node (lf 101716973740197) (lf 9298122879135705120814) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 6789140484234552836104) (lf 1728595) (lf 1728595)) (lf 1711436585126035516)) (node (node (lf 1515669) (lf 138548935098396) (lf 1515669) (lf 1515669)) (node (lf 12953526441) (lf 85221546655756) (lf 12953526441) (lf 12953526441)) (node (lf 15101304989) (lf 7305793440084505690132) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 88859811120685952419553314) (lf 112163608428616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 129752774836256) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 1335380) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 7379472340983537303592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 1130531063778312272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896691) (lf 9076897090125446414440) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1135014320561684532) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 864791189650931766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1540295949585891398) (lf 9076680864566774104072) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 17249050817)) (node (node (lf 85837127663781805736280084) (lf 100066832859176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564851) (lf 1130504671069667342) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 9076734915458884042774) (lf 17248821469) (lf 17248821469)) (lf 3424565)) (node (node (lf 1384489) (lf 6346391615862070296604) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1130512369127571492) (lf 680003) (lf 680003)) (node (lf 7047274537) (lf 9076626837863919976486) (lf 7047274537) (lf 7047274537)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 6641584557038233780252) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 1062939682415673380) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 9076870032243798425638) (lf 15638241481) (lf 15638241481))) (node (node (lf 1188972292462395396) (lf 14362001475) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049777679) (lf 7379508369780556333096) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 1130538760359821392) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566579) (lf 1153056760375722092) (lf 8389566579) (lf 8389566579))) (node (node (lf 46731190509573) (lf 963877534855512118) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508519) (lf 900825484228100160) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650887) (lf 1153030365385375752) (lf 16577650887) (lf 16577650887)) (lf 3187075)) (node (node (lf 990895282651873428) (lf 117659019165736) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 1130531059349127182) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 936838887815544864) (lf 843811) (lf 843811)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 7084369465202851627036) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575462789314) (lf 1130534359494672422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13429720636300764741676) (lf 7674737355146901635140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624254603) (lf 900827138327379996) (lf 13624254603) (lf 13624254603)) (node (lf 1581231) (lf 918826688598081576) (lf 1581231) (lf 1581231)) (node (lf 130306155323533) (lf 1130538762238869612) (lf 130306155323533) (lf 130306155323533)) (lf 974935)) (node (node (lf 10256632915856606773254) (lf 112155823800387) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 1130484879457419272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 6789140486433576091660) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 53330676293661) (lf 109962840309806) (lf 53330676293661) (lf 53330676293661)) (node (lf 8389107741) (lf 140747891441684) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 1098986069003108384) (lf 1876069) (lf 1876069)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 6420241643651337650206) (lf 11745452171) (lf 11745452171)) (node (lf 12101532530700077023300) (lf 1130537659237564472) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943791) (lf 1153056757691367492) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 918821190502998046) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 7527172396562072010796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262754050588686) (lf 738665108095631368) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 7852597305)) (node (node (lf 100615985488007) (lf 92369446043676) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543145) (lf 1130531058946473992) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 7674584203072756809742) (lf 6510321741) (lf 6510321741)) (lf 3473695)) (node (node (lf 99517413531813) (lf 112162400469046) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 137999849668640) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1108015258624950304) (lf 15906676901) (lf 15906676901)) (lf 3457359))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (node (lf 11611234445) (lf 8264961087021922041886) (lf 11611234445) (lf 11611234445)) (node (lf 15638077641) (lf 1130517868967493702) (lf 15638077641) (lf 15638077641)) (node (lf 1941713) (lf 9003056057440805912656) (lf 1941713) (lf 1941713))) (node (node (lf 86871016292486) (lf 107213658685480) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973625493) (lf 864790090139303988) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 7305658325498614562824) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513900345131196)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 499739) (lf 1130512367516958732) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 8560181044298291658772) (lf 15101321375) (lf 15101321375)) (lf 3440941)) (node (node (lf 100616656707719) (lf 13690896460) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568160) (lf 135247849324571) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 8560226089090658467876) (lf 16577798375) (lf 16577798375)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 1130538757407031332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 7674728341350577111096) (lf 7449976939) (lf 7449976939))) (node (node (lf 1188989886728839174) (lf 15033172035) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11142328850567594852366) (lf 7379517376979811090472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 1071984265065775208) (lf 59928551661581) (lf 59928551661581)) (lf 7852433461)) (node (node (lf 10537312403) (lf 107215269298240) (lf 10537312403) (lf 10537312403)) (node (lf 65424633159703) (lf 1135012667535818816) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1153035862943596552) (lf 135804116066455) (lf 135804116066455)) (lf 3318163)) (node (node (lf 18144022421519) (lf 98967589650476) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056347) (lf 1130534357884059662) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 828753594659684384) (lf 1990885) (lf 1990885)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 864776895999770652) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 882806692436803640) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 1153030369411907652) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 1581225) (lf 6715398563727063498796) (lf 1581225) (lf 1581225)) (node (lf 8707800064226900869260) (lf 140754334629998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575)) (node (node (lf 10256777044239291965446) (lf 117658683621460) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 738675560167014408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 1153022669072302092) (lf 1827027) (lf 1827027)) (lf 3195157)) (node (node (lf 417827) (lf 123156980039726) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 1130511268676403222) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 1044943972181000224) (lf 7047258149) (lf 7047258149)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 11543273516) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 6715398556030482104350) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1130512371275055172) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248936173) (lf 9076734941847163109446) (lf 17248936173) (lf 17248936173))) (node (node (lf 918828891447050372) (lf 963857187447791646) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 819750795330633774) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 891787497707929608) (lf 6510223437) (lf 6510223437)) (lf 2072827)) (node (node (lf 10134659209) (lf 100066027552796) (lf 10134659209) (lf 10134659209)) (node (lf 12416639157) (lf 1130534357481406472) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 1153035863346249742) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 8412526040113757855906) (lf 138550679928886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516143) (lf 138001863180320) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 140753863868448) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (node (lf 12684992677) (lf 8265006123018195828766) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 1130533262130511942) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 1153051260938453072) (lf 2105553) (lf 2105553))) (node (node (lf 783713206178758790) (lf 918829986596020270) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460773) (lf 8265042163909842763828) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200348022960848916) (lf 7305739390291907379208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 7986864191)) (node (node (lf 1269907) (lf 10603888670) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 1130533258238197772) (lf 417835) (lf 417835)) (node (lf 193520556802080) (lf 1153055654958497812) (lf 193520556802080) (lf 193520556802080)) (lf 3359023)) (node (node (lf 127005875364007) (lf 14362001492) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575609) (lf 17181138976) (lf 12953575609) (lf 12953575609)) (node (lf 16040911047) (lf 9076734923155465437220) (lf 16040911047) (lf 16040911047)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 8264916049926136627228) (lf 101716168335525) (lf 101716168335525)) (node (lf 918844288368394372) (lf 1130504672680280102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040943819) (lf 8560226100085774745656) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 16913031292) (lf 13490004101) (lf 13490004101)) (node (lf 12819226791) (lf 864783493069537320) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939107644646129676) (lf 140754334580840) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 138554908754148)) (node (node (lf 12147990677) (lf 918844280247222307) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 963880277192114248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843401) (lf 9076861008551869251592) (lf 1843401) (lf 1843401)) (lf 3482023)) (node (node (lf 855771350710796430) (lf 112161729380396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 1130504671472320532) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 882806686598234144) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 15637749897) (lf 918820091528314908) (lf 15637749897) (lf 15637749897)) (node (lf 40136939708425) (lf 936849887965347896) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 9076734940747651481668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797112474035109892) (lf 878297595452440606) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3557187603) (lf 8264952087519248678956) (lf 3557187603) (lf 3557187603)) (node (lf 5436432455) (lf 140753863868443) (lf 5436432455) (lf 5436432455)) (lf 135805928259766)) (node (node (lf 10671546503) (lf 123158389325908) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813353) (lf 828747552714588168) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 9076861010750892507148) (lf 1728715) (lf 1728715)) (lf 3211543)) (node (node (lf 1466531) (lf 109963242962996) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1062934734277804054) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 140750776483872) (lf 7852564517) (lf 7852564517)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 11677491246) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 7895990176750040891422) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 1130533261996294212) (lf 15638012103) (lf 15638012103)) (node (lf 17248936145) (lf 1153049061244076102) (lf 17248936145) (lf 17248936145))) (node (node (lf 2080497675) (lf 1134993975838007326) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593337380) (lf 8265006131814288850990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 1107960283042938888) (lf 15101206733) (lf 15101206733)) (lf 1711436585663037532)) (node (node (lf 1515671) (lf 10469670940) (lf 1515671) (lf 1515671)) (node (lf 106115288703145) (lf 140754333794312) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369885) (lf 1044916484389994516) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 138002668584992) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 8560036937906308562980) (lf 7047274535) (lf 7047274535)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 13691543628) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 1134993975838146590) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 140750777180230) (lf 15772262603) (lf 15772262603)) (node (lf 7852679251) (lf 1153056758496673872) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 963869287243235380) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 9298167918430513791028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (lf 25636487230)) (node (node (lf 51129505521685) (lf 94569274638376) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548459) (lf 738675560569667598) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 7674584207470803320854) (lf 17248821471) (lf 17248821471)) (lf 3309875)) (node (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 828752501791981604) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1153055656032239652) (lf 15503777959) (lf 15503777959)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 783712102706954268) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 1044926383417786406) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 9076870042139403075640) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 878297595318222876) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 900812290088566824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1099008061853302892) (lf 121510062301381) (lf 121510062301381)) (lf 138554908639412)) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 138005084799003) (lf 135802102669479) (lf 135802102669479)) (node (lf 679963) (lf 936825693675978764) (lf 679963) (lf 679963)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 1062934734143586324) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 140749836845088) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (node (lf 7181017131) (lf 7084306415907579953182) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874309) (lf 1062950677531951160) (lf 57729796874309) (lf 57729796874309)) (node (lf 909419) (lf 1153049061109858372) (lf 909419) (lf 909419))) (node (node (lf 112710479093899) (lf 878301993499017246) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 9297978762848117375020) (lf 12148170899) (lf 12148170899)) (node (lf 7449698375) (lf 140754334695542) (lf 7449698375) (lf 7449698375)) (lf 1112522164304265398)) (node (node (lf 14429642887) (lf 1135024762163740739) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 1130512367248523272) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 936826793187606542) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 29139809902597) (lf 123157382692916) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592311) (lf 1130538756467507222) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 140751447654432) (lf 15638241477) (lf 15638241477)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 8264952079822667284510) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455598217) (lf 1130538759554515012) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709713) (lf 1153055658313941062) (lf 15906709713) (lf 15906709713))) (node (node (lf 9961448981879698046982) (lf 900812295390167080) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 819754093865517108) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 7674584199774221926408) (lf 5839167571) (lf 5839167571)) (lf 14020088509751603462204)) (node (node (lf 1515657) (lf 92369580261406) (lf 1515657) (lf 1515657)) (node (lf 864792845495992488) (lf 137998104789004) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980353229) (lf 7674728321559367811092) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 88859811084653856798556166) (lf 13422461000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 864796144030826654) (lf 138004547862560) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798663) (lf 9002839860469435924516) (lf 7986798663) (lf 7986798663)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 688195) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 8264916056523206393896) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1062963871671484496) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 1153055660595642472) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 8265006136212335362102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1540278906820018198) (lf 1153029265873731592) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 141304224555201)) (node (node (lf 85837127663781805736280076) (lf 105564391079976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564843) (lf 1130511268139532302) (lf 1564843) (lf 1564843)) (node (lf 141302345474257) (lf 9076861016248450646038) (lf 141302345474257) (lf 141302345474257)) (lf 3473717)) (node (node (lf 31338833174565) (lf 6420178592157042720796) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 936838892849070116) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 1153022670817132582) (lf 7047028777) (lf 7047028777)) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 6715371533333206204444) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1130533259848810532) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241449) (lf 9076897053841562697766) (lf 15638241449) (lf 15638241449))) (node (node (lf 1188989884648439812) (lf 14362894422) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11142112669538808283150) (lf 7527082322370501181480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 140754334384208) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679253) (lf 1153056760509939822) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 1135014320695902262) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 8265042170506912530496) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430036119) (lf 8560226073697495678984) (lf 14430036119) (lf 14430036119)) (lf 3195139)) (node (node (lf 990895282651873420) (lf 123156577386536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 1062934733740933134) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1044925280483049504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522871))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 819740899725983772) (lf 11342749833) (lf 11342749833)) (node (lf 963880284776317062) (lf 1130537658029604902) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980484331) (lf 8560181070686570725444) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 918820090991370268) (lf 11476787339) (lf 11476787339)) (node (lf 12953428137) (lf 8265060171711282511912) (lf 12953428137) (lf 12953428137)) (node (lf 130305886822541) (lf 140754334613612) (lf 130305886822541) (lf 130305886822541)) (lf 974903)) (node (node (lf 10256777031044682629126) (lf 112163272949836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 1130485978969063432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 6789149493632830849036) (lf 1810635) (lf 1810635)) (lf 3195149)) (node (node (lf 1297071879269629980) (lf 112161863598126) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12953559221) (lf 140754333892628) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 1107993268392067104) (lf 7315726437) (lf 7315726437)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 7084324430306089467934) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1130538758749208632) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 8560226107782356140102) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 86867056287774) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 8265042159511796252716) (lf 1482805) (lf 1482805)) (node (lf 1504262753647902734) (lf 747672307484590088) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 206716105818168)) (node (node (lf 118209782210711) (lf 94568469331996) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511056563710617616424) (lf 1062934733338279944) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389402717) (lf 9002839848374808018958) (lf 8389402717) (lf 8389402717)) (lf 3490079)) (node (node (lf 99517145063557) (lf 12214501430) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 101165472088096) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 1108016358136594464) (lf 16443547845) (lf 16443547845)) (lf 3539279))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (node (lf 15906218155) (lf 9297978755151535980574) (lf 15906218155) (lf 15906218155)) (node (lf 14027399305) (lf 1044943975603830854) (lf 14027399305) (lf 14027399305)) (node (lf 17248886993) (lf 9076843033735778336848) (lf 17248886993) (lf 17248886993))) (node (node (lf 95667109314694) (lf 1135014319756378152) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025317) (lf 8265006135112823734324) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 8560036922513145774088) (lf 64327135158293) (lf 64327135158293)) (lf 9445872513900345000124)) (node (node (lf 221203) (lf 105563719991326) (lf 221203) (lf 221203)) (node (lf 516147) (lf 1130517865075179532) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 8560226080294565445652) (lf 14967038111) (lf 14967038111)) (lf 3457325)) (node (node (lf 127005875314855) (lf 117661435084876) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702560) (lf 135250333057056) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15638257863) (lf 8707800041680603316260) (lf 15638257863) (lf 15638257863)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 7084324429206577840156) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 140748495478820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 8560172056890246201400) (lf 7449960491) (lf 7449960491))) (node (node (lf 1188989886728839172) (lf 15033983072) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11142328850567594819598) (lf 7527091329569755938856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 1130534363923857512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68727329169461)) (node (node (lf 12147925139) (lf 1008913531800387648) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 9298167925027583557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 9003056017858387312648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 10551816850933027127318) (lf 100067101294636) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9224227824150015983770) (lf 1130537656418992142) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1044926379994693664) (lf 1876163) (lf 1876163)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 7896071240443822080028) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 1130511270958104632) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 8560226106682844512324) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957888523) (lf 1008913529384468508) (lf 24740957888523) (lf 24740957888523)) (node (lf 105564794618024) (lf 7084360466799689891884) (lf 105564794618024) (lf 105564794618024)) (node (lf 8707854109071898132620) (lf 1108019656671526939) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805995245751)) (node (node (lf 10671546515) (lf 117653516222531) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1130493675550572552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 9076680866765797359628) (lf 1827019) (lf 1827019)) (lf 3277077)) (node (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 1130512368188047382) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1071965570347876384) (lf 7315693637) (lf 7315693637)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 7084333437505344225310) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399367) (lf 1130517868833275972) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153035867104346182) (lf 1958125) (lf 1958125))) (node (node (lf 918828892453707914) (lf 963877533244899358) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864341) (lf 7896026214343152943150) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 936823494652723208) (lf 6510223433) (lf 6510223433)) (lf 2056435)) (node (node (lf 1237141) (lf 105563585773596) (lf 1237141) (lf 1237141)) (node (lf 106115288719529) (lf 1130537656016338952) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820701) (lf 8781695092272004923406) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 109964048269376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516127) (lf 108862053597216) (lf 516127) (lf 516127)) (node (lf 7449944167) (lf 140753998102560) (lf 7449944167) (lf 7449944167)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 8265042151815214858270) (lf 11611185293) (lf 11611185293)) (node (lf 630859) (lf 1130534361642156102) (lf 630859) (lf 630859)) (node (lf 1153052362330144976) (lf 1153052360450097232) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1204243) (lf 95663149309998) (lf 1204243) (lf 1204243)) (node (lf 134702859460757) (lf 9298059832039456702516) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 8560117987306438590472) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 25636552814)) (node (node (lf 1269899) (lf 117658348077086) (lf 1269899) (lf 1269899)) (node (lf 11584834534455200006170) (lf 1130537656284774412) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401323032608) (lf 1044917583901622294) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408175)) (node (node (lf 127005875298439) (lf 15033172052) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559225) (lf 17181925408) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 1153035864822644772) (lf 16040911015) (lf 16040911015)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 9297933718055750565916) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 1130511269750145062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 9076734934150581715000) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111941) (lf 711654507528044572) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745419407) (lf 8265006128515753967656) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 1071986464089030764) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513980596)) (node (node (lf 12147925125) (lf 918844288233209928) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 1135019264605585484) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034138824) (lf 1153055654153191432) (lf 15034138824) (lf 15034138824)) (lf 3514795)) (node (node (lf 999886538786652302) (lf 11543412780) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 1130512368053829652) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 891813885987192864) (lf 1892547) (lf 1892547)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 1134992876326518812) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 1130517868027969592) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127393965) (lf 1153035866970128452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270128132100) (lf 810737553727979550) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7717953587) (lf 9297969755648862617644) (lf 7717953587) (lf 7717953587)) (node (lf 7449747527) (lf 140753864188020) (lf 7449747527) (lf 7449747527)) (lf 135805928128694)) (node (node (lf 12282224791) (lf 138546787287107) (lf 12282224791) (lf 12282224791)) (node (lf 3825655861) (lf 1130504670667014152) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1153056753933271052) (lf 2056403) (lf 2056403)) (lf 3277079)) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1130534358420930582) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 1044949469739221024) (lf 6778560549) (lf 6778560549)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 13087653934) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 9297942726354516951070) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490512009) (lf 1130534361507938372) (lf 13490512009) (lf 13490512009)) (node (lf 2105583) (lf 9076861042636729712710) (lf 2105583) (lf 2105583))) (node (node (lf 25840603750407) (lf 1135014319085289502) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 9298023799943902789678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 140746615422984) (lf 15101206729) (lf 15101206729)) (lf 1711436585663037500)) (node (node (lf 12416360585) (lf 117658213859356) (lf 12416360585) (lf 12416360585)) (node (lf 12953526453) (lf 1130481581190922252) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 1107966880112705556) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 127553751547936) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 1153012775078117412) (lf 7986864231) (lf 7986864231)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 13690830915) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 6715389554328785485864) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 140754334302278) (lf 13758980235) (lf 13758980235)) (node (lf 7852679219) (lf 9076861061328427384936) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 963877534721294388) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 7379562420672666271798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 7674728314962298044424) (lf 65426781003799) (lf 65426781003799)) (lf 210014640652350)) (node (node (lf 33537319477261) (lf 95668786282536) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548443) (lf 1130494775464869902) (lf 1548443) (lf 1548443)) (node (lf 141302345490641) (lf 7305658333195195957270) (lf 141302345490641) (lf 141302345490641)) (lf 3326259)) (node (node (lf 8486322021408760414342) (lf 138553498501216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 1130504672546062372) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1153056755543883812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 7895990175650529263644) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839069255) (lf 1130531060959739942) (lf 5839069255) (lf 5839069255)) (node (lf 68726792429613) (lf 9076897063737167347768) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1006739467) (lf 878301993364799516) (lf 1006739467) (lf 1006739467)) (node (lf 1433773) (lf 7896107275837910876200) (lf 1433773) (lf 1433773)) (node (lf 130306155323589) (lf 1130537662727225452) (lf 130306155323589) (lf 130306155323589)) (lf 2023543)) (node (node (lf 30238650327059) (lf 1135017065582231619) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 1130480481410842632) (lf 135802102669463) (lf 135802102669463)) (node (lf 614427) (lf 1044912086343483404) (lf 614427) (lf 614427)) (lf 3227913)) (node (node (lf 35736342749213) (lf 98967723868206) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107765) (lf 1130533258775068692) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 891820483057057824) (lf 1990851) (lf 1990851)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 7379454321087469649950) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1130533261190987832) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 9076861041537218084932) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835723) (lf 878307491057238046) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 864785692092792876) (lf 16308936883) (lf 16308936883)) (node (lf 7449698319) (lf 8781289765007005958152) (lf 7449698319) (lf 7449698319)) (lf 7986913385)) (node (node (lf 14429905047) (lf 1135024766928781398) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542185) (lf 936833943771676680) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 1071934784021987342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490077)) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 140754333909014) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1062977062656868384) (lf 15638241445) (lf 15638241445)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 12214255651) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 9297969747952281223198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 140750642962500) (lf 15638012101) (lf 15638012101)) (node (lf 1941737) (lf 1153056757825585222) (lf 1941737) (lf 1941737))) (node (node (lf 96217938911371) (lf 900812289283219496) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 8264961099116549947444) (lf 134702322573461) (lf 134702322573461)) (node (lf 102158438002440724053245970) (lf 8560027915313891016712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 141304224719085)) (node (node (lf 101165137297544) (lf 94568603549726) (lf 101165137297544) (lf 101165137297544)) (node (lf 516157) (lf 747682759690207244) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 8560172037099036901396) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 88859811120682653817520134) (lf 117661166649416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 138004682096672) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1153022670682914852) (lf 7986798631) (lf 7986798631)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 1597524) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 9297933724652820332584) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 1130533262801600592) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662515) (lf 1153056760107286632) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 100061195821110) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9298023804341949300790) (lf 1499191) (lf 1499191)) (node (lf 1540295949585891350) (lf 7674737322161552801800) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17248821441)) (node (node (lf 85837127663780156267462668) (lf 109962437656616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 1130512367651176462) (lf 1564827) (lf 1564827)) (node (lf 17248821457) (lf 9076897045045469675542) (lf 17248821457) (lf 17248821457)) (lf 3506485)) (node (node (lf 22542605918217) (lf 7526983236581629083676) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 1130517866685792292) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 1153035864956862502) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (node (lf 31338833158153) (lf 7084306414808068325404) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 1071946881670430756) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638012073) (lf 1153055656166457382) (lf 15638012073) (lf 15638012073))) (node (node (lf 9740205152082650513412) (lf 15033172003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567594852390) (lf 810740297540993064) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 1062977065811017832) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566549) (lf 1153056760912593012) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182836931262867980292) (lf 900827140743299136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258007) (lf 918839882737614912) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577650839) (lf 8707800026287440527368) (lf 16577650839) (lf 16577650839)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 138549740404776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 1130533258372415502) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1107975676205760544) (lf 1892581) (lf 1892581)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 9297978754052024352796) (lf 15637749925) (lf 15637749925)) (node (lf 1035937878814244998) (lf 1130538757541249062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639757) (lf 9002902928456405270596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 107212853379100) (lf 13624270987) (lf 13624270987)) (node (lf 1417385) (lf 9298077839840896450600) (lf 1417385) (lf 1417385)) (node (lf 8707854109071898132676) (lf 1130537662861443182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986667575)) (node (node (lf 10256777044239291965458) (lf 963882476215304259) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653869361651925142) (lf 85221278220296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 7674593209172499939340) (lf 2056413) (lf 2056413)) (lf 3244301)) (node (node (lf 303139) (lf 11677630510) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 137998775877654) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 140750642249760) (lf 7852597349) (lf 7852597349)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 11543085091) (lf 11074084997) (lf 11074084997)) (node (lf 15771984011) (lf 8264916051025648255006) (lf 15771984011) (lf 15771984011)) (node (lf 13490512069) (lf 140754334187576) (lf 13490512069) (lf 13490512069)) (node (lf 131407344877742) (lf 8707800060372300988486) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 774704907278172292) (lf 107212987596830) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579237) (lf 918828887621337132) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 828737101985218568) (lf 1712209) (lf 1712209)) (lf 1693418338862825528)) (node (node (lf 118209782145159) (lf 95667980976156) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 1130533257969762312) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 8781532962685419290638) (lf 6510321693) (lf 6510321693)) (lf 3211553)) (node (node (lf 99517413499013) (lf 117659958689846) (lf 99517413499013) (lf 99517413499013)) (node (lf 516151) (lf 138001057775648) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 140753461166112) (lf 16443547813) (lf 16443547813)) (lf 3293523))) (node (node (node (lf 2617434119) (lf 13087801408) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 7527136360068471586846) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 1130531063107223622) (lf 15638012041) (lf 15638012041)) (node (lf 2105577) (lf 1153049061915164752) (lf 2105577) (lf 2105577))) (node (node (lf 95668115988618) (lf 900827139401121836) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025301) (lf 9298023803242437673012) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1153012773199069192) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513899808129212)) (node (node (lf 1286299) (lf 109961766567966) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 1130531059214909452) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 9076734914359372414996) (lf 1843297) (lf 1843297)) (lf 3506477)) (node (node (lf 127004935774343) (lf 123158993305676) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047669792) (lf 138005219033120) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638257831) (lf 8781587017975575740452) (lf 15638257831) (lf 15638257831)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378440740) (lf 7527046286976412385308) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125907840344261) (lf 140754334023716) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 7674737348549831868472) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 16912769148) (lf 11342520455) (lf 11342520455)) (node (lf 11745452199) (lf 7896026211044618059816) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 1130537662458789992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664576181)) (node (node (lf 99516339626131) (lf 1135012667535679552) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 918844280784126024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843415) (lf 9076842994153359736840) (lf 1843415) (lf 1843415)) (lf 3416479)) (node (node (lf 10551816850933027127310) (lf 105564659515436) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548349) (lf 1130538755930636302) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1107976775717404704) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 9298023790048298139676) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453701) (lf 891813891691561016) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484269) (lf 8707800059272789360708) (lf 16980484269) (lf 16980484269))) (node (node (lf 42333143932939) (lf 1134992876326379548) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1108019659154571380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805189939383)) (node (node (lf 12282159251) (lf 117660831105108) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 747682759421771784) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 8560226075896518934540) (lf 2056415) (lf 2056415)) (lf 3293461)) (node (node (lf 1368227) (lf 100067638165556) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1044920335768289302) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 1098987168514752544) (lf 7315693605) (lf 7315693605)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 11677319203) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 7527055295275178770462) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 1130531062973005892) (lf 128107132035271) (lf 128107132035271)) (node (lf 17248936169) (lf 9003056051943247773766) (lf 17248936169) (lf 17248936169))) (node (node (lf 918828892453707908) (lf 1008913529518686238) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 864786791604420654) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1044909887320227848) (lf 53331750395977) (lf 53331750395977)) (lf 2056427)) (node (node (lf 12416376969) (lf 109961632350236) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 1130538755527983112) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 9076861011850404134926) (lf 8389369933) (lf 8389369933)) (lf 3260709)) (node (node (lf 8412526037914533249156) (lf 112163071557696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 138001997414432) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 6789149506826970382372) (lf 7986815079) (lf 7986815079)) (lf 3473749))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 918821191039942686) (lf 15906218149) (lf 15906218149)) (node (lf 7181279307) (lf 1130537660177088582) (lf 7181279307) (lf 7181279307)) (node (lf 1990771) (lf 9076897076931306881104) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 900827139937992756) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 918833285667848244) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 9002839845076273135624) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 210014640652350)) (node (node (lf 1286173) (lf 123155906297886) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 140754333827084) (lf 1564861) (lf 1564861)) (node (lf 193520556703776) (lf 1107967979624333334) (lf 193520556703776) (lf 193520556703776)) (lf 3457327)) (node (node (lf 6715398561535624495238) (lf 16912449620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559289) (lf 747687708499165220) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 1153049058962374692) (lf 16577781959) (lf 16577781959)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 6715398554930970476572) (lf 12416524455) (lf 12416524455)) (node (lf 1026930679425286276) (lf 1130512369261789222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 1153049060304551992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490266249) (lf 878288799225069596) (lf 13490266249) (lf 13490266249)) (node (lf 16040452263) (lf 9298023796645367906344) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 1130534364192292972) (lf 114912724082829) (lf 114912724082829)) (lf 138554908754100)) (node (node (lf 99516339626117) (lf 109964249694280) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 1135030259721961556) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 1153056753664835592) (lf 761939) (lf 761939)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 117659287601196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389140541) (lf 1130517865612050452) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 1044936275599491104) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 10940022812) (lf 1409392645) (lf 1409392645)) (node (lf 8560118005452542083208) (lf 6420223629252828135454) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120453641) (lf 1044936279022436408) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298226494919463764140) (lf 9003056050843736145988) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797121271134789636) (lf 878300893987373086) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 92487031301390908245950482) (lf 7084369473998944649260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436399631) (lf 140754334679156) (lf 5436399631) (lf 5436399631)) (lf 1112522164304265398)) (node (node (lf 14429708439) (lf 138551552344148) (lf 14429708439) (lf 14429708439)) (node (lf 35737953558569) (lf 1130511267736879112) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 675618011578810382) (lf 1728667) (lf 1728667)) (lf 3375389)) (node (node (lf 29140078370853) (lf 12080283700) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 1130537656955863062) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 1071971067906097184) (lf 15906709733) (lf 15906709733)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 12080930868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 6715425577628246376478) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 1130537660042870852) (lf 128106595147913) (lf 128106595147913)) (node (lf 1958097) (lf 9076870049835984470086) (lf 1958097) (lf 1958097))) (node (node (lf 2080497671) (lf 878296496611885096) (lf 2080497671) (lf 2080497671)) (node (lf 93091568025198314593222676) (lf 8265042160611307880494) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734856) (lf 6125057697579801018376) (lf 123159329734856) (lf 123159329734856)) (lf 1711436585662906428)) (node (node (lf 1220745) (lf 123155772080156) (lf 1220745) (lf 1220745)) (node (lf 12416622761) (lf 1130484879725854732) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 7674584206371291693076) (lf 16980386013) (lf 16980386013)) (lf 3260711)) (node (node (lf 88858040197222780681601030) (lf 138551351017536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 138004279394336) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 7674674287159932289060) (lf 7449927751) (lf 7449927751)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 13691805772) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7084324435803647606824) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1044949473161969744) (lf 15772246155) (lf 15772246155)) (node (lf 7986896947) (lf 1153051262549065832) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 1008905279020490804) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 7527136373262611120182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8560172030501967134728) (lf 65426780905495) (lf 65426780905495)) (lf 17249050849)) (node (node (lf 51129505521677) (lf 98967321215016) (lf 51129505521677) (lf 51129505521677)) (node (lf 2056381) (lf 828747553117241358) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 8560172038198548529174) (lf 15101305041) (lf 15101305041)) (lf 3391797)) (node (node (lf 8486322024707295297670) (lf 6198817663272125448220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 891802896575283236) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 9297942725255005323292) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 1062940781927301158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792233005) (lf 1153055657374416952) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 878307490923020316) (lf 9597722763) (lf 9597722763)) (node (lf 12953444521) (lf 8265042157312772997160) (lf 12953444521) (lf 12953444521)) (node (lf 114912724033677) (lf 1108015258624950299) (lf 114912724033677) (lf 114912724033677)) (lf 7986896983)) (node (node (lf 47832446984211) (lf 1135017070347386952) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418983) (lf 698136016694919176) (lf 135801968418983) (lf 135801968418983)) (node (lf 1558296054108602394) (lf 1107962482066194444) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3260681)) (node (node (lf 53328528793629) (lf 100067235512366) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094009373) (lf 1130534358286712852) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 936856480001851424) (lf 1990819) (lf 1990819)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 7527028273677414498334) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1071957876786708536) (lf 57729259970569) (lf 57729259970569)) (node (lf 909415) (lf 9076897070334237114436) (lf 909415) (lf 909415))) (node (node (lf 95118293049477) (lf 900806791725080606) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 6124994647185017716744) (lf 7449665551) (lf 7449665551)) (lf 7986913337)) (node (node (lf 100615985488019) (lf 1135030259721961539) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 1130517864806744072) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1107963581577822222) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 88255274378863047984037892) (lf 105565330604086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 90170355646496) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1108013059601661984) (lf 16443613413) (lf 16443613413)) (lf 3539277))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 7084369466302363254814) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 140754334285892) (lf 13490495625) (lf 13490495625)) (node (lf 17248919761) (lf 8707908152260916215888) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938911367) (lf 900827139132686376) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 9297978767246163886132) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1153011673687425032) (lf 14430134419) (lf 14430134419)) (lf 141304224719037)) (node (node (lf 1269787) (lf 95668115193886) (lf 1269787) (lf 1269787)) (node (lf 499763) (lf 1130494775330652172) (lf 499763) (lf 499763)) (node (lf 16980353181) (lf 9076680871163843870740) (lf 16980353181) (lf 16980353181)) (lf 3375405)) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568160) (lf 134150821412896) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 7674728330355460833316) (lf 6912794663) (lf 6912794663)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 7379481348182792060968) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162635) (lf 1130534362313244752) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880275) (lf 9076870070726705397868) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 107214598209590) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 7527172402059630149686) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134471) (lf 8560181037701221892104) (lf 14430134471) (lf 14430134471)) (lf 141304157438144)) (node (node (lf 846763051944411276) (lf 112161460944936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 1130517865209397262) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942032) (lf 1153055655092715542) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522869)) (node (node (lf 57727112241189) (lf 711654508668895260) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 1044925283906158628) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 1153049059096592422) (lf 15638257865) (lf 15638257865)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p28729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2327f4c60b0c453f9e07781289fcb17941fe84531f393f8e14a8f1e9fc316542cb802a9fbf09ec0724fd787ea0c2c2ed8fc11f773eec3d74f23894a10526f1c3fd0bc6114c79142919fae378a132c29104ca02941244fdd8cfa0e323fbc8190fee16127edc1af03e93f662f284490b7618227ebc6671bd93f560a98d729fa705646ab4f6d8352017c046c5dd1ed9022e045800101193f4618d81f49f9f0fcc01a840a9f7f0fec7df4fcd8cf21b743494fcb8bca3f261fe8453084d3f1e14a8de79bce12fc6a14fc59bd23f0e33c86b09f7f014c7df4fc18352177c0ee4f278bce3c9a7dec3f51f7a107a7dfc45d082d3d860d483011ec2022a7dec4f30d693a96007801f1d49098e138826307193eee3f287589f7314b42534fb7886217f27dac273094a032a7d9c5990d251d0e03f87429f630fcc034843109ee3ea62ed8fa902513ebe2e28f4e9f5b0fec752400380ba04a400180889f570c2c7cc4fa99dee1eb22edc5db09ee107a7d3c0891f4b1f94390432b8bde01cc214432986520de41954fa380863dea7d0c5b90c113d0e0d38f429f3f1a4c15e86969f3306a47cc4f9d8a0a10a27cdc1a904021c0c0ed4f998ba6019c0ee4f9787fa108a7cac1a901de0c040ee8f9382521d5c77bc8090e690bee03c842685ef0bec1b882f69b0b01fc77b4ab58a06108a556cab515ce0e845564ab5872e0e441c98ab49987330c7c98d85040e365a7c9c20b041a3602661cccf198e08246614f91835a01340e4469b877e3cda34bc69b0b161a5a7c7c55709aa3e3637b857e9f17208c3b2c80b0ec92c2e344868b16151da63cd87689f1308e41454f878b9207427c2c09f018d3e0e2e2869483ef0f5c1ec81f69f030f5419141bf834e00e412981be9eff027c0724f7d813e03827bdc09f01951ae636586fe8d6b1ad42c986b89ef317c40fb4f77906a1e361b6879b0f193dd6417878390261e0a0c2c16703093dce04f80c89ee305b40b380c89edf027c071423f836208fc0154f6d860607727b5c01d0b413da61fd8415002211e27b3c3f500d6107a7b2c2b907193d8e0d4830b01063d860ee8f5f81d21c627aecf5d137a1a1c4db4f5d8d121a2c4f74f5b810e1d2e3a588190e353d6607487fc905320a441587c89eaf250c0cf895a9eab110421a8b3a9ea71a1c5d04f5189d220843e6c8130f993d3e1fd845f0092105a33fc5a10d9a19fc29e481d877a0f82387c81d0e1e1fa42b5481190421b14388c71110213d362a286d288130fcc2044f4b902e1ea27a4c30315153d1e0d381be8cf71b3433d4f4587e616a421d84088cf719ec29e4f43859216ac01e81c09e8311b42a1848e819f04dc2b2819a819b033400880ce9d4f0f5c7534f379e6e15aa79fc163079203640c74f19877a3c6279ec6a30dd93cee1d0861f0db13ce62b68f3787ca3cd63f787f10f2d065e0b481969e6715042b446e78ab61b9a114c1ad008e171c1728229039d3cc602984128e0f00343838704892f028c24b80ca8a13142429e442b80fa10aa797c56d1e5b1bcc795ce8d0fcd10ae1fe850b0bde10aa794c5bb08213c9e0d78319043e07d2792c5ab037d3c361fe8f0c8e5f1d44083870b8e161cba791c50308513c862f381f49e3f06bc2f3821b03e53c76160838c9e370ae41924f19872e0f923c3c8090f0d3c461fe8f109e2f0fec0d6805500551cae40c872a97132e2c5c4853c9e2b172402a84148f4b1f943d24f1390321d2a788c505089a1092227c44f1e1f179474f4f0d8a0a11342144f0b8a061ada054c16d01513c26149828f07193c161fe84249d3f0ff4213474387fa3c223a0cf050e811c4e38987428f873a7c3e14f098be6109a783c1af03ed1c562ac87149e0b20ac3f34f0387fa10aa780c3fd0be610aa406c1af0be607da393c80d0e4d3b9e0b38ee68f8320ac3e04eff82123bf63d1872d90121cb2402c80d10091dfe33c86928e2f1c5c3bf4efb8aae0ec477cc6cb0dcd1e7e40c879e9def17cc0fa4ef5900a20343d04ef38fce1f4e41587d29de31ce43f447138e261f0a3b0c81f0ec13bbe74a87e89ddb1f4c415881a9dd7134425447d98fe21f62774c7110fad3b860b38ee09dcf0ea40c240c58aba0312770c55f1dc13b963cf88190ffd3b8e0b4816d01c53b861db81849dbf1a241ce86d69dbb3a343784edb8b0e1aca76cc3e910493b5e3788ed59d1a206a769ce951d8b0e6c7624ed1865a0e0414d4ecf836206cc1c64ecd87c61cf437947038ea61c0c765c719010d3b2636583b50c6a1ba2763c1ff1b0d3b162a986890dad3b0e75883e29d831e4c39cc81f0e713afe75883e08eef207c3bb4ebd87fe100429e4ebb90de21ac0154eb989b613b275bc4db09f9030e06181c704f13ad615c823d075a0e32759c1610aa605e2758ce950f253abe1d7811303053ab606c89669d570ac41874ea98aa61b5a753c169026a065a752c5c5082d3a8e3a480e9902e1d4a073c0e7003203a2750c83507c21e6638b87988ee31c5c3b847f58e061fd42c24e9f901620c274ec6f31d370a2c74cc8310edf202c3b7476b90561daa74bc0f7005506660b481989d2b207c40e4e938f223a4641587409d1f20cc3a2c7f10e893a3641588288e7b20a44158790818b059c0628715876606121f4c7150e79060e0b3818287cf0fa41ae83e69d1705842a38395034605e2744c473094d) (ReplayFast.packedGroup 6 0x6bc0f941f1835e07c223cc3ff08f105fe0b3817e8303059c0c0418782ce061a0e8c1ad03a1073e0d681ce839706b40e541cd835a07320f7c1af03dd104e1fd841288330fec20c46178d9e185a372c6cb0dc91b8e36586e28dc31b2c370442987fa10a2161c1b30585138620084e0839306b40e4419582d206520cdc1690335064e0b481928dd31b2c3744deb87463aa220ac3fb082910461fd84109bd317bc7fe4de780f63c9a132c1b104c9379603b8fe2901b01fc4064de187f63c526ebc55b1d91374624f84148d6f0e041bd8324884b00ac2ca81f288470044170c29501c90a462128de1084601ac6e8829105c2053c35b8dd69bbf04b40154d8584320262212c2e1052201bc1fe84550a0a10926b9c071035e086414a81f28523377c170829100e235cc0348d851bc1377e170829100e2108c6c2c5f31007115474f4291900635cc6e88dd70522019c21182e1065640126c1c5eb1d3d0cae22a83fd0a060caa35bc6b70521355e2e08f229a870f5475a44238846055c170475b8f1e1d6a35bc6c11bd617c428386b699b7080c6f24bfb88ea12b255ac3150719029607082ad1efa02943308278901317a4358480382b60b823ebcf590bf9108e170815b08451cd605380e48847375c1488de105c2108c2188ddf1f5e404a211c2e1084605446b9471f8a3e1f5c27e46df80220392211cdd71aae378417080ef0e6a37ac2118dd100e21b7c38f44238522080c211471f9bc217c438f473587ea3ea238fc1af203207ca36fcdd71bc20b840fc842304323742211c2910ba20b846f286c30eb637a43c78faf1006377c2d48fb6882f14cc28642e18522336c17081f9041a375c20b8061201e378220bc29119b60b841068dd702b20a4466d82e1040a374420b807f0be6355c7ff8cdb05220b841068dd703f208146e88417201a35cc0d7807f0be607cc14a8d431b0a0bf46c180ef0062062c091871f0109105e1488cdb1bc20b841028dd1035e08346eb81f9082e0c6403d84228b0706bc18d85f103e1105e20b8d7283eb06bc0fa81f3062a3c2220bccdb05220b841068dd71fa6378420b85830dbe37aa2c1c29119b60b841028dd100ee350c21c84f70b051b7e1488cdb05c208146e881af041a375c0fc8de6882f336c07782911bc210e41fa82e1040a37440d7820d1bae07e420b8deb0bb613dc3d688090e6a04a417e842383ea07bc2f68fc6882f06bc7e842e199b60a44170842d087e10e46ef8de107f6105c02c805f00ba37446b985f31f39105e66d829105c210fc6ef83fb0872378421686df00a6105c2c385c51bd2108c281900a8dbf336c14882e1087e377c21c8de1085a1b7c28283fb20291b7e66d8d5700622fec14882e1087237842168d7301de2ad427985031bd61b7c094873510121d5c7cc87431ba12ad61488cdb05c210e46f0843f1bbe10b455a8deb1bda01fc6e88ff71f5537b61488cdb05c210e46f0842d087e377c1fd8424956b0fec2f78ab497f7375c66d82e1085a0a4421f8ddf08722fec6f04bfd8fd21f2e40f87ca97f70fec14886c30d8237a46f58ea50a0617bc21447a9842e40323a9cec107bd1cc614a8f7e8e4301fc78046df85fa0c2c6e882171fe10b861488cdb0e4213cc39885031bd614146b986c11bae2ff45fd86bd1bda37a41708dd11f560c2c3a98757102e202438c873500050b860d7807f0be6085c6c281f3062a3c2417086df0d2d1c863908d7302a61ea27e2c4e708170fcc2054721a0360a4439087e50eb23f146e88fab20123e627e2c7230f1e200c3d4873107fa0a440d7807f0be6085c2148d85088e0c6c6ef8deb0b52173c2fe47a98f52375a0eec1a903b91ea63d487309bcb06a42e98fea8f530a443608deb0bde3f12398ccdb1bc201846f282910ba20fd439884f30f52107a132c61104c9379e18d85f103ea07c403b8de68e6337846f28fd50e6237ac6f08de519b601841fa85db0f531ea440b8719011200c47e947319bc23794398831d0d69401e13d8f7e8e6337846f287311ba235cc80d82910e421f943ac90071f31379680b8dd11bae336c030901b0e4237943f28deb0eb2023280dc08b19b5379614885d10e461e3c4018de4a02f0a442e883f519b6018480b84f3083e1ea440b87190115405e6eb8291200a405c6eb46b786421ada7bcc07b035e0c847bc5019852a379e14b8de68d6f0a4436186b70cf237a280bc5f11f8b0a443618fc4a01b06bc806501580fa1092809c6c31bd1403e02f900f035e3742808c51f0faf1f5c40987dea01f017c02e8dd11ae6403618c8d84a0171af46f550099bd6401e17e86b49fa317c47e850058d8237aa6f2c2910bfa1b0c2d185a51bd237946f650038be21ac2800c03101113ffe2168e9e9fcb01f47f24ffd87fa01f428584289f2b019c7ca4ffb8bca109e1fe8073084d1ca640b87289f270184077830b09ee3e4c7e04fbf8b763efa7fcc08d1fef1d4c40b87190105002600481228f1320ac3c4836c8e3f1cd4404871e9ec308047b04583806203bc2c180848e630c6c35a4705859a139c08445838e32205c39887230f1e1ec438d88190e0a0fd420f81250b06034c0064fa989ee0c147d44ff587620bc27f9c3011f813fc60d78d849e4306bc7904fcd87f6105a6f2cfcd1bc93fbe304858b0d613fb640b87309fd70c040ee4f2387f6013c791408d8352)) (q (ReplayFast.packedGroup 6 0xc040ee50258f9a147a811c5c7039d408615c83d5064d404e09880faa01f16f40e6400980c61ca47f6800901b5113e2278e6884eb09d40e44f959fb607cc0e78d430399336e2e481ce8ddf3ddc3774123831625a204dc1231c023e7473f809b1a9e336c80c445b8092116c04c4f298b92073266dc1231c023e7473f821900e2026c6a78cdb1a66010c04c8451097239a266dc1231c0208647f882fd00e2055c6b4809b1a9e027401b8cdb08a21fec04c84f30092011c09e8e3d1be235ec1f981a700c603bc794812899b7026c6a78e690246336a741c26d03991cbe32a8e828247026c6a7812308aa11947ca8e548247048c0e9815b1c3205448074123a02637c43978e3d0b6a056c70c81fb02ae35a401f82c903821d247f6809b1a9e01940a88dc31af6062c1808122a027055c6b4872f1c7a00fc1f9842d02b6386404d8d4f00ca06a40238225013205440398d7b1b8639540778301031610c40918e750e6616f438381cd013a09b4699472f8e5e37c42e48f4e8e5f055c6b4842d202639a40ad8e191f5e3a04024803d0b6607ec8108e750b761cbc3f28d32a03312fc72a5013a02639d480ac6671d05404e21d8e3d1f5e3a040ad86c31c313e6e789833503813e5625b8e6899b738047ce84b91cfd026e66d809b03f201b46518ca11f3637c40238f951cea080c7008d73052a161c0f781cd039e0ae41358261071a0f5c0734f9588ce3e527cdc20903f639d46f28e009f2b01b404d81f90132011c6f88f951cea379470081fb19b53e561048cdb82b6386204dc06d19b608cc10c822f1cea380470c90251f3638f404d8f951f3638f466d82251be208cc73a822f0432406204dcf9b1c7a336c216809501353e6e66d822f1c3208cc8108e7499b701b466d8e3d0092117c04c4cdb99b600b40238045008637c46b48d330b6a1cbe0ad81511c32370c6bd82c902e203bc39781c099b701b404c842d0135128602484610131026e036809b1cea08cc233809881370fcc2508d330076055c0ad81511ad238646bd80ef2026380419481a900ce336c3aa87070136408c7cd5013894208643f19013202940962e585d31ae63802811c06d08ca11547348e5510563f7c3ce50199c02174c70c8f150ffe3c4c7868d69012e052c807cd7b06523e6a250c4a11cd240648078219045e08947008df10ba6408c71e843b2035408e70c90219f5e40763618e80a01f010c0368099201e117c71e500fa03a37c40368043013210b480c84a11cd2403c80d8e010b9635ca80ec06d008602642169019094239a404f826d019607342c3840f1ae638f48078e00a033027c02181f9203237c41368f910196031c80bc113075e15740c144a1813e010c80b81f9203237c41368f910196031c08983af0942060a80cc06d03fe406280bc09f00da405c73f85cd008611943f180991c0208bc1128e191be2407471e901f893e104a80ec06d20363e562188e5502a2055c7828d7b1ad213cc7ca501b808216ac2fe87ff0f3e3c4c2048f4708f6092c7d150198e62380280bc29901c940562328e68a01f174c8079013013e026478a87fd1fbe115472a5013898e100c69984ab090e25fa807c0431e4a34ca292c42d088e3c5471e44b18ba608140ed44ab895614942584fdf8bbe01ac0748fdf03b54036015813f01c13c96792882a9fef0f5c193412381de048a134c2690c2318447fb500b8ad61dcc3f4500985720bc2802c5f103e53ffe12285a09ffb03ec0154ff7814209227f9c4851e893fbe2ab86e09fd7019c66d4fe38aaa129a415c03b10553f5e2d8840a9fab178c3044d8580e236127e9c3a903053f461e981929f8f0aec07d4fc18bc63fba7ddc22100e202627dbc5e31f853ea62ae81809f3b086403888129f370c044e04f998ac606527c3c09d0e0d3d8e0398f049eb316ec7e647f980e61fe27a1c4cd13093d0623a80a89e632fdc5fc853c9e533bdc0064ed187aa3b4252bc33b0682295a793c48708113c967728f149e473c542d4803f0ffe1e7c2054f158b5217f26e8cfbb1e2120ae2438f44903f170420a48198ac6066240bc5590301204e14b85ed03e5202e396800c8ff717cc21447f98bca10a23f8c05d1ec507d610b81f48fdf017c7cd469b83421a6a3f2c3fb1ba11f8e03b8d848fc301ac7eb45db87ea176a3efc06b1fe51f760d38f248f37132c7a0417982c205e20c7c163031d07060d381c082f705840bd417d82c205f2206c3f3081906460b18190831b058c0c641df8352077a0ebc1a903ad107e1fa841e83b706a40ed41d9835207623c2c79b0f091cfe3cd873e8eeb1fc43ba47bd8fe21fba3c7c7f10f791c263c787088e1b1e3c38647238f1e1c8a26ec7e509b91ebe3f287ae8f77202c3dd47b390161eca3aec80b0eb91de640987788ee7207c3b9436d903e0db23dbc81f0f6d1e2e415878a8f0320ac3c0472590321c92380c8170e0116163fd85848fb71fe42c2451f8fbe147a3e3c7e10a3d1e2e3ed851e8eeb1f8c28f47738fba147a26ec7c709b90db63c5836c856f1dcc15b47098eea0ada006c70900191c06380800c8e1b1c340064f1180d63f0217dc3fd05f507de0d781f68b5f06b47c341bf8b5e06fa067c169019d1b9e36586e69e1b08247a14ec987f63cc275ac07d1e213aa61fd8f289bdb01f4786471582ce1c5207dc16b01f509260d8824883e7) (ReplayFast.packedGroup 6 0x1d4700809b1a2600240188d3304ce13fa651cfa50e61149673f800904ce405473a85251be216ac2e685fc993f00bc02d8086892b172424a452599463e9440082671cfe405473a85cd00123c542fe8c9f1c7a168c7348055096a149472a4ca38a0235ec13380311a6639fc80a8e750b9a002404d8d1319460164700c05f00c2380472a8e191cd23c9471e8e818a0a111c3fd4e198be637b2651c2670136344c0188d33005e0024043450184ce026c68980311a6600bc004805d011214046f8809b1a26017413380311a6639fc80a8e750b9a002438d8fa50f3e20046518e69096a09d44158e550b4638f402a85258a4a3f326b4c22305ca073a651cfa5100214046f88c9f84ce39fc80a8e750b9a00242fe8f150b4638f424ac4590929140604d8d1304ce00c46998e7f202a39d42e680090b5614042fe4731805e0222280c05d09ff00bc70c4275805e17347d34267a02a39d413a8d7b09fe37c42d5826689ff026c689842d202a39d421f8e3d0937172424ac0551f9909d680a8e750136344c2208e6908723ad472a4267806234cc04d8d13005e002402e80830136344c80a8e75087e38f421c8e55088239a421680311a6600bc0048ca319421c6c38c8f1301d207041338275093609c424a8e9f0b0e16447b4449b8936104476485c51ad20b3c7404267a02a39d473f809b1a2601fc03c826684eb026c68990151cea10e472a842d1e09099e70082671a9d09c628084ff0a7900c680a8e750136344c018842d088210fc7348e3d01db013c80f40318136344c018805b1a9e017c70080590e6100c680a8e7501da37c42d580311cfe1734004809b1f4e344a092cfa5100217f2076c0310012026c68980ed1a9e016c04380ed04ea353a076c04d035a00c41388e5507fa405473a80090136344c04f8079005603b47b78189203a022438c80e91fda327c2798141024a35ea80ec09b1a26017402f8d7b1c0205047804c9f80f2026c68980e51e0609ec2f98c9e84eb026c689805b009a405473a8e7f0e3203a413a8e0104cf0a0c258403184e2395404d8d13006a38f40198df10b9240747348001202a39d473f84b91a9e027c03c80e504f600c43fe80e9096240f2018c09b1a2600c46b480351c7a00cc6f882711caa172480e8e691cfe12e46a7809f00f23c5c07c80e51ede0f6480a8e75005a17340048ca3194217f42d38e8105de1a5c0e883b504ce0e3280ec445206909c604d8d1300c239fc80a8e750b9a0024138802d009e38f42d48fa78bfa38667d38800993f12c470042719cfe09c48194275a02a39d46518ca104da08440e682750b8e407470c42718136344c1388e69207239fc04d8d1300c2405473a85cd207612ec20f82711cd202ac0048c9f01121c6c3cf8f13206238f424f8f7b04961f746f885c9083140c62d49030a07b0a54700503b84e239a404d8d1300c200243d88723010e026c6899039806600d46f88e3d0b92116481a503780a63eb281ac04f0fc940c620584090a92136c3e3c4910f761f1a817c22b0b7a40b617181ce9f970b2c7e550198b6a10227ecc64103b53f2e2d981c09e4f16d47934fc588e6185a7afc2b9064d3c3e2dd8dc388ba1822229c30115150b862ec805f0506021c7af81da84e312d473f40099cfe00241388e75001e3f2c72a8669096a39a2138c02d001e004404d8d13040a082c7008df100aa014471e8d6904e2395425f82e11a9d09c62d4809b1a2610fc1058df1041a38641028e0103f2328c6508dc30be6353c0fa805b04d60b7c04281cb0e36171c3cf8fc51d0100260fc8e7f0136344c6518ca1001234cc13884531be23c3c73a8205041a10e47008e19205a3952787c1f90136344c7ec86691caa10dc73444538136344c216820b03fa39d470084531caa01fc7874fd98136344c7ec86691c7a10f473444538136344c21b90188893113c0fa8587039e073416c82611e120e3418b81ee84e3026c689802f03f2328c65082711caa114c6a7805b010a1c6c39284491cea0814106820b1c0238646f8902d80fe17cc0fa844f84d60b7c0e444498136344c04e84491be207f4700807f0972113a224c09b1a2600bc0fc85bd039a092c05a847b089238f424390198cd239a2224c4490829114e04d8d1303f2370c73a8de51c0207f46f885bd0bca114c3044dc380f207e404d8d13040a380414a86038be607ca138c1f90136344c6518ca1096a39a425f8d4f0cd239d4102820d0416380470c8df100ee0a540f781f3062a0c5c2c381cf039a0b7c130838c801339fc04d8d13194632848168df1041607f41038e751c0238646f285e71a9e0024138901903e9002604d8d13205a37c40fe8e01041639d46f28d4f040e38646f38d7b006607e473f80091b86062c81782930326026c689820b1cea16ec71e82071c3207f470081f912ba06dc4b0834b1fe2180c72a843312cd002604d8d131bca353c02d8de71af6179c73f8dc3031640bc13d90311fb60bf40048719010a10b4304502f9bca40bc78f5033897e353a818ce7f1bca40be6a7901980fe4062816c1f90136344c8188e19205a3804102902ea06307e404d8d13041a40be73a826d201d40b60fc8ca3194209d613a826d039a3e442c3858905b207d4784801903e2092418b838c84eb0b7c13a502b88123b942fe4fdf80da027c7ef5029807e0b240e0502780ce))) (q (q (ReplayFast.packedGroup 6 0x1a442d050e3a06a3cac2b550e187ae15940a28196a1bf164c2c38698a1bb0f5c09a8192a1b7159409b8194a1b3159409b8196a1af0f2c3208e9ca1ab18b42574ef19de215aa869cef10ad91d062e290371f9a03040c34361831e097e3a0856a84b3097c1b08258a1a325340cf89649a0b38b468284331c89425621e843b1a21423671a8cfb088238ea7ebc3b70dc927762a78fd7212906ee0dd896713ba42344e650918abe424283bc55f20ed433e08982f6a19b157c1db86e50cc21ba2865c779214d43262e381d0a183157c86050a3875e428a79dc54320ca3cea838c62d094d27760dd89dd1399351626d878a9627078419449dd92ce06ec6a28b1312ce0efc86490450d46143c4ee50458de241148384b1392ce0efc8648391067e143c7508b12a193430c4d95071867e41c2863c6a31d6d43163ea8e952095430e2ac8eaea183044c83b50bf8d1615243e8509d8d46136c23685490eea1bc283bc3b7030541a61f0873d8e7a1bc2589d079162540ce2a987c49a8b253c0ce89cc837706ec1f682ab037625f41d289b3068206ec1d583a50d2e259c4f09069213a0a8c07380d91a8906ee155897d213a06ec4b390772066270437e8cc0a06706ec8198239132140ce0ea8ead12ce0f24142876f106240ca850c55721413a6e3208e9b0de9429632e8fbf094d427615189a2a0ef0aac4c890770752058c15189db134625f41e48239217e27841d08687209a206c41088230f121de43b282af213a26cc1aa811302fe4294178509d836e429c84e8254a17f0ea42af8ee10df2060c0558cc1216603f408989c10c321d8c4d950bd8be207c285dc0ab02fd42e62a28edea16f137c07d50b587561bec66050b387563be20c8c3cd0d560642858c3a506aa0fc2857c07703dd42b6058825aa15708e40ea828690db21b441050a9879a1bca853c399036e0d0416b50a5836a02ac12a50a3822605fa3b8c5c303990a2e1458771098541be07e906ea1431bec77c4f778d4a0ac47bb86f08323048437a8e8f03214276055909c8ec70e641588333036e0b443b1825ea13f170c0e542d386d60b4a84ec0fd02fd426e1d483f0a133171c2e186e8a12f08e412d50958c3e153c36d5091876e3be2845c54f1e75125e315849720a5419e1c990670f260f841b3836504b60b543b1c7790ec5419e3b0877720cd420e1f0836505a941fe2b0857ea0cf096c1b582d49daf0f843c88cef9d1a41e238bc717102921b63e684ec90d707a47c048698d46203e1e086f08377259c15481bb13991f4626d86a309da20a4378470d9d1a1b1e1e690788bf33b5c825447d876a419a0ddc19d0376253a238c1c305e111be29684ac856b1e2c3e682b388fa13a20dec5c11f9906ee1d980c5211a15644ec8183211603f44ed8549037627041589090837741fc846908b076615640c189db0d1603144ec854910d621bc8418059072203f4436886902c604e484882b50566143c0ab89dd09b60cfc27687c90fa21f2c3c58717101e11c423782d7036a06ec4be81e3065208dc34e85f70d8d06ee0fc81bb037a1c1c386871b0b0a02142e585f919de3e8467650938f260f82848c3910a1e277426d868b067e13b416a908f8e2e1f42846c1a113bd3afe1cb8ebf0dad407e2a586c5203e1b5a845c3b30ab2060c08989b2a1133ac436c50878aae1b92187c6ab061e3dd437850858ab2420e38a8183009602e4085802aa0cf155c83350818bda07c283fc2a9139a06740d0894f13be0ecc2ac8159030541f639f87d0a0cf1bdc833507b9d7e417a83cc6a30de141de4ef819f129d41d6770855f04e63be2839c11305e941c634586c4a0df1a0417a430d83aa0c32836c2b10d4a07541868783105e40d2835c6a30d4a2c02834c6870d122ba2833c62f1df1419641290638f7a15a2830c6a5208e40d27a6d0350d0e20b474a8f4ca0bf152c76f47138e26130a82ec5631d4d416e35582b10ddd41661e686f120af3a3c0c750558bde3e5a3e1c46d0f85414e33d8698a0a31904379504f8d463b5a3e1c6f30f86130a826c54b0d0e1b5a825c6871bd5412676a86d6a08f1b14822c711105d410e76a90348eeb1dd441950418f9a13a281fc6410de940f62ac8fd2a0771aac37850399d1a40d61e390338d4a1bc2818c2b10f1140be1cc8549016240a6082817c8f8b0f1c3528ed71dbd1dc63b887c4a03f1c4441047d98fb220ca80ec5c70395405623c853c9faf208c3dd84909f4f01440e44f6f82361a741934f698b7a072a773c5591dcd35d62ac818499c701f47824cc1879e0d3c1f84cbf9aea33040358069197d33066ba8ce300ce33026bac05d00be01846ba4e978b7a011c0e647f988ae1fe271ece3d205139fe03a8e969ceb177c0ed4e69811239562d580330e361c6478980e90fba0704258839904721db271ec7511c333e94045476d8ba6017c25881dd05620f0c1b6876d0515380603c8d829be3139c7eb4d7b8b4e17f26a7c5ab0066174c02d871b0e323c4c07487dd038212c40ee82b1073209f41408d338f121d7c12d4d13809a073233ec051205d0b0e33e82c28e5f172402a8f948c2b01442e382ef039d14962238fcc8a03172402a841889ff174421c803304cf16ac7d3409b84c218541244031806a0222004c72f0a4a14046bd8267006234cc73f90151cea1734004809b1a2620047d28c9f1a9e) (ReplayFast.packedGroup 6 0x2be0578b45070f046c1158c1f023e314404a8c7b02ce0df41c1816903ae2da45ec818b128205c45cd815518760c8c1808962815f08ac04a8c7b015e19a489640af82d202bc4ad422ba1f6047c628803900fe01c46348b450872321c2dd85e70436370a08fc16921f2025463d811f168a10fc059416b8bba1fc208fc039012a31ec0398c69086202ce3348c8680730dd40b38383023e321c1158b690072314405990fb087e2d14022804702b62e6c6018bd918760bc40b882c9129102ce771803918a2047c643816b02da43ec2188c6907fa360c0158b85035e307c1c3837d016500e62c08b45007202641178c3b023e321c7d786c3193516062c08ee3170916060b6816b07f600e401581af183e047c643838706fa034475d843918d2360c059cc9505360a0c428403984562da40b6816b1e2e300c01c811f190e01240298b451736082c2c0847b1dc62e1404e805b17b205c404180b30e4e1c72380c74b1e1916060298b9b070e08ac1ba816d02d63c5c13c8c0316d2059c1c185810b8a326c17c82cf1292262c05889b48b0302548878c7a84eb1714887422b823e321c04a8c7b02d2075c628822b00862d1421f90f88457047c643809518f608ac6348d83192a17341fe81d718a216a40b5816702da3f84063872900560bec1258c1f035a2e146018065050601040ff87248457047c6438169045643e20ebc04f03ad08ae04a8c7b087210c45a28c510086075e24f8f70823f02543348c7a816f010c04c409584562e142c081d7012a2da402780b7089601cc89840b7812a2da40eb804f07f608ac5c2811f1806057c5a2803300b602dc13a8729183e27dc04382e11a9e1c0464a49f783ae02545b4804f016e2d142208c870b76149205bc22b016d1ca60b5816d035e01fc01541d784562e140eb858084eb047c3948c0283af131c294853b094e31441158b85023e300c04a8b6903ae3dc41258043168a10f402d82750e5307f41058c1f1f92321a13ac5b500823d6c7a3422b845609d2392cea31e8d09d60b482750532039a13acc69096a3252115c09516d2131c0eb816d02d201e414e80e083af14ec0b3852902da0334063804f094d047e04a8b69009a04760b3816d04da031a05bc581170902be0c58bd8812b02545c280b7015e03ac60f40b784ea075c5a284c70a7614a405584ad085a10f46f08c50815f075c5a2805f03a602545c280af03f208048968c3b016e01e463484b5023902de13a867d173616f40eb8b45005e05ac0b68f1718a2121c5ec8171010a1c6c3cf87251be202dc64d824b21dd02be13a81ad03ae2d1404a8b85098e14ec29480ab095a05ac0b3816d1cd2321c0578f17044e314424388e1141200ac028872917b102be017805f010e1c647a580e90e36074c0d4853b0a5202ac256816702d201e403a8c691766445c1fa85df1e22107c1158121023e28fc4fb80af0e0d39a60eb8b45005e017c043871b0f3e09d4263853b0a5202ac256882b0a02314213ac1d7168a00bc04a815f18063c9c6438441041616ac8978c1f00be09d4734512f812a449e5c280eb852a03aa793cc031e4e314489384c70a7614a405584ad085a3aa2893c16908ba43e2793c1d7168a00bc04a8b85087a3c9c3d38de50e46307c02f845783fa021a0ebc095224e2e1204ac4c70a7614a405584ad02d605b404e81d7168a44cc60f84b9096e325463483fd0bd601cc89b8e9f18a2115c01d8487190e20ac3d08727016a092c04a8873005502560b38047225e025289bc0730092444c225858f082944ce0eb8b451f3a44ca394c1711735075e89991391876075c017816b02ce1ca489b81f90422086c64f8c03190e1c6c2d5879f1e2607047938f0d058a31445cd805302313f262f3807f1f9144e60eb9139226544ee18c81eea273085c89bc2970c06160625b8c6883af075c2c05133897232522c0c4b9192a1604394c4410e01160602d8c1f0972325464f871b0f3e12dc2c08c688e0319446434581805e131c29d8529015612b43288c87105631442c09133180516062238de083af44b425c811d8ca2325206dc1a90e5203a40ed81d701b6160408e8700a26b144c2878f96a26707f422085d304cd44c67f08e9ea25f07fc601512d983e08146434a67833e299a895c5a5040a17f2075c16d02d201dc07551198cc6198488c512983fe0a4288cc5290a6215fc5f5911582ce05a488c816702d24452893c06d1dc544962a983a30db12ee609086ab1771448e79f91219d260f8a301c07f0c05447e22085ab041609d288ec7650f29446e603820b1915446688c89410342255a88cc1a3033a25ba88bcc1f176631a461d8c7b0bbe10dc7b0480b9016042288ad0d113a9444e0b5816d07f60124015511193b2253c0588990812b02544a1897f016225ca887c4590821443655f8a0d033e2912885cbc908662f32751cea303b5432602890c8a21302c44c4510788b2127420844ff80c213fa882c061083d440e1778118a1ff170487f510186361aca87fc49d08293f860b5816d1fc143f63a58082a1f705a487cc1bb17b143de2268d829fcf13cc17e805d1fcd43d62f381f2a1e7140c19350f1877e0f8a397c5f300fe1cba877c2e5039543b6058817a8c271b3c309853ca1d73b840259076a1d305842a38772a1930bbc86450e787f60ffc25346258c5618942d050e58d1e)) (q (ReplayFast.packedGroup 6 0x2fde0af85a1004a03921c0c38105f12fce0cb819900ea03925f7c04f08312f663498dca978b0dac1434bbf85b20e32120c2411f892ee63cc83e297671e641f24baf809a3a0a5cdc12103190e061c082788f1f096c24887678f1e1d9a5c2c2b91fed19161d781828c87190c32285a0889319a48524213842611225c0c5d322552dde2a084ec96e710ec7924b6980be3d823a0c5c50e8114de2d985369693156c86a4b45875e41ca5a0c3b520e913fe10584fe89bb013c7da42b787f213720d5c1ab056d1c260d58708917b0e7c45e4b3d878e40ea2c1c3a30b052ce62b391149667010480c4b2f80d639d2595c5c721dd2c7e01f8df08a4b014c292444f8446113a52bc07d1d010b761e9881881f30b7407c45818b8a160251fc0551e5128261d590a093ef157c7eb422d845a3a5a3fdc07f0ff516be02a85ae921b0f4c86c48cf85a6095245ec55121d922b62a883e31d8243b244fc18521d6032a405c3cd0de11fc61d185530e723a540bc906f1bd51f960f08f808e8310442ae87408faf3a44746818d060a1bc23c6c3b321091dc62a3856a8e53027401b880a8e4b158c37e857e8e3b15ac79586f08e0f04d41eb83228c6b06640dd45db872e41322c1c55302f50d9631a86e68627011c112808286230c4c1b2831083ef07dc0cb40f981f20b0a258c05f0961160602984188a7711847fd4537859e0702241c2c50d2d119e27382cf150d0e1e2e0910685031f5c0ed427782d221044428bb910c108ae75689a283af01042da8f4682bf007c7b5411f8b6a38f2075c7491fda04a2057c5a90811025622290fe811f013408f408580aa020a01cc039010a057c32e809501d6023a04ac0af16822cbc1018b32811f198c04781f90106003c0af8085102619740eb822b012a30cc1068c76845730fc1068c8a812b12e45c0820d16ed023e0af8085011e2ccc04a865d1681023e0af808f0cba08aa047c0850cba023a0bac27716562cbc0fd8b3282bf198c04281750cba057a0bac1f90b8609bc0e583552231057e0fc815f01d605d440981d722360a0425c838682eb057c03f8175167a2ce425b8b1e82eb0a040ba84b7070f0a441058c7683af2cf458f84b91691057e0eb815f16810a065c0820b16e505d6632820b17ed02be057817484ef09dc103820117dd09de60881fd17e508ae61b820b17e5023e106808e83af075c60d81fd17fd075e102820b17dd05d661b82051821057e59781ff165503862e08410815f08341008c1a812b08241068b2a811f2d041038bfe810b07e41ba837d070605a40ad808f010a057c0ba81bb012a01c432e815705e202bc2f880e102a20c9c52b85fb1702062c5d740af83f2056c04a807102ea023c0b481bb0cba3e746b98fdb015e17ec0eb40af80e20df41c1822a812b057c0fc808502b6025432e80ae82eb057c0fc808502b605d404a8467015d05d622a81f9010a057c7ce807101c219740ba40e182da05a414a80e082eb05d410481d79702319425f8c8a82eb14ec29885290a6e3cc45b984bf180d057e047815b03f205d40b4865d02be075c0dd415f80e206bc889837d0706057c7f8822b9e02141487941d788aa3e7461f8c2f04560a540eb422b80e23e7461f816d02d203840ebc4bf16ed05d60ad81f9010a025432e8c3682bf30dc61784311855047e2e182770399047608e819d034222b208ec89f033e243206dc8bd112e068c467408f8cba023a057cbff03f6306a04ac0950412080c5f7409597e607fc608408f82b607e45e28bd504122efc042c047010709bc3b840398072025463d80db011e31a4030808318a202146018041007210b404a8c7b08c6321c1058087010a300c01c809518f6118c643820b011e31a42e8808318a216d42168124811f00e404a844d18f5021601c809518f602bc04780511736011c5a2804d16d200b40418c51007210b404a8c7b02be0dd4294806108c6321c2d4811d1be2102c2048c9b0a92138c24185c7010a1c6c38c872b1e961e2c3f3811f01de176c65086790d321a4c16281c705ca3be40838c3b0afa02c41068569038a29ea08fc15f011e01445cd808318a200e404a8c7b08c6321c2d4802d085a047420584e3081215240268b690906011c5a285d1010a1c647a591050ee61f545d984fd02a61b0461d40858072023c0238b4500c200b42168084823b00e40478047168a0184016842d0f4e1c8c042408f812a31ec01c808f08c6321a047c09518f600e404780db88ca2d12047c039012a31ec04780af889a31a2047c5f7011e07e4896820d187605645cd80af192a12fc89340b38b8e35a2057c08318a2204c2f6829700f607c42c18bb305fa00240778fb0811f17440418c510b5200e4216808f015e049464f40af8ba22e14030808318a200d401c842d1d9601840b480e91dc6039c03b827b03b6307a047c11d16d1020e04a8c7b08b200e601c800f023e314487d8083170a01e40368c69168a10e47ac8c86810743ec01c809518f6020c5d9806f00fa2d1463484390165020e08f8c510072003c04a8c7b01060e1c5a28033005e300c5b485c90fc9020e05781f90456307c0d4811f18a200e402c809518f6057c1ba81670a5205a40eb8b69013a2f640c5883f128205d40b88177173640dc3748971011e2d14041871b0e321c1c06d80f5050209f43c688270db1020e01c80590105) (ReplayFast.packedGroup 6 0x25a4058894099b3011c6504bbf85be2efa66bccdd1ba633640ff820b19ad374e66e820d0406335a66cccd9040a373a66eccdd1ba607ec1038cd69ba737dc0fe8cec99bb37646e9820119b945fe267897ea2fb17143494381875a013c0298380a2f719642344ead9d223ab28bcc59309c1434686881a303422502538c5450a8629c28bbcb9b137d2c262a28543161145d62c985870d250bfe0d681b305fd2ece1cb8bb31dc545ce2fd86c885ff167c2c782fe8db708e4343861f0db53b0e2ed83971d8545c64bd81a112b5297e51d833b14bd3c66845897094930ef478c90d514910c361e1830ca2df15142a18541162945b61df8360a2d70bd433c8c3fa0ea30fa8b4c393072e266a645c3971915277630f83a113b92a5e54b83a114ed2a4e549904d152d3b0645e8ec121a93b5e1e08ed6a2cf16742c68698a28f136428645298a52451c01c5165856218428aecf911f4e05fa18fc31f1e112bee2e3869495e7457457d8af2a2bb1a248ae4111817e04440bf51638d86399a7b9c0431ee543e600890f89eeb004400780e282870f1c35581431eea0c32814c39b205137c683b810b1be24372814c54d20512f160ea833b178a0c32548c6a515213c5e06890dc858f3c5c1f041818aba04440c0412f825e0b1a8b0cea116793ac61cb833120be3a66758881c85133a64144515f82420c3a836c333079641b28aec68715e1456e0db8d88a13f407484f86e2a2b302ac7705157852a43728aac39105a9454e3c890d4830303040c04df1a1d6307a3f2c39107c919fe2f7867e8c2308e41cc836c869b42444fb83b70d96059c1e98fe11dc241dc1a680f9053e0a9430841e187aa07841e687e51be20c928a8c3cf069a0fc21b2c3b506c93b4e1cd8ed2a29f171434c4b178d4e1b12010c0210036039257dc68b162d2b7657d8add15c92bee19f833515f50b0616083249d9b0f04766514da1b21ad276ec3911d6504ae1ca83e4824f3b743c8400582560014093428d851a1e42759c3c11d65452e31686e0a2930fec1ff911b1691451e30c90b2a28b07ac14d5143820a1a2c16a51418bca168289fc4db09d52b7619c8adc9ec30f5c7b0513d8cf2437c3594ed39da61e4c759c33f07c50dae1d18eb2858f0afc3f2425586d60b1c12a430f878e0c3a670d0dd026a338438351398b7a073a35bc28f0d6d0a36748818e85130a341b382889d671ce474a8eb3059a37aa89bc39b0a9a04140bc4b9b878a2e6a899c69d101d336e39c81788e77015466d42d18e761de4168513180da0392897c04d20450b9e1d882e707e140fe81f8790a25b0e4c12b512b8b560702740c3571d01449e00c800f0195446e0128017018d39d60e28e74a2330f340c65117808636120c7c3cd031d3b761e08edca22b437414a8706a2270ebc689510fa1fe011c1784d138226344c8515107848602ec7a043df87760f7a40ac0ab10293e2e2de85b905ed205607e81868f0b1e1440a46d59f161b5282bd0a9079a415a87fc2f120ea07320a1c6ab0de904fe0a1813f00553a0615c8e80860f0f1c4058307031943ee025804d05ed43e600780e485cf0b9c4fb50ef8d061fd276dc6791db61a4a876c7d909f13a4e1d781171d2543561c983e4a14b3b543774d13a0ea344c1784ddf879a377a850c81b209942163528c8a9bbf3a447468ddea0eb0bc42e382f48e131a7428645858e121612839c7b70f96123c28c84e88db70e8412d8f8b0db541be1d0904c8c2318441c650518ab618b4374503f9d1a202a81dc7390f2640e61e083e4a03f3a3480cc3cb20a13ffe11c82549ff712145994ff787a606627b0c565028a066a6c5c5ef0d6513f635384db024213f2672c5f10d6533867b0832699af338466b820919c9331e3b28254998b33146638d8b040a365a173c2e720ed21ae2af8ee104e61ba209cc13910d53f861e983f09be31a7408d8df09faf14b405c80a89f930e8c7594fb583aa36427d8c5270c8933f62188cfc9ad30e8c2a98d689ee3065c03a81989edf0eb408b80bf02fd3c0640d8e8d16790bfe34982f284fb0bfc13e4ce79e02339a7b5cc47192608246074f618be201dc0f94f5b8bc61aca6c6c4e10a79331666282030402333a662cd8d041a3312377c3cb20f109f61e1830304fa1bba7a3c745106640fa794cdfb19ce081c6ea4d3780ee01ec69b4bb39766209a793c39707823c961f28f178f223a348284f0199be07fc6884ee3872e1b5a75dc6b917d93ab63c883e69cd30f0419c8e689d471cf41f14e978c32096a749c1c505e13a0e08d815c9d0307843834e75822a0bc2373c62d0dcd39a61f190390f2138f60a981969be3202c747818c9bbf202c7b7818c9b87148c29984ae9b070d0c1f347d787821f5a6b4c6d91db2160a237c52108dd325611c8c94977314fc75747d79036209c3eb8bb89a9f04cc6ef4ca180da026264dc79307c91dae3c0876b03aa0cdc6344c95855e1e2263dc553074631ec0bc4c1f81be307a645c687203d321e0da82f098f73b646f54c7798ca428a634c30d050b0dac1424c658332027c5f94c5180f607ca61fc69305e9188e77a86229877043c08b802a986f3b041f24c339d26063a617c4e71e4530ae19c8d9a983f03740154c1b80a20732601c18318060612608cecf1ffe0e32531c3bf0776298a603c04d201d300e02580ca97ff06140c1804b1ef5)))) (q (q (q (ReplayFast.packedGroup 6 0x4786026826d1ef53c2e5c980030d9a1b2c36086c323c63c2a881c6cf0a720e2c297852718b6312c1fe867e9f5718d45e54f0b8d9a32c465b850710121ac465385ef18de12d43358c809c3312d46534d7b8d9a1b2c3494ba980aa440a5c9c003172630b45d48c3100fa14142238f04988b1b2c35e917518852ea65d4822718712ea65c98c2d23b2172c1128b351826017c00181f908722ea461a8c450ffa20040748fa503b612dc13d8b7900ea3dfc3988b60988b2e0461e8661188d2ea621c8ba91702198c61e4ba9887238625c9cc13044a2cd40fc8b931862177c21982271e1630e25c9c6cf0d9a06b41fe8b93187216f48a04b939826000c1128b35172631142ee81f9087e3c2a5c9c6cd0a1617bc3584003844a07e41138003166a304c61c85d3172631145d48d7b185a3c2e78a805f10023e940184d7b844a2cd41138c39175207e46bd8e199c3220026bdc225166a089c61c8ba903f21b343658d7b18863c2c0e18afa9af7174c6bd4f0b8b5e0ddc3658385219245aa5d4c43f087230b461885ef23b12e4e1128003166a304c02f8ba9044e30e40fc8fab0eb23e941538b93085a10fc24d8c2c97271af462190c920022e4a5ddc48b0811000e11381f900062eec7858c1d00be3db43ac8fa523c2313c01a808923eb10f463c91f18cd6324a8f0c2270d9a1b2c2e48fbd8d7e1a4c6474f0b8d82000a5ddc227044a1b045a14003844e0e141bf8323044a07e436680031776362c5a74bbb8d9a2eec6c58c269777017c3ab85ef19222eec7f587591f4a00c462d808b176f10b424d4031887e00c23abc3fd0d9e1b340d685a10b8e1d5c78591f08eaf1b347858c908007089c1c2837f064608940fc8bb723b2000c8e78757197f10e421f8c4a8eaf08948fa8b3a800732fc36680030d662d3a001c75700063ef23abc6cd0d662eea001c30100061f7c7f58c6680071b343ab87591dee3e94001808909e600d435d8c5a9f7b1b348f04bb7844a32fc113838506fe0c8c0fc85cb176e30745988c17184e10e48fc87191e963ef28fcc43901152ede112822703f22edc2f48c91169e2eec63884391fd638643ac4bb7844a32fc113838506fe0c8c2fa91f906022ec42c386cd0d961b0c3498bb6a3f3172c113822503f207743ab87591dee3e943d786b509e647e46338bad1676000c216843f0936312a8fcc225083e10b48fa843923ef126c8e751f5885a08945a1843109362cda566c6a3159947ce62f843316a5240e35189029eb71b347ad51d1a3a231148f8c6c31961474636091d0a3df320c8f6c6c1186947ae3608c2ca3d343444b789d5033a255a8f3cc470d8232ea671c50519c547968f284350876312a8f2cc63086231328f1c5c70d2547863598c26a3bf18d45e151dd8bd6191a8edc5870d61476636786cd035a0fec2e485a0a3af171c35f8c8ea3ab1b0465451d38d8632728e8c6bd1885473e6338c4f08662d0a8e6c5a90b4e315a8dec3ab23790876038821d013108560388047042a02628e5c3a902fd0a062e982809e8f0f2c7a38f3ea3730f042a291b8a39315042b54f39877e3ce28e3c19703750f7e19c83dea38b158c1e98196a2e300d42d6840aa25f45c44c24f2985ca44ba3a5c74b1f95337e794820103f6337a6b5c2c9059635aa22bc03308ad470e1368a3e980f09b46034f678bbe3d9a8e0ce8b034630da39ec73d20712abe2458253155d46fe0228fba8dc70eac37151bd8df61b928ddc5530ad23bbc6f5428d851a0f9a8dcc3970ad61c743f487f31d2a1e6477186bf07c50d8e343854f09b63ccc3f387e90f963a5427486d70da60d8c240878aa36f107427c51b587561be437351b38bca3e5a759c56f1e6a3aca8d8c5470a82254a093c6a30722049c75951af87223f1619f8ed68c4f189c7e2486da0be1a3443651ad87961c72435c3b510d546561ca9194825f0d440974537807a14da3b6c2050ed939561028e54919f0e64467505b878e416a7bbc3c71eed403603a900ca08b0f048224fb182ce0b8c7d88bbe95930f1c5644753872a1d4a796cf2d0ad533ae2828ceaa3570e8436b51a9873e05ea8d3c36f064d46561cf9194884b06bc21247538ea605ea549c10d15254696453868711613b6676c908aa347422c4c74ceb80fa10a25f7c5f30b41185e2528bee848f091c30b4ce999d210c467551a19c1a10cc70843818702104a8cfc3951e7134c630f8d30a33b0f0479c519b9e6a0f9a8ccc55f0dd1465e1e08f2ea32b0e8c5605193a1c6258a8c8c877099e21ba61dcc3b0305463e200859d0b2a1acc286518d872a05ea8c5c5430a822c1a81cc397207143ee87d8f7aa31317147cf4a9389be2a4a8c3d0af200a3d7a8c2c5430a82278a8bfd17f12f93c6678c895ca307157c770809f113d3ece2df8fb30c6d46062dc85bd05e507160e2805305ed28ce2a385430a8228ca1c0c055070143962a18541124922b61cf88aca0270ec487286e8822f0ebc08b804f02fd36362ad84a6857b0aec1c282bd1b193de62ae84a6952f2a5c4ae41f78be23de40fb4a97928222f44b44a938576404a533c97b0346250a51ac5450a8e150451a4a29952e2a4a4fec9fd14ce28a24fec1a1034627f25f7c5c117dd297e52f8343067228e202bc11500ad37de1ca8393072e28526ecc9d10d0e275a6e9c073008e026212fc25f031930ce1df8c3299bb) (ReplayFast.packedGroup 6 0xc946128cb106062a32342c1df182a000c5cb871f0d0a2a8c00186cb154e00bc7a9471f800612142438b9d011e2d5a342c1df182a2e5c34286cd0d961a4c0ef8b970836048c00186cf0d9a0ddc3658385035a2e8417a91d9039e005c02385a108d212d42f08b9e8d0b000c1bb86cb070a170c2e39075173a2e842428aa3154e1a3454242cd8bc61d620efc2cd0e3e077c3358684897712ec3c546858d86311a166d02d0cd23244627871f02461b34297837f059a161c2e186b10d663224279850705fa2ec43428b4308ca480a342c6850cae3232342c03500d216c41fa81230bae182c20f87ab0f5a1ebc3cf8ef7081604a400586850fb50b3681686691922077c627871f00061b3c36682cd00a207343ef85f102be0a740f947df9872048c60e87df02ae2d0a3efc06b006a080476580e90fbe05345d842cd9872313c34080030d9e1b341bb8385035a0bd45cc81cf059a139c00b8047150e16845a185f10402307238fc6690d9a1b2c905871f0b521694629865f18bd1c7e0ef902d024614bc1bf91010ffe1ff4400879f1e963e948e18c431636315c591871f169a11940a891c717c11c7e2e880351f9e481c882840909b611b42a4871ea003018480051018ba2077c36686cb23c644028e6d1c717d9470e2e38d7aa203048c62185fd164708341018b4d238630920efd02d0cd2048c01781df191e32c42e891cd1eda309488087fd164617f2880cf6d184a01ac2e880e91e96107c27986b505fa3c44591c20502b62d320efd02d243219a40918b2303be05645cc41df83be313a591cf6d164619ac6144f6d8d9a17c48804b238cd6074c01791cd0ba2048c0ac8f6d1ece13cc35a82fd23ee3c441028b23242a475c3cf87ff2273056c89c521582b62cda591c15b16453db67b687aaa3ef1d547b6c79f1ed9077e58f879d01d23d2c8fb85cb0be217a460e8c8d00d63d9c27981df0d6947de36686b10d6613cc18d8f67183944e689c85fc83bf0bf432081dea3b32a8454d868d150540b6816866923e11aa635487f6a05b19a4335902ca387119410a513996a60814614502d8d3a2eb401791e69edb32dc62f91d717493786028902c975b324c35e8cb6975708047b64b7197ba12fc5b84123885a048c5d58bad1bc244e48e1866523e5470e8e18437086631328e1cb3f085e2cda89cc123085a2eb46f091c317562cec625843d18c632fe3328c74975b2eac0018cbf147e09b45d64cbf997e2eaa7aacbcf165210cc5e54cbf982a000c29c85270cc6301c2574c15800614e429384a9011e129a5d6c0030a72149c5d68a3f0952196c2574bad8a72149c318866909592eae5d58123238647da5d5c123238610b424d8b7b997e2cec2188b368e773d5459f843918c5048e8e18003008e48545bd91390246319c038806f175a487c60b412380062dec39d80472272073c2e181c906fe4854036852f00de066c03885390a4e09b42578bab086232245c18bb116ce122c0918bd697570dfc1c28c4f182a2eac0ad921d18592dee90a806d238610b490d9221244647643288b7b085e2dfc25f8c7e96f72dec25f8c54a44702146f051d9a3ca4762910d21b238648842de85c923ca319a910d1c30626486c023842d000614e429381cd04da12b46f091e518ce199c63a521ba386486c910866918cd488690a806f23862eb40388c170006487e1bf8385243a056c618521d865e080c180832312f1486e90a837f00de01c40018385243610c490f832f0646488c9108377070a48745d5522386ee0e1460a921d82ae4872910c301040625e290fc377070a056c0ab8c2d243b3ebc17a521ba42a01b43348657170612fc6465215808e10b40018098a3eb319c8eccc4f085e31e28e1c42d0006470c6e99214a38747d48a0842d23b2313c6f0921b010b000c29c8527010a470c256521ba3b245048f851d9a3ea1104622cf0b23b2486c36086bd188a00bc640866b196d486e29783fd035a149c36785390716172433f8c83243319ac65d4f0b8d9a485c7858c5aa42f1b0435e8c2d005e315a90ad1f5176e2cda909c6c1166947d68fa843f085a10ec9098b3f0cd62d4a909c0031ba548463618c34a41f47e45a751f5800645048fa8b43085a374a8a0c1ad0b7a450231dc63b0fed48363a1832ca417478c64750f39fe243cc3fd52098ca631d2903c05d006148165f086c3178d480e8e38bd6a40300d47f94bef8d9e1b341fe8bee8007084400150038a0e1b3480140038446000a8ffc02f184a47e435e8c26a3f31b3478551dd8a0a3c126c5c6cd1b15475e2188b1e9f7b00bc5a64f0b8bde140c3584dd18b5210fc7e74c3b887e31325c9c6bd1951142e36791dc805f1b34365802e844f1b343658c710d7a31bc017c2e515f5000e1138f0b1726000c36786cd035a00bc61d83fd0b42171c6478dd10a161ac26e8c6bf192130ee1138f0b005e476460e8b93044a07e463391cf0eb232448eb8fbc8eb31b3435886b309e60bf46e8402fa3f23c2c1138c1d00be000c0fc85cb0b2a161c7de85ef0bd2141c35a82fd03ba1d647d28c3b16ce00bc11281f9010e47de21691f698773234633804d04da074461d84bf170530ee136804d06ee149c0d68075013e30ec7c24fbd9e16089c5c98c910d9a1b2c7de51fd8d4632ea8fdc6a31ba337447b351f99e1608941138b42a2831b3c36683fd2281)) (q (ReplayFast.packedGroup 6 0x11c00181cd04da077c0d6841b008e000c0e6824b0b4a00c42428fe9100e1e944158ff3007e055c5ab431b808e00c430581230006313c2d68485044e07345d7824b0c462d9a113c0730b0e200a018c0310716077c113831b18cd19262e585e10bc6179c6368c71182e182c33881a90fe90c6e0ef8cbe844f00c48a091f1071500c61c58031044e31543298c5e844f00c41c5822706361c7c5a5865316a50c6e0ef8b3b024614bc1bf815108ca471c5e7422780620e2c11381df241231b2113c031071619240918003044e00bc32b8ca70d960c6c611820517021ffc3cf844d0d0a45c218dcff106362e4a34fc20500be0a02113c0310716195c22685f70246000c1bf8385188208341138ded21e60c8c5da8a8b060a1d5a113c5ef23a900c61c582270062202432485a50246000c36589210d3e1e7c2268aa3041a2a843358c45006a2a14057861f14f209b45b74aa38c921694091852f06fe30b401a8a85015e2d8423d91e10c6a2f1a34fc5cd0b4a048c3ff85fd1702083434f8c1292432cd436191c31699089e018822723f24862113c02f0bee19ac5d64031901219242d281df0246312c59d803112421e7c3ff8b81182e3db411349218246000c5428b6304da3ca47c88c6f05c62c7c5ca4031806a17342d281231862083478a87ff10021e7c7d28a85015e2d8c23d91e116fa016c018480983be1c7c23280470c72048c001838906fe08546508c1716fa0a6c14189a28e3f000c228469f8be601fc2268e9e8cff327435e91f900111926331866b194911462288dd28bff314c2e1841ba42e440a1c5c1df18c6450463c822903be318c8a08c7907fa1b3c29c838b0a5e149c0d685c70cfe00bc8f7422999021af48fc8c8283bf077c60a85ff04522d948f08b7f097e31fc32a8c848453077c60a841b0c9217fc34f8c790452320433e871f18fa17441fa8123000620247d382e3242120262d48a850f4a122c64086cb172e139c5638921162a186c34187da8e3f092c32481df0bfe1a7c63c85a9024631f438f8c7f0c1609b4551471f8bfe077c34f8c7908361b3c54d8c19040a080c59f815b186908a62d4812300061b3c2e3867d175e31f45b2848b150a1e84402871f04963fa463f8a9b1832081410182288e3f171c00181cd1656011c61a820d167d08a659f822918691a7e0ef85ff0e3e16f42ff864903be048c00186cf0d9a06b463e880918fe175c3058aa70b42178c2f38c8318321a7c6038b648d3f06a42d683f5150a1e747a587f50d3e3d9a553c5ff03be31f44048c7f0c1619242d685bd0246000c00b900f04962ebc551cb650916188e3118a84901317fc0ef864f190917fe2ff86510bfe195440485ff0836077c60a86cf1536324c25b8aa323c22d7c1028203163a056c5b04aa380060e241bf8b7516aa080c1368b791f223ec406648098bfe195464986cf0bfe2a6c324882b0f3a1e7c7a587ff10112a6e14b85ed0c8d202609186cd18523d9c2798a9b1012479a54dc6490b52174409191388fbf305433e45ff83be305425a85ff0cfa325a2ffc4b50c92106c09185ad090a17fc5a5803508121e747a587df0cce32aa3efcb4b191a17441068205220a310461186a31eda32a22ffc4b50a7214bc29385350bfe1f7c25b8b888fbf3234023841b00060dfc0ad87df00da31042c38203039a073c611829d02a2461a2ffc0030d9e1b340d685bd045a12dc5c5829d17ee17fc66c47df8836056c6b98c410406308a3d6c26d03923abc066467d8d9e1b2c2e18b1a8837106c324c1df189a317c32a84b518a9106e0ef8c150246000c36786cd035a192420d85bd0cfa121454c88e116d919f620d85bd0cfa077c0918003035a35ec36786cd19021eb427388e316d9106e324867d007e077c60a81230006106c2e387df0ba22a1c6178c80950f3fcc7728aa68fbf31e4647848509ce2a8a20dc6490b5a19f401f81df02461b34365841b0ba217f479187ff09ce1e7c7f987de883719242d6867d007e077c60a841b0246000c63c8c93090a2a6420484690f42011c40281cd04963fa432a8c8c8c9319f40ef81230d9a1b2c3248c7d0b861c7c63c85d11e46139c3efc6931901192633e81df182a048c00191c31646192454384e71536238c5cf87df19112e7e00186cf0d9a06b404785c316ce2db62ff85a08c93000c2438aa309ce327470c8649191d2c8e2e88b730cfa470c2e88123185e2a1a58dc26f0c6d2a9e2e88f14950f000c64e808f16d91eb63658a9b0d0b1a1c550467d8cfa1a1402881df182a000c3d68b6504da072408980cc8f5b19f40ef8c150d0a1eb463e80030c2a3204365848b154e1a1c5514a8580762eea3d6c0030c2a32042e18de1186a1c7c3618c788e3f1964642467d8d0a19f424284870f5a1c7a3efc5bd00062ebc5b547ad80a2000c2de8baf0006020c5b5471f890e121400186150e3e1eb40018615011e30f48e98c888f5b2d845b686c316cd1c7e001861503be106c09186cb1bc20b8c2e18c9d0f5a476233ec68503be305420d812300062a64551871f0cfa1eb60aa84688e3f077c60a80030d962a9c34386850006077c60a86cb154e152c091861516361c7c64785d10f5a32740478b7316d91eb62d485d10bfa1ffc3fe879f1e963fcc00084b3083e136c8128eb88e3f310c00188e10d9e1b341bf8385035a16f42d085e70bc6) (ReplayFast.packedGroup 6 0x125436882e506d610341ff84010a7a158c2898671918212dc25a90568c4736e425a8db08a170b94368840d0bfe12561c583fd17da2f3c5e98655096a2f72206c1670b1a16748d2869317bd0dae1fe840c85cb0ff4172836b081b10342858495179a10bc2bd450b87fa2f3c218842f0cfe2f5a24ac5ff0ce215ea206c3fb0c450dae17283fd07f619f433f836b1b3a368421c8cc9111a15bc3f48e951bd6056c3618d9286d719f41b580ab0a150dae1728685086219f433f8db50866333c0ad8d971b82347401d871f02ae05446a98d6d01de0dac3f4856f11190dae24a836b1dfe3a5424a8deb0b62103238fc48b0cbe36f2342c2e50cfa19fc1fe8dab087e332c342815b1b291a16368858d0b3a1a4c1fe867d0cfe36ac3618dae8cff199c3348dba8cfb0b9433e86670ce119f61fe83fb0cfa367421a8da08cfb10bc21d8daa8ce30ff41fd8da7085e36ca324c43f19f917ae19f90f0862f3b6445e42e585ca223418b857b87162f445e985ff1b7515d61ec819685cb0c5c2a9856d05ca15d443783fb0fd21ce474a8583224a02ac30c84d109550b96172857b0fd21ce474a8583091644922bdc3170aa615b22bac3170aa615b417287e9092a2492285c88d0aa6434c2c142e5862e0b94446887d0d0e46ea172c50b05ca0fec2ba857b17962f2475e450b87f6367a18bc3170a160fec2f589330c472f2c6d38bc90bff15e42b98ebc8bd71b442c6859d0d260fec3438da28a17132c2ff43178a1617ac18b89330bff154c2b587e9098e0fec39c858301563a548928619095621da18bc4c7062e24922f5c86f092a1fa428985530ad622322ecc3c107c50c5e2aa83168b7b132c43b450b890e12146b444958e723a547e484e71bd5102e34080fd18f510265ad8ebc871715f45f5857d0ae215dc5f68ebc862f0ffc1fd90e7095218640558d6885cb0fec6d342e182be039214cc4e7081908b618b8ab480b7016c220808683bf01740ef42278b5617f20efc033040e02220e7d05d229904762d68a8481b7047406d41238082102a040c5572379000e00184950102000a042c4b7096a2e2a040c0850a0100c665584b518e900be5f981ba8007000c0d680310102450401786030be601fc5f785c710260a547818503045a048c65384b91719048e09184b91725048e35e8b8e816b12e45c1402f839e02048a080b50062048c0ef8c4f183a00d42d684850352017c204879d0f4e1c8c0438201187200bc6478299191a08b42ec822685331954649422d970612e46464227989e16b41f98227191a182c3fa867123f23242113c2990a15077e0ef8f0b0101077e01881cf010202d409192010f3e1ffc5c081df041a47fc60941df824602d40e7803124021e7c3ff8b811e2a173461486551845073e040914107fa02d4018812300061b3c36681ad039e188c6298c89006a121c5b5804d03be325c2f585a10b8e32741138c21040a017c13681c9010e1c6c3cf8b1f0d862e741718c3c844f188c04081df192e000c03f881283bf188c0409141191206b411381df1841089e3118031039e314c2438b6b0102450464480b5006a131c60a8123040a0b848f08b86839f00c42638c15039e19f462941cf8102450401884c7182a0e2c05a803500623d143ce80e90c46073c04080b5044e30842e9805f03ba0bf43528d8b0011089e04081ad03bf2fbc2e3867e839f020405a8031098e3054106867d187a00bc33f40818062131c60a81df010219f4635408183be312c0e78c670b5200c426380b5010211a41f98c150246000c36786cb090a4804588891315321e7410682051862305c0178a9b18de31b430585cd21dd073e05a81df189600d40188123044e31ac2d6848508121e84402822d0496073a116c1df189600c41138c6b090a02d401a81230b5a10243ce80e90b7a0fcc00186cf0d9a06b47b4900f002e16842f185e70c9231c460b8c6f17560b94618422783be450432c8c74816b02d40ef9141167608b41258c4b0b7a00c42638c150246000c33e8baf18d62d8c2d68485150a1e8440281cf9fd2194463640b58062077c00186cf044e312c59d8c670b52011c3118c6b090a17fc5b1803b10561e8440287270d0a073c0e48587049602d47f4809d18da2df414c86468d0b1b341bb86cb070a056c0ab8c3e8bff011c01884c7182a000c29387ac883712e45be42278062131c60a8227083617fc33e8b468c4700c426387de8bff077c0d685ff0062131c60a8123000614bc1bf838508aa0cac311868502a2471c7f88487174e2bfc5e1830b17cd1a1609180030a5e0dfc22a8151238e2f6c0478b5a8837089c01884c7182a0e2e33e8c88844f048c113838b08363234297837f08aa380431a8bd68837048c297837f0836315422a8e011f55106e001837f070a106c7f88623865605440ad8326883700c424284c7182a048c001841b1846115454c820302b6310220dc031090a048c297837f0836115470091de883700c42638c150246000c20d820308aa2a6220dc1230a5e0dfc22a8e010c6a056c5e3438b844e0ff436786cd035a2d0c5a585eb0b42171c18dcb4d0d7a483a113c0310006182c1138b43166e16942e6848506362c745b9882b0f3a1e84402862109722c841c58b31052a180a1c5cb3707e606a410187f5166a1a0c7de431b8062131c60a91e109722c82113c2270636))) (q (q (ReplayFast.packedGroup 6 0xbc44682e1236a0ffc1fd8f790c3217fc449887d1e9a21822ffc3a90cc233022ded0191135166e2cd88071b6e12fc69d459b81b6201c25a84b71a7913561cf8ef102f511267778f328813213444983a10a8a1c3c36c42e1805e22342049191081216542c684490c12112411983fb05c2135471783fd1c8e1024683843310dd135632e84498812166c2c68029003e005c01284490c6e0aac1518aa70106032c04c842505222dac46f87f511611126170840907fa0fec7238e2f1cbe10c443742e181b6186422482e10df219b2170c4490812007c00b82e1055602645b54449881216542c682ab0c11102615184490df21024012801f01ca036c1fe8e4d1cda12fc6a544498892102444b4449805e2234204858d07fa007c00b83fb154e11242348607039a0a4446b82a30cce3c7c68581fd1bf9112600b802501960ea40ab817e881300bc2de888c86bb2dc45e742e1922a239c30f891e84ef166c2c685950b3a009415182e0805f1bf415482ab01b600bc2bb85550aae166c2ca858d0c6e19b42898608829310d42208cf2805f0d7400b802510ee131c26a857109a6032415481490812143c0174149803e005c1558098805f21dc2ca859d0d6223542b884d50052007c0178ebd02d2052413b402f804a0dfc2ff82a3005d102620484490fe921de2bf85610b2a167435888d5120621da46ac595003e0f3c660834f06e20aac19282a303e521de06d83fd1ce63a1425a8e5c900f036c1fe8da91a7212e46d647df897e2dfa2ffc3fd07f619a45bd444987fa0fec7aa88d51d790d76154816706ba3af47738017004a032c2b08aa70752060c2ca83ff0b3a11242d683eb079e1aec5a688e48b5b056484d435d9dce005c012852f055215fc26980ca81b7166c2ca835d01b50b9676a908a81b70b9444685ad0a1e430c8b387df0bfe27dc06d8911126e24f432788f881b7036c3efc5ad05ca223486185130a1e241c48b88ef1236193e351904481b70b9444685ad2186459c2ac85ff100e15c406d87de8bff16b4172888d0ab2059c1fe83fb0c9e17fc1bb8b7b02ae060a403c2e5111a16b4861916707fa0fec4038e411ce210bc72d45ad8b5a21dc43348b19a4e07fc697487785ca2234391836b0a2621ba391c7230e3e224c82e887d10c21a1c33fc33920c1102668d85770ae22d6420442e58c720b9433f85ad10ee219c2a183c111471e7437948979076009400b80c9112621dc2cd858d109a18dc0588d308cff0b942de46478a4214322d6c59b0b2a0d76151864685cb0ffc1fd82e50cae19347bc42e585ca1d5c3298b5e85cb2e3431c83ff07f616b433f88a30a8e0b94797856d06ba0f341e387e9112e241439c817b0156242c25448a38b5a2e3431c88b10a8a3cbc2b6835d0fd23a548d286d68cff16b45c6865309a22a6c33f88a291c333ec4708d0295370b9433f891e8b5b159c41d85ad09a221045c4890d0a2916b632a8b8d0c9a0fec255847b0b3616341fe8e351cd639342d686511cce2e1c2e88b8f205607e454d8baf225237f25c7c0350082342c1488225175d2e361ff83fb098e1d5c3268f79112618e441d887d05ca412c4208b8910363a344868f3d11092e2e1df90d491cb23945c58e7d0d7e385a5c5c6bd0d863882472ce1f1d0e1b0473d4495900e1252470c4311a21235e46b88e11e7623925c4c1a310cd240e3528902970f0ff41fd8e351c9a10c47334b83a12a423246ac3fd07f623525bdcb7b239d2d965b28866908320ec0cf884096f315141cb8f388cff0fec33f8da6914f151c2a088a696eb0b944494b6b87fa0fec5b58d0508622db621c8cf496d70ff41fd8e230c9239125b2c1a110812d8e79a83e296c302c46904b5f86ca45225adc4cb0ad923568858b26912f235444b4b578c5a42425aad0651dbd2d461a383f091ab0b9446a4aa7954e3b825a6c58d0b3a1a4a5a0c0031f292cd61eb81351ebd2c8e1fe8565026e43848c74b1f8a9a2c6e3458eb8913f157c1db90910dce227a58ac1790e721e4c2ec47578ab61d5a44fc62f113d29e653c91a119d92c4637c8aff8c5e42ca563d01f10352ad63528df8954f005c01291b50df22d040654aa3876e061a47ac3a511e92a161d882f494f333a421c843f1c1124ce2198cce924b1a1c75f4921867607546fc4913873a41ea485c5211d4d201e343880691eb0ae41a382f490570ae41a383cf064520262658f3a8cff0ff46d9867f086237023fac8a3122a02c4473440d87963cb206dc3fb081a3af462e83fd18e60dd40b3837d02d21fd4404815702b22d441f88beb0866036c28981ba90130fec62e837502ce0e0c0b482f517460d5427388a717d6242c0ce88c68feb103475e83750dca0fec62e87f51746139c49b88078d1223c23fac1670052005c08c440d870a0ddc00188070fea000c60783fb18be10345d247f58006303c1fe8c7506fe0fec0ab814d02b247cc6238bed0596471c28887f4900f0be40ac82f290071ac48fe47f58b2a167435891fd11e91f7e1ff8401196a32dc29e47ad9d2a417a3d3c6f10f3b3cac2b4475787fe0fec838471f8aae1b2c1ff840102d21c7a393c2b122bd1c8e41d819d10811c7e2b1853c8d0b0f6486c467d8a42060a285cbfd09d5125649b868b11f1103627382cf11e10e2e17286d10b1a1674285838b0ab246945ec438b8716142c6dd83fd1b66) (ReplayFast.packedGroup 6 0x47cc1658a8283cf0dfc1c2832500f60c9a02ccc470006303c0378b53040e1b3c366852f0a6a016403f807b18ea2ef41fe8cbb0a1a0c1427b8a8f1602079c8f9843902be16ec64943fd8d9a339202cc05919760ff46c58c7487fb30a42ef80591976311c0018c0f00de2d4c10380330d9a0ff465b8fcb0e9203a45979027177a01d42838b910d760a0c2f48caa87fb1b2c76d4059988e000c607806f16a6081c0198c2900b23fe2166c6cd0d9616e434941878006303c36582c505961a5c65b406f80de08cc64983fd1852311c0018c0f02ae2e94786874901d23fac0a88bbc80df0ff461482cd188e14bc1bf8385030e01b40378b91177a0c8c0cd83011472062c5f64187859a311c0018c0f06ee149c1c280b7030e02621fec2cd188e000c60783770a4e0e1488b82191b0a061e5b78045174a0bc40c382c9140605c45f642cd859a311c0018c0f071214e41bb8527070a07e40aa8f6b03f62e941788c290592445c038865d16de116c6528279095e2abc62f42cd8006110c1668f6b1926479c00b8c850d9e1b342388c29035e445c7ce85f10b422dbc1fe8cab0b8217345b98c5e88e30cac63a84b5195617a43ac42cd8886311c0018c0f0466134461481fb1852311c2388c7509c60b3465d44e386fe0e1434e83251e91134688b865d07f911c6623837f070a3f941958bbd064e32ec1828a8a888732146238003181e14e41bf8527070a110c61481fb08e208cc2688c5f085e31d47f2832b0cba2ef41938cbb194a129c182848515191346642844308e208cc6238003181e30a40fd85bb188e000c607837706fe0e147df8faf02a23f541788d6b177a0c9c65d8305150111c6649843518ea0cac8f34443990a0dfc1c28f9d0432110c649843518ea05448794443995632146f284b9172105560018c0f02aa311c7b5820703f62d4c8df8c2882ab005c0018c0f0d9e1b340aa8b53041607f46498c29035e379c2f385a10b7610063348c5f0a5e0dfc642843d23990ff66528c850006303c1c4853906ee149c2568b6f04f212241298ac286d730dc0bd42c18d961be4294838c805300a48868a13033a291a06dc679058100a6014819f03422832014c9f903462912012c56d0fe61e641cc85ea803f044c2384017804a005c26886090782036c44687230d4a007c08d813d04be150447f401f803e00941b5840107fa1a7426886471d5d007e012869d002e1c8c30480db111a0dac453916d0782097c08d856b0fe61e643f687b30fd21ce43f38e8d1e5a058c00f86a50b2a15ec44e88fb00523a2c2ec84cd097a12fc360878b09c6110a2cac7230c12036c44688a7078215ac3f38e8d025616f22c6d0191d1e3cfa1b5c017003e18241e080db111a1c8c1b5891711de15041c88f2d22da12e4759436b90b6036c44686090e460e442c6401789a2007c30483c101b6223400b87231182231c2a091c90e3a1f9c34e836b1d1a04f42669019116615ec45b83911d6515ee1a5902089a3007c06d8514804b036c4468609101e20cc3de801f07821c8c38e856f0a8a131c8c887571125007e26880170e46007c01280e30b35134606d888d0e46131c268857b0ada1f9c7468511108222122bdc0db21ca22321b5c0170d4a22ea06dc5950b3a143c3588513002e1c8c06d83fd06d615ec460891b0d46416433884b91cad16362668eb2892b15ac3f383fb9d1a21a21efc39507bd0e2e1eb813506963d7a00bc017071622344538723164615ac3f38e8d0c120fec43488aa87f72234453860907821c8c095c56b0fe61e64095401787162c8c28a801720ee055c1db855f21820ff41fd916713ee1ba432f917a802f0e2c59180170e4616542c6859d0d621bfc3498dcd1b96240c24a82b906962d121c5c7230a260e2c38f836b123d1c8e2ca859d0e46059c41d850f0ab2430c8b386b1108a41742b1871f12063af424a8cb0908b182441d87232186143c422892f235e23c2422c83b0a1e22144228609077e20ec28981bb09b61a8c83c882f1dd246da422c83b0e46430c2878609118e233432788b6907720ec446484190d2182241dc6090e460f0400b8b651646221443e86a320f24114416885b1d2a43042ed88928e47005c391888d171220ea391c7230c11201e3e687b88feb1a8c25dc4db0a8215a43f38e8d0fa61bc437684f906d212ea2cdc0db0b3519b6343854b0fa1182600b88668c0f151c2b58f350bb117fe1e586411e5917661ca85d888c70f0445644099b6237141ffc4b51b7109de1e78276863f363c6e282831a7d005e154801685c30c7c7c04277868e3d7a017cce703fa082c6ff4029a06a23fa00bc2ab0b2a007c014801707fe07ca00bc029121a16542ce80170d62102200bc029121a005c2c682ab039a0b840178277111a131c28a846508c6335c46c88e3206a10967958f3284ef00a413b81531fa110261a7813506510ffe2ca801f22ae3f6a014c0170b1a0aac0e682e1098e00bc446802908122d341ff849511261514426906523550ffe1aa90ce805300bc446884107fe00bc44688410bfe0aac014801f002e00941d582a30df2109466088551f6a21822ffc2ab1089128e6e38db3097e3502204c3a905c2005c0128ee10abe430406584a322ce1ba21ffcb7510750b86017888d07f60b842ff911b095618641ff84a90a4246d4012840910820f4c1518bf28bff)) (q (ReplayFast.packedGroup 6 0x2fc2033c12312fa0d444e0406580062fc401985cd04cd000600b80a500ea048c018806b0caa0cbc0018b3f16622d2c5968b1907de06a42e985ab03fe089c25a87ff0ffa2cec3cf8f1301d201945908079029e02ac04f8155000e000403381c10fba2c941cc8de9169e05ac0ec827f030e09ec7be81450cc210a45a385971ff640340278b36830f2bd4375863d07c21fdc3c886770f1105ae1cc800703520c2415886a90c1a182c699415580062cb40ff85d3044e1ffc789814f00f216ac8038280829f000c5968b1d037e19845a340a580ea048c018806b0caa000c1c4852f06fe029414d8635045e2f0c5e0819903fe0ff2032c28300ca0a02052c00306ee14bc1bf806d029e471c1f7822f174e065c5e18bc100ce02942d581ff04f60a0203ac04118f200c432a8c8d024601d20a3c48904a6264a03ac52f06fe2f5c31a91c700ea12d48ee8c668247010403580030246300460e815b00d22d0c8fc81fd006632440b581531761048e0ad8123010a051c220843b166d051e61d8b3e82471cec18d84410451021636686cb22f901ae018865500821d0c035807d98f2323425a8c6680d701043a1821700d6000c042829118c631fc091820b167e01f43ef41238c8212fc53f829516fd02160208743042e01ac0428123000612d460484ff1695048e00185390a5e149c29a8b3b1e6231b41058641097229fc14a8b7c810b01f4042841b18d901f603884230fc501ae035874300df47948fa406b8e8601a4024821c80d31cec63c8b43086e319a02cc483038101063338031808200c403e8c9300b2000c60781e716a607f46148de70801010601881f900fa324c02c8003181e3c3c2f38c2903fa066a018c03100fa324c0378c7500b201042f1806900d50106018807d192601bc63a852f0a6a0104286815116a610dc0c34041997601f4649806f18ea01640918bbd0082087c11a8c2916a63e4c0ac8ba4808301640378c7500fa324c01880411976048c1bf83850d4a2a3c19685e700d73c3c035412382a60162035c15b23e5010603e8c9309e647f436685e30d6100c603e8c93008200c465585e109e61b34401403180fa324c03786390062061a034c07d192608c402c404180fa324c0378c7500b2051c0208cab0bae01a43d8875b024630a40358fd8824714bc29a812280d33d9c20f8c2900d2379c5de4041802e051c03e8c9300de31d402c8003181e1b3c366852f0d9614d42f0823111b62a847d085a1196e168c2dd8c5f00821eac7b38c290247379c7b6850c808301043cf8f1302461a340e0414780fa324c02c8231153901f603e81e716a501f602c814700fa01bc63a85d10a5e0dfc21c8155220a13cc35a831d239905560018155181d051e03e806f18ea016429785351976079c5a98439028e2ef428684f70fc22a7410b8c28828f079c5a98cbb00fa051c614806f18ea10e48fd84390006303c2e886a7220a05563d78801044d051e0378c7500b20c6410b84390d4a2a2a03ec0590006303c105819a80df000c607807d028e324c0ff806e828f01f40aa8ba503f247e465d8003181e0ddc1bf83850bca3e8465b82f9059e3c3c62f84e71fca1a949068ada80fb005c36786cd028e01f464985e50b76168400a8fcc80fb051c8fc8cbb0bee07b403e8c8508822d4c7d78bac80fb051c0018c0f0b5601f45d2821b0e9a20148fc8cbb0cae32ac166849f04e62dba166c5f704ea2eb2139c003181e16ac23d849d194a094c7f4407d8006303c2d581470a72149c29285c11d92329423d807d16de12b412981bf0e9a20147f48657195501f60a38ec90a4a161c0f6849f190a110403e421b8006303c01e86cd0d96070429b82c51f0632da0f6c0590a5e0dfc0a991cc828f051c0f6821b1d6a2ef210dc52f06fe046c8e641ed990a051c62f91f919761b3c36581ed16de086c1828a99090a329413986370cba0b32182c1470006303c62f85b5008247e465d85390a4e11ec253865d1926173c815421b828e000c6078c5f0b6a01048fc8cbb00b2085c1188c291926177410d847b2055086e8fc8cbb00b2085c61485dd0462324c0a38c5f0d9e1b2c10d8485194a09cc31b82cd8b7e2eb210dc003181e16d4020902a83db321462f85390a4e02ac24384a913b1079e0ad8058828f317c02c8147192610fc0cdc15b16a5051e62f814716a610f40c3c6691909051e2f28c5f00b2000c6078377070a08d40ab8fa1174a0be42338cb680fb109c5a9406f8e8630a202cc059188e01bc7ad8cbb0d7e0b3465b406f988e1b2c64986c323ce3b6c65b405980fa01bc63a87fb00b2324c28191e680b301f40378c750be601641bf83851bc633ac193406f802e01f40d786cf0d9a01bc64985e70b42086c182406f988e000c607806f16a6081c01984390b56051c5de81df0e363c4c0c381c0828f01f419091e680fb0bf46238003181e01bc5a9820700660dfc1c28c29064a0c8c6f48c751e221d547898fcb196e061c28381c11f6e16ac6494059988e000c607806f16a6081c019837f070a016417e81e7033630a4191814700fa31d478887551e263f2c65b8fb7030e44ac649419b80b2311c0018c0f00de2d4c10386cf0d9a14bc1bf807703c601fc03d81ed03d2066c63a815f060a324c21c863507fb29fc2c68a3c860b311c0018c0f00de2d4c1038377070a16e42dd9181196e) (q (ReplayFast.packedGroup 6 0xc607427d850609f2271c05f1ca90e0e1e18bc4870303841c042bd87060af226ac1a122d909561af825489a30f2c74d42138006084a257c003177d12b61ab8e74894f1c343f3449d8a8a261a241cb630ad50c964318837064a068c444447186ae0bfa233c5510ea5116e19882b122a9115e7638d8e88a71be48da83ab0abe2bfc6014451836606b47fa44498d4634d2221c5570b1e167c31686990dc1109e2709014884712e4379431d8dee0c7220fc83d11120684431441b86aa0bfa205c54d03e50c96287832484f3198c13c43fd833a20f21c2c2f308160bc2192c837070a0f042cf85970d6206bc0d983fd065e0cfc194832502360dbc1eb82ff116a23cc0ce90791d1e44621fec3c107fa24e483c883520ba1e644688401833a17621fec3c107120ff4761892a87fb067482e88c887130e5476b4385870a0ce442f438587820e1483c903512010e161e08837072a3a821bfc11b09f50dde74a90b886c3157c55141918c8203640c8435d8732058c11c8f768647067c26a4321887640aa187c88f0d12215a165c11b061d0b266c48d9b05920b2c63d431d802a008c23e86e701950c6e431819d106d0c660b386cb076e3b3a10fc21f07cd0c160b3830486130dbc1914305879e0ea476742f58d4a2722167c4cb12d1032600c800f01910b3609083350d4e0f14755418da2420632159c2b906960bd214dc48f0a3213aa122c2450c4d0a46265919c85031fcc3cc90d4802f0f6400b41e783ce207213fc4050a9213c2139c68b0fa1099e224905e847f0acc3c5423581b20d82118cac720bd012e1d485591aea012c0c142298d1613b210fcf350ad5087625984b50ee620b4376404ba38a012c16e421b872e42241f241f797fa13b20f9c395162907b632087c283cf407c3c840178ac6206400b819683bb0ec4372409387821c72048c093012200aa025c09f0096005a0ecc5570ac60edc0c18d7521d620640cb809f002d06a603c8f0483373f243948582830f136c27d41718bda0a5c11681f082d716a42e6848b2055055630780a308f1005e00b8e7e829f005c809413f802e04fa0a3c0171a9d048e00b8df0823f005c60f40b5802e3042054c0170f19029600b8642811b005c3124085802e08fa03ec0170b4100ae00b802a80df174c02f8207006601bc0ee80890b563e6c38d406f80be081c019870280cf017c72a8064808308443974031844a1142000c03100020104033807d0cd601bc671806f06fe0e141918d8b011a02140528c830876316a052c0a5087647b2052c08523d50236037837f070a0c8c6c591d080df0e1439d85f700de3ebc1bf81510646474436686b30b0e3d3a03ec067008217dc00080310006023403e8237014a0aac35c40a5808a15f45e98bc3178e1b045f3832b179e12d43ac85e917b9023603380410bee0004001852f06fe471c03e8151046d01f6000804100ce01144be406780fa00041bf838500ce0004052808d00fa00c402080a902ba400c8e840a980060e141bb82f10e8617dc366852f06fe1b2c3358695010a161c2df80a903f2330c62891c68153000c297837f015206ec7b881f7016a2fd43608c0a816b02d46188c4b1676047c5ca40b589fe484c5a740a5811a01f4018800100821d0c2fb80030d9a0ddc297837f0d960e140ab80a505e640dc33591750d2616fc05a80770c6a330c05440b58a5e3c1c0f981f901523a9c0dd40a980062f3c5e08b2917962f4c5ed8033150d0296000804100fa023436586970a5e0dfc90281bb1ee207dc8e8408d80fa00c400080410e860234335873a811b0dfc1c2806780e208640a8806680fb00c40208743035e17dc1c48539070a14d414b82950cd60294038911702ae01f4054808d00dd029639d807c811b005c0a880491ff901f6297837f0c6a0d7203ac4db00d7152c43640698092104a033d005064e07ba02cc03300ba0222022c00300b201145fa4059800608241018bf0808b08240ff8c12808301040018c01000230e401880451686081c0198059183a017c034806700ea324404687551e263f2c647806b087a021462740758d9a0dfc1c28de90bde0c8c3594069806200040228059183a000c11b8c3918022d0c103837f070a138c64880691bd22ec4191845280d300c4335865500f90166297837f00b2480c5a1805900ce01a4627843d00d719ac63c4069835e2fbc61c8bb100ba000c6008033040e171464790fd1f95016602c85050ff501660018c01168600cc61c82070d96319c030806701121c6c7898fcb191e01a462785b500b101a600186cd06ee1b2c1c290370b8a0bc434a40678cd601a2022c15117ae00c4000866b18f2000c6008c390a720ddc297837f0a4e0e140cb86610caa32240358067008a012402182f11732060c62784a716ce0b240b88485144101ae64680b518f1019e6448c790006300429c852700da328415382a11efa2d9c256814680cb017c22b4001806219ac0004007852a44ea000c031000601d400085ab0b4a19846024001800200c40358655024601d40528067000e017c17e800300ca053c3fe88011e963e940b58155181505ae02f80031b161ad42798f6717f205560198088829f174c2fe406580d601d400080a50d4a019a003c2fd014a000c5f88c23034e16ac03285cd044e001c03087ff182e362c61386a10c75029600182050416) (ReplayFast.packedGroup 6 0x3c242c88249045a07ba01dc08f0075016612880591b7d00ee01d8dcc80b3174c222403b8076334c0038da504a236fc01a80590f3e02bc6dc84871a3e3fcc004808b08f637442d4809b1b8a17342fe88011f4a016c69f806723c2361a033cf13000e36941288dbf0b5207043458dc90dba019a045c2511b7e07e4045409b800e369401d8cd3006a01643cf82511b7e36e47f9864b0011023e3358dcc8117082c0478d8680b300ec66982511b7e2f945f38755011607e41068205041636646c78d870e8636c40768dc500b202cc00c800f2102113c04d822c81db2f9425f8d3f052a01dc36f82128117022c6e640b384a236fc13d82970962363a045c7ff000e36941288dbf0b5217f42e6808a80cf1e7c7898b3303ae11ec1258fb28077001c6d282511b7e019c6c78f9d1b8a02cc88b8d1f007605ac075c0090cc23732059c2511b7e02cc6c38209012902ce03382151b1d019e1288dbf00ce080c04a406780ce361c112897c812b056c6cc406f82ae3552033c2511b7e07fc0038da500ce08bc6cc85d300de03a43fe8f1480df09446df8feb02a235ba033c2511b7e07fc4be40659f3a3712020c1df040e1d2a003c0411b7e001c669814b09410106020800708be334a003c00700ca3efc6df406580ca363c04a8db100ce36e425b8d3f00ee02ca033c459008101960208067081e01bc003806501d6361a032c0651f4a200410285d3008210b411340678082111c22c85011b6236e40338d8680cb010421680ed00ca361a076c06f000e1724075c2231bc101be1028041085a001c6cc806f1b0e03b40758d1f04da432416d40ed800e1c640748feb0d8635bc6e480f70b0243240628ba881d7017c2168730816702546d880b31b8a204c10884ff1b0d02ce04a8db1008211641ff4095888e010202cc1f91025010600390371b921b0c6cc8159000f09446df80071b320254020820900b101060038d9904a236fc16d8095008236c40038d9904a236fc6aa8faf19a6126c21c90010e02361a04ac0411b6211646dc84b51b9a022e32a8dc48083111c02080598936361a02acce31add01060038d9904a236fc02082eb19a5010602080071b3209446df80551b1e02540374055888e1d0a020c0071b3209446df8d5517ca17442e985cd1b62363c6e284470082295c3fd8f9d052e361c6b784f319a62034786805d01de0bf4075400784a236fc00385d10a7636c2003cbe517ce02cc6c78217000e361c02a85c9089e010410981cd1b6201dc1308d3f007b05c422540078166363c10b815b19a609446df820b000e347c02c88131b8a022c01e844708b2188a045c2511b7e056c669820b1aaa06fc22087331b723c4c24f853704ea372201ec0b31b1e085c0ad8cd300b2204c6e282511b7e082c0038d1f1aae002430585ab1aaa00f40d388dd044e1ffc78987f70a6e07043378dc9058a453a02cc2511b7e082c6aa807700fe01ec69f8db11ade10e425b80591b721c6c22c8f131d4a0932003c0b31b1e085c0458dc91f5e334c076812500b2327c6b78d3f1a6e001a076c2511b7e35540df84410e6636e478980ec811702cc6c782511b7e355429b87491fda022c2d181bf885a085c21c8db10f523fc43fd8fe71add022e6aa85370ea23e940ad808b19a502ce0ed804f1a3e02cc6c382511b7e07fc0df815b19a6017c398812584a236fc2d5812483b702cc6c382511b7e07fc0df815b19a6017c5f181db1a3e0bec6e485c51f9a111c22c8db11b7212d425b84e30e610bee02f82511b7e07fc6aa853719461d420edc0b31b0e09446df81ff037e16ac6aa81db1b9214dc78987ff0bf9076e1288dbf0b8a10647e6849f088e36e46d8806780ce13720dfc0b31b0e168c04ac42d04a236fc0ff81d300be10e42208db11b720254008800f009e43dc68f80ed0e9203a40ed827b01ca0c7a076c1bf070e002204ac09500120bec12980ed1a3d0bee04a800904a236fc0ff8d55007a074c3ee87490e9a03a440281db0cae371418f849905f611ec2c3841481672edc1288dbf016608142d140b380aa02cc6e482511b7e16742d1c15b19a516762d38125011514ee2e985cd1b1e371403f82171025137625b8d3e888b1d0c6c742fb888a0bea250cd3f0a7636c4328844b897e3712128c6671b99093629b8dc8829701b411984a080cf019c68f804f049a334c036814b085a16720a5c06d009e07fc2e985ab0bfa1ffc3fe8f1301d23f7c6d8844b013208bc6cc8f0d204e052a126c0671a3e027c26e800903fe16ac0688be3006611045c0869f0ffe1ff413d8f1301d21f740e08251049a1db425a8db100f23dfa033c0d117c6168c669805f0882447c03345a380da117c024859d813208bc6cc82eb9f5e0b6e3618dc8829735540a58d6e801707e42ce8d5500163724595901d05d60b6c6cc910f0b430834669400b807e17342d483f30d0e1a0c34487db001604222cec6151f4e372417186c31b31166e7ce8dc51b3208641048d87008e0c4c004845f08ca36946dc84850d86372430a902305d60b6c6aa910f007e092c7f98ef5093116562a2868910223b7a29cc3b7233114d62dc85b70dc114be1a786b48a5303f40be4525867e120a28cc3c30ed5010600180408a0f041458f4299807e0a6224cc5a51fd10c6621d864883b30c640ec415589320552120c629048113b60018c008507)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a20fec7cb09d507ee2a983f307f2412c3438f5083eb0aa444c41f18ac615642bf41df8fa61f220edc6fb07560f4c8e2815307e1075e4169078839b1e2c85041cb8a9e21d20e4c16302e224b20dfc3f307f21a1c2a58f510bb5069e0d3813e8367058c092c3f907ea0fdc3b9812482e3152c0b841b187f20fd435181a709f106be1f980810d0205ac07e903d035b46d445241a79dd220bc36341758d0e152c274417187e60fe41fb86872082147a092c7d5024905ae277851709e1053e0a78e3b0866394a0a7c43f087238aa0a5c2b91509051e1fb83f90ee504fe28b81258d4613e2091c825023f1ef48e4411d8aae1ba2074c56301d2065a07bc5450f8903b61b3824f06d502461db9182802b00540484017802a005a025c015009503ae00a814e81d3005409f40b3802a051a057c015024502a600a811e814b0054052408d802a023204dc015015101f600a807c8057005401540999fba1b9204ac9cf12a206744b4408f836e233a045c521032d02262ad914a810f15142668b5481070f2c74e406f8cce1974848406787621a62030c0d121ad017e8468b831cce10fc685405d99be37ec6ee81fd19e1016e0fd8dfe80b3385c6fd81ff1bb900be0178ce71baa08146f74045836e37d201ec6a3000d00e62ed83fb103500d62a58027a0921b1a011c33520c1007641088270ef21e648414015803a009c15582a91086212400a802310ae06dc42b858f0b3e06b434a830f0682376a011c027003a0e9420d4015804e0aa400a8023006a031c42482ab10860a8c42881af07d60fb41f7803d036e215c1a3885f03aa00e46148ece807300e41298b5c807b06b41418c0d1d9d00d601382a910920aac421801d02ce0ea401a8857036e00f41f583ef05063b3a01ec027055221241558843003a0a8c428803510ae06dc1d481af007a217c18283cf008a0fc433384ec807b06bc0d681d50666373a01ac3a9111e21241d0887905fe0cbc1a3908510bd009e00e802710a20a844218863111e0f0402e8034804f00740138325007a218c1de888f00b6016402ec54b10f1016e1d7847080b3223c42b830f00ab0cfc75f403d803a009c1928863077a09ec4478843055a0314439854f006b223c1a18ebf0d0e21e2013c863003a3c9c447401d804e0a8415582a71092007441e8851004600d437b889f0636163201ac027054221441558863054e212401d885f003a20f41de81af083e43543c88e911d1a4464405811b0d3a00d4194401d90c6214401d885f003a008c07290dc80770e4c19c81e6804f00ec4218015035a008c01e8863004e0ed41d883b71092031c42b8837067a06dc6c08d23034602c444488730dee110a013c0270d96015476740278076210c0d78015003a06b40b4853102ea009c7c7809880ab00f4431803b1086015401383d907ae214442f81d510be165c0d7859f06861acc55a4027807a00ec0134055877200f443188430dee11f418e86e7055a21246ba834310e60f6441b83fd115900f601d8843035e005401182a305520eac37c91b508a6214442480c707e221cc41b83cf0162217c0ea833b1a4900ee42181b1036600ec1d583eb058100ee01e8837065e218c1ca803b1dae143c440403d8046114c77083b7063a00ee44488630b1e167c01e81a3007620da01ec32f11120f9c3cb87bd239221e2013c889107a218c1df841f1086163c2cf80270077430434c90cc804f21e441b8395004e215c22880fd2381009e00a8027058a0cf408281191aa100d620f832f10c620f4150885101b20a32018c3970a8a1a6a005c071008e171c5a04007800e36941288dbf001610b4218843b087e36c46dc8cd3006a1d0c0188456806b09446df80071b4a002c21f8cd3087636e42188db1006a00c46c34035806a3664005842d000e36941288dbf086236c402c843f19a61d0c6c781571aaa3c343a480e9204e015201ac2511b7e001c6d2800b087e168a005c0071b4a09446df803d19a601846dc800b0e361e7c90080ea80170944003803d007601842348db91b4a334c01a800b1b7e016c69f807900ce017c6c785f300b9019e003803d1b4a334c01a800b010d018601e8cd300ce36c4030800b000e369401a808904a236fc0338db10ba2001c6d2800b1f4a200478a4067889a00ea032c67d032d017602e8f030a0a35ba01ec00b000e36941288dbf0b52019c004803d1b7212140328321007e01ba032c2511b7e174c2e680651b1d019e033864d1b89019e0038da50626361c00582511b7e173401e8db916e6347c80d84b91a7d00f6232803a8017002c0048067007a334a033c08b1b1e07e41288dbf17ca2f9c106820b1b32019c6c3403d8016002401d80830079022e128808b1b7d020e1288dbf0106363c045c20503fe334c1898d86810707e41288dbf17ca2f9c04180671f3a361c1058cd2801709446df800b1b1e0814101809519a5002e01d82511b7e002c6c3820b19a63e7401ec45508ca1022005c03b010607e40038da504a236fc2d48be5007a204c6e2860b0426013468f811d09161e843d187a5100a1cb47f486210496002a041c2511b7e36642cd85a0807b07e41288dbf17ca2f9c00c800f00ee01c403f8d3f19a636c41068d99089e020c130803c8107113c0e481cd05b2161c2c48f0903e2092411640678b8609bc04181cb0022003c16f82d903ea) (ReplayFast.packedGroup 6 0xe7c8d88f3684271fcc3cc8edc8393072410991b513e507264cb81c912a9084e0fe89a90546083e8dc89d283fb46c42ff41fb818a279207ac0f50b1a26a20fac3cd02c63a4474683070f11078615c834903c1079e1cb8e68839327940668b6082034464080818e81eb03d40f382a313a607244f983cd13720e441f287911d1a1bcc31c8e91031e034488c811b0de21e543ae87930eee1d841db855f0d3a0cfc81a89c705423b444c181d303ea0a744cb41f5836e083c35e90a7102a233a0f3c0f513720f344aa839b0546274c1f287930e7244dc4f541cfa13e456a07ac0f5039e430c4f841cf839e03d20efc54113d5073e0e789f30d96059c1e682a313a6077c1f390d50672265c6a189c683bf1e5c3de91c913d5073e1e682a313a62de481c879103973a447468423031d03d64aa81cb13e203d44f983b1053a265c1e682a30dee1b9c0e740f5853a265c162887f01ea0a8c4e940f58102154c1cf83cd02c6435410d8bb30f22187430d80ed1d223a343c491190de21bcc07a83070cea17542c241cf93ca3b044e941cb92aa151c14e8997073e0a8c34d89d28393274c4dc83c1037f0cfc1ce9093073a3a5482689ea8203020434480631d8a31ec41280ef02020fa409485831f0e1cca0dec5530ad506b650489f113d647243f48739117a05d6154899682e323d44dc41258b8a1042040c1ad0102151c09283f907ee05848054125810206b40d1886502e20f4c0b8812521b2220a092c081035a151c0924171810206b40cf883e828f02ac07e836080a70edc029874102e20d8209dc13b1dc2030605d80c1005504fe11c8082810304fc0408883028e20fc48681bf10c905ae34088f480a7014c81b81bd0a71020604081ad107204fc4418175039203f40b1816b10f507261f983f907ee41dc487890d1fa6472c469853f0aba02ac0b189290f161ed43cd4081835a0f7441c808107f20fdc0e481cb20ee24d42a0900b0dfe2fa20e5c0fd10f60fcc1fc85410a1647220e4c1ad107204fc0d0888302eb20fc86c83d9039205d442941c9a0ee22420bac3f307f203f443d854102ea40620d8c39703cd05c630b8538828f058c0b8887a82833a64845410f89be05040878fc6827f20e4040888b027e06c443a84cb20ee03f443d9159028d06c644881cb036206b443a84cb07e60fdc2b48f3b0fd2212c3db83b32176123a0d8c8910226072c43d824910b104fe09f88910362151409241b1810224fc040901711ee06c449841b387b202a40c941b18a9609220b5c3f307f20fdc2a0822c827f1574757907701fa04fc0928223036215041e383cb036504fe04083f307ea24c447b868b024a04fc0ef816a836723f446280af11d906be2a2870f1dbd06b6040888a82eb07f4416408b87a6022c7e9417383aa0c420a3c3f307f20fdc1284081810206b4141408190720934025883f049a02042aa8fd301fa06bc0a383f307f2058c13787c909d502060d7828302ea05cc12680810366072445285590096089a0e4c1af050609340a383f307f2073c0b181c90f6a1ee43e987cd03ea15647e980fd09d507d612683f907ea22541bf91c4839305cc12683f307ee07220e7c1af02e609341f983f704de1ed40e4c48d091e187c0558ee703e906ce12683f307ee24a44578ee7009602ac469848f02c609bc3da4081850605cc12680810d02282430c814707e60fe41fa83f709d21f243e787d304de1eec27d8163091a046c8e288c2835f051c2a58549049a0fd41fb81b3114a24a402582a3035e230c47587c901b219043e084c4836709340a3854b236a22420bbc239051505d612681470a1e1bec0ba821302ea093437d8147035a05dc45741ad828e15340924175849a012c0d681750a1e072446541ad828e05d40bbc54b024905d612686fb0a1e05dc49d4173849a051c28781730a9a152c0ba86fb115e24ec025817682eb051c0b9854b112205cc0a3854d0a9209340d6824d01021a041d581730a7e051c2a4850f07e60fd47e980fd02d61f243e986e7027e249a0b9c175049a1bec0a3850f024a24ec0fd81c902e504960928369044505d6263850f0a2605d448c81cf0afe158c0d988be839f144c0a385570ab224740fd88a082eb131c0e7857f0ac605d4113827502c2049213ac1b31129089e126814707e60fe41fa8fd3075203f466084eb0f921f4c13784f902c61aac45c4175849a051c28783f907ee232c2648163124e147c8da87cd02ea24ea0e7c1470a1e155c2ac81cf042722a40fd893a839f15542ac812502c2132445241478a1e24b40a381b1118905de0d888d2828f051c1098227121105ce454804b1195051e1268147050609d40b083f5024a05cc0d388c282e70a0c0a38177236a05ca0bbc1610aa604920b9c28302c20fd446981a70249051e14186a304ea05848e2811b028e154c1e991c507e6073c003817702e6053449a89231a32357c2528a088507143c44142758aa205842878125125909be1fc83f70f1509462a4848f100e13aa0bac3f307f205d2127d0a90972063a126c22710c9051e1fc83f5028d092e0278fac802f0ecc38a80b9030602fc00b424987e60fe482f868d1ea1089e2878227110508be20880e10b8a1b82116d02509d5089e1e0822387f20fd410bc6a321da41e20ebc77303ad06fe0df887a828f051c3ea84fa8427012c41c41ff8f92)) (q (ReplayFast.packedGroup 6 0x13348cb430587661d041c042ff9a0a0c645b68e2285f70f041e58ac8829f053c4704085810a3d02175c13d0af50b9e3f987990fc90b7e2a0854314dd043e06290c122de43641dc90db026e1594088810f1d5e428c29180b9005601e4384871c85b71a941c142d986760c320f6c0f7129505560aa856703da0b5e15491e883db0a740f642d581ee258a0f6c2a903d90b061e480d904450afe2658f3283db05540f681a112d6257c0628969053f132c212901883db0554062896513420f2406c81ec851b273c4eb826d8996099a0aac29d121a05520f6c9a10446273a0aad0d906f20a3408890db026e0ecc8708565054e05541ad810f21823abc08990a30a4602e401580790a1a3b6c13682f882ab0a9c86c837921b604dc14683b3053e436c87082a7215e0a342b380d121b20ee409b80c50aca055437f8ee104da3dfc333806d0a22335c4bf897522fe07b20aac0c5230a055434b8f5d1c3e35fc7038301137e26bc02a89ca853f044c0ae82f10a2233620aac1690abe3b8484889f702aa18cc829401f8766007a146c685054e0a32148c4cd0ad10a26320828920310a36870890d21b60344533828d0346251c4a583430d4a40d428c882f0f221e0c40e835f06190a3686d80d121b20ee487089bf13421a9481a833b03aa20bc41887830ede31a2145cddf0fcd09be37b8d2083b31a2c364412987b20762006c1291dee0032054c3d9047a0ecc0888065036602a40598fd703310196096810b00c909ae1b78c64811f0d04047411187660442130c26104d60e32131c6a5159908b61d0812283371b3478e40178ab2005a040c08103350036040800c83f702043ed41bf8152441a030ce8d10161a74748911902360ca40f48ddf057e0302022c061008a11f40df8061008a076c4e983c1132e0e4c82e89c70d4a0ce4834404580c21b2c0df816901ea27c4022822d13a6068c0fd89551352430483b8ee110d60f64057810b0586098a116c2a9008b27c403080f5008a274c0d18955218226e419f806101ea01144e981a312aa41dc07e90c11372265c1c983c107c21e443c98e8d0eee203c34e822d0d024332116c393037e0b5c22d82d5036e271c1578983026a0f5c1a88326808b018437c8044844f0a54194420f85724452022c1bf00c20f4c1d5899707e2330485883590a5e271c4dc8983213e1a940224061845a274c1e089f3041e27c403081bf054e260c82e89c713d60cdc137420f845a274c03089f3044e083a116c2a900c327cc03089d3037e08b44f883c120ba271c4f5833904df152c492422d93a6265c07a8545034625541e0822d13720156344805480c327cc0df899707420a8c4d4823900c2012c0d6895513ca187c058825b0eca208c8924061932e0a8c4d48239037e09bc1f780610556260c15189a9037e271c35a86a5067607541288df885070ae4670426f93e20aac15189f3037e0f4c85889b901ee271c1a78cc106e23382128d0af03de01ec7e841bf81ea25b40df825113a606844f8847d132e06fc07a896d04a2274c0ce895513d643044dc868b067e3b84055907701fa06844f886f7212218648334251855206fc1d5899704a227c485a86fb138e1ad413786a50dce25544cb89e5019a09d60588d3484a3265c4b680f5033e09444aa426f837e43044dc89eb0d160e6477080ab20ee03f41d58cc12122271c30c82b1066a1d8c16a89830ef60a7c3b29097135109460df8ee1015641dc07e90c113720eac37c82ab198242444c189c70c321d8a126c0d909a106fe4f9824d12da03d412889d3034227c486189b9079a06fa128c2a9132e0e844f582a313522b1c826424d92da03d44aa819d13a6067c4f886fd0556260c28989eb03761a1c82585fb103620847468711206a1b244e38341079e42c44dc424981b208c6320813e81d30f5c074809f103108b680b880913c9018603090dc844f03d40d18955034225b44f58227046226e2113c0c513ca0f2c7b78eaf2146148405c80b3032a0344111c64109961f0a0fdc0f5034625544f58541018a27940f3d01909961e720efc55f1621070e821904c837b132c2368f3f01b219043894171875a070c15c838481eb03d44b6817113e206f40ed89d30ac61bdc0ef89a907b2417471e8c2b138d077e0de817113e211f44cb80f512da076c0e489d2837b03d44b6817113e206f44aa804b13a6077c4f941bd93e606f44e9817113e203d44b681dfa0ba079c4e341bd855227cc4cb80f512da05c44f8831713ca06b62aa84d30e4905c60ef817082eb1904766417182ea05c40fd81ad037907ee0ef817102ea06b44e98997039226a41c981fb052227920fdc17102ea03d44b6907702163b8487581b3017602ca0e4c3c107263c920d6c55f01ea25b41e986f9069a2c447e989f705ce260c30a899722b626e20bac9f30a8a05c40d6899702ea06f64e9820f043607ea0bac175035b0e844f58123824641320b8c171035a46c44aa86f913a615ac1e0839501ea25b43f387f31d1a1e6481a880f07c63b744e3869d065e2cd44dc417193e625540d685670dfe06f43f387e91d1a1ce474a90351f9237ac76289c701fa1a040b841ad839206b4107c29d135106b610789f303920d944f284cb0796083c4f981c90c5e0d944f291b112aa06b48cf89d28437132c3209196841f083c15481c98392274c1e0899712aa) (ReplayFast.packedGroup 6 0x4ae01c8ed706722712041c12b09e2068c0418945001601140d1803912a5020e0d1803b8472190401d80831e2e252a27dc03b129513c68dc812ba3620ef44ac81a302550c0e27b8db2850f0ef411c808301a2436c86e8287060a01144d7830106063ada05fc6ab08422cf205cc1132146191405f80b90a4202cc0ca913102b913be59e89c489db405c87d90a289c737dc51a8f3689bf151c09542d3859a1e1458b425787320b4c36a825689bb0dc407d44d195e6387a262c4db202213f2122c71703b103ae12280ea878b08e4268417390621dbc4178783078a05ca25cc3390971123e1cc8239091d12e635284b8897f08e435184d086130dc418444b9a07e100225bc2390f110b6e32082da884b0f1c352864108490e1e320838689630f3485f44a586d220b2239c507211e11ca07fc69d05d5003607f800c88b30cfc22c44a184720adc88e912c80a30edc2af909900a1127e35190470ddd126686f8fc285a340bc08282d0891f190482d448d8eee1e4c182448b8e2217ec0ec44878c561a6223bc34b08c911d61e0916088e70e6c8a14471a05241f428344658572444a086c10d022a00aa22cc3431511115e3518eb71dda4132225c46d0c82112a229c3cd0cd91146344844f873a009a226c6a3218a3ada225c5490d46136c3ba86f485b311b40b183cd05b1073626d81cc85cb0b9483c43e186860f82223c163213901561de8054888b1f2c2834443a0f220a489f43858d0e3ae216cc54903ad0a16320838483170cfc1824173867607540b982d903160a12212c6f505b720c43b7882f0f060b6a06ac6ef01a90dce1b982431805108e0468ef883af136c0eb40d5a232063c40580ef01aa1a94006408181de0202210c82f1dd23ada20fc41d15e90ad640d82b51041106e79a813a8833254c45e8994881f090c1f2425584aa1842204ce970a710ffe19786a30b290ff607e811b01150fee26587f487f32cf43778a1687ef1ad401e41f58d4646b2076c3c122a60e5c3eb81f501da4492080cec510363a4408043f58fd215a21f9c5c10b8a1b8a1f6d1a313ad0f961ea8f6487872504058895c876b0e4c4fc4387878642aa1c2c0d901050e0e2a1906287031e74376437f899e27821b5c23920610da61e5916486cb03441114361a212251a111c3cb044504ee2a18b5a807f00fc3824131826204ea020c03300810cb60058044853316c414c4025834200920c6c3bf03190c861da862f0dd10c3600589928617151c1ca8482860f2bf48458ab6856f0ef486a421b8a86086a0fdc2b703f50c161c9881c82830e5c0a042bf8bb63bbc15f42478796190445142418996273a0e8c477048d01460e88051009a0d8205ecdf7017a2ab2005c2a9001508264d680d912e1080e320897482bf0f1c0af41c78c82267a0bac3cf16a1057e1e5899e82ab181403e40cf8d821b0c73740c3a2d609da02dc5211f71016602c805b040608246ea405b80b637ba05ec39d073628ba042c32d1b81002e14e8085001605548d885ff1341021614e800b2362055404280bd06ca0c8205ec00b236205d41d68155017a0c142b582b90fce1fa4748873906d63a2c07e8511027a0d2c8b5832905e208540ae40bd810a002c0aa90e1019e144486d813721f235c41538307215e32846c88cd506160804303894a810b002c8d88175075a05542b383691d761bfc6eb86911526144405e830501ce15ac15c813d06961f9c3f48e910e720dac8c68e8b015603f40ae82f11f5e08540e38b4906520214239830c817b14446eb86910d1e156c318815502d2159487090db026e030c15380cf21f242bc34e8fad0a1a14cc6e18d8d017a199432980e5048217d40af436b928e3cfc4a04369801646c40aa83218ad60a9c3f983210f32360a1afc951080a253a182d1b121c60c121adc56b0686466a190c97f043625d2061c5110c6209c4190842108ea039406140cfa362024a061ca93075a033c042837b01850c86318807d1d3e0904007865306410d364e084cf138503ae2ad80ea82eb002c0aa8175136225344e8821386b644da0bac155069a084c0aa91c907220cfc14e8175134d0d364db815523921f9c746901906990d6e39c87e923910d6689b89d0869b0a744ce43378a8e1504515432d886236ca192c10503e50c867e68e88863f1a2c4a4431d863a0c7c2188932863f36ac21f8cca863b36746d084391991021604280bd00550c6e74a831c86233cfc4d04305937e267c4b180d909a908ae26589e8814f029c23c414f96162b9c3438ae2801703148c2814f02aa15ac3f9879900160a7418891850bfd002e860800a829f031414e831a821f132c4f1401f93a2275c82f89b080170cb408785670dfe03148b7815521b60c7c2b587e70fd23a447468e95063a202c88c869d02360c9419083050226436c1d9816706960acc2bd82b90652007c17891750016180c7d0814f04550cb608780c502aa45bc1928f610ad61fa474a831d0fce3a3485485670dfe0c7c196844d097236ea196cdb3097e42a2192d0e3137e46e44e5410f81a2159c37f80c522de055418f810f06431a5c18b431f8ad61f9c3f48e911d2a063c18ec96b12ca176c4b8410f82aa043a18dc9d1139e0a7c4d043179eba372a189c2b906590216042802a86233b744ce430f8a8a15044f7430d8d5e1ab40af430792ea25ec4be849d0c82))) (q (q (ReplayFast.packedGroup 6 0x6961cf854702f105fe59e897882eb159c7a1897c82cb0e940ba413b846a04aa083ca6901a715040fa40c3808a035c04080c301a60b041aa8543074a020401d800b037a041c4b883cb128205841d1895d1e3208e4058817f1049041e01d800b12ba020401d81bd0796428c055811302de0d542a183a507ba08e44b8908b0c3e04ec410882312d6069428e851b02ca1f343dd86870e8e124c5bb872b080e041a0dec00b08f60d541d290c10df20aac0668cc11eae25044ae896301620cec6954173a06a1a940b9417f87d214a409d40d38186020401d81bd01a504ee84583a10c3e05fa069c00b01a604ec3f48e951e31034e23d90c1001604ec3f48739152d030e06b80810506034c0cf828b12a20d541d290c10226278c4f4830d0742070c4e182b9027a030a145d017033e002c124894481a7034c141c0d7010200ec4b491b5001625c412ed019105a3a544ae906f12d50876266824682ff206c41187890eca0abc643825c81af01140bf80d7043a020206bc17f01ae020401d828305160b044fe428b939e002c86083ed104a09041c14283810216340bf4263931e08b44e8417f84c6035c040803b054a068c145828314e205fc14f89fc82ff25a400583af022605fc055896b0db62572152c0d70076020413191b905150a7e15f89fe851725c4141d0c1050627f40d1829f13fd0a0e16f85fe84c700ec4b2421d8342163206bc03b01ae034c040803b008a035c10e896500162924130c31b0f25087606b821d218208d486083bd00163cdc04983b4846b151c2a089fe843b29a42a0864101ae10320bdc5450a8229ca06bd01721a1034e2c68080815b0f2411a400d872a151c1df91c909aa120c12f87e901ae034c19c8739001a05ea040c99d00fb00ec03e8081015a151410e901712be058c4d289a704c6002c1308045133e0d8c262847f1e99098e4d28809131102b601d807d12be1514056832d094e15aa130ceaf0a4e044c0b38355074a0f3c15c8261201102b603e89890742048c4d3408180fa00ec04089a10342068c4fd901714a20afc527408180fa46e44d0406380c602040bc407d807601f405689ac843b257c0cf8946815b02b44af819f2182251a0f2c6c70d46136c41788331dd21ef427c821d0ad102b64af89ad015a43041aa8263079e0ae414540ada1820a0c2b587e90e721f9c74884f300160f34871871d031e446434e8063023609dc50b8acb11d202b4555407d807601f40f281a1033e2b548608a1883cb293452a81a3054901f601d807d03ca0b6c56a8ad9077e04ac29f85471d5e287a16dc2db21820a0a16dc30721820b6a183cad10e1a1f9c8e48ace83cb293452983c102561504528407d807601f44d689a121820a0c00581e48507151c2a08a1a83cb0efc2b587f30f320a0a056c39f235202b4006c179006e003203eca93149a29541d88a510782150487191c90e3a3cb452587e90d3a18e415c834b027a1ce419490c113f60c2c745834301fa28dc1599075095a078c0f2868f005602340e8807c85b715ac3f38e8d077e21a40498a1c8507137c14142a5a18227ea145c2a50a8e0a2c2b542a594360a2c8e442839716282a101c3b10dcd022e3ce8b3c8077022c01d899d0406268415483d3121a01141aa82a505560a0c4d68989134a057c17242a587a61be4858420393420f4c1aa9017236a0aac1418947135a267c1d181c3134d022e101803b13620aa4101803b13622434022898b0116252435186ef105a3a5415289bd236a1be41d589b5019a3f84058852f1a690a964c58949073e41344db408b921a01141e983a9136e150435186ef105a20bc3e58ee91d6e046c04581971fa203f4290838517fe46d44de407180e243d202bc2f72312015a13ec54702c2136c18384ba840700ec15282db07a642c4486804506aa0aac15486550df20a0c35a82510d461bbc41688311d2a1dbc10189cb20962712101c3cb02c22484101898712e6380c70d8f89074609f216dc2a50a8e058416d800b070d0b6e152854702c20b6c1c3c0450d461bbc41788331dd21ef42b4830709b62742183c21d09f10b6e4c783cb0c824064418876f21b603447c442a5860e13fc1e9890d008a0d541c382a505061bbc4a182db12950e1e27f83d3121a01141aa82ab05060fe4418876f128a252c1c3894289ff0f4c757852118ed0c1e4a690c1202e2c241e583070016011412086a30f4d0c1e08986450a423a9c860901721462c2412084ff21b601142b487e70fd23a3474a8b3d060e2bda143c6810fa1020e19c808284c71ad413180068127068c26f403b8076267401d8287218246c44a381a3012612540224093a182251c0d191b1078204dc049830b21c61a741978b85133d0a1e01d89ad072e46e40d189471d5e14844d38ea70386267a01dc03b203219044178831106a3ba43b787990a0226dc14f8287136a03144c54501a03220cc3de91b11292068c2b543819f8600f2041c6a7191500ee04190c1007614041ee800b008a068c8d886a30c820e0426582a712a2299c6eb83430d02127a01dd0c10a0a068c01d89448a0b0ef427845018016011486091b1092913c68d884df1e6e0e4c4a2412b8ad633bc3f34083810614040058045202e02e41a584f1072e04aa280d169202e428c75785211d4e13c427f90db0256011227fd0f91ef513c64f4829f13dd) (ReplayFast.packedGroup 6 0x289c1988304809b0ac419a8472805f40641c983c106623a82002c0050a7e3abc8d84029942a068c56040158116035a002c0051d5e1484162801500760f6471e800521820b1400a803b202e428c757852107b206647bd82a1009a045c7d190d900f6011475385670dfe449c08983af1a2613b48ba8f9f0a2a3c0c7ed8f8b00ba11a426385690fce3a340bf401580f60014860901700520b3c05f4005800a0b1403d90d1007602b403d800501a6299c86882c500760f6486c80450d461ad42b380150dfe2ce406b83c7167a20cc41a87bd0f3215a426380fb00fa0f640a9815b0326013c32e8265052a12bc0174015858a01ec00290d10076159c1d880d301860d2c09a8014818701ec069800514ce0b14868803b07b2436402286a30762001403d82c521a200ec1ec80d7078e2cf441988350f7a1e642b484c701f618b4027811b0185013e0cb804f053d03ee12081a3128a03761c983e081872cf44178ee901863adc82886810cfe274206bc9bf0346252a00ac3d921b2064c06e80df021a0052061c0d70ad2030c12040d78fce3a343e98eb709dd00560ae8515221e0aec00a40d3800a01ec16290d1054200ea061c10f084221a205fc56906361fa2056c34b041d01ee16280ad00f501f619d8e2080f701ec01482c50546097403e407b858a02b403d8029218225c203dc2c5015a01ea05ac6a5167a20bc774827c80f701ec1d28029058a25c415186f9236a030c66080cd09e61ad44a089690d4609d203dc2c500f602b6151803a80f700a44ae40418d0e009a014c005005201ec020811303420b144eb89d1131e0e840e18687137e009c1a584650062035a014c07b000a06840cf8567031200a40208a2f07420b1405680c3004e1a1c51540ad8ace062400280290342067c0208a2f074202b44168e95209a28aa056d0350d8e202c51180ff145901ee020807b058a0a8c061807d0792405c05a8191015902d61aa82ab08c902b64c689cb05ca270a03dc041000a067c16282a3018625644a283a1004e1a1c4a94063824202fa020d0c1008200140c490d0808301041aa800521820ec40cf86c7105e3ba44a984f3218e13f408d894b04ee20ac15c85f11f861ac417988f50b16084460d4041858a0a8c0614005858a001401d80c300c601ec0bd804080f70b14031807b177228d2031c2c5000a030c01d80ad00c601f486080d313fd02b686091b1058a01ee00280ad00f9018e2a382c5000a030c020c1f500f900ce1df828080630ebc1ab803100064022018c357075e0ae4097803302723a4c015400585420012016c3bf039500360319118800b00c486082a32362001401886cb076200b407d807b0ad61fcc3cc804109e602d40068b8b1299003627990e3137e271442e800c816b263c4a28995108e0032020d1b10ad61fcc3cc87e71d2203d40208b9b171626fa03dd1b1000a00c436583b1005a03ec8c94041808a047c020877123922842020c7e70fe63a443cc8b9b05b60d0c4df402d85720d2c016403180620a8c131402d805a443a018c041016a2ee4018821f0d360d0c03d4041816a044c1d783dd000a03ec0a583dd0081052e1978a5f0572443a05acdf723621a6c07d835b12b500160028355016a43040a583370696438c4df414b829602d486083bf09e1052e05a90c1000a0d5419780fb02e902d60028355065e02d208fc175023e0cdc0b6411f877e052c1f3830b0f2e047c5124175846a15ac3f9879907ce25920b6c56b0fce3a448bb414b9d5a2e6a05ac30f043e098a03dc39314f9010613083e6805b0ae409c80330219001607d82a3000a00b48608041023601ec1018d9b1466097c52f407b81f60a8c002802d218206f4288807b0cce0a641708282808303ec1518005005a43040ae80fd022a02d41018cd51b3628cc2b587e90fe61ce43cc804105b606940f540b582ba03ec1518005005a0ec40de851100f6199c661829905de0b8482882f680f705d415f402d8ace1bfc66a8d9b14be00b40ae811b016a08041068d9100f6370205ac49d04bd00b608a8113146a15ac3f487f31d2a1e640168041841a081c6e0900f1b1100b65148b8b05b500162b382a31d7609ec1ea82b9027200141d88033021a05740a5900920ea43fc09e868f147e00b428a842d00822fac66a8d9b1e1202d46c885cb0fdd0106333866b08d210ac3908f1a806705b420740058ace1bfc6cd8cd51d76119451a80050ad61fa474a8033145208041028d911b820a5414b8fe5094500ce1e084e2800b366c66a8beb05fa0b142b3815d1ae20b7c1c782ed05d2372c6c485b30066081c02081c1085a1d243a785151fda1e1c27980050d360d12186cf7900b6105a17bd1850ad50b863f387f31d1a1e6481a8a6115722e2c57a42df85720b842bd426384c6275a0f5ca050672281a07dc3d905be0ae409a838b069604e47c081eb21b23a9c86e852b01ba04340ae80fb0366011c7e182f68533330c6628a3f1fe20c7201fc2991dfa00fa183c41913c50b7e1ec90d903790b6e53b8a7507be2802160c6e50cbe1ba215fc56f0fce0a4e746903512f10a3e0f58312840b2fac10682050416366c6c88d8905260a3a12fc3cd04bd06f60de8044854b336c3f4428f851e12ba14fc193032e3e14237404f88de013c02d407b80f63c82145c45f09510a0e8e4856b0a8e28c20dec4f307ed)) (q (ReplayFast.packedGroup 6 0x3a0c0c340ad899a099a047c01d0116001400a80250ace44bc05680ab13a2275c4d8905f10461d9441087790d1a023a056c9b113ae3ea400f89d101fa208434690ca8117007400280551362009400a856720ee274407e85410d160f343e880450116429c89782a1012709244d0408b8efa1ef4148807d8a2206ea02ac07d003b005400281a112c2009404589710a8a0074150805512bd00760d08015004a00144b0808b12e20e4c2b3912f036e0cf400e80ab12d60e4c82f891310460d9c663401d9f5225ac07e868d003a417a045c1a10ace41dc4b580fd0a821a2c327867f208a01144b1869d026214440dd821d0522257c3f480d70eee429c897407d802a2592012c01521a200944a6801512ca151c00289b100fa0d62012c093128a0054868808b000a25248d88024811700544a0402d88363b72012cedd004a00b43c8407d8e6e1ce47488e8d0fd2093c2b6407b9d223a34127406b86fe27a2032c3330285013e1c880b4802b0194035808b002a00ec4ca89e3134e27bc1e580f705ca013c4e24015802a0194035808b012241dc07e90dd21b6011401d8ee101561ad44ca89a7138a01f403d86ab0df232e203dc99500f6269a045c08b00d600ec03289a713de40641bb882c811701ac01d8065132a269c80c88350f3246d40c589d080f7274403d89c480d7019400a80bd000a01ac4ca89e3101227ba035c0bd07b205a436590770abe02bc1db810b1806090c1c682c32199019600a80ad00ca00ec045806b008a436c87080d1017603dc1338511069902ee4d6822313d101ae26d803b017608ac327839d08ae01ac1fe828c81170054056809121b6011486e907701fa019401d85410116057c59e81c70de501960568685008a0194061864f05460a32061c005131626d440489bc80cb005483b90eb029a0192056c0150186436c05e80210aba43641b78185018201e40368077030604dc48680ad007600142b386970dfe1a2c05d8e071cb635fc68a85df02b210dc5b48e1e818702b400a80bd007615742a08005008a136c345864f01863f4c07e806b0fa20f2c4d640c3803e42944d040bb8a82099c12389ac815b005405e80ad008a243486d80d101762684118898e81770054056804520ee042c77080c121b601e48708565030202ec05980fd076e02f401d8541000a030c2b484c70c5a414489e85111d4a0c32061c5410fce1fa474687cb101e1a7428684d9045102b6061907701fa02f401d8541236a02b2045c08b105902b605689a0818702f4327803a817b0604032812d037e02ca032c3d90366065c08580650a561372045c7cb163501ee11c839106621234182845b0f261a043b08408802b01ec48680bd0116005400289b713a20f0419f830a80f701ec05e8547011600542ff89a680f7030c045807a8187011405e8547002a125205ec9530117005404580fb042600ec07a80ff017a04d486e80c30d3a01148e48ef304f903d6002890d136102f600280bd01e903fe00289b081f7022c049c3c10125022e04580150a8217fc4a340d786a22c4a045c0150d0a03d4342801507ee022c4a685410ad604d486e84db0fce1f4c74680c30d3a1bb427c84b50975030e1a78226811700540028127129100a61c885410a49005600a8005005226544a981610346278c4db89d1121a011404589a7018601f2045c02912a6068c03dc2a313a100a600a8a330052035c486804509b603ec01d810500d603fc045822b00f503fe06b890d008a00ec07f84cb00f503fe02689c281f7005451980290546035e0d18005131e26c44e7902f0e72034e3f482410ad100a60698029129a02fe4868044805302fc01d80d3002a28cc06b89510052022c136895881170eac37c8cc0805300ec04584f30076033435a802907f21a8c37c882d1a6a32e41b083691295035e12087f481a700544a88945017e251c27d80c386ca437205fc01512a21a141fd8044816b0cc423a40ad879609ca014ca0f03ce282a00ad1b1002a068c0b08005005226544db89d1121a011415189a700fa3a9c86e834f026a1484296802121f23e1408c8247043a0574263828b13b501f64e284a509dd00a600a8029015a243402284db054600ec082806b135a136c082806b203202d403e890b139502f605a89ae815b068c0b08005003e263c4d8919513ae206c082806b09b601148708685137e0bec1b589a08053068c002855b236a18b44c789b10052268480c8161105a01f41b484db137e013e870804480530f643428045016a26fc09a8028802b254c0028567002a24340278ea721ba0d3c09a85210a5a0a8c87c80211f0a04640ae851508be3baa027d1b5000a013a045c3f9105a3a5482f8958809f25240f68958802b005402290d906de4384002894901ae013c07b8958809f41443408022802b00144a484db002a3a9c86e81350a4214b4027895904ce417c346806b098e208407e87cd09d2100c254809f018e010c1ff815c809f00541eb81350c5a00a602784c70fe9005600a80d7098e2cf4355882d105e3a5477487111d6e046c045803b20be02b450f8029145d02b6316804f06de41443408335162d022e263800507b2013c30c862d017a1b644ac407d820a20b441987390f9643a43de902909d611ac2b480ab0806131c254407b8ad211143f4405d866a127a014c82d106a3a543cc905f0052) (ReplayFast.packedGroup 6 0x2b60148015018602b44eb821b13d102b6014803b058a157c190868101a641da014c02912be001419680ad00520f2c09d40ad80520f2c002832d0256150c0628968810345bc0954029805216340568080805302d48da83cd0b1a02044d380291341034e07e80d3136e049c4e840b5816a01141e691850255034e2a091c909b607da061c0c5000902d6005800481670cb400240ad835e26b2050c2a9000902660c889c2810f03644d6407b92be06844d04065a1be3e8202cc399036e0162030c371234d0166158833305a101560598194806711b40bb40318c321282016c2b100c9008e0898030803f1b3404c401da0660402002c005132a001400f80230a8200cc345899b20be2084388899b006600742288045055625cc288834122e62642011c005003a0eac37c82ab05463304019898912e641b44c6401f802a2574002c01d0046007c00a800512d626dc012830f13de3b7c40d8e8d0732058c1e6845101ee202c02289c50d3a04f41a783cf064e0a8c15784b7134d00961d490771dc21be415580fd0156424466089810c321d8c4e24023800a005400e801f12d626dc4a991b1033e008c8da89ef00c23b7a011c953033e46c418387390fd2043c2b6401f80aa144400e80590046011400286970a820054016807b003e01d407e8fd30aba417c41087cd1036099c34684db0a8225a430f8025015a1984659407b874225847ae8026805b0ea434b8971137a3d7401680fb139607e40db8341069e45746ed4059804601142a08015000a016403d8075020a11444a0407b81a6084c4ac4059818608b44de4023803a005400283ab0df246d403d80511dc20aac1518cc1224e07bc37c90910c323b84055907701fa0eac66082ab0a8201f437c83ab19820a8c1558023135e021c87140238d96059c77086f9113e02841d589f720ee330407c838d0d020a8c1558399004608e41f58ee10df2424430c80ab00de096c02c82930ebd008e011899e810f25dc0408173135d01f64b0895b0ec6258a03dc07d00f60e6407a80dc80fb015403d801d236a00544a08cdd08e202ba03dc01d236a0054002807c80d70aac5204055803a02d42a08015000a01540dd89b307321a2c2b581230fd227843bb907701fa429c155897c80ab007405a8015000a015404380d71eba0e640b1854100f603fc03584cf2172009c0e183cd103601141a68e8d027a0d3c1e7880b05461a744d28c95064d03fe2a0856901fe1fac1a0848a820f1c440ec407b8752159c2ae818301fa01ec07f82ab1e8503fe13380fb8556261a06bc541137a3d748d588250f7a0a4202ac01d016a001483b8ee101fa02ac02a82ab236a26d403d897e816b035c00a8005016a03ec1cf808701ea067c09189bc810f2584043897081f700144a4808712b1035e00a800501ae02d62a0894f12ce26cc1cf80b481af007407d801d236a1be400a80050ace01f41cc80d701ea0d7c4a884cf09ae38d207dd1b50df20fcc20840f58a8202d608280b481bb001400a801d236a01f437c83ab063e008c4a5834f0556250c84f81b70682377206bc94119ba25a4082805480fb25244b0807d1369034e4b8819f12b1030e4b0819f129102ee1d0908b209a2bba05ac19f054a15aa056c68709b6326411f407d8a8602c4191401f82c6079200ec01f003a263a012c68b0a8642e415a8266803b007c03e8263016a02b400f801d231601f401280050a2215ac3f487cb136227444e6868b099e101413f814720e502d603e801f003a462c00a856b0fce3a3402280050d8e15ac3f58711008a2964534868b020e293435182a10d8a0d0451d40ad803a007c4e740978b7e1a5203ec01f00fa275c00e8809139d01f600e801f004a3b8400a907701fa273c002809700fa274204bc9d1139e150c02289b116361f2c069408f9c8216bc6f9407b8d160d042fd8245214d00b6345833505a5007e047802d034201ec00f8032811f007c00e8992806700144c5402d803e00544ae401f803e06840198005005a01ee20d83bf03421f92016c1a108360efc0d082b701ba02041508976803f007c0198015000a00b44b0401f8066007c00a80050ace258419f808f12e23c6430f81410d12206c410895f1d1a1de403d809701ee258c89980d6812f04f416a407b80f644ba047c0150066007c01290771dc225ac03ec0fd0156015403e408b86722b7a03dc1b704ad01562a184cf080a0fd43db87cb053500ce02a801d230a0014019839315de150434d4055803a00544b4403387260efc0d08524803f011400a801d000a461424a81a112c2193c4b5401d8066263c00a8033003a00940028965136201544eb8545003e018640d88250f7a01ec2b6405580aa0edc828868112ca0f343f387e91d223a343bb818f2232202c8549079206a034408d869d0c7201144df83111da2035c1ea81e912f63b848538061018203f418a90b680ab47244e840338066007400a895d132a0efc8e4800505ce262a019c055003a00cc045808f0f21022e00291c90115023e03d856e81173b744db4055803a005400289611dba1e5c3de91c912d5007600a801d131e06844ae401d803a0054002805513620e6404589d7011e274405681bb012e03f403a80ae812f02b40dd8097015f14440224097a0be20943de8f33015a06ec04b881b0fa61e042a28163059a07344df84b306a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4335830c805b41dc0ab8003008a005483b810b0102014c87580511dc2157c3658167029a012c03d807514f2140c13880a3005601fc66b8329225e00b40034075800a06ec6618a9e80970014005805300a23b8411b82a1010603043a1807503c6012a041cee1076e157c36581671806028c138807514f20cfc0124081800602ba03ec0050d2e134203dc00508b22b941a08a9480ef00144ef4075800a2b14536824915ad01ae00289bb067e275202ec005160a0cfc575404b95ba29e200ac2a9002900b60028a90805300144dd89ab13aa27d44e48eb113d9009e00289ab1e8e25ba011c005137601744fa401f8006005e2878044802b000c022850f053a00144dd89ab13aa0e441de833f058d000e00a82a3002e430c00f805500060054014802308ed000e00f801721860ebc00a823d000600a402a401fa182005e00a8027003e005c025903d01fa01ac4de896108a626da00bc077002e007c03a89bc802f009c01d801f004e005c03b802d155a01ec03e86a3101e20b474a904d01762ac203eca5d20ba022c76b407b877e26f44da82e5131500b6013801f20ee03f4289802c80ef007c4d8402d936a26cc4db83c1080a15242214017804e007c00a8017005a25844da89b70782111a016ca5915c20b64571401f805a007a035d03d07a21bec2d6401fa35e007c035839d0d1201dc00a89bf12ca018c05e854f139d01de3638451105e152c3c182cd15f101ae013806b003f46bc013905d12ca007c01384510a96144c0d3841d1605007e00a802707aa275c2ac8167076e11f401d86f706e6007c4fb8487212101ae00a89bf13ae0cd4094872712c9009e00289bb004e00b61518014804f46bc0054015802a009c861899d004e430c00a802d009640f407e806b12c226dc1e4866c80d700b4013804b218600544de8961216a06444d7402d804e430c00a806b20ba00b403b839700723b5c19c8ada805b0054013806b218600b44de4077804e430c00a89b080d701ac01390c3002a26c403ac039136d01ae01390c3002a26f44b0847d0492262a031cf010dad015600289f4804f00144d58005002a009c0318055079601ac1e98025202e428c75790b106aa148405c8ff70556199c8578fa323c2335c55282e514f501ae00a802700c600a402ac005002a0152031c0051d4e148475789ba804f00144f68027000a25bc03189c8805300d4014800a804f001400a806b0da201d415482ab08ee296c5788af31566152c1d0802680eb00540358025075e044c15980350d020f2c2a5800b209e3b8a035c00500ab009486089f4806b00144f64029800a020c4e44025800a26ea00ac029004a00d400a804b235e2b3a012c05500ea009202ac4f3002a009401a905d0096015436882c50d6a1a8c0148697029e2be455e8cad091d00a600a8035004a00a42ac8563102e09ac0c14055802a009401a8559009641742b186d1058a0ecc04d811103060064099805500ee01e40358075873a3f12035c4f30d6a1a5c0a786a31c0a35f472c851302b2107c1808e1c806b00144d58025000a00d4377405da0be27b201ac82d0f5a27b2016c5590ac6059c77090eb0dee11f40f889f7092e4242012c005002a00944d5804b134e193c4d04025a35e0054012804b20ba26fc4e8868b00b9009600289f5005a00944ea402d800a0f2c4f6907701fa1904351868b0dea20b43e58eb90a9246d44f34015a35e01d44b5801500d600b401a4075806a01ac1d486fd1982005403a89a703222712035c96500d6024c4c740758a961142035c015018a01ac583854f08a101ae00a854b058a1b440a7844e806b00144b78005058a00543688af3073a001401a89ec805b40f4014c0fd00e90096002864f13d900568d78015004a26b400a8025075200a437e8cc100f62994320802d00d501ee1d486fd1982021c1548191097e2aea014c005058a2bcc24f834105562aa2012c3a9236a3b8483b86f90556077c05580fd2122330430c80250052292c51b8763148500a60b189a5134e267c23685490989009683b83a90df2330477090910556077c30c80fd01560b14012807d12b900960b183a90df2330483b89f701f21b2c0b38ee1212209a41c683b903be46d404c802908960092014c1911319005600a802913ae00ee37b8b568053001400a80c514d62c345698abf02c60f341db8ee120a202ac3638681093e20b43b08254802b275c83b80fd13a2259425889ce80172754002c029002a00ec0408005001646bc0224015802a020400281a107ba159c8f4807b018a46140f38968810302040508029002a00140b7856700760b5a050c029000a0aa400280811342002c02286ef105a1f2c28389d0810300141548081129a001405680a913a20314005804512ca058c03189bf04820282056c005018a15144e781e713410286002800b008a274426d80c5139e0ecc2a282670ad226c43f387e90226428c3c58e95056602ac340907309021b4a040c0a1129a02844eb808103be0012040c0ad010202a40024081a0ee03f42af896513a20f3404040ad93420f2c83b80fd0abe2744040c541000a002c19082870089000e0b381130696402400183e4802b0054014c29d0009005605980a1005200ec09389a103fa005401481af0075005601480ad017e030c01480ad079600540ef8080815b00a4056832d0029) (ReplayFast.packedGroup 6 0x1f481a882d1d2a41bc154806e8017008c02a807d001640d44168e950bb600d2011c0050abe3abc00ac0150046001200ac2a300f60aa40378239000a023c1428072801b003400a40278d0e018a006c0770a1e01dc0258027129e016400683cf069e330482e90b5074e06ec4f082c50d120b246e5901d15f6084406d400d80b22704158833500ee00340dd91c50596011202cc04b00ba06ec02c405d80ee012c013894f07a6076c8e290b1008a046c574844d15d901664d981650019012e01386fd0009009e00f8076802b273400a80270782017c39e401580b21a7401380150782017c03b899112ce09240b189a300ba253c2a99153009603b47488e8d008a27040c791190de6158406884bd023618e4768878b0e86451a02cc05f002a26440e489a307b201dc2b181970d4a1a8c4e081450089009e01389e080770d240b8401580760b1401389e10782017c00a8ed3129d00ee01d89c1067201dc4d990c3129e017c2ec87911d1a0a7480c89a2807701dc4d990c3129e0eb401389e1072e0f0402f82b906961fc464d402780ee009c1c9847d1321009e03b86f700ea00ec2ab83c100be009c1d880ad1df21a3c04689d912ce276c236816300b216342a481d71382268c02281e1010202dc4be402780ee11f403a83dd00ee014c88889b3129e0f0402f833f08ce009c3a9407580ee155c37b820309a641fc02f8045024e26ca01dc05f00ee01d477090eb01d2270400686a5000e00ec23e90eb1dc2158c0b485570d9602440658f990146142203ac05f00ee01d403f80cd222209ba03fc47d00ed01d603b84d300ee158c2ab8f8c80d71a8c022405980ee0f7425c805880bf01dc2878077037641744e0805d129e0ce41ca80ae80bb01dc1ee805280b3014c4a74027929e1534587401d9f2e164c2c8801c804b0f0c4b4401d9e0a006400d8426801b1ad48358006800b01fc02f80c900e6035c00e807d004a0b140138553074600140069034804f00740494025803a017c03e802500b240cc02a401d804e13cc035807501ae0324039805f00fe0304012801d00aa026403783ab004a45440e7805c81330aa4035402780d6035c06480450d46026413d8026818301ac03a816480d701ac005805f01ae032403984b900fa01d46cd834b018101d606b80c900e6017c06e800b00d60efc1ca80f701ea009406e806b019201cc00583bf00be0e5406b83e30f223a3474886ff09721b1c766911900fa011431c811b01020a7403a862d01d503de891807a81eb017c06b80dd00d60324039800b077e0e541f187930e7244dc01a40dd81320324039858d01af03248f480d7019201cc06e807b049201ba06ec2d70193037402f80c900160e5403590e1015d037606e80c980be03d4012839b01320aa4155806f00ba06dc80c882d0ec23a547ff8ec5019246d402a40f585460d5403d9019105a3a5407a83a507a6017c1f886f90556015407b8553074605ac36b40f5874a0f4c07a83f101fa1be402a82a300f60aac1e580f721c20114336803481ef017403d842500f903d607e805f068e0d4c171807d000a024c1e386f10aa60e8c41687391d2a05f489283ef00ba01f415182a900f6094403781d504a6375203ad1e900de017c005846300e9030e15380cc8127015402cc0c3055246d40378059054643041aa80cd01920aac03e807b00ba0754002833b1a4a42f4694405980de46d403a807d004a024c02f82ab00ba016401a40c381860376005805f072a01ac03e83bb000a41a206bc27b013102261a5808881a7162c8ed40c980ea02c402f40c58c020552060c00b006a030402f81050049030e8608022818301ac02f840b006902fe22a8f62817702ec17f8319029102f62e2811c81770bfc05d843d085e33fa05dccf7086e389205ccd4503fd02de08d8343031902a60549078816b136c10b40b387823a8a057ced7008902b62ab81dc81531f6486340a183b6257a04dc6a309b641bc77684f88127024c04cc2a300f5024e012801500de023c039835d00f9023e486800380060112045c70b035501ae005806b067201f2035c06b065e0224005834300ba0cbc047808b00e607842c6807a81170ae4045408f85720cbc8f4808ba1ba1c1c74080d103a60a2403d40898572000c08983af21820114804916b027a0ca40ae851104290036416883320b21ce474a874520960032043d1751f41020e23080491f9902061ea86af051d001600282f480ff0014443407d800a272203dc005135501d600289e680e700144b7406f800a266202fc00512ad0176002898480b7032405b40538ab23abc011405180e610a2025c19d078205842a991531d223a3488c818f101642a427a84bd0f1500a62a68028805b18b4044805b049611ba014c33f033a0c92011c003008a143c014802d000a17dc4dd806b004627b40838820805b01bc014c05102b60014025808100a200b400a8003008a1a5c57980291b9639ec68a832f00a606ec1a8843f225e082c0474029a1c21a140144053800a26ec4ea89f513da298c4894051809600b4035807c80971bfc016d07702b241dc0ab8015005a27dc848861921be1a0404080531dc202ac83b80fd16ae449c26b8e9f0096017c02e404b800a29e45828ac520ce2baa016c08100a641dc08580151dc20edc0018045005a438486d8137012218b482880c1227a)) (q (ReplayFast.packedGroup 6 0x34404280af199503ee07d8085015a384207dce0d0126382207cc53d057a0dd417c40f78072013c04a80e90822104c2c585890022004c23c84e101e103d623c80f0801f03a405b8f050b0e003a00dcf051f2e006c8bc406988be01a2055c0ab012602b46ac40ab9ac602146ae4037806e34040418e4a8123390c72e80911a2d028605080ab015e026471440f381b203b60768e531c56003468140ed81da02240548cfa81e3000429e40ed9a22024471d40eb8d46033206ec06b1c7e39e40568e6e817702ec06ac0d5015a021472740d59c4e024c71b40c7818e359205dce6301763922066ce4b1cca0224719407982d202940cb807903520f6439a8270818f35840448d5a816b02d400b40a3818e033405180d4817b184c0e84027817a03740394005804e0012071cefb0009036e7f7800481ab3f8c00240c9a10e001205bd135000902ce23e8004814b3e64002409d8ae6001204ac5710009023e37b8004811b15fc00240538af20012027c577000901362aa8004807700ec0268d09015a343a026c00d015e399201dce3919f2020c7194037812602a46844001800a144c000401f803e0012018cd771c7213dc712402f890a122469640298c560f540cd808d014a4512013c6f701c5005e00b8033139d005e0138969009a25441ca8029002e26d4002802f13d20ec425c89c3006e0cbc1a1897f03c2278c4d2854d207605e407e86f708fa402477d8993036a00c201bc04d12a2009c4b48017136a12e44e1839500520efc43880b3016e43c4064869d008a1e447488e8d13c615340f987530206027417580d5134900be02689510052009c4b483bf002e26d425c802f13860d0c4bf81e10076269401b8992809b005c06f89b4805f00a40138969077e3b0c4f1402987ba005c4da8027000a430c04a4017802e0014029802712d2005c4e7802913c5005e4f18005002e007c4a84017800a00bc4e190b513d20e7482688210f9a141c00b402f800a143c00f8045009a2542013c005005e273c0ed89e9011e25441d1905d121a270c022802713c500be017804501d626d4002905d009e270a017c0eb136a43844e1833101b643844e180eb136a00bc34289a481d7001400b800520ba270c19c90c30712254206dc68501b500be002802f08fa264a074c50f0009039e82e800481c7155c21140b989b602e206fd0c300090376343897081b727a40d889a481b315f400240d79b3e33340488da881a3332404c8d9c819733240568cce818302bc6d0409b8136333204fc0c100e5022e04f808b1b4202146d5408b815a024c6ce4037856e08e43c983a302c21ce474a836d1f92160c6f5904b006e03c408486830115032661984008163384c70580891c1d027e6d48d9f011236d201ac09f01ca00d407140ab99f2021468040a19c66392c0488d08813736d40068d9e81030cac3fd8328801f003c7e6406f9b76369c056808501963702029c05312a101066868e630132393a019c09b0082012c154803301b21904064864101b20f3405a87c28067012c02082a3134a02d401982a30552262402089a50c3e0aac4ba804b000a1bf403786630cd2020473b406f80660a8c15489890082269430f80050dfa01bc32e8e6a80df0a8c15589750096001437e806e80670a8c020804b000a1bf4155803312ea26944d680b514121974331806f8102399a019c09b079a0624020804b05520a8c03789e913360824019406f8546026c0c480e70082012c00283ab1412193432e866301b219046a68d49015a020c6a3806f1979026e020804b000a0aa415182ab01360284055895b12d225c405a86411412193432e866301023982055c3cb000a0b740ed80d113d2266c019c641016a00ca050c005014226b204dc0050156213c4ba89a51312257c2a7861f016a11b41d0808f05ba0d844a380d113ba12440b0809b0f6a1efc3e3823b0f821cfc3b48673098613040be82590c7e016427280f3037207ea055c0050c8202ac16e80d1016202d4064c13f132502c600282dd01a219041e582310f86264a055c00512d225742a7861f016a11b41d082390136250477380ab0f1d026e30f854f01ae1d9c05840418096001437e82a9054646d42aa81ad09a615fc0028561008a007c04d80c90082265406d89a68193266c35180dc808303242a58040813725c44ae896b00b2026a06ec9ad04120f1206dc2390d46093206bc39f2159032e8d98db281930e8c1d08944816302c430f849081830f340ce85f913ad01ce039896a817b02f40ce8dd8817b01cc34389588177024c0448e30816f1a8c059400d887e003205ac4c9001902be21e800c815b10ec00640a98872003204cc4370019024e21a800c812310cc006408988620032042c42f0019020e220800c810317ec00640278a96009a03fc3c1016901f622e8ea880f70f0405440778b76020a03ac0ad0009015e08a805680cf3be403386e080e7254c0ce89d080df012440f80bd0829018e2ab800480bf00340428da680bb17047a74059883a003202ac563000900d601a800d0097144c002403989a6001201ac035052a0a84151829d01be10b41ec80050ac643642aa84d31e0a01140cb857f1c7a054437b8667002a28fc66b8981130e00e44bd403587b2008e40c8004802b11a405d800c8017101400640058016005404480048017002c01a802300aa) (ReplayFast.packedGroup 5 0xc037403580da00d2013c0450d46009a017c04b006603a4001832b0d6a034c0738f4f005d00c6016802902b600cc0ab80e90006012c01f832b0d6a034c0738f4f006100fe004802d005203a40ad80450d46385401f8faf00ee019201fc04b01d2056c02286a3000602fc0a88d7902ae359c0778e1508f638cc066803f0cb239bc25591751f420a9c02180a2801300b401480e902b60114025800900ae018402887f922ea1a8c70a8065819e3992030c06901d2011402586a30cce033202bc00900d200b401480e902b600cc0ab800300960cac35a80d301ce00c63bf8667011602ac05880bb00e61b0c2738e2c801301a40168029006603a4001804b00120cac35a80d301ce00be3bf866700ad002602580e9005a1984014815b006601140a8800300121a8c0348667004f009c04980850061009e71480ad1ca10026034805101021fe48ba80dd002e01ac0de8027001202947b9802e805b03a405f802d005200cc025806100ca0154046804d016901960a880e9008a000c025806500df1a8c03f406581d20114054800680c300a40748033008a000c025869d0d6a034c0738f4f00fe01ba02bc0d5004e022a016c04b01d2011405f80591c9900a60748033008a000c0258063011e023405f8055005a08bc05a802901c601d43408057002e01cc23680590a92002c63080b880af19740454029811e018c025808d005a08bc02a853101d202fc0ad8033008a054401486b501d608cc32e806501b500a605f80b3011e018c02b832900c2361410c8ef91eea0ab435b802880af020c24c805681073f047db82210612032202bc0b122c602ea00fc0e9008a1a8c01c801f0077012c074800f0075007e01c8057008203a4022801f0096020c019807e810703a40258039009a0154073808d0d6a199c01b407f80e6016403f894d013e2592020c04b01d201ec04380070d6a034c041834b06a23d747ea80408107001c02280591b5236bc04180af1eba3f040e28f58810f03a4035407b809603a400791b30111015e02580e90072026c34b91751f2e3f0c02b8357010e01ac01b4057809600e404d803301d245d47e18f970d2e037c026804501821a8c0508037093640dc1258fad010e057402b84ad02360e3c03d80550cce023203dc07308ae01ec4eb40c181d201148ba83808137012c01c804d011e0266016808c8107034404c80831b55022604d80c1019500365ea8bc9011200345e680bf164d02a61818d70808301046d780a919a100de01b8e651a1e026472840ab8156031a01dd1b320aa00ea079c0f30029024605080d90121030604d8083018103466678093199502c607d80b0815f))) (q (q (ReplayFast.packedGroup 4 0xc0258005032e0084012c01700e6002c02c8e2a804303a400480bf007201a4003c0d9009619a402f400581d2002405f803900d2013c06c815b006601140ab800300960de41b780050d6a034c07380251df245ac3bf8317002e01cc7ae800b00b2389a002c36f06f200a40748009017e013c06c815b02ae012c00380210cb6009c16080050c561a642fa821505e1009e1b78379187e025c4724021800e0dbc01380e90012013c04a80d902b600cc0ab815100963be401083d9005500861b78ef906fa00cc0168021014a0f6c194822100e1008603690f91942008407280c509c202f2003c36f004e002402780d902b6055c0a8804b000e009477c8669005b0dec1b78033005a09e41538047042a328419480a507b500b61b78379055a0894178869711c900963318008800f0a741ec837d06de009c07480090072013c04a80d900660114001804b00560b04340867b08d6112401286a302c6001c00b80730a92002c05c402b807a0112014c6570011009e07480090072000c02580c300b5002607480bf004e012402e8029005a0024018802f013a014c0198151008615d4052802100da00d45fd802a808703a4022804b007b00fc01e4027805200b40048031005e03a40ad803302a2012c01386590956010c7dd8329006a02940de803f808a) (ReplayFast.packedGroup 3 0xcc0748045009646cc03e800700060084031808f001a023402a8024801b018c047853501d2011402591b300fa000c04a865b00ce3be406d859906de0dd4340867b001a029c011402181d2011400386a3009646cc03e800500421ad4073803e8043012c048400d802e01cc02c846d0016152462480b8800f001402580e9000e02dc0078f052366006c03d85910032003404a804f007203d2003c0050096001c010808f01b2007c09280408043001c025802117d603da010c00500960024070812501b60102004c0050096013404c801e800f00140258007015e035a002c0e9001202fc01c8069012a0364019804502a2)) (q (ReplayFast.packedGroup 2 0xe07480450006012c67180b7001e3c1482a81a90036164400c80a50d4611e400b80730076002c04a804f18b203c200ac0e9008a012c031808f045e007400a86a300750076047804b00c608bc36580e9008a000c04a802119c6415403c801d0d46005c039800b18b10086047804b00c608bc02580ec801b) (q (ReplayFast.packedGroup 1 0x12c074800d0066011400a80030016126c2098411024a3b2400880130b16162423c84e10d46034c01b8095009e000407b80f91eba32ba005c04b01e5) (ReplayFast.packedGroup 0 0xa000401c801f011e0022000c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28729 : (runProg 6 (evenMask 217) (s28729,get4 s28729 0) p28729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h76 h80 h88 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,Z5073,Z997,Z997⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6380,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2661 120),Z7625,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z141,(R (R Z4026 u8 8) u72 72),Z141,Z141⟩,⟨Z1165,Z5340,Z1165,Z1165⟩,⟨Z1930,Z6620,Z1930,Z1930⟩,⟨Z2946,Z7846,Z2946,Z2946⟩⟩,⟨⟨Z476,Z4490,Z476,Z476⟩,⟨Z1368,Z5666,Z1368,Z1368⟩,⟨(R u108 Z2220 108),Z6854,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3317⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4792 u8 8) u72 72) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z6146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R Z7400 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5118,Z1025,Z1025⟩,⟨Z1811,Z6432,Z1811,Z1811⟩,⟨(R Z2755 u56 56),(R Z7732 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4151,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5380,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1965,Z6682,Z1965,Z1965⟩,(R u60 Z3003 60)⟩,⟨⟨Z531,(R Z4593 u106 106),Z531,Z531⟩,⟨Z1406,Z5960,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨Z787,(R (R Z4815 u8 8) u72 72),Z787,Z787⟩,⟨(R u29 Z1509 29),Z6224,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),(R Z7447 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3984 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5206,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6520,Z1837,Z1837⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7767 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z291,Z4216,Z291,Z291⟩,⟨(R u93 Z1293 93),Z5462,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6770,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u60 Z3061 60)⟩,⟨⟨Z551,(R (R Z4751 u8 8) u72 72),Z551,Z551⟩,⟨(R u60 Z1428 60),Z6006,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),(R (R Z7081 u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨Z907,(R (R Z4839 u8 8) u72 72),Z907,Z907⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6296 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2554 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4004 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1122 88),Z5248,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1860,Z6569,Z1860,Z1860⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7804,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4280,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1346,Z5599,Z1346,Z1346⟩,⟨(R Z2133 u106 106),Z6807,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3205⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4771 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z6060,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z7257,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩,⟨⟨Z967,(R (R Z4866 u8 8) u72 72),Z967,Z967⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6340 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),Z7531,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,Z5079,Z1004,Z1004⟩,⟨Z1735,Z6388,Z1735,Z1735⟩,⟨(R Z2678 u124 124),Z7688,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4030 u8 8) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1171 u24 24),Z5347,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z6656,Z1940,Z1940⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z483 u12 12),(R Z4527 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1378,Z5723,Z1378,Z1378⟩,⟨Z2231,Z6861,Z2231,Z2231⟩,Z3323⟩,⟨⟨Z724,(R (R Z4799 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1497 93),Z6154,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5139,Z1029,Z1029⟩,⟨Z1815,(R Z6448 u64 64),Z1815,Z1815⟩,⟨Z2770,Z7739,Z2770,Z2770⟩⟩,⟨⟨Z244,Z4167,Z244,Z244⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5410,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1972,Z6696,Z1972,Z1972⟩,(R u63 Z3012 63)⟩,⟨⟨(R Z536 u12 12),Z4615,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1410,(R Z5972 u80 80),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z6990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4820 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z6252,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),(R Z7453 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3990 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,Z5220,Z1091,Z1091⟩,⟨Z1847,Z6533,Z1847,Z1847⟩,⟨(R u120 Z2867 120),Z7773,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4230,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1321,Z5521,Z1321,Z1321⟩,⟨(R u39 Z2031 39),(R Z6783 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z564,(R (R Z4755 u8 8) u72 72),Z564,Z564⟩,⟨Z1441,Z6014,Z1441,Z1441⟩,⟨(R u45 Z2334 45),Z7148,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨Z930,(R (R Z4844 u8 8) u72 72),Z930,Z930⟩,⟨(R u29 Z1567 29),(R Z6310 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R Z7486 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4009 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1131,(R Z5261 u106 106),Z1131,Z1131⟩,⟨Z1867,Z6582,Z1867,Z1867⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7810,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4373,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1350,(R Z5610 u106 106),Z1350,Z1350⟩,⟨(R Z2157 u44 44),Z6829,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3209⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4775 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),Z6082,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7285,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3534⟩,⟨⟨Z979,(R (R Z4874 u8 8) u72 72),Z979,Z979⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z6345 u64 64) u80 80),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z7543,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1016 88),(R Z5095 u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1759 u106 106),Z6406,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2714 113),Z7699,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4043 u8 8) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1177 88),Z5358,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z6668,Z1948,Z1948⟩,Z2990⟩,⟨⟨(R u76 Z496 76),Z4548,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1384,Z5759,Z1384,Z1384⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6873 u64 64),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3333⟩,⟨⟨(R Z750 u47 47),(R (R Z4803 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1501 29),(R Z6168 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1033 88),(R Z5150 u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1821,Z6500,Z1821,Z1821⟩,⟨(R u120 Z2776 120),Z7745,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z267,Z4184,Z267,Z267⟩,⟨(R u29 Z1255 29),(R Z5436 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6704,Z1976,Z1976⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u76 Z542 76),(R Z4655 u106 106),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1414,Z5980,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z7011,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3422⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4827 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z6272,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),(R Z7459 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3994 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R Z5228 u106 106),Z1113,Z1113⟩,⟨Z1851,Z6550,Z1851,Z1851⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7785,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z300,Z4246,Z300,Z300⟩,⟨Z1328,Z5536,Z1328,Z1328⟩,⟨(R u120 Z2068 120),(R Z6790 u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3158⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4759 u8 8) u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1447 76),(R Z6026 u64 64),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2338 45),(R Z7191 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3495⟩,⟨⟨Z934,(R (R (R Z4852 u8 8) u72 72) u106 106),Z934,Z934⟩,⟨(R u93 Z1581 93),(R Z6318 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z7493,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4013 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),Z5283,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 Z1880 45),Z6596,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2895 49),(R Z7816 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4444 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1354,(R Z5633 u106 106),Z1354,Z1354⟩,⟨(R Z2162 u44 44),(R Z6838 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z682,(R (R Z4782 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1485 93),(R Z6112 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2466 108),(R (R Z7306 u64 64) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3543⟩,⟨⟨Z984,(R (R Z4889 u8 8) u72 72),Z984,Z984⟩,⟨(R Z1655 u80 80),Z6352,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),Z7559,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1021 88),Z5104,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1763 u106 106),Z6420,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2734,Z7725,Z2734,Z2734⟩⟩,⟨⟨(R Z190 u72 72),Z4131,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1184 88),Z5373,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,Z6677,Z1960,Z1960⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z510 u106 106),Z4567,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,Z5874,Z1394,Z1394⟩,⟨(R u45 Z2306 45),Z6915,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨(R Z774 u80 80),(R (R Z4808 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z6212,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z7442 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3979 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z5196,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6512,Z1828,Z1828⟩,⟨Z2787,Z7757,Z2787,Z2787⟩⟩,⟨⟨Z281,Z4207,Z281,Z281⟩,⟨(R u93 Z1281 93),Z5444,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1987 39),(R Z6709 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u76 Z546 76),Z4686,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u60 Z1420 60),Z5994,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),(R Z7073 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z896,(R (R Z4832 u8 8) u72 72),Z896,Z896⟩,⟨Z1553,Z6286,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R Z7466 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3674⟩⟩,⟨⟨⟨Z88,(R (R Z3999 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1118 u24 24),Z5236,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1855 108),Z6562,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2877 120),Z7794,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4268,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1335,Z5575,Z1335,Z1335⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4766 u8 8) u72 72),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u76 Z1456 76),(R Z6042 u80 80),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2359 109),Z7248,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505⟩,⟨⟨Z958,(R (R Z4859 u8 8) u72 72),Z958,Z958⟩,⟨(R u93 Z1593 93),(R Z6330 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z7516,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z5317,Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z6608,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2921 113),Z7840,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4464,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R Z5656 u106 106),Z1358,Z1358⟩,⟨(R (R Z2210 u44 44) u47 47),Z6846,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u120 Z3305 120)⟩,⟨⟨Z694,(R (R Z4787 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1489 93),Z6128,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2473 108),Z7375,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3566⟩,⟨⟨Z989,Z5058,Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2637 60),Z7586,(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z998,Z5075,Z998,Z998⟩,⟨Z1712,Z6382,Z1712,Z1712⟩,⟨(R u120 Z2666 120),Z7628,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4027 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1167,Z5342,Z1167,Z1167⟩,⟨Z1931,Z6624,Z1931,Z1931⟩,⟨(R u60 Z2947 60),(R Z7848 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z477,Z4492,Z477,Z477⟩,⟨Z1369,(R Z5710 u106 106),Z1369,Z1369⟩,⟨(R u108 Z2223 108),(R Z6855 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3318⟩,⟨⟨(R Z720 u80 80),(R (R Z4793 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z6148,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),(R Z7403 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1026 88),Z5127,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1812 u103 103),Z6436,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2757 u56 56),Z7733,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4152,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5383 u106 106),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1966,Z6684,Z1966,Z1966⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z533 u12 12),(R Z4595 u106 106),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1407,Z5964,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6948,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨Z793,(R (R Z4816 u8 8) u72 72),Z793,Z793⟩,⟨(R u29 Z1510 29),(R Z6230 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2522,(R Z7450 u80 80),Z2522,Z2522⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5208,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1839 u44 44),Z6524,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2817 120),(R Z7768 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z292,Z4219,Z292,Z292⟩,⟨Z1304,Z5464,Z1304,Z1304⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6779 u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u60 Z3067 60)⟩,⟨⟨Z555,(R (R Z4752 u8 8) u72 72),Z555,Z555⟩,⟨(R u60 Z1431 60),Z6008,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2331 45),Z7087,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3464⟩,⟨⟨Z920,(R (R Z4840 u8 8) u72 72),Z920,Z920⟩,⟨(R u29 Z1564 29),(R Z6300 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R Z7481 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4006 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1124 88),Z5253,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1861 108),Z6572,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7805,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4288 u106 106),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1347,(R Z5601 u106 106),Z1347,Z1347⟩,⟨Z2145,Z6809,Z2145,Z2145⟩,Z3206⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4772 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),Z6068,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),Z7259,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3530⟩,⟨⟨Z970,(R (R (R Z4869 u8 8) u72 72) u106 106),Z970,Z970⟩,⟨(R Z1629 u64 64),(R Z6341 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2603 113),Z7540,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,Z5088,Z1005,Z1005⟩,⟨Z1736,Z6396,Z1736,Z1736⟩,⟨(R u49 Z2682 49),Z7689,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4031 u8 8) u72 72),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1172 u24 24),Z5353,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z6658,Z1943,Z1943⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z486 76),(R Z4528 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1380,(R Z5736 u106 106),Z1380,Z1380⟩,⟨Z2235,(R Z6862 u64 64),Z2235,Z2235⟩,Z3326⟩,⟨⟨Z729,(R (R Z4800 u8 8) u72 72),Z729,Z729⟩,⟨(R u93 Z1498 93),Z6156,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R Z7412 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R Z5141 u106 106),Z1030,Z1030⟩,⟨(R Z1817 u103 103),Z6494,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2771 120),(R Z7740 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z247,Z4168,Z247,Z247⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5419,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1973,(R Z6700 u64 64),Z1973,Z1973⟩,(R u63 Z3018 63)⟩,⟨⟨(R Z537 u12 12),(R Z4650 u106 106),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1411,Z5974,Z1411,Z1411⟩,⟨(R u109 Z2318 109),(R Z6991 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4821 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z6256,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R Z7455 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3991 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z5223,Z1095,Z1095⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,⟨(R u120 Z2868 120),Z7774,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4231,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,(R Z5525 u106 106),Z1322,Z1322⟩,⟨(R u39 Z2032 39),(R Z6784 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z593 76),(R (R Z4756 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1442 76),Z6016,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2335 45),(R Z7151 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3489⟩,⟨⟨Z931,(R (R Z4847 u8 8) u72 72),Z931,Z931⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6312 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2575,(R (R Z7487 u64 64) u80 80),Z2575,Z2575⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4010 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1132 88),Z5263,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,Z6584,Z1871,Z1871⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7811 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4387,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1351,Z5612,Z1351,Z1351⟩,⟨(R Z2158 u44 44),Z6830,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z6084,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z7291 u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3536⟩,⟨⟨Z980,(R (R (R Z4883 u8 8) u72 72) u106 106),Z980,Z980⟩,⟨(R u88 Z1637 88),(R (R Z6346 u64 64) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2613 113),Z7544,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,Z5097,Z1017,Z1017⟩,⟨(R Z1760 u106 106),Z6408,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2719 113),Z7706,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4044 u8 8) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1179 88),(R Z5366 u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1949,(R Z6672 u64 64),Z1949,Z1949⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u76 Z497 76),Z4553,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1385,(R Z5768 u106 106),Z1385,Z1385⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6876,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3335⟩,⟨⟨(R Z771 u80 80),(R (R Z4804 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z6192,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R Z7434 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1034 88),(R Z5158 u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1822,Z6502,Z1822,Z1822⟩,⟨Z2778,Z7746,Z2778,Z2778⟩⟩,⟨⟨(R Z269 u8 8),Z4200,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1260 29),Z5438,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1978 39),(R Z6705 u64 64),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u76 Z543 76),(R Z4656 u106 106),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1415,Z5986,Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z7029,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3424⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4828 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z6274,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3995 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5229,Z1114,Z1114⟩,⟨(R u108 Z1852 108),Z6552,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2874 120),(R Z7786 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4247,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1329,Z5537,Z1329,Z1329⟩,⟨(R u120 Z2070 120),(R Z6791 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1450,(R Z6028 u64 64),Z1450,Z1450⟩,⟨(R u45 Z2339 45),(R Z7196 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨Z936,(R (R Z4853 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1582 93),(R Z6320 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z7495,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1137 88),(R Z5296 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),(R Z6598 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2901 49),(R Z7817 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4446,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z684,(R (R Z4784 u8 8) u72 72),Z684,Z684⟩,⟨(R u93 Z1486 93),Z6114,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2467 108),Z7312,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3560⟩,⟨⟨Z985,(R (R Z4892 u8 8) u72 72),Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6358,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7565 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1022 88),(R Z5108 u106 106),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨Z2743,Z7728,Z2743,Z2743⟩⟩,⟨⟨Z194,Z4136,Z194,Z194⟩,⟨Z1200,(R Z5375 u106 106),Z1200,Z1200⟩,⟨Z1961,Z6678,Z1961,Z1961⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨Z1395,Z5942,Z1395,Z1395⟩,⟨(R u45 Z2308 45),(R Z6938 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3352⟩,⟨⟨Z776,(R (R Z4811 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1506 29),Z6214,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3980 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1051 29),Z5197,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1830,Z6514,Z1830,Z1830⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7758 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z282,Z4208,Z282,Z282⟩,⟨(R u93 Z1286 93),Z5452,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1989 39),(R Z6712 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u76 Z547 76),Z4687,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u60 Z1422 60),Z5996,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),(R Z7074 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨Z897,(R (R Z4833 u8 8) u72 72),Z897,Z897⟩,⟨(R u29 Z1554 29),Z6288,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4000 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),Z5242,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1857,Z6564,Z1857,Z1857⟩,⟨(R u120 Z2878 120),(R Z7795 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4274,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1342,(R Z5591 u106 106),Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z6798,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4768 u8 8) u72 72),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1461 u124 124),(R Z6044 u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2363 109),Z7249,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩,⟨⟨Z959,(R (R (R Z4861 u8 8) u72 72) u106 106),Z959,Z959⟩,⟨(R Z1604 u127 127),(R Z6332 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2589 49),Z7519,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z5322,Z1148,Z1148⟩,⟨Z1924,Z6610,Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R Z7841 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4476,Z455,Z455⟩,⟨Z1359,Z5658,Z1359,Z1359⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6847 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3306⟩,⟨⟨Z695,(R (R Z4788 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1490 93),Z6132,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2475,Z7390,Z2475,Z2475⟩,Z3568⟩,⟨⟨Z991,Z5059,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6370,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2648 60),(R Z7587 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,Z5076,Z999,Z999⟩,⟨Z1723,Z6384,Z1723,Z1723⟩,⟨(R u120 Z2667 120),Z7630,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4028 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1169 u24 24),Z5343,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,(R Z6628 u64 64),Z1936,Z1936⟩,⟨(R u60 Z2949 60),(R Z7851 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z478,Z4508,Z478,Z478⟩,⟨Z1370,Z5712,Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z6857,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3319⟩,⟨⟨(R Z721 u80 80),(R (R Z4794 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),Z6150,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z7405 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),(R Z5131 u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1813 u103 103),Z6440,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2762 120),Z7735,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4155,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1238 88),Z5385,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1969,(R Z6688 u64 64),Z1969,Z1969⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R Z534 u12 12),(R Z4596 u106 106),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1408,Z5968,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6960,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R (R Z4817 u8 8) u72 72),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u93 Z1527 93),(R Z6232 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R Z7451 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3988 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z5211,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6528,Z1845,Z1845⟩,⟨(R u120 Z2820 120),Z7770,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z293,(R Z4227 u106 106),Z293,Z293⟩,⟨Z1307,Z5468,Z1307,Z1307⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6780 u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z557,(R (R Z4753 u8 8) u72 72),Z557,Z557⟩,⟨(R Z1434 u12 12),Z6010,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2332 45),Z7125,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3465⟩,⟨⟨Z923,(R (R (R Z4842 u8 8) u72 72) u106 106),Z923,Z923⟩,⟨(R u29 Z1565 29),(R Z6306 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R Z7484 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4007 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1125 88),Z5256,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1862 108),Z6578,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2883 120),Z7806,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4308,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,Z5603,Z1348,Z1348⟩,⟨Z2146,Z6812,Z2146,Z2146⟩,Z3207⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4773 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),Z6072,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z7266,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3531⟩,⟨⟨Z971,(R (R Z4870 u8 8) u72 72),Z971,Z971⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6342 u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2604 113),Z7541,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z5091,Z1009,Z1009⟩,⟨Z1737,(R Z6398 u64 64),Z1737,Z1737⟩,⟨(R u49 Z2694 49),Z7691,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4032 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1173 u24 24),Z5354,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z6660,Z1945,Z1945⟩,Z2965⟩,⟨⟨(R u76 Z488 76),Z4536,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1382,Z5745,Z1382,Z1382⟩,⟨Z2241,Z6871,Z2241,Z2241⟩,Z3327⟩,⟨⟨(R Z747 u47 47),(R (R Z4801 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u93 Z1499 93),Z6160,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R Z7417 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1031,Z5142,Z1031,Z1031⟩,⟨Z1818,Z6496,Z1818,Z1818⟩,⟨(R u120 Z2774 120),Z7742,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z255,Z4172,Z255,Z255⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5432,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1974,Z6701,Z1974,Z1974⟩,Z3041⟩,⟨⟨(R u76 Z539 76),(R Z4651 u106 106),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1412,Z5976,Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z6999,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4824 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z6260,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R Z7457 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3992 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z5224,Z1102,Z1102⟩,⟨(R u108 Z1849 108),Z6540,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7775 u64 64),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4232,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1323,Z5526,Z1323,Z1323⟩,⟨(R u39 Z2035 39),(R Z6785 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4757 u8 8) u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1444,Z6020,Z1444,Z1444⟩,⟨(R u45 Z2336 45),Z7159,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3491⟩,⟨⟨Z932,(R (R Z4849 u8 8) u72 72),Z932,Z932⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6314 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2576 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4011 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),Z5272,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6588,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2887 120),(R Z7814 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z406,(R Z4395 u106 106),Z406,Z406⟩,⟨Z1352,Z5615,Z1352,Z1352⟩,⟨(R Z2159 u44 44),Z6833,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4778 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6092,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z7301 u80 80),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3538⟩,⟨⟨Z982,(R (R (R Z4884 u8 8) u72 72) u106 106),Z982,Z982⟩,⟨(R u88 Z1643 88),(R (R Z6348 u64 64) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2614 113),(R Z7545 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z5100,Z1018,Z1018⟩,⟨Z1761,Z6412,Z1761,Z1761⟩,⟨(R u113 Z2720 113),Z7710,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z183,Z4123,Z183,Z183⟩,⟨(R u88 Z1180 88),Z5368,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1951,Z6674,Z1951,Z1951⟩,(R Z2994 u124 124)⟩,⟨⟨(R u76 Z499 76),Z4556,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1388,(R Z5800 u106 106),Z1388,Z1388⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),(R Z6882 u64 64),(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,Z3337⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z6200,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),(R Z7435 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1035,(R Z5176 u106 106),Z1035,Z1035⟩,⟨Z1824,Z6504,Z1824,Z1824⟩,⟨Z2780,(R Z7747 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z270 u8 8),Z4202,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1261 29),Z5441,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1983 39),(R Z6706 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u76 Z544 76),(R Z4667 u106 106),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u60 Z1417 60),Z5988,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),(R Z7036 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3427⟩,⟨⟨Z883,(R (R Z4829 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1535 93),Z6280,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),(R Z7462 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3996 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),Z5233,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1853 108),Z6556,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7789,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z317,Z4248,Z317,Z317⟩,⟨Z1330,Z5540,Z1330,Z1330⟩,⟨(R u120 Z2073 120),(R (R Z6792 u64 64) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u76 Z605 76),(R (R Z4762 u8 8) u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1451 76),Z6032,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2357 109),(R Z7200 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3500⟩,⟨⟨Z941,(R (R Z4854 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1590 93),(R Z6326 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R Z7500 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4015 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5315,Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R Z6600 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2902 49),Z7835,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4448,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,Z5653,Z1356,Z1356⟩,⟨Z2205,Z6840,Z2205,Z2205⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z685,(R (R Z4785 u8 8) u72 72),Z685,Z685⟩,⟨(R u93 Z1487 93),Z6120,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2469,Z7323,Z2469,Z2469⟩,Z3561⟩,⟨⟨Z986,(R (R Z4896 u8 8) u72 72),Z986,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6360,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,(R Z7566 u64 64),Z2626,Z2626⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5109,Z1023,Z1023⟩,⟨(R u39 Z1770 39),Z6428,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2752,Z7730,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z195 1),Z4144,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5376,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1962,Z6680,Z1962,Z1962⟩,Z2999⟩,⟨⟨Z524,Z4583,Z524,Z524⟩,⟨Z1396,Z5956,Z1396,Z1396⟩,⟨(R u45 Z2310 45),(R Z6940 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3353⟩,⟨⟨Z780,(R (R Z4813 u8 8) u72 72),Z780,Z780⟩,⟨(R u29 Z1507 29),Z6216,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R Z7444 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3982 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z5198,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6516,Z1831,Z1831⟩,⟨(R u63 Z2802 63),Z7761,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z283,Z4212,Z283,Z283⟩,⟨(R u93 Z1287 93),(R Z5457 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1993 39),Z6744,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u76 Z548 76),Z4688,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1424,Z5998,Z1424,Z1424⟩,⟨(R u109 Z2328 109),(R Z7078 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3456⟩,⟨⟨Z898,(R (R Z4836 u8 8) u72 72),Z898,Z898⟩,⟨(R u29 Z1555 29),(R Z6292 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R Z7474 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4001 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1120,Z5245,Z1120,Z1120⟩,⟨(R u108 Z1858 108),(R Z6566 u64 64),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7796 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z340,Z4275,Z340,Z340⟩,⟨Z1343,Z5593,Z1343,Z1343⟩,⟨Z2107,Z6800,Z2107,Z2107⟩,Z3195⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4769 u8 8) u72 72),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1468 29),Z6050,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),Z7251,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3512⟩,⟨⟨Z960,(R (R Z4862 u8 8) u72 72),Z960,Z960⟩,⟨Z1606,(R Z6336 u80 80),Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R Z7521 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,Z5325,Z1160,Z1160⟩,⟨Z1925,Z6612,Z1925,Z1925⟩,⟨(R u113 Z2928 113),(R Z7842 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R Z4487 u106 106),Z459,Z459⟩,⟨Z1360,Z5661,Z1360,Z1360⟩,⟨(R (R Z2212 u44 44) u47 47),Z6848,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u120 Z3310 120)⟩,⟨⟨Z696,(R (R Z4789 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1491 93),Z6136,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2478 108),Z7395,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3569⟩,⟨⟨Z992,Z5064,Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6372,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2651 u56 56),(R Z7611 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,Z5077,Z1003,Z1003⟩,⟨Z1730,Z6386,Z1730,Z1730⟩,⟨(R u120 Z2673 120),(R Z7631 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4029 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1170 u24 24),(R Z5345 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z6654,Z1937,Z1937⟩,⟨(R u60 Z2958 60),(R Z7852 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4516,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1376,(R Z5718 u106 106),Z1376,Z1376⟩,⟨(R u108 Z2225 108),Z6858,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3320⟩,⟨⟨Z722,(R (R Z4797 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1496 93),Z6152,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R Z7409 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),Z5136,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1814 u103 103),Z6444,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2768,Z7738,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),(R Z4164 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5388,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1971,Z6692,Z1971,Z1971⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z535 u12 12),Z4599,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1409,(R Z5970 u80 80),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z6963,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R Z6236 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3989 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z5217,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u108 Z1846 108),(R Z6532 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7771,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4228 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1309,(R Z5474 u106 106),Z1309,Z1309⟩,⟨Z2030,(R Z6782 u80 80),Z2030,Z2030⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨Z558,(R (R Z4754 u8 8) u72 72),Z558,Z558⟩,⟨Z1440,Z6012,Z1440,Z1440⟩,⟨(R u45 Z2333 45),Z7133,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3470⟩,⟨⟨Z926,(R (R Z4843 u8 8) u72 72),Z926,Z926⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6308 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2557 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4008 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,Z5259,Z1127,Z1127⟩,⟨(R u108 Z1864 108),Z6580,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z7807 u64 64),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4332,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1349,Z5606,Z1349,Z1349⟩,⟨Z2156,(R Z6817 u64 64),Z2156,Z2156⟩,Z3208⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4774 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z6080,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,Z7270,Z2435,Z2435⟩,Z3533⟩,⟨⟨Z972,(R (R Z4871 u8 8) u72 72),Z972,Z972⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6344 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7542,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u24 24),Z5093,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1750,(R Z6400 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2713 113),Z7697,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4042 u8 8) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1175 88),Z5357,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,Z6664,Z1946,Z1946⟩,Z2979⟩,⟨⟨Z491,Z4547,Z491,Z491⟩,⟨Z1383,(R Z5754 u106 106),Z1383,Z1383⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6872,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3331⟩,⟨⟨(R Z748 u47 47),(R (R Z4802 u8 8) u72 72),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1500,Z6164,Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R Z7421 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),Z5146,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1819,Z6498,Z1819,Z1819⟩,⟨(R u120 Z2775 120),Z7743,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z256,Z4183,Z256,Z256⟩,⟨Z1254,Z5434,Z1254,Z1254⟩,⟨Z1975,Z6702,Z1975,Z1975⟩,Z3045⟩,⟨⟨(R u76 Z541 76),(R Z4652 u106 106),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z7010,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4826 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z6270,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R Z7458 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3993 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5226,Z1105,Z1105⟩,⟨Z1850,Z6548,Z1850,Z1850⟩,⟨(R u120 Z2871 120),Z7784,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4236,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,(R Z5535 u106 106),Z1327,Z1327⟩,⟨Z2041,(R Z6787 u80 80),Z2041,Z2041⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z599 76),(R (R Z4758 u8 8) u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1445 76),Z6024,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2337 45),Z7165,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3493⟩,⟨⟨Z933,(R (R Z4850 u8 8) u72 72),Z933,Z933⟩,⟨(R u93 Z1580 93),(R Z6316 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),Z7490,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4012 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),(R Z5278 u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1879 45),Z6592,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2893,Z7815,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),Z4432,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,(R Z5618 u106 106),Z1353,Z1353⟩,⟨(R Z2160 u44 44),Z6836,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z671,(R (R Z4779 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1484 93),(R Z6100 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z7305 u80 80),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3540⟩,⟨⟨Z983,(R (R (R Z4887 u8 8) u72 72) u106 106),Z983,Z983⟩,⟨(R u88 Z1650 88),Z6350,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2615 113),(R Z7556 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1020 88),Z5103,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1762 u106 106),Z6416,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2731,(R Z7722 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z187 76),Z4124,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u88 Z1181 88),Z5371,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1954,Z6676,Z1954,Z1954⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z502,(R Z4564 u106 106),Z502,Z502⟩,⟨Z1391,(R Z5845 u106 106),Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R Z6883 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3339⟩,⟨⟨(R Z773 u80 80),(R (R Z4807 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1504 29),Z6204,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),(R Z7438 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3978 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1039,Z5194,Z1039,Z1039⟩,⟨Z1825,Z6510,Z1825,Z1825⟩,⟨Z2785,Z7756,Z2785,Z2785⟩⟩,⟨⟨(R Z273 u8 8),Z4204,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1278,Z5443,Z1278,Z1278⟩,⟨(R u39 Z1984 39),(R Z6708 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u76 Z545 76),(R Z4668 u106 106),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1418,Z5992,Z1418,Z1418⟩,⟨(R u109 Z2324 109),(R Z7053 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3451⟩,⟨⟨Z894,(R (R (R Z4831 u8 8) u72 72) u106 106),Z894,Z894⟩,⟨(R u93 Z1536 93),Z6284,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2549 113),(R Z7464 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩⟩,⟨⟨⟨Z87,(R (R Z3998 u8 8) u72 72),Z87,Z87⟩,⟨(R Z1117 u24 24),Z5235,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z6560,Z1854,Z1854⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7792,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u39 Z318 39),Z4256,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1333,Z5546,Z1333,Z1333⟩,⟨(R (R Z2078 u72 72) u103 103),Z6793,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4763 u8 8) u72 72),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u76 Z1453 76),Z6036,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2358 109),Z7207,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3503⟩,⟨⟨Z957,(R (R Z4857 u8 8) u72 72),Z957,Z957⟩,⟨(R u93 Z1591 93),(R Z6328 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),Z7514,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4016 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5316,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z6606,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2908 49),(R Z7836 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4451,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5654,Z1357,Z1357⟩,⟨Z2209,Z6842,Z2209,Z2209⟩,(R u120 Z3304 120)⟩,⟨⟨Z686,(R (R Z4786 u8 8) u72 72),Z686,Z686⟩,⟨(R u93 Z1488 93),Z6126,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2472 108),Z7356,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3564⟩,⟨⟨Z988,Z5057,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6366,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z7582,Z2628,Z2628⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,Z5113,Z1024,Z1024⟩,⟨Z1789,Z6430,Z1789,Z1789⟩,⟨Z2754,(R Z7731 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1232 88),Z5377,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1963,Z6681,Z1963,Z1963⟩,(R u60 Z3002 60)⟩,⟨⟨Z528,Z4584,Z528,Z528⟩,⟨Z1401,Z5958,Z1401,Z1401⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6944 u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3355⟩,⟨⟨Z781,(R (R Z4814 u8 8) u72 72),Z781,Z781⟩,⟨(R u29 Z1508 29),Z6220,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R Z7445 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3983 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z5199,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6518,Z1834,Z1834⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7766,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),Z6766,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z3056 60)⟩,⟨⟨Z550,Z4703,Z550,Z550⟩,⟨(R u60 Z1426 60),Z6000,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,(R Z7080 u80 80),Z2329,Z2329⟩,Z3458⟩,⟨⟨Z906,(R (R Z4838 u8 8) u72 72),Z906,Z906⟩,⟨(R u29 Z1556 29),(R Z6294 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R Z7477 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4002 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1121 u24 24),Z5247,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1859 108),(R Z6568 u64 64),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2880 120),Z7803,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z343,Z4276,Z343,Z343⟩,⟨Z1344,Z5596,Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R Z6805 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3197⟩,⟨⟨Z618,(R (R Z4770 u8 8) u72 72),Z618,Z618⟩,⟨(R u29 Z1469 29),Z6052,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2365 109),Z7255,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3527⟩,⟨⟨Z962,(R (R Z4863 u8 8) u72 72),Z962,Z962⟩,⟨(R Z1627 u24 24),(R Z6338 u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2591 49),Z7523,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4025 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z5330,Z1161,Z1161⟩,⟨Z1927,Z6616,Z1927,Z1927⟩,⟨(R u113 Z2933 113),Z7844,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z466,(R Z4488 u106 106),Z466,Z466⟩,⟨Z1362,Z5663,Z1362,Z1362⟩,⟨(R u108 Z2217 108),Z6850,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z718 u80 80),(R (R Z4790 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z6140,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2485 u80 80),(R Z7396 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3570⟩,⟨⟨Z993,(R Z5066 u106 106),Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6378,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2660 120),(R Z7622 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28729 ok28729)
