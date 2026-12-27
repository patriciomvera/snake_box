import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s39567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 8707502788712033533960) (lf 57349)) (node (lf 7969822186296669536392) (lf 95668451278894) (lf 8781713119864653971494) (lf 7969822186296669536392)) (node (lf 532541) (lf 7527046286976412385308) (lf 532541) (lf 532541)) (node (lf 123160135041180) (lf 698136016694919176) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 1122313) (lf 3309935) (lf 90169349013516) (lf 1122313)) (node (lf 10847144907794593103878) (lf 123152819290147) (lf 9076897090125446414440) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 8264925058224903012382) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 891797947900542990) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 711652308504789016) (lf 118757188632596) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 8264925050528321617936) (lf 7449468971) (lf 7449468971)) (node (lf 1958091) (lf 8265060171711282511912) (lf 1958091) (lf 1958091)) (node (lf 7584211049) (lf 16846225512) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321931657349) (lf 900827138461597726) (lf 118760409858116) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 7379472332187444281368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 918829989012013102) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 1130522266879852612) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3342663) (lf 118756383326216) (lf 1597579)) (node (lf 846763051944411276) (lf 900825483422728227) (lf 1153051259327840312) (lf 846763051944411276)) (node (lf 532543) (lf 810733700471226396) (lf 532543) (lf 532543)) (node (lf 1585320401457348696) (lf 1130512367248523272) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3416479) (lf 7305739392490930634764) (lf 110512261111943)) (node (lf 31338833174537) (lf 5829873768000938803216) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123534404) (lf 900806792530427934) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577847527) (lf 738675560972320788) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 918817891968114712) (lf 90170020102166) (lf 87420906365063)) (node (lf 7583686701) (lf 900799095949033488) (lf 7583686701) (lf 7583686701)) (node (lf 1843345) (lf 7084360466799689891884) (lf 1843345) (lf 1843345)) (node (lf 16443654372) (lf 1130511269615927332) (lf 16443654372) (lf 16443654372))) (node (node (lf 10256777031044749778962) (lf 783718705078321192) (lf 134154915053656) (lf 10256777031044749778962)) (node (lf 1107989973884518550) (lf 7527082313574408159256) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510288969) (lf 8265042163909842763828) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 1062958374113345606) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 9002758780282980319240) (lf 10000343173)) (node (lf 319523) (lf 918844288233209928) (lf 8707908145663846449220) (lf 319523)) (node (lf 140750441922748) (lf 7896125283639350624284) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 698139315498287116) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 734172510832263184) (lf 1153052355886694412) (lf 7379454317793767399556)) (node (lf 128105521160359) (lf 7084261372214724771856) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 7084324435803647606824) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 1130537656821645332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973581) (lf 878296495806578716) (lf 1153040261929697302) (lf 1140973581)) (node (lf 7583834129) (lf 6420169582758764707864) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632900) (lf 8265042159511796252716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986683961) (lf 1130511269750145062) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171532423) (lf 810742501865848876) (lf 7305658340891777351716) (lf 118208171532423)) (node (lf 12953526425) (lf 8265060162915189489688) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 918839882737614912) (lf 778315) (lf 778315)) (node (lf 3490077) (lf 140754334449752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 8560262102494514708488) (lf 2617368583)) (node (lf 125905692598437) (lf 1008918473160097827) (lf 1153052359779008582) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 756691606333358110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1071941932861472780) (lf 7852597349) (lf 7852597349))) (node (node (lf 80999653353768227677749252) (lf 918813493921603600) (lf 7305658328797149446158) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 756683909751963664) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 810740297540993064) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 11007123492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 127554489745446) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 711652309645639704) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 8264952088618760306734) (lf 135804250415315) (lf 135804250415315)) (node (lf 210014640652350) (lf 1130511270958104632) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10330573028832560988180) (lf 1008900880973979692) (lf 8707908128071660404772) (lf 10330573028832560988180)) (node (lf 2056381) (lf 7895918118056491204636) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 109958679658568) (lf 1663131) (lf 1663131)) (node (lf 3260711) (lf 1130537662861443182) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 81372987424776) (lf 77978150488493595035746308)) (node (lf 253979) (lf 864790088998453300) (lf 1153029269094957112) (lf 253979)) (node (lf 4094009373) (lf 774704905331245084) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1130485978969063432) (lf 6510338079) (lf 6510338079))) (node (node (lf 40134926082057) (lf 3457393) (lf 108861046964236) (lf 40134926082057)) (node (lf 15503532199) (lf 5829855753602429288464) (lf 1153055660864077932) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 7527082316872943042590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1044920335231418382) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 774708756306296856) (lf 135249863294996) (lf 7527046286980775231620)) (node (lf 7449468943) (lf 7527082309176361648144) (lf 7449468943) (lf 7449468943)) (node (lf 1958111) (lf 92366493614120) (lf 1958111) (lf 1958111)) (node (lf 7986913395) (lf 16846274670) (lf 7986913395) (lf 7986913395))) (node (node (lf 6641530511650192507012) (lf 86867056287774) (lf 134153572876356) (lf 6641530511650192507012)) (node (lf 12819308711) (lf 8264916047727113371672) (lf 12819308711) (lf 12819308711)) (node (lf 48934106603545) (lf 8265105211006091182126) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 1130533261996294212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3375437) (lf 134149546344456) (lf 1089541)) (node (lf 8117414155484147122316) (lf 105564055699520) (lf 1153056756886061112) (lf 8117414155484147122316)) (node (lf 1581247) (lf 7379562406379015110684) (lf 1581247) (lf 1581247)) (node (lf 193520556802136) (lf 1130531058946473992) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 92919001325701) (lf 3539325) (lf 9002839847275296391180) (lf 92919001325701)) (node (lf 7046766629) (lf 6641530507245635469328) (lf 7046766629) (lf 7046766629)) (node (lf 119310502125765) (lf 918821191039942686) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 882790749048438804) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671497359) (lf 107212584943640) (lf 118757322850326) (lf 10671497359)) (node (lf 4362461201) (lf 918813494458548240) (lf 4362461201) (lf 4362461201)) (node (lf 15101141137) (lf 7896017206044386557996) (lf 15101141137) (lf 15101141137)) (node (lf 16443539636) (lf 1130522264732368932) (lf 16443539636) (lf 16443539636))) (node (node (lf 10268893331) (lf 864783498371137576) (lf 134155988795496) (lf 10268893331)) (node (lf 4362543157) (lf 810731503327019032) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 8265060178308352278580) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195157) (lf 1098987171132375110) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 7969876220142187741192) (lf 11074117765)) (node (lf 1368227) (lf 963880284506996808) (lf 1153052359644790852) (lf 1368227)) (node (lf 565315) (lf 85769423847452) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 16845471756) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 878288798419763216) (lf 101164599672846) (lf 11476770955)) (node (lf 128104447385737) (lf 7895918111459421437968) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270217) (lf 7895981175048344272936) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 738675561106538518) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 810737553593761820) (lf 107763145932836) (lf 79724190736521)) (node (lf 11289920812058490978322) (lf 7526974227183351070744) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726246480931749908) (lf 8265060173910305767468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7047159865) (lf 1130522264866586662) (lf 7047159865) (lf 7047159865))) (node (node (lf 1253401) (lf 900814494413422636) (lf 8560118002699601379364) (lf 1253401)) (node (lf 101716973658265) (lf 83570400591896) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810643) (lf 963875879145603136) (lf 1810643) (lf 1810643)) (node (lf 3440927) (lf 1130534363923857512) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1153040260990173192) (lf 4765048839)) (node (lf 125906229502117) (lf 112161125695564) (lf 8707908156658962727000) (lf 125906229502117)) (node (lf 918844288368394372) (lf 7379472335485979164702) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 1130538755796418572) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 107212048072720) (lf 7969885230639977381902) (lf 95118293049483)) (node (lf 130303739125925) (lf 7379472327789397770256) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 7379562412976084877352) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1067481769849749676) (lf 12349300792) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 85769423708188) (lf 135251071254566) (lf 46731190509587)) (node (lf 101716973740181) (lf 6420223625954293252120) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 864786791604420654) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105536) (lf 1044936279022436408) (lf 2105536) (lf 2105536))) (node (node (lf 101715094462613) (lf 810743601377476654) (lf 7969822193439333613606) (lf 101715094462613)) (node (lf 2056383) (lf 6420223628153316507676) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 963882476215369804) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 140754334629998) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 8707529810309797806088) (lf 1335429)) (node (lf 1269899) (lf 98961684193332) (lf 9002983986652628320312) (lf 1269899)) (node (lf 12953559213) (lf 7527055294175667142684) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130493675550572552) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 134149814779916) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 6641512492847125954576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 810734801861902366) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1130534357884059662) (lf 7449927751) (lf 7449927751))) (node (node (lf 25839664226315) (lf 878297595049787416) (lf 9002839851673342902292) (lf 25839664226315)) (node (lf 1071961176664260774) (lf 810727105280507920) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 6641611587432091074604) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 16846340214) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 1008895937332641822) (lf 127556637229126) (lf 810733704834072708)) (node (lf 16577355943) (lf 7379481339386699038744) (lf 16577355943) (lf 16577355943)) (node (lf 48934106505241) (lf 7527136372163099492404) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 1130537660042870852) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 7305649318299359805448) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 963877535526600768) (lf 8781541999571487998020) (lf 10551960982613777399822)) (node (lf 1564831) (lf 8265006121918684200988) (lf 1564831) (lf 1564831)) (node (lf 17248821469) (lf 1130534357481406472) (lf 17248821469) (lf 17248821469))) (node (node (lf 110511187435657) (lf 3441023) (lf 7969885229540465754124) (lf 110511187435657)) (node (lf 3825541129) (lf 702640712344371216) (lf 3825541129) (lf 3825541129)) (node (lf 15638012103) (lf 963857187447930910) (lf 15638012103) (lf 15638012103)) (node (lf 7584161833) (lf 1130522263658627092) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745222795) (lf 89620399128600) (lf 135249997512726) (lf 11745222795)) (node (lf 3020234769) (lf 1008885487811330064) (lf 3020234769) (lf 3020234769)) (node (lf 16309215443) (lf 7527136367765052981292) (lf 16309215443) (lf 16309215443)) (node (lf 7986798679) (lf 1130533259848810532) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171548823) (lf 918841537642201128) (lf 135255768875116) (lf 118208171548823)) (node (lf 35737953443865) (lf 7896071238244798824472) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866687688) (lf 8265105214304626065460) (lf 123159866687688) (lf 123159866687688)) (node (lf 3277079) (lf 140754334302278) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 9002893888271801679880) (lf 13221798021)) (node (lf 29140078370853) (lf 109958679560227) (lf 8781623065464292442182) (lf 29140078370853)) (node (lf 1614019) (lf 6346436652957855711262) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 828747552983023628) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 878296495001272336) (lf 127552879132686) (lf 1155085)) (node (lf 1044928033423917192) (lf 6420223621556246741008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 7084333443002902364200) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 891797948437413910) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724123619464) (lf 900827138327379996) (lf 129753378816036) (lf 79724123619464)) (node (lf 1466515) (lf 702645112269930520) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 8265105209906579554348) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056435) (lf 1071947981182058534) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301641) (lf 918828892922937388) (lf 7969885242734605287460) (lf 31337759301641)) (node (lf 499739) (lf 6198817663272125448220) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 963875880890449984) (lf 1827027) (lf 1827027)) (node (lf 3178789) (lf 1130538761970434152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 9003074032256896827400) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 117653516222531) (lf 9003074076237361938520) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8264916051025648255006) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 16845488142) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 1153040261392826382) (lf 95117487743109)) (node (lf 846771849111306380) (lf 8264916043329066860560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832738501) (lf 8265006128515753967656) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 16845930564) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 774708756708950046) (lf 118759604551736) (lf 29139004465157)) (node (lf 134702591025317) (lf 7527028270378879615000) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 7527172397661583638574) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248813248) (lf 1098979474550980664) (lf 17248813248) (lf 17248813248))) (node (node (lf 119309428007063) (lf 918841538044854318) (lf 7969876236634862157862) (lf 119309428007063)) (node (lf 1400987) (lf 7527028272577902870556) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 963882477960216652) (lf 761941) (lf 761941)) (node (lf 3391797) (lf 76974940848136) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 91268592222216) (lf 1335431)) (node (lf 10478164998020038606860) (lf 1008905279020490804) (lf 9003056044246666379320) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 783712104586002460) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1130504670667014152) (lf 14967038111) (lf 14967038111))) (node (node (lf 92918464454791) (lf 3187075) (lf 7969732107153134878732) (lf 92918464454791)) (node (lf 57727112241189) (lf 684626313834856464) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 7896071241543333707806) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 698140415546802196) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 864774695835664408) (lf 9002983966861419020308) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 7896071233846752313360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843405) (lf 783720898799976492) (lf 1843405) (lf 1843405)) (node (lf 958549) (lf 747687708499165220) (lf 958549) (lf 958549))) (node (node (lf 17044108140551) (lf 86868935335966) (lf 17181491270) (lf 17044108140551)) (node (lf 1107989974287270054) (lf 8264925054926368129048) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287332377) (lf 864790092018352180) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 972886381565771846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 1153011673687425032) (lf 2483200005)) (node (lf 999903581552459926) (lf 105564055928896) (lf 8707836088069808390212) (lf 999903581552459926)) (node (lf 141300197728441) (lf 7896107269240841109532) (lf 141300197728441) (lf 141300197728441)) (node (lf 876645) (lf 1130538755527983112) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 123158389325859) (lf 8707836057283482812428) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 6198817656675055681552) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 963857189192777758) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1130533258775068692) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745353871) (lf 878288799225069596) (lf 9076536757075279380502) (lf 11745353871)) (node (lf 7583670289) (lf 1008885488885170192) (lf 7583670289) (lf 7583670289)) (node (lf 64327403610181) (lf 864785693971841068) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913369) (lf 1107975678689460260) (lf 7986913369) (lf 7986913369))) (node (node (lf 10671546515) (lf 92369916395560) (lf 135256305746036) (lf 10671546515)) (node (lf 12953526453) (lf 8265042148516679974936) (lf 12953526453) (lf 12953526453)) (node (lf 123159866572952) (lf 900825484228100160) (lf 123159866572952) (lf 123159866572952)) (node (lf 3375389) (lf 1071975468972752984) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 8707754990291166740488) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 112161125466188) (lf 9003056051943247773766) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 7379454321087469649950) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 972862741059141644) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 864780748316999696) (lf 135249460641806) (lf 42334217707533)) (node (lf 11611234443) (lf 7527028265980833103888) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 783718701655769128) (lf 1663115) (lf 1663115)) (node (lf 7584194605) (lf 1071941933532561430) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 85767544659996) (lf 101166210285606) (lf 10134659219)) (node (lf 64325255864371) (lf 6641539518842936737816) (lf 64325255864371) (lf 64325255864371)) (node (lf 103366625961301253300994070) (lf 7379508373079091216430) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 208914994659388) (lf 1130538757541249062) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 48929945329673) (lf 107213927120940) (lf 9076689887159191650340) (lf 48929945329673)) (node (lf 1564861) (lf 7084261378811794538524) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 8265060189303468556360) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 1099008061853302892) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 1153055654153191432) (lf 11208417415)) (node (lf 10846892702916925472774) (lf 7516880963) (lf 1153055659521900632) (lf 10846892702916925472774)) (node (lf 12027736542807803314182) (lf 7379481342685233922078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 828747553117241358) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 734172511369134104) (lf 91269397528596) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 7379481334988652527632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480269) (lf 7896107275837910876200) (lf 15906480269) (lf 15906480269)) (node (lf 16040911023) (lf 14496235547) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 864780749256523806) (lf 134152767569976) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 756688307798474776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 900815590502498350) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 140754334187576) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007049) (lf 1008901984982138926) (lf 8781541983078813581350) (lf 119309428007049)) (node (lf 1548349) (lf 756690506821730332) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 123152819290196) (lf 761885) (lf 761885)) (node (lf 3391803) (lf 6051171642093026263048) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 8781289765007005958152) (lf 90117)) (node (lf 972878684850667656) (lf 95665028358190) (lf 1153051258119880742) (lf 972878684850667656)) (node (lf 4094074925) (lf 774704903452196892) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1130481580922486792) (lf 1826911) (lf 1826911))) (node (node (lf 22541666230281) (lf 3342703) (lf 91268860657676) (lf 22541666230281)) (node (lf 11745435815) (lf 123156241973344) (lf 1153055660595642472) (lf 11745435815)) (node (lf 15503909063) (lf 783713204097630238) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 1130512367651176462) (lf 16443547813) (lf 16443547813))) (node (node (lf 7526974222789667537028) (lf 878288798956634136) (lf 127553281785876) (lf 7526974222789667537028)) (node (lf 3154436111) (lf 783705507516235792) (lf 3154436111) (lf 3154436111)) (node (lf 1663119) (lf 918826690477129768) (lf 1663119) (lf 1663119)) (node (lf 7584194665) (lf 15838961772) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339658901) (lf 918821190502998046) (lf 127556503011396) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 7527046284777389129752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 963865983540953134) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 1044942876092203076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3408201) (lf 127552476479496) (lf 1335443)) (node (lf 990878240020267148) (lf 900825489529700416) (lf 1153052358839484472) (lf 990878240020267148)) (node (lf 4228243487) (lf 7896017197248293535772) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 972862740790706184) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432581) (lf 3441021) (lf 7969822179145682452492) (lf 84122371432581)) (node (lf 57727112241161) (lf 6198808649475800924176) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101460469257547055112) (lf 7896107270340352737310) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911047) (lf 747682760227078164) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 918841536568459288) (lf 91269531746326) (lf 96216999387271)) (node (lf 4362461225) (lf 7896107262643771342864) (lf 4362461225) (lf 4362461225)) (node (lf 15101173961) (lf 7379508371979579588652) (lf 15101173961) (lf 15101173961)) (node (lf 134706416615604) (lf 891802896575283236) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10256777027746147745798) (lf 810740295393411107) (lf 135254426697816) (lf 10256777027746147745798)) (node (lf 1515577) (lf 810731501447970840) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 900818889037381684) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 1130533262130511942) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 1153012773199069192) (lf 11074084997)) (node (lf 352291) (lf 109956800512067) (lf 9003056050843736145988) (lf 352291)) (node (lf 140750441922744) (lf 8265060165114212745244) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 1130484879725854732) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 702640711203520528) (lf 81373390077966) (lf 1138699)) (node (lf 128104447402121) (lf 7379409277394614468624) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 7379472340983537303592) (lf 119310502109321) (lf 119310502109321)) (node (lf 1049465172316979368) (lf 1107970730417373204) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973577) (lf 783715955829489692) (lf 9076897045045469675542) (lf 1140973577)) (node (lf 11215908652483279650832) (lf 6641530511643681980440) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 102762089264516544363790356) (lf 900814490990870572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 891803996086911014) (lf 7852597337) (lf 7852597337))) (node (node (lf 14429708439) (lf 810742495423397932) (lf 8560036937906308562980) (lf 14429708439)) (node (lf 12416524441) (lf 918817894384107544) (lf 12416524441) (lf 12416524441)) (node (lf 680011) (lf 7896125303430559924288) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 1062977065811017832) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 8707836055084459556872) (lf 4764852231)) (node (lf 99517145063557) (lf 1008918477656555596) (lf 9076897071433748742214) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 6420241643651337650206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1098963530625744908) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 918841536031588368) (lf 1153012773601722382) (lf 81000834017446539126980612)) (node (lf 7315234853) (lf 6420241635954756255760) (lf 7315234853) (lf 7315234853)) (node (lf 59929625468941) (lf 7896017203845363302440) (lf 59929625468941) (lf 59929625468941)) (node (lf 130307497500845) (lf 16845668388) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 1008892084880957468) (lf 129753513033766) (lf 1220629)) (node (lf 64324987297813) (lf 7895918115857467949080) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 810743597954924590) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640521278) (lf 891813891691561016) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10330573028832560988168) (lf 1008913530458210348) (lf 1153051257985663012) (lf 10330573028832560988168)) (node (lf 1564851) (lf 8264852999531353325596) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 8265105225299742343240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309863) (lf 1108016360619688046) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 6051198663690790535176) (lf 1106053)) (node (lf 1286299) (lf 900827139937992756) (lf 1153030368606601272) (lf 1286299)) (node (lf 499757) (lf 6641611578635998052380) (lf 499757) (lf 499757)) (node (lf 778327) (lf 10402988040) (lf 778327) (lf 778327))) (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 118756651761676) (lf 79790579942186610048679940)) (node (lf 127004935774343) (lf 6198790635077291409424) (lf 1153055660998295662) (lf 127004935774343)) (node (lf 1646665) (lf 810734799982854174) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1130531059349127182) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980976582788) (lf 878296495538143256) (lf 17181081620) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 810727103401459728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 8265105207707556298792) (lf 1958031) (lf 1958031)) (node (lf 7852679219) (lf 16375832692) (lf 7852679219) (lf 7852679219))) (node (node (lf 702645114753925252) (lf 107212987596830) (lf 135253084520516) (lf 702645114753925252)) (node (lf 12416508055) (lf 774702706307989528) (lf 12416508055) (lf 12416508055)) (node (lf 6510288983) (lf 963865985285799982) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 1071964473856475204) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3391821) (lf 135249057988616) (lf 872488965)) (node (lf 1302559) (lf 105558753960000) (lf 7969885260326791331908) (lf 1302559)) (node (lf 12953575599) (lf 7527136358968959959068) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 1062934733338279944) (lf 15101321433) (lf 15101321433))) (node (node (lf 110511187370117) (lf 3359103) (lf 7305793435686459179020) (lf 110511187370117)) (node (lf 31338833158153) (lf 7084252365015470014480) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 7896125284738862252062) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 891797948303196180) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 963877532842246168) (lf 127553416003606) (lf 11745239183)) (node (lf 7583834159) (lf 7896125277042280857616) (lf 7583834159) (lf 7583834159)) (node (lf 123158994157712) (lf 8264952087519248678956) (lf 123158994157712) (lf 123158994157712)) (node (lf 2023543) (lf 1044925283906158628) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 878307491728326696) (lf 135255500439656) (lf 118207768879251)) (node (lf 31339638497305) (lf 7379562404179991855128) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 918833287546896436) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277077) (lf 1130537660177088582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 8560172030501967134728) (lf 13221601413)) (node (lf 1400995) (lf 1008916274136809507) (lf 1153055658179723332) (lf 1400995)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 756694357259911184) (lf 107761669537806) (lf 13624254603)) (node (lf 128105521160329) (lf 8264852992934283558928) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012041) (lf 8264916056523206393896) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 747682760361295894) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956877) (lf 864780749122306076) (lf 108862657576996) (lf 9731956877)) (node (lf 1482931) (lf 702645110390882328) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400518164) (lf 918828889500385324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862825528) (lf 1044926383417786406) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 13745439023113) (lf 900814488306475052) (lf 8707691955289546227748) (lf 13745439023113)) (node (lf 106115288604825) (lf 8265105198911463276568) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 1008911876090396736) (lf 1810635) (lf 1810635)) (node (lf 3473695) (lf 1099005862830047336) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8707908112678497615880) (lf 9597689991)) (node (lf 125906229436549) (lf 112157702848579) (lf 9003056061838852423768) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 7527046288075924013086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 698139315632504846) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 963849490866135056) (lf 8707754993589701623822) (lf 112710479093899)) (node (lf 103915460010125) (lf 7527046280379342618640) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939107644646129676) (lf 7527136365566029725736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833036972) (lf 16845832248) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 29139004497941) (lf 107212853608476) (lf 17181229094) (lf 29139004497941)) (node (lf 99517816152213) (lf 6641584554839210524696) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 7896071250339426730030) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248813248) (lf 1130531062167699512) (lf 17248813248) (lf 17248813248))) (node (node (lf 119307280507029) (lf 878300895061114926) (lf 8560118003799113007142) (lf 119307280507029)) (node (lf 1466539) (lf 6641584557038233780252) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 1008918473160163404) (lf 794717) (lf 794717)) (node (lf 3244337) (lf 1130538762775740532) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 8781316786604770230280) (lf 1597573)) (node (lf 1286173) (lf 963869287243235380) (lf 9076770962947600744504) (lf 1286173)) (node (lf 12953559197) (lf 783712102706954268) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 747682759421771784) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 135249326424076) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 7084234350616960499728) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 7379562407478526738462) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 1098963530759962638) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 810737553325326360) (lf 7969876226739257507860) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 7379562399781945344016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040845455) (lf 7084333445201925619756) (lf 16040845455) (lf 16040845455)) (node (lf 9224480056519836713138) (lf 2097179) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733705035423876) (lf 1008893184392585246) (lf 129755660517446) (lf 810733705035423876)) (node (lf 16577454247) (lf 7527055291976643887128) (lf 16577454247) (lf 16577454247)) (node (lf 5973401625) (lf 864790090139303988) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 1107993270875504708) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 7969732104954111623176) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 1008911880586788928) (lf 9002902928456405270596) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 864776897878818844) (lf 12819226783) (lf 12819226783)) (node (lf 17248821465) (lf 1098963530357309448) (lf 17248821465) (lf 17248821465))) (node (node (lf 110512261177481) (lf 3506559) (lf 8560181039900245147660) (lf 110512261177481)) (node (lf 7046897705) (lf 7895909104260166680592) (lf 7046897705) (lf 7046897705)) (node (lf 13490512009) (lf 1008893184392724510) (lf 13490512009) (lf 13490512009)) (node (lf 62129453998121) (lf 1044920335634071572) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911367) (lf 107212585173016) (lf 17181098006) (lf 96217938911367)) (node (lf 7583670313) (lf 79172354080784) (lf 7583670313) (lf 7583670313)) (node (lf 14430134419) (lf 864785692092792876) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1071946881670430756) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 107213658685480) (lf 17181802604) (lf 10268893319)) (node (lf 4362543145) (lf 8265006119719660945432) (lf 4362543145) (lf 4362543145)) (node (lf 123159866687640) (lf 963869283820683316) (lf 123159866687640) (lf 123159866687640)) (node (lf 3408153) (lf 1044953871208480856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 1153029265873731592) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 109958679560259) (lf 9002983994349209714758) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 6420223629252828135454) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 882790748511567884) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 783715955024183312) (lf 129751902421006) (lf 42333143932939)) (node (lf 1044936279962468488) (lf 6641584550441164013584) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12175328511995280900106) (lf 7379481348182792060968) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224444023324234301610) (lf 1130512368188047382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 918820090991370268) (lf 134151425392676) (lf 1204243)) (node (lf 1990835) (lf 6198817661073102192664) (lf 1990835) (lf 1990835)) (node (lf 65426915254295) (lf 963864885774172204) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056427) (lf 1130534359494672422) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346057) (lf 918841537910636588) (lf 8707755005684329529380) (lf 48929945346057)) (node (lf 516147) (lf 6346391615862070296604) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1008911877164236864) (lf 1827019) (lf 1827019)) (node (lf 3195173) (lf 140754334580840) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 1153051256106614792) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 117660831105108) (lf 1153051261475323992) (lf 8412526037914533249156)) (node (lf 47833655336967) (lf 774706004842872862) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906709733) (lf 738675560569667598) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293082253) (lf 89619862257680) (lf 1153051256509267982) (lf 95118293082253)) (node (lf 1062952877763674276) (lf 774698308261478416) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480325) (lf 864783494948585512) (lf 15906480325) (lf 15906480325)) (node (lf 7584210991) (lf 13288128539) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 878297595452440606) (lf 127555697705016) (lf 46732801187861)) (node (lf 134702591025301) (lf 756688305919426584) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 900815588623450158) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 1130537659237564472) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 963865983540641827) (lf 1153029267886997542) (lf 101715094446217)) (node (lf 2056363) (lf 756690504942682140) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 1008918474234003532) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 8707493781512778776584) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 101164197019656) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 1008913530995081268) (lf 9076843020541638803512) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 7084360458003596869660) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 882790748243132424) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3219847) (lf 9002749775282748817420) (lf 110510650499207)) (node (lf 3825541159) (lf 7895891089861657165840) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 8265006123018195828766) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 9932333076) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 900803493190197272) (lf 9003056024455457079316) (lf 87420906365067)) (node (lf 3154485289) (lf 8265006115321614434320) (lf 3154485289) (lf 3154485289)) (node (lf 1679505) (lf 7895990184446622285868) (lf 1679505) (lf 1679505)) (node (lf 958517) (lf 1130494776941264932) (lf 958517) (lf 958517))) (node (node (lf 47830836387863) (lf 107212987826206) (lf 127557845188696) (lf 47830836387863)) (node (lf 1107989974287270038) (lf 783709905562746904) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973385289) (lf 7527172400960118521908) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 1130522267014070342) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 7231871349203642138632) (lf 4630683653)) (node (lf 999903581552459918) (lf 105560633008192) (lf 8781623064364780814404) (lf 999903581552459918)) (node (lf 106115624304824) (lf 8265042150715703230492) (lf 106115624304824) (lf 106115624304824)) (node (lf 876647) (lf 140747891343368) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 734170311808974864) (lf 9002983962463372509196) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 6346391609265000529936) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270277) (lf 1008893185466564638) (lf 14564270277) (lf 14564270277)) (node (lf 128108474212521) (lf 1071941933398343700) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6420178585566483398790) (lf 756694358065217564) (lf 9002902903167637831702) (lf 6420178585566483398790)) (node (lf 4362412049) (lf 5829873772398985314328) (lf 4362412049) (lf 4362412049)) (node (lf 48933972254741) (lf 7527172396562072010796) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913337) (lf 140754334023716) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532435) (lf 107213658914856) (lf 17181868148) (lf 118208171532435)) (node (lf 12416622761) (lf 900803495874592792) (lf 12416622761) (lf 12416622761)) (node (lf 778333) (lf 7896107289032050409536) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 1130534362850115672) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 8781541966586139164680) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 112155823800387) (lf 1153049061244076102) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7527028273677414498334) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1044920335097200652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888517) (lf 900809545336029200) (lf 17181032462) (lf 24740957888517)) (node (lf 15772000427) (lf 756683907872915472) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 7084360464600666636328) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1098963531296833558) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 107212853379100) (lf 107763280150566) (lf 12013707411)) (node (lf 64324987412501) (lf 7084261376612771282968) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 7527082325669036064814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208914457788476) (lf 140748629696550) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 48932092846101) (lf 963864889196724268) (lf 1153030367264423972) (lf 48932092846101)) (node (lf 1548467) (lf 7379409283991684235292) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 918844282663174216) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 1130537662727225452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3162479) (lf 78074720927756) (lf 13355901063)) (node (lf 10847144907794660253730) (lf 13087146068) (lf 1153056759033544792) (lf 10847144907794660253730)) (node (lf 98531217821732469624815622) (lf 7527055295275178770462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1130504671069667342) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 702645109250031640) (lf 101165002326036) (lf 112710479093893)) (node (lf 1062952877763625100) (lf 7527055287578597376016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 8265042157312772997160) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 14496784472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657363) (lf 864777994370547742) (lf 135252279214136) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 6420241640352802766872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 918829987132964910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 891820488761327684) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 1008901980485607470) (lf 1153030367398641702) (lf 828746454143238280)) (node (lf 4362575925) (lf 6420241642551826022428) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1008923971792142422) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 6124958618387998687240) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 9002650693891923230728) (lf 90119)) (node (lf 972878684850651272) (lf 107214061568046) (lf 1153052357631524902) (lf 972878684850651272)) (node (lf 4094074909) (lf 7895981168451274506268) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 698139315229851656) (lf 6510338135) (lf 6510338135))) (node (node (lf 40133852274697) (lf 3375473) (lf 101164465455116) (lf 40133852274697)) (node (lf 96218610196615) (lf 123158389456992) (lf 1153056760107286632) (lf 96218610196615)) (node (lf 14430036103) (lf 7084360459103108497438) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 972862741193359374) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 756694357796782104) (lf 129752305074196) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 7084360451406527102992) (lf 7449468967) (lf 7449468967)) (node (lf 1958087) (lf 963862685006069800) (lf 1958087) (lf 1958087)) (node (lf 1657386792662171752) (lf 16846258284) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516071190661) (lf 918841536971112478) (lf 129755526299716) (lf 99516071190661)) (node (lf 12416606375) (lf 774702704428941336) (lf 12416606375) (lf 12416606375)) (node (lf 48934106603593) (lf 1008901980485746734) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 1130531062973005892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3457353) (lf 129751499767816) (lf 1597587)) (node (lf 990895282651873428) (lf 900825483422752832) (lf 9076897063737167347768) (lf 990895282651873428)) (node (lf 516143) (lf 8264952078723155656732) (lf 516143) (lf 516143)) (node (lf 193520556818524) (lf 1130522262853320712) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 92918464454789) (lf 3473789) (lf 8560117989505461846028) (lf 92918464454789)) (node (lf 3825541157) (lf 6346382602065745772560) (lf 3825541157) (lf 3825541157)) (node (lf 12101532535098123534344) (lf 8265042151815214858270) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 89620398899224) (lf 107762206408726) (lf 9731956871)) (node (lf 3154452497) (lf 8265042144118633463824) (lf 3154452497) (lf 3154452497)) (node (lf 13758963857) (lf 7527082324569524437036) (lf 13758963857) (lf 13758963857)) (node (lf 16443654324) (lf 1130512369127571492) (lf 16443654324) (lf 16443654324))) (node (node (lf 10256777031044749778950) (lf 810740302842593320) (lf 17181638744) (lf 10256777031044749778950)) (node (lf 35737953542185) (lf 7896017195049270280216) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288921) (lf 918833285667848244) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 1071965573368102982) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 1153022668803866632) (lf 13221568645)) (node (lf 417827) (lf 109964249694280) (lf 1153049061109858372) (lf 417827)) (node (lf 140750441906360) (lf 918820093407363100) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 698140415009931276) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 878287698908119056) (lf 90169483231246) (lf 1006739467)) (node (lf 101716168319113) (lf 7526983229984559317008) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 7527046293573482151976) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541313192) (lf 140754333892628) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1140957193) (lf 783712101566103580) (lf 91270471270436) (lf 1140957193)) (node (lf 11216124835161132335144) (lf 7084252369413516525592) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 102762974726248130400632852) (lf 918828887621337132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 1130512369261789222) (lf 7852597305) (lf 7852597305))) (node (node (lf 14429642887) (lf 864785690750451747) (lf 9002758795676143108132) (lf 14429642887)) (node (lf 106115288703145) (lf 963853888913047576) (lf 106115288703145) (lf 106115288703145)) (node (lf 12765570287955020955674) (lf 8265060184905422045248) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3359007) (lf 1130533264412213352) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 8781623031379431981064) (lf 2617434119)) (node (lf 125906229469349) (lf 1008918473160097859) (lf 1153055658313941062) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 6641602572536254922782) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1130537656284774412) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720907) (lf 79170474631184) (lf 1153022669206519822) (lf 86321394720907)) (node (lf 7315234829) (lf 6641602564839673528336) (lf 7315234829) (lf 7315234829)) (node (lf 12249124504285601153092) (lf 8264952085320225423400) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307833233612) (lf 11141341222) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 15944596496403) (lf 1008913529384468508) (lf 130853024677926) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 8264852997332330070040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 7379562416274619760686) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014103650366) (lf 1130512370469748792) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10330573028832560971784) (lf 94568939651116) (lf 1153052357497307172) (lf 10330573028832560971784)) (node (lf 1564843) (lf 711654510547943452) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 963880278936961096) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 1130538762373087342) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 6124985639985762959368) (lf 1138821)) (node (lf 1302683) (lf 918833285130780707) (lf 8560262128882793775160) (lf 1302683)) (node (lf 499741) (lf 7084333436405832597532) (lf 499741) (lf 499741)) (node (lf 6376054815) (lf 16845438984) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 127552744914956) (lf 79791760533807327459983364)) (node (lf 11745419399) (lf 6346364587667236257808) (lf 1153056760912593012) (lf 11745419399)) (node (lf 48933166964805) (lf 7896017198347805163550) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 1062934733740933134) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 783709901133471768) (lf 8707601874500905631764) (lf 1171471)) (node (lf 131403384938639) (lf 7896017190651223769104) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 963862686750916648) (lf 13624729743) (lf 13624729743)) (node (lf 16577896691) (lf 16846323828) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733705035423890) (lf 963857187447791646) (lf 17181474884) (lf 810733705035423890)) (node (lf 16577405095) (lf 6641611576436974796824) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348761) (lf 1008901981559586862) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 1130534361507938372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 17180983304) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 107215269298240) (lf 8560181070686570725444) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 864776895999770652) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 1130533257969762312) (lf 17248821471) (lf 17248821471))) (node (node (lf 110512261111941) (lf 3383707) (lf 7969876222341210996748) (lf 110512261111941)) (node (lf 57728185999397) (lf 7379400270195359711248) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 8265060166213724373022) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1130512368053829652) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 1008889885857701912) (lf 129752439291926) (lf 96217938911371)) (node (lf 7583686673) (lf 918813496337596432) (lf 7583686673) (lf 7583686673)) (node (lf 1728595) (lf 810742498443296812) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 1130531060825522212) (lf 974951) (lf 974951))) (node (node (lf 87421443301511) (lf 900827139132686376) (lf 17181769832) (lf 87421443301511)) (node (lf 3825639465) (lf 7527136356769936703512) (lf 3825639465) (lf 3825639465)) (node (lf 119311441666201) (lf 1008905279020630068) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162391) (lf 1107994370387132486) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 8707745983091911983112) (lf 11074183301)) (node (lf 1466531) (lf 1008916274136809539) (lf 8560262136579375169606) (lf 1466531)) (node (lf 614467) (lf 963856089681149980) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 747682759690207244) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 878294295977984016) (lf 108861181181966) (lf 11476787339)) (node (lf 828755251310133384) (lf 711647913478176784) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 774711502401011752) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960523) (lf 1130494776001740822) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956873) (lf 864776894858919964) (lf 118758262374436) (lf 9731956873)) (node (lf 12148170899) (lf 7895909108658213191704) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1008900880974118956) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 1130531060959739942) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759301653) (lf 900827139401121836) (lf 1153022670682914852) (lf 31337759301653)) (node (lf 864792845361676440) (lf 963853890657894424) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056413) (lf 105560633147456) (lf 2056413) (lf 2056413)) (node (lf 3490079) (lf 1130537662458789992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 9003056017858387312648) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 112163273179212) (lf 9076843038133824847960) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 774706002963824670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 698140415144149006) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 1008885487810928656) (lf 1153030365788028942) (lf 112711552835723)) (node (lf 130304812884133) (lf 774698306382430224) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980293) (lf 864783493069537320) (lf 13758980293) (lf 13758980293)) (node (lf 1067481769849749676) (lf 13153894427) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190542357) (lf 756694358199435294) (lf 107764488110136) (lf 46731190542357)) (node (lf 103916265447573) (lf 7084306412609045069848) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 8265006131814288850990) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248813248) (lf 1071957876786708536) (lf 17248813248) (lf 17248813248))) (node (node (lf 101715094462601) (lf 864786796906020910) (lf 1153022670817132582) (lf 101715094462601)) (node (lf 1466523) (lf 7084306414808068325404) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 112157702914124) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 140754334679156) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 82472499068936) (lf 1138823)) (node (lf 10478164980977407000588) (lf 1008905279020367907) (lf 1153040264211398712) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 7895990175650529263644) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130494775062216712) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869320014209028) (lf 3449251) (lf 17181016076) (lf 79791760605869320014209028)) (node (lf 2751782949) (lf 7379382255796850196496) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 7527136360068471586846) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 1130537656418992142) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 878300893584719896) (lf 8707754996888236507156) (lf 25840603750411)) (node (lf 1071961176664260750) (lf 7527136352371890192400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 7379481350381815316524) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 2097307) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 134153707094086) (lf 1237015)) (node (lf 16577257623) (lf 783709903683698712) (lf 16577257623) (lf 16577257623)) (node (lf 53332287332425) (lf 7896071253637961613364) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 1130538759554515012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 8781388844198808289288) (lf 2483134469)) (node (lf 855771350710796430) (lf 1008911876090257472) (lf 1153030369411907652) (lf 855771350710796430)) (node (lf 1581121) (lf 7527172387765978988572) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 1130537656016338952) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110512261243017) (lf 3539327) (lf 8707754992490189996044) (lf 110512261243017)) (node (lf 7046766601) (lf 8264843985735028801552) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906183) (lf 86868935475230) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047028777) (lf 1130531059751780372) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671480967) (lf 734173611149213724) (lf 7305649325995941199894) (lf 10671480967)) (node (lf 4362444817) (lf 8265105194513416765456) (lf 4362444817) (lf 4362444817)) (node (lf 1089988771729391762) (lf 7896071249239915102252) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805928259798) (lf 1130534359360454692) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118207768879239) (lf 1008898681950724136) (lf 135255903092846) (lf 118207768879239)) (node (lf 4362543129) (lf 864774698855563288) (lf 4362543129) (lf 4362543129)) (node (lf 119311374549144) (lf 1008905280094470196) (lf 119311374549144) (lf 119311374549144)) (node (lf 3424537) (lf 1130531064315183192) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3375457) (lf 7969885227341442498568) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 109964249923656) (lf 1153040265150922822) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 6641584558137745408030) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 891797947766325260) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 878297594512916496) (lf 130851414065166) (lf 24740957921293)) (node (lf 1044936279962452104) (lf 7084306408210998558736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679563) (lf 7895990182247599030312) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 972862741730230294) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 135250937036836) (lf 1543675923)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1008900882047959084) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994790492) (lf 1098969578946330662) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 48932092846103) (lf 94568939421740) (lf 8781541981979301953572) (lf 48932092846103)) (node (lf 516123) (lf 6420178592157042720796) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 918844280784126024) (lf 2056415) (lf 2056415)) (node (lf 3227941) (lf 1071986464089030764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 9003083039456151584776) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 123151745450051) (lf 1153052360986968152) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 6641611579735509680158) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 747682759824424974) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479126669) (lf 79172353941520) (lf 1153052356020912142) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 6641611572038928285712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758931085) (lf 7527172394363048755240) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 13288824902) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801122309) (lf 810737553727979550) (lf 129754720993336) (lf 46732801122309)) (node (lf 103915996881045) (lf 7895963151853741735960) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 7896107279136445759534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 1130538758749208632) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 963877534318641198) (lf 7969885243834116915238) (lf 119307280490633)) (node (lf 2056347) (lf 7895963154052764991516) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 1008923970718318676) (lf 761933) (lf 761933)) (node (lf 3506485) (lf 5460875831733246869512) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 107761266884616) (lf 1204363)) (node (lf 103914386137229) (lf 98966986162228) (lf 1153049060304551992) (lf 103914386137229)) (node (lf 4362592303) (lf 7379508363183486566428) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130511267736879112) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3375485) (lf 1153011673955860492) (lf 92919001325703)) (node (lf 2751782921) (lf 8264825971336519286800) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 864777997390446622) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 10403086356) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 900827138058944536) (lf 9003074038853966594068) (lf 96216999387275)) (node (lf 4362461229) (lf 864770300809052176) (lf 4362461229) (lf 4362461229)) (node (lf 1843401) (lf 8264925065921484406828) (lf 1843401) (lf 1843401)) (node (lf 7852433461) (lf 828752501791981604) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836371463) (lf 774711505823563816) (lf 129756868477016) (lf 47830836371463)) (node (lf 1107986675349635222) (lf 7084360455804573614104) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48933972287513) (lf 900818887158333492) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 1044943975603830854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 7305658325498614562824) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 918844280247222307) (lf 9002983993249698086980) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 900805694897848348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 140754333794312) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 684626312694005776) (lf 9003056020057410568204) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 6420178585559972954128) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012101) (lf 6420241649148895789096) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 1130534358286712852) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 878294296783290396) (lf 1153030366324899862) (lf 1187857)) (node (lf 7583834153) (lf 6198808653873847435288) (lf 7583834153) (lf 7583834153)) (node (lf 64327403610133) (lf 900814489111822380) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986815065) (lf 1130504672680280102) (lf 7986815065) (lf 7986815065))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 17181884534) (lf 14429642899)) (node (lf 12416622745) (lf 918817892505059352) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 8265042170506912530496) (lf 761939) (lf 761939)) (node (lf 3440925) (lf 1130537661385048152) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 9002902895471056437256) (lf 4764803079)) (node (lf 99517413531813) (lf 112163272949836) (lf 9003074066341757288518) (lf 99517413531813)) (node (lf 42336097181701) (lf 756691604454309918) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1130531059214909452) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932933) (lf 900799095143686160) (lf 7305649321597894688782) (lf 42333143932933)) (node (lf 11745452171) (lf 7895963147455695224848) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710789) (lf 7379508369780556333096) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 1130537656955863062) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 108862791794726) (lf 14161191059)) (node (lf 31339638464533) (lf 7379409281792660979736) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 810743596075876398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711431637323710524) (lf 140754334040102) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48932092846089) (lf 1008900880973791267) (lf 8707836070477622345764) (lf 48932092846089)) (node (lf 1548459) (lf 7526983236581629083676) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 963880277192114248) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 140754334613612) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3244399) (lf 8707529812508821061644) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 1008923970718318659) (lf 9003074085033454960744) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 783713202218582046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 882790748645785614) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 878287699444989976) (lf 107762072190996) (lf 112711552835717)) (node (lf 1433647) (lf 783705505637187600) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 900812291967615016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 16846094424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190675) (lf 878307491057238046) (lf 17181376568) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 6641602569237720039448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 7896125293534955274286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 1130512371275055172) (lf 3260675) (lf 3260675))) (node (node (lf 972861642219094152) (lf 1008913530592428078) (lf 9002983976757023670310) (lf 972861642219094152)) (node (lf 4362575917) (lf 6641602571436743295004) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 698134917183275016) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 7305550239107557474312) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 1152999579059339272) (lf 155655)) (node (lf 237595) (lf 864790095440904244) (lf 1153055656166457382) (lf 237595)) (node (lf 499765) (lf 8264916049926136627228) (lf 499765) (lf 499765)) (node (lf 794719) (lf 1130484879457419272) (lf 794719) (lf 794719))) (node (node (lf 40134926016521) (lf 3408241) (lf 107761535320076) (lf 40134926016521)) (node (lf 11342766215) (lf 5756068777307456864272) (lf 1153052362329145452) (lf 11342766215)) (node (lf 15503777927) (lf 7379508364282998194206) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 1130522263255973902) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 878294296514854936) (lf 134150351650836) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 7379508356586416799760) (lf 7449600047) (lf 7449600047)) (node (lf 1630351) (lf 1008898681950863400) (lf 1630351) (lf 1630351)) (node (lf 1990771) (lf 15973179502) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 89620801552414) (lf 130855037943876) (lf 99516339626117)) (node (lf 12416606359) (lf 7895981166252251250712) (lf 12416606359) (lf 12416606359)) (node (lf 5973401685) (lf 95665028497454) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 1062957274601717828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 130851011411976) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 900827140743299136) (lf 1153055657374416952) (lf 990895282651873420)) (node (lf 516127) (lf 810733702350274588) (lf 516127) (lf 516127)) (node (lf 193520556818520) (lf 1044920334828765192) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 110510650499205) (lf 3506557) (lf 8707691942095406694412) (lf 110510650499205)) (node (lf 2751766537) (lf 6420169578360718196752) (lf 2751766537) (lf 2751766537)) (node (lf 13490512069) (lf 900806794409476126) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 828747553519894548) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 83568521404440) (lf 108861718052886) (lf 96217938927759)) (node (lf 7583686697) (lf 900799097828081680) (lf 7583686697) (lf 7583686697)) (node (lf 15101173905) (lf 810742496564248620) (lf 15101173905) (lf 15101173905)) (node (lf 134706416615604) (lf 972867689868099620) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 87421443301523) (lf 810740296400142376) (lf 129757942218856) (lf 87421443301523)) (node (lf 35737953542169) (lf 8264952076524132401176) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 7896125296833490157620) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 1130534361642156102) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 7305793433487435923464) (lf 10000375941)) (node (lf 1351843) (lf 963880277192015939) (lf 1153051260133146692) (lf 1351843)) (node (lf 1597507) (lf 1008892084881096732) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 10403020812) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 711647910458277904) (lf 91268994875406) (lf 9597722763)) (node (lf 128105521160357) (lf 711647911599128592) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638143177) (lf 774711500521963560) (lf 15638143177) (lf 15638143177)) (node (lf 128108407095464) (lf 10403102742) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1224988445433233416) (lf 878297595318222876) (lf 101166076067876) (lf 1224988445433233416)) (node (lf 11216124825265393434640) (lf 7379400274593406222360) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102762974708232082422267924) (lf 7896125292435443646508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852466233) (lf 972868789379727398) (lf 7852466233) (lf 7852466233))) (node (node (lf 7895918115861830975622) (lf 864785697394393132) (lf 1153012775078117412) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 1008889885857841176) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 918839884616663104) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 1071984265065775208) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 9002983960264349253640) (lf 4764917767)) (node (lf 99517413499013) (lf 1008918479804039244) (lf 1153056757825585222) (lf 99517413499013)) (node (lf 1026932878649893058) (lf 7084324430306089467934) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 1107970729880502284) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743115) (lf 79170474893328) (lf 1153029266276384782) (lf 95117487743115)) (node (lf 59926403915789) (lf 7084324422609508073488) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052438445024641036) (lf 810740299420041256) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307833233580) (lf 16845684774) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465171) (lf 89620667564060) (lf 134151559610406) (lf 29139004465171)) (node (lf 93091568025198314593222676) (lf 711652311524687896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 7527136368864564609070) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105568) (lf 1130522266074546232) (lf 2105568) (lf 2105568))) (node (node (lf 84122774184073) (lf 107213927350316) (lf 1153055656032239652) (lf 84122774184073)) (node (lf 1564827) (lf 6346436651858344083484) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1008916275210747976) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 140753461534830) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7305577260705321746440) (lf 1204357)) (node (lf 1269907) (lf 98966985932852) (lf 8707836081472738623544) (lf 1269907)) (node (lf 12953559221) (lf 7379481341585722294300) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 738675560167014408) (lf 778271) (lf 778271))) (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 129751768203276) (lf 79791760605864921497911300)) (node (lf 15503581351) (lf 6420151563962208682000) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 8264952079822667284510) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 1071941932995690510) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204107) (lf 783715955561054232) (lf 8707691946493453205524) (lf 17043571204107)) (node (lf 855780147877691534) (lf 8264952072126085890064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966907023) (lf 1008898683024703528) (lf 14966907023) (lf 14966907023)) (node (lf 16443662547) (lf 16510050422) (lf 16443662547) (lf 16443662547))) (node (node (lf 810731505810817156) (lf 963877533244899358) (lf 118760544075846) (lf 810731505810817156)) (node (lf 16577405079) (lf 7084333434206809341976) (lf 16577405079) (lf 16577405079)) (node (lf 5973401673) (lf 7379562419573154644020) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 1098986071620747332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 6125057697579801018376) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 963875879145463872) (lf 8707755023276515573828) (lf 10551960982613777399830)) (node (lf 1564847) (lf 7896071240443822080028) (lf 1564847) (lf 1564847)) (node (lf 15101305049) (lf 1071941932593037320) (lf 15101305049) (lf 15101305049))) (node (node (lf 92919001391241) (lf 3408255) (lf 8560172032700990390284) (lf 92919001391241)) (node (lf 57727112224777) (lf 7526974222785304559632) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270279) (lf 918821192918990878) (lf 14564270279) (lf 14564270279)) (node (lf 7584161865) (lf 972862741596012564) (lf 7584161865) (lf 7584161865))) (node (node (lf 10671480971) (lf 1008913529116033048) (lf 134150485868566) (lf 10671480971)) (node (lf 4362444841) (lf 963849490866536464) (lf 4362444841) (lf 4362444841)) (node (lf 5839167571) (lf 7379562415175108132908) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 1062939682415673380) (lf 974935) (lf 974935))) (node (node (lf 10671562903) (lf 918826693899681832) (lf 134156257230956) (lf 10671562903)) (node (lf 3825639449) (lf 864774696976515096) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 98963563380788) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211543) (lf 1130538759688732742) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 8781532959386884407304) (lf 13221666949)) (node (lf 1351717) (lf 1008916280780783688) (lf 8707836089169320017990) (lf 1351717)) (node (lf 680003) (lf 1008892085954936860) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1130494775330652172) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 774708755769425936) (lf 118756785979406) (lf 7453250302387237781643)) (node (lf 1044936279962468516) (lf 6346436645261274316816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262138234951729288) (lf 6641611585233067819048) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 882790749182656534) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940489) (lf 900805692213452828) (lf 127554355527716) (lf 9731940489)) (node (lf 16308936883) (lf 8264843990133075312664) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 94565516869676) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 1062940781927301158) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945346069) (lf 918828887084204067) (lf 1153029267752779812) (lf 48929945346069)) (node (lf 516157) (lf 1008889886931681304) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 8265105220901695832128) (lf 1810587) (lf 1810587)) (node (lf 3522847) (lf 1108013062084804712) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 1153049057083326472) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 117658683621460) (lf 1153049062452035672) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 7895981169550786134046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 10403037198) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 1008885487811190800) (lf 8707836058382994440206) (lf 86321394720901)) (node (lf 130303739076749) (lf 7895981161854204739600) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980237) (lf 7896071247040891846696) (lf 13758980237) (lf 13758980237)) (node (lf 130307430383788) (lf 13154607172) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 46732801155093) (lf 878294296917508126) (lf 108863999754296) (lf 46732801155093)) (node (lf 101716973625493) (lf 7379454317788934766616) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 864786793483468846) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248813248) (lf 1130534360702631992) (lf 17248813248) (lf 17248813248))) (node (node (lf 119307280507017) (lf 900827139535339566) (lf 7305793449980110340134) (lf 119307280507017)) (node (lf 2056371) (lf 7379454319987958022172) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 8265105227498765598796) (lf 6241820749) (lf 6241820749)) (node (lf 3195187) (lf 140754334695542) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 90169080578056) (lf 1204359)) (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 8707908139066776682552) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 8264925057125391384604) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 828747552714588168) (lf 1827031) (lf 1827031))) (node (node (lf 84122371432583) (lf 3539321) (lf 6789140486433576091660) (lf 84122371432583)) (node (lf 22542605918217) (lf 7526956208386795044880) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 864777995511398430) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1107970730014720014) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 864780748853870616) (lf 8707836061681529323540) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 864770298930003984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679561) (lf 7527055302971760164908) (lf 1679561) (lf 1679561)) (node (lf 958579) (lf 2097403) (lf 958579) (lf 958579))) (node (node (lf 17044108140563) (lf 89620801781790) (lf 135253218738246) (lf 17044108140563)) (node (lf 855785096216887446) (lf 7895990173451506008088) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510288981) (lf 8265006135112823734324) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 140754334285892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 9002749773083725561864) (lf 4630618117)) (node (lf 999886538786652302) (lf 1008913531800387648) (lf 8560262135479863541828) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 900805693018800156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1107970729612066824) (lf 843877) (lf 843877))) (node (node (lf 6198790635083801870468) (lf 107214463729699) (lf 8560262104693537964044) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 702640714223419408) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125705) (lf 8265105202209998159902) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 1062934734143586324) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222791) (lf 711654507528044572) (lf 7969732112650693017622) (lf 11745222791)) (node (lf 7583834157) (lf 963849492611383312) (lf 7583834157) (lf 7583834157)) (node (lf 64327135158293) (lf 8265006130714777223212) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913385) (lf 1098968479434702884) (lf 7986913385) (lf 7986913385))) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 17181818990) (lf 14429659287)) (node (lf 3825541145) (lf 900803493995544600) (lf 3825541145) (lf 3825541145)) (node (lf 1008925627905540248) (lf 7527172407557188288576) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490073) (lf 1130533263338471512) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 8560181037701221892104) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 112155823800355) (lf 8707908146763358076998) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 7084306415907579953182) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1130512367516958732) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 810727102260609040) (lf 134149948997646) (lf 42333143965709)) (node (lf 11745468587) (lf 7379454313390888255504) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 8264925063722461151272) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 1044920335768289302) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422740499) (lf 89620667334684) (lf 17181212708) (lf 3422740499)) (node (lf 31339638579221) (lf 6420178589958019465240) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 7084360467899201519662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208914994790460) (lf 1130537658029604902) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 31337759285257) (lf 94563637682220) (lf 9002902910864219226148) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 6641539521041959993372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 7896125307828606435400) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 1130534364192292972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 1153052355618258952) (lf 13355835527)) (node (lf 1368103) (lf 123158389325908) (lf 9076897081329353392216) (lf 1368103)) (node (lf 12027664485213765386246) (lf 7084333437505344225310) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 1130494775464869902) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 107212048302096) (lf 82473304375316) (lf 112711552868493)) (node (lf 1062952877763674252) (lf 7084333429808762830864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832738445) (lf 900812290088566824) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666995246) (lf 16845946950) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83417800140907063963435012) (lf 810734798842003486) (lf 130854232637496) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 8264898033328603856920) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 8265042160611307880494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 140749837656120) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 1008901980485435427) (lf 8707755006783841157158) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 8264898035527627112476) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 117655261069396) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 78074452492296) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 108860778528776) (lf 1335435)) (node (lf 121506572181645) (lf 107214464221236) (lf 9003074058645175894072) (lf 121506572181645)) (node (lf 4362592287) (lf 7527082315773431414812) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 891797947497889800) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370119) (lf 3391869) (lf 1153012773467504652) (lf 110511187370119)) (node (lf 7046766631) (lf 684626315713904656) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 7527172388865490616350) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 16845537300) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 918817891967852568) (lf 1153055654958497812) (lf 9731956875)) (node (lf 3154485265) (lf 7527172381168909221904) (lf 3154485265) (lf 3154485265)) (node (lf 1646737) (lf 783720900679024684) (lf 1646737) (lf 1646737)) (node (lf 7852433461) (lf 882795697320525860) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 878296496611885096) (lf 130856380121176) (lf 84023517438318590189256710)) (node (lf 1107989974287171734) (lf 7379508360984463310872) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973385241) (lf 7896107282434980642868) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 1130531063107223622) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 7969741112153366380552) (lf 9463472261)) (node (lf 303139) (lf 918844280247222339) (lf 1153040265016705092) (lf 303139)) (node (lf 1153027620231151800) (lf 918820091528314908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 698136016963354636) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 878285499884830736) (lf 9003074034455920082956) (lf 7379454317793767399558)) (node (lf 101716168335497) (lf 6641539514444890226704) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495625) (lf 6641602578033813061672) (lf 13490495625) (lf 13490495625)) (node (lf 128108541542568) (lf 1098963531162615828) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9346855575561) (lf 774708756574732316) (lf 9002983967960930648086) (lf 9346855575561)) (node (lf 7583637521) (lf 6346382606463792283672) (lf 7583637521) (lf 7583637521)) (node (lf 64327135043605) (lf 7896107278036934131756) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 882796796832153638) (lf 7986815033) (lf 7986815033))) (node (node (lf 10671546503) (lf 878297596391964716) (lf 6789149506826970382372) (lf 10671546503)) (node (lf 12953526441) (lf 7896125281440327368728) (lf 12953526441) (lf 12953526441)) (node (lf 778323) (lf 900825486107148352) (lf 778323) (lf 778323)) (node (lf 3473693) (lf 1130538760896692312) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1153030365385375752) (lf 1543626759)) (node (lf 95119098552453) (lf 963882483530252364) (lf 1153051260267364422) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 8264898036627138740254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 1062934733606715404) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 900827137522073616) (lf 1153011674090078222) (lf 42334217805837)) (node (lf 1417261) (lf 8264898028930557345808) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 7527082322370501181480) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 11006148635) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 963856087936163868) (lf 118758396592166) (lf 14161207443)) (node (lf 64325255864357) (lf 7526983234382605828120) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 7896017207143898185774) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640652382) (lf 882806692436803640) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10330573011789929414664) (lf 1008900885470511148) (lf 9076770951952484466724) (lf 10330573011789929414664)) (node (lf 1548443) (lf 711654508668895260) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1008916274136907848) (lf 2056395) (lf 2056395)) (node (lf 3227943) (lf 1099009161364930670) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 82472767504396) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 1008923977362178134) (lf 1153051262549065832) (lf 10847144904496058220550)) (node (lf 14430052551) (lf 7895990176750040891422) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 1130511268139532302) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 734173610880778264) (lf 108861583835156) (lf 112711552966797)) (node (lf 3154468879) (lf 7895990169053459496976) (lf 3154468879) (lf 3154468879)) (node (lf 1663175) (lf 918826688598081576) (lf 1663175) (lf 1663175)) (node (lf 7584211053) (lf 15570526312) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 108864805060676) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7084324427007554584600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 8265060175009817395246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 972885282054144068) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667668) (lf 95665028186147) (lf 9076770953051996094502) (lf 972878684850667668)) (node (lf 4362575901) (lf 7084324429206577840156) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1130480481410842632) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 7969633025762309292040) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p39567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fa9fcc4c108d94e3612081d1271a024a9fbc30304f94fd63cb93f38ffa208491253f1808e042a9f7c44b0d2a153c23d53eda62a20629b8d3710fc94fae42987e28ca3194437d53e9a6c621a29f3c30504f94f9637393e38ca21c829f0c4490cda14e423153718ffa208423c481d8896207423b457d88a612b49b8457b8af617442be53df8e1a1a0432d53dd8a76118a9edc5b908fe16ca9ecc68126e54ac622892b0a7af1a542aa847aa7ab02443cac8530f294f4e0f7806d01790e7e353807109110e761ce83e3073d4f4601f814927594f3e33a86c2a6a708fc9a953cd8fbe1e9644687a4a797195c32593c98ad212229e3c00b038d1f860d187e1278b21fc3d843838596133405f437f87060f6c1bf53c38412181c2138763253e08ba9e0c61708fe15d29dfc4bd0cee1af29dec4010816348287dd3bd21f607648b853bd83ae07748804729a376455c1b1910a8e4b0edc1d98b9c8ddf1ca432187248dd7007407592b88c831bbc32086eaa7771a1413a53b98d9e1bea9dbc12f004d42f62178396a153196401350a5a17a428c85490a4a76b165c5a5486f8ffa21ba85ed0bd21761d1485b50bd8e921d1c85e50a98e8642a23bac77510d1095e11f803505ce095a9d9c159031d4ec6063813aa75f185c2f153ad818e0412966c20d259a178a9d5c42b26414ea61ee83e508811fee1eb88090ff54e9e228868108dd08ee219823a872b1cd41ca8576a74b0e3c2bb42278416089a9d1c0c702054e86108820b02054e7e12582d9004d4dfe02e937ea73b4a5c1e58188a73710ac21d48178f1e1dd63ba881708f14e6600c865aa44b1a5c23cc44b08f1119e2288466a42748943a2874324254896912874924ed4e5e225806908f54e5602d806920b94e4e1a583f6a41b1cec39c920ca7230f7c1f882f0a71f0924352865aa71b09fc9c5d2ad0f1d158e0af85630a694e2615f86a500de0a429c3c71b0e322c2a9c2c08f0fa71f4c9c1c89b0f211fae44687eaa7031adc13e92ad10d11f9e44c87e6a6ff112c23c808f26fb205c44c878e915722ac4568832a6f70b5c18753798e361c6467053778a824dd64518837912a20da9b9c45109864dc6022846ca6df196c3a887110bc54db626086bca6d7013c236489f8d321afa3c2c89f0f0a215c311536987fe10da449c8a30e9a1e1e3c38892a6cf17ac3aa44618892118223ac44b08e94d963e893639132205a9b0d36122c20a548a7536185520a7c8a2535f847e095a9aec06d01714d6e2038756a6b31a6435e53579e1e3bec39e8efea6ab1e743ea535386ba199401c8258819b0b5c066813a821705640c54107820e003408552b388624aca9a8c72f0ebd4d3e20586dd0eb5111642e885f100908e610682388327156c98687c8831b063400781928887091c021868306e20b1413940c1888a0f6422140bf8182002c05f534d809e11a23bcc5330a0e15da3bbc0090ef21dda9a5c62526931d949a3d29d10a91ed644a87b4a68b19dc23353438cf20af436053418cca095a995c45326554cfe28290d4a67b159c244533b86a60fda99cc34b07314cd62289334a66f11441238051004d4cd6237851708d91ea644d87a890f7226443d53339d223a3c2f15331a65a21aa997c68500a211aa409c85310254cb644d87d2a65715a42578488a653056c1fb47d9809a0ddc0c747838f061f62067c211019d4c8e283850506291e363e786250f1a21823e2d3230f894c9e3788314a64b215431247c18bfa1f02991c8ad10a94c8616b8314a63f4c44312531d87964baa11dc61b041a04e411d530b84164c2a98dc41308814c66407879d911a1e72984c20b261120460bc88110f5721fc3d54875911a21d298bc70d0e414c5644d880c907f22b441f53138f76215a988d2a510ad4c3e41f88ad1139211642f8844a61b1e1c421530b8bfe4c262098226a60f204c42987d6a60b104496e528f8bfe4a3a981c2d725a14c061a0832b15f14bfe21084251ac94bf638d84070eb14bee36786e6a5f30b5c18852f78d361af2363c6c70e861d148b846c7a2e61d1c8cd46c58d8a18fc36352f5a2f246843a491a8a5e71e2c453488981a21b5496e4885915622b444247898f122222964c40925914bc694e889ca5df22bc976d2a525ad4bae208843aa5af101496b52e9879610ea973c3c725294b961d092e387d60c62970c0fb044d4b7e125824d07ed4b7616b82f6a57f4afc59383351a854b6e19e833b164d4b6639c873723354b5e2fc871b0eb14b5695e8436a5a720043ddc8a10f754b4612e92cf882a0bc2966c15f04711fc645087f091bf115422b85e291b7237c46d8026a597161c2978544a59317e436c875aa58f0d2c96152c5913e22843d952c385ae10541fb52c1840e17e410b52bf866e0d0457452bda54a200295dc4170306089295cc2270446105c0c752b78786080a95ac5f90eb14ace10681af04714ac6340846ca55f1f44956c8990fb5201e3c6880690c71dd4431863ca55706cc10152a982b2009a953c20d04754a96450889ea5471ffc950c8ad0f894a7e45987cd90be1f3294ec8ad11554a6e06882f6a5330f6c1cc5297878a4a56207843aa52710541795291915622b43ff528f841603fc3e0c419044d1e2e3c587c0844b082c1124629840e17b41ff82168c4f0824304841f045d16ee31485bb0c4d1b4e36983f10bc5) (ReplayFast.packedGroup 6 0xb94071931908c14db6216936ca9371a64a4cc6730d7d525e3dd8628a92b0f7411354938cfa11baa48c42b087d523e2d2858b153552369b1922490cb1b3c432536b8cda118a31cc8a10fbe18e49b5548b96de33e40cd8c58a913198c4505487860609f23bdc77b02315216022867708d54f3618193cca9071a6c36151df8826089289cc55523bd44de89b854f227152061a68160a3930b0c03780baa3871a6ca1a51bfa386472414f91be8ef71e943bd53eda7da11ea8ecc5510aa64762a3fc0c50eed4d060389340a8fb011433b942689af135c067547b9e463c942f152e5885e4b92a3cc61b046d51aea228663007621ac98a8462a89f0184181868d04f9511633186b6a7d74fac9fd544380c6500a9ebd3d7244950e633e846aa84b10bc1cc541181ca009aa01d2250d2e0c0c9eb53f78c2a4a9a9efc5fd04454f3608c93cd04f94f5e41087e504f9470e159829b23854e3635282908f571eac0045381838e10c49b6c61b254d4dae43e86f6a6a31aac24453418d3a122297ac1cf28054b86228936a872b1aa41ca52b9853a50e2906c2a1271922b610592b891431a349c0489b8cbe511244cc5a728491b4e3a986d28d8f1b1c97a489580ae513a445c6ff2885219e02d93f690cb11449ef485f80d2504242ec44b27ad214e39b920c90a308fc9a0484f8c164d42426c67726d9085e103821684630824118484b8bfe4b8212ac23f04a9096e11f825a84a708fc1294259847e096210cc2070431086e103821a842b081c10a445f8892117a232c44908c908ce1048232845f0824117422d841208b2140c241050109e6120827888f7112c23d427d848209f213dc24104f511f6225847c90131264a3547cf90121f3a3e1c8090f851fbe42f87ee9077217c42e483190be20ea3fec85f10611ede42f87b68f031ff43c047978ffa1e5a269c85309a51dfe429877e903f214c40f479f90a61e7a417c88b105d209644588248f4f222c3d347f3912a1fca3bec8a10ef90f5e45083d69057228441547f9915a1fe21a4c89b06911e6e44d879a8ee722643b9463d90ce18f2424c8650c79171642885c4908f212c2e24827909a17123fcc8470b891fbe42785c48efb21242e244d3904e134a1ebc7f907ad0d263f7834880131df4004477b8ef600223b9c77300111dfe3bf80088f031e0400453e58cf64f92a06c06328194f2e03d93ca870707e41c153fb80d24fea1cfc453073d0e4e24a8392a777091c9dd538984924e2212bc66b04ad158e22b8562a44b01a49125353855a4d4a9a6c451269951de21592eaa68b11449a2532b80f64caa9a1c69f26851f0610587c082c3083c0b047138ea21c4a148c2490521088610582208447082c1114229841608a213ac24704e909ce123827284df091c1374271848e09c2234c45108d111be228846e8913114c244453588ae14d2136c24704d908de1068236847b083411e4235841a08d295ac40d256911ae228846a8ae71a9c2b9532f88a24cbaa3ac3eb07ca0e62a39c0270c9a0a4217dc1a7004d0bd617a83dd05f551c6340857ca8df058c0ff53dd89324f72a36c0c5023151ae01d93dca7030a7c9c044b7896e114c2b3839e86db19f41b652c7885e4b1aa34c355031d1f963fe87e4a88b0acca225467870a0fda9c0c241060a1c049c053718d164dc29a5c60726954fa69f486b6a8cb17642bf46eb8bfe1baaa31c857106b228441a53dd8892198c9ee54538896514aa30c241061609f2231c44908c509fe120827ea8bf0904346827ea8bb04fc047545b8cf64c5aa2cc68b08f1515e01681d9012151560988026a8a7154423d53e784824f9aa28c5571087171442188951095513e34693f6a89b198c34487010d6d512e0a2808ea80f1c343409406a8931b3c372486f8f2e21bc35b544790de1e5aa22c7030d6d50f69c18090a79307cca1e481da716022a2b8c5711039223603d93c88a1f143c2f1457388a601ec2b9848890e7226c43947a191321e8243ec88d10f9510e172866909c250623f0c05d039605543f054418fb60d1a3f0c5550fc24feaa1fc1f5287b010405e543b8dee220e3f287fd11054fe633b93f888db1144025846c8fef22b43fb83d690ff1a7443f54398482050c1818093271609e2a1bc41507014fde120829d27ed50d63868734a86719cc04a54318f2e1ff44108477889611daa17c1f5285b010405c53f380d24fcc9fd542b83ce02f29f9d3f30fc950a633a889ea84f114423654258d2e01a4225859327f64fac23d542382321e9440d54058d361afa406c80d113601a4a0247e78c2e05742bb47db8fce1f6aa10c69700d24dc2a0fc3dd061d5076214839707b610eaa0dc69f05861314a045403807614ec0aa84630346202c3d6c8990f590db6228804b28050da61b6836907ed4fd69fa8090a8331b2c36f541786e60632a0ac15503454f2634e8453096a4f22a09c64d0c9e009aa08c44b27ae4fec9f5d3eb103d500e27d846a90ff19dca01481d8ada178a3d8c7b110fe207299ec4530d3612d499e540f8d221bdaa06c69108f1502e0db8202a7df017423c439380ba4fba1c8c39107260fdaa04c6770d85501e1b98726a80b206491240958d9e1ba2049c09300020252a01c4ab0d794fe622893f8a7c74f8c37254018f761f1a9c1d38310194ffe10e8190a7fb00c49f053f9809e4fe29fdc2410d2e)) (q (ReplayFast.packedGroup 6 0xa0c189565d8be21c7c3ae93752cb714bc2c485448467109c119565987860a1c16643178c2e121428a4313862e0f941895637882e58da9a7c5e90f0a4d3ab2bc2832baf51d418855a78ec6569c1d495d6acab201c2e256538e5e5862b28c841254a56aab27c5fd25755936ace8db8ac9703d4111564988560c42b23c5eb25f959162998160a5d310ac9745643808202eab20c57326a20e62b1fd617114558f6379963b884e183c3b2563989b2033ab1bc183044158d633f8270abab058caea561f88564b9a10dc40904361c7c3e188a92c3d19463258650ac6717d43ad56318e2214d2b17c597176d58b63978893256908ce94f8232ac570434993562981a2058c110562785060c429adc71b26b558962f385970c3d588e07a930aac43165c2a2561f8dba17d43ae561d8bea4d3ab0dc5870e321d32b0cc52f0b0e156ab0bc8370a89047e26c811eac2b0a3485e55ed8c1657b2b09c72f2c2310843b154ab885252aab07c2d72c1b04ac187560b915256aab04c3bf0875581e20c80f3044205ec0c08097015e4e7caf248ab8a5e161c397854511561d8aacec60d084e1cbcace95aaa8df0654a3755ff81e257fab02c25d06f1580e34f86bcac031bcc3b255ff81ce009a08fc11f019d57f612e82ccabf70d2c1be55f18e5657c2afcc67d284d57de395819507391ff63fe84e4910b221438255f58bfa1f04112804701d205ec01355e3880e578aaf9c5fd044957ae20c95eaabe306dc2bc55ef851a048c187483d8f8620f244bc807112d57b63978762abd717f4ac855e98b2e30daaf2c0f32bc9579e44e92fcabcb088417b82f1030219fc13955e386ca1fccaf0c8a30eb1577e20685f90daa1d6aaeec18306f9576e12e837aabb31044ad155d78e3a1d32aeac71506f9574e0798220aba318442d58634ab9f01d401355cd8c2618d2ae5c7190e363672ae4d2b50e322edaae3c5f125f9571695287190ea9570e09593aaab830dcc37755bf8c2a4acaacfc4332b3d56f62c585baab77109c3b195b9a53e08c2adbd29d0ec556d60b58216ab674a9497e55b187d60bcaad7c43b07ca0bcaad6c5f10e321d62ad5c719256956a69788758ab4f1e1c45855a5906e1502ad1c42b088156862fe91deab2f565c273421b880617bc06f81730435567e09393f6ab3b4bc43b1559b824e0c52accc7871145565e41787be908b211445947fd8ffa229aacac8a30f0e1d3aac9c8a5105e13a2ac8c0f3044d563e3dd87b2ab1b19f4178958b85b61b92ac4c04f2871561e214958587724a52ac1c04d04d956060ca957f8e560e6aabec283061d55ee1df86c4aaf319e413753098bfa4c22abbc5fd044d1f2e3d387caa6fb016c24a869701224df423d55758ce253d2ab9c6792ae3010c138534189724d02ab7c0570286022aab6c1d729e61f4c049556b808e063a10fc0470322082c10f85e2a55301cc95455698d2e09f22a4c7f910661522ab3d4f5028a4e12ab2c02f028a4e14a9f5563828a024aa84c6992a1150f601881dd287a4f829b5c53f26d5558609e937eaabf1a1425d846ca27301d489c53ff808e4ffc0c892df2821557634680570f1e4ab413f555b8cee4b82aacc02d0936534aaabc04904e155561ae8252aaa70a9c3378363011655463e98258aa3b0134a8e54698ce251a2aa7c619254d553633a82c1113d552e24586bca7ff011c9ff55498d0a0144a645547a58e0a42aa2c04d0d060ddc1395543809611a2aa0c14326fd54fe33294f4aa7b1a14028846eaa771a2c24b802f2a731994a95553780564dfaa9ac031012154ce33286890e02536ca7a545d8056015ca2e553182b20dbc0c7552f8976509aa96c56909524d42a95c86f011d54a63428051284d549e27f85658aca157c2f154b1809652c2a92c4a708d9548e33b84bd08d95486028850ea563013c958482789d220bc413551f89b64d12a65c4ab284d143e15e94ca8a1b143428753e78d264f9aa8ec2c70cf2546e1b78272aa331a4c433551586be5452a8bc6750d7954563378258aa270d7466e551186960e6aa66c53b2999543e349827caa1b4e2c13e550b8d3e542633c86c2aa0f131c36244b58d3a12d436155058d3e1b0aa81c6ab0521540602b940d29ff4df404654fd80de02f2a7dc7730f32038aa7cc1ef26b94fa69f48478a9ef0184a7854f5806a0b849af54f380760d7412c54f1818a05049e654ef8d0609caa76c34b085e0e6aa75c5c70af153a620a92dca9cf06ac0b054e5853e0c0c66954e380da07b405e54e18592010c03794caa9bf19e413854dd88564a5aa6dd32d10d61ada2bec6770af9536640a878304b1535e29d82e129995356034869727cd534e29d8462a9a352343e854cf85521264a66c67126be4c1c23154cb8d3e19e4a64c29104e64b1c13854c78d0a09ca591cb23152a066c56154c5882210eca61c3e505ed53063428270a97f011423454bd80da07b405b54bb808609b2a5cc6170ae952de30d8238a96b0e8c1ce54b38306105c2ff8224a96313d42345469807a51a412c54af8d1a0a8c13e54ad8c3a1dba9c6c69700d20c149eb5139861a4e3289bd1370aa244e2a29c06728a552ae1e0843aa95310a421e54a78c461df442b54a580c650341849422a9470d2c1bc46c98d921bdaa50c6a90521476632486e4a26b476489a549f85364feaa4ec42d08814c6633480c5006e) (q (ReplayFast.packedGroup 6 0x38ac7834e5f8d3e0a42715c5cf0bc20844107933709fa27c402183df07e20bdc36586ff1cbe3a347298dfd0cd238ac72682910d0e1a7c72d82b52d1938ae14e8e2a9d1b1bfc1728e8d1e5f13846a54e8d85ca1bfc70d8e8d1e7e0a4434f8f83056a3332746c305053a32f272fc6ff009a010c108820f266e00a414982631cbe0b947468e1b1d5205147978f3f060a1a4c02d83470fb609f2797c2930422083c99b82b9057a3d7c7c181d70d123cbc44d94472ac53cbe1f383ed0916125c24f8f7b1efe4d44355932b1d6f159c1cd4e8d85ca082c27086691116345c6008d2510ee0c14409846108ca05cc7518e05057a12747594e5f85261bfc36580430422083c99b8e531bfa19a47158e4d057a396c344968c9c570c14349805b287609f24f8c3df07e20bdc2f0820f07ce173c1088eb71d1a091c12793372d4e009c27e8f2f13e20b94b498e611c9a0c4437f8305140927c622985cf0bc213f41f8820b07ce397c7ea8f871f4238ac1888f4f060a27c406f89469c571a4401b829305760af47158fc3028a124402e808f0e02511ca224f2f9e060f7c1f882f70b9e1784108820f1d1a4cdc27e8247004e093c75b83e72d260c44b5696969d1b3adc1ef83f105ee083c1f382112d565a44b518e8d062a0c4412480271e5e5a5473086ff13cd5a5622884e11ddd3cbeb48820b1282397c79780d701ba2344b4d8fc3029a5a541538e2a9d1b5a441078211041a26fcb4b96ad1faa3cbc1828309006a3d3c74682490276009c09e864d2d360a447e182932d295ab64df96a309c25ab42f0820f0bae0844a6f8249004e114c28a56ad841e0844106813b0a3e5ac4013864713ca11acb5656b188a2279cb56c6ff1f155a5e4df820f0422397c73086ff060a393412489e7004d5a46b4b96911cbd5aae75b83df07e20bdc2f0820f07ce173c10884fd08a2009c12483112806537c4df96972d5a397ab4bc2e105ca3cbaa6fd4df06120c0c7a854df8bc2175c2e785dd1cea0c1499954038422083428d813a9d6f0f7c1f882f70bc2083c1f385cf04225a5c75b850b061e537cb558247266e5a9c01384fd08a65ac47268e3f1ca639540309403091e124472d82c91bf95ac617296b1137d5aae1f383df07e20bdcb4b850b061e3adc2f0820f0b9e0844b5682e52d5626fc013845109fa5ac6b5184e11e7e0c0c73e56ad9c9a38fc725830305c626fab55c3e707be0fc417b96970a160c3c75b82e5137e5aacb56851b119e5abe19689e4ad5b082c172893f0c8e5a8c27080d7119e147c23589e50e063e0ab55c2e5137e193c32389e5065a233cb54c51f0d79537eb4b820f0422537c17289bf064e279c4f28026ad4f083c10896a6a9bf0a4c7268295053e392ca6f8e5aad4f09c41238645004d5a9620f8436ad47083c10889d113a6009ab50d6a1052a0a9c70956a19e320a74707569dad3a0aa414f8f18ad3b3cac14a8f4a9d6f0f7c1f882f72d2e083c1088f4f1d6e009c1238f2f052a5a747c385051f421a5c72f82471e5e0b844ce820b127e00d432396a113a211ac06b848b119e4dfc0598e2aad43397c1238f2f05c2146c28588cf02823a32b4ecf4f048e3cbc14a8e5f2aea1f44956969d0a0a3e82b4ec69700d25a7275bc3df07e20bdcb4b8f4f1cbe11442298f871f4200dc34b80691d6e3cbc1708671052a4d7c3e892ad2d3b521c2858e8c9d6f3d3c2298fa10d2e11447c380370c8a09c413a82931d6e3f0c1648e2b028a12449bf4eb785263d3c2298fa100d21a5c2288f87091e3adcb4e881f08f15a760348697042208343f1944f04fa3a3417e8fd9829a04ea75bc4511f0e114c7d0848f0d5a0a4c7a78069006e38ac169814506de0dc40478eb71fb21e4498a936aad2f178410785cf04220924013845108a6191427e96971cbe3e1c7d080372d3a3cbc138829305760af47158fc3028a1274b4fc68b26fd5a762288f87006e1914352820b05c2274c4a080d72d363f0cb4a8293054e1b042658e2aad2b11447c3867105c200dc2298fa1133e0b0c71584912d295a6e46884531f4211447c3848f055221444e6899f0fae02cc3ca8e2b00ba023ab4bc5cf0bc2114427e96972d255a66a6d8850ad2f173c2f0845109fa0b8c4e986d713cd5a5602e9566ad27191422984512d260b944e984e11e3e09c415e8f830e06279ab49c20f0416394c72a8e4b0cd209c414982b905760af47288dfd1cb600c424e805d0e061a2c35b886d0f2a02440e481d7031639024dfc20f042226fc4de8026ad230b8c725568f8492083c108968f05260ad46fe8043004e1914138568f8422083c99b8e530d120924b46802708a6191472a8271091e0aec9f78dfcad1b084410793371ca600a4021804d1bfa390424e946b0d6e14fc4368e630f2a1a0cb4581d71ca20ae4137568b812255bc02e8e3f2d13141c72a5687833608b2aa4c6ab00fa5522137c37104dd5a1606f8218ad070a0c1e182d2ad03092c124830eacff17b4ada41c183760704013567d8c0e081c2f6877cacf70b7418a5679886218640e18238acef192c31f8726aceb10c40d78234ace718640d88236ace318640d88238acdf10c40df8234acdb17b4b30566b8bda59849898622acd317b4b309667a6261892b32c2310f8b1f143115663a53a4a84213963b04621bc40868514a8cb185ca328514acc3102406a8218acbf) (ReplayFast.packedGroup 6 0x1b4e36b8d2c89c70b9401483df07e20bdc78c805b0da63cdc27186990bc2173c37a93bf09f91bd638c8d448da70a4c0a2867509c61a649df86bd1e3e122c33484612706023a271c6990da50d0e183814505ca020405283df07e20bdc1a196a1159e1a642f085cf199a1b5c66284fd0a4a50221a1c6f501490c1e05289f107be0fc417b84e3060e0d0c37ac679113d0d0e34c829105fa0ac41d1814505ca0f7c1f686f50f2650a43f5837b06860ea465f430789c6029434c814505ca27c401482bd0a1639cc06283070f221e6c07186d389c24efc78f430780ae0ac4014808f060e55ba271c4e3057a0b0478e44e3814a1a6427186790d7d1a3e270931889c73c741c68f392a0e553479387391e6d02964f8801100260f7c1f882f70bc2175c1f385cf07da177436980a50622138c149868f054e0ad41588e170e0e3ccc7e389cf1ed9385e1f685dd1c96396c72889cf8cf21a7c1c68ec28e0f173c2f089f10bae177436983f107ce029418884e305261a3c15382b50562385c27e83150052004400983df05ee051438389cf09c23f624e7c2e502562baa383c7071f0619a444584e1092221c643b881308c11c1e348844b05ca1b2c34f8e8d1e3a3d7c33c86691116138432d8871139e1c1c4314e8d8d3e0fb42ee838b071a3a3433c8ec38cb609bc3894e8d8bae11c42ee857f1e3e3b2479c84e10aaa351a70bc01100260fb42ee80511e563b0c78e468f89c60a4c1f883e7014a0c442e785d70bc2177436989f10022004c1f6868f1d1a11643f682a9054a389c70b8ec38d3e19dc1c6865b0e2612f49e74e8d8d1e37f40528f070dfe1b2c17e8e1b111621c443d940f26791a3e1f883e7014a0c5409589f100865a442e785e1008a13f41ef83f105ee0f9c052831109c63c1c10585d70bba1a3c3f68e5305520a947c18f5f071a0e2c1c18f931d9e3dfc2bc8553180a351c06b8aee8d1f0fc41f380a513e2010cb4885cf0bc2011427e80410dfe1b2c271831105fa00a41ef82f70bae17743478e4b111621c443d86f70d224c8ca3d468f8dfe0a4c1ef83ed05520a9434784e11cb63904265869f279e21e673183810a7e0d8c693468f8cd21b2c1058c010dbe21c443b887910f6204c3c186f708ca096c34781731d4e0e3476144e3814a27c401484e31d1a1fb4171866b26be1f4443d943b1c5e01147c5543b85fa0fc41f386cb0dfe1bdc348933d008a4c8c7bd533d87e20f9c9918e1e9d1b0f7c1f882f705fa0f9c18a85e10b9e116427e8e8d267a1b2c37f94151bfa222c438932310f6503c70f541580863b8299ece2f00863cca746c6690052082c171935f0fa21f543eb887b10ea204c99e8e611c5e13840208c01198a3a34232533d8d961bfc37b888b0d225a223f4d32d0fd11fb63f68051008a383a3f6ce1b00863c7a271c3f107ce0294188831505fa27c401487ed2d22138c335935f0fa21f5443d87eb267a0d1c38186ff1f8e398434f85071f4a0174ab3849509223ee44268f8aa67b0fc41f382fd028a398499186cb0dfe1bdc3488e548fdb0fc41f380a506220c5417e89f107be0bdc2f0820f0b9e084499b84fd0fda0514730968d26461b2c37f8e550d22017437b8479103e22023f6c04d0422083c99b82fd00524cf4a0a86ff28765a3417283470fd21fb443987951116022c75481cb03ae5a3e767838b1ebd5a3672984912d1150ee37f8211041e4cdc04787910f1e1e4c98a93630fd60d1c1728e531c8219a4aac936b1cb2398cb478e5b057a1a7c26393cea82b39847c582e509c20a0c662533d8422083c99b805d2d124cf42838fa4a67b1bfc17283470fd221cc4458fd98a0e3dea271c0290bc2175c2e785dd2d22392c79981450dfe0d1c3f487ed10e61e544458f1f009e3a8471584e3011538ae0eb81cb1e3a0e2c76440a59c56029477046f5828a00a42f085d70b9e177437a808f2ac6017402c81dd28f63b244468f268deb051401485e10bae173c2ee83072ade022c73984e380ba141ca3d430783ae07740e88ea11e4e3b24027888d1e3e124479140a5814a38ac18382932d420a9c15482910d3e389a183c0a51c161bd47158f070d965a4437f866b04ae1f5443a86df09c61fac7d080a5028a0d1c18381452d220f7c1f882f715e605441068c730a3e141c2908ef51a86355424a8fc38c12599237ac0a507be0fc417b89f11c563c1c37f96910b9e175c2f085dd0da600a47258dfd0cd60a9c9af87d1255a3f0c37a8e4d00b64f9a37ac6cb0dfe392c3358029054e4d7c996886b0fae1e543e887ad047e004400983df07da3f6472d869f0582394437a8e5308924cf443187070cb619d4731837b06be34b299ec68f0d22399c72a933d0a0e396471f81dd2add1bd67288e4b047e004400983df07da013c33b8e4106f2196c1ae87071386344437a88629fb31a2435b848b093a125c24f8e531caa3964027952d26a23904722854d00b23f560e594149f870f7c1f882f7199902960528e469f0f08441068fd8814b173c2f089f1008a13f41ef83f105ee38ac78386ff2d2208441068f87014a095c3ea88750fd6222c7d08fd91cf93e861848141068d02960228211041a3c7c2708d17198a0c24052813b1ce53e1e02286ff1f0e3cbc78f4f878526011415482951f0e13847c18e5f1e7d3e1e37f8d4a9e9f05943bf4e8d81523aec0b68b829c57)))) (q (q (ReplayFast.packedGroup 6 0x503c0478f270f2a21b435b94450cba3c7ca9dc4bb26314fa615a8e591c961994017943b1caa1a2c02e93e8a8770ad42828e611fc61a2409e86b7288e50eaa8fd0a91d9d5416b4f94ff856a1ab42f085d70b9e1774a3d95652a66016c02b80591f4a3d0c7408ed122720e2c16a54db9ef6503c78f545b856a5594a9980571f721444742543bad16023c0e4805921523912a0bc02b060d503e02e953a9fc7141c25783f107be0f9c1f683151fbe2b5c57c94df0d564d44995856707360ae41df82f116260c745744fdf8286051471f4fad80d222827c9c0c50282529274bc2a92a7d38ce05283f1041e0f7c1088e331d2e37f470d867d266e0bc470782a92a664bec7174f718a0a3dea76dc4f301293a5e15a80a5041e08443a487430e7a3b6c99b8e9728b6398c7b88f372aca016c1c68f549d2f0ad47338f392aca54cc02e80571fc63eb42888e969db73e3ca2d8f929c6702943a1873d1c660ad476d4e339c66516c71b4edb814a1cf43a187490b0200c47ef8edb10164c54956936310d65134a07944529b6505ca1d805d2852164c048543ba8763ea2a6dc05b04fa0cb4047540f814a1d247ef8edb262a21aca26873d0e861a2ca07543b8bae17747d68f430e1a0e52a07c0a5282e503a7efc0310e7a198c3c88795262a21b4231944d0b0e50ec3458fdea8771e3c9b194290f2a21b4a268791262a3f7e3318fdea853017423d54178a0a141c730945d1d1d3b6e15a803110124f847749429028a558c04781c91db6016c1058f55282e3a8a76dcedb2853082c7208e6306e606340e481e9012201647224edb8416558c0e481d328520e2c0c683731db550a61c58e98a84f083c105804d03153f7e01893fd08c2136ca0794270a0a3f7aa13c67b28b651247f154138d9e4e3aa07cfad28b63ea2a04c20f0416062a99ed4ff10b94c662798466a153083c1068569038d3f6613382f09e5f083c108865721513c7633e84bb1d8713cc2354e8d8916509a4f8c05d055627c2713c2a113e3077404849cf841e0844a0948798ce6131c35e47eda7f61f8c40f847c8e0f083c1f383ed041a071c0f883988deb19dc26095048d1f1f4c04543438686095a183c2b52d3d02960528f02814f01640e5808a814b27c41ef83f105ee17842e780a5060e1a3c37a8707008a13f44e780a7015a389c3f68f7f099612cc7c188791ef5389e17284e115d6331419f8d4a939f173c02280410bc213f434782e5139e13846a28e271d5e3a342828eaa9c4f14ec77d49cf808a3bba43cc66b0e060aa43458493139d1c1e37a83df07e20bdc4f880a5060e1a3c0148e2310f2141470f8ec309c21fb470d866b009e3814383932d10d6138c713870305521a2c24986b69d870c1c05289f107be0fc417b868f0dea21e42828e1f1c460b940148e8d0fda386c0278e050e0e1f543ce8ebf0a16380275fc0c50282038a746c5e10b9e116424684fd1a7521e64f880a5060e0f7c1f882f70d1e17842e78e8d08b2138427e88789d1b122c3f68e1b0cd612f42538e271c3e1c0c154868b139f536c12b487993e2029418383df07e20bdc34782e50a1638040a0815115d51bd61ef83f105ee27c405283070dea382a383c66b049e0b9412b825b05265a8415483630d4a389c9e78e328deb1a3c0228eef0b9e178402284fd0082010c17284e10e0e13842e785e109fa0f7c1f684c90a0a34ec755848f1d661a64a8b83810dea0b2ca8347078992141469d870710df3bd42478efe8e0f010c020886f0d321c1c9e7486f841630041ef83ed0702273c692470784163004020804307be0fb405482cb17060de40b58d248d1f00a46fe80450086010472996911c961a3c72d87070d32132ca8b47079c82392c72983df07da21e2347c6690e060aa4428932d10d6141472a848f0d161ada183ce47014a27c401483df07e20bdc0a283070e0e1a3c426850b1d11213602e87030cbe0ad424b868b2a551a3e02e844b028a0b9401480c5109a1a3c7c18051009e3cac759823f054e095c3e887d50fae1dcc3ce879501c20594045468f828a1244347484d8e06197c15a84970d1621bca2e4707805214141728f9d0e060ad438387910fba21340278eab0a163a04a27956f1e86072c0eb8ed11c2f0e2c7b1484d8bc2173c27e8f2f1ef51c1e32f85e1041e175c2e785dd04224c54996825728f64cdc7bd84e1093a11821a1c7d70f2a558a183c307054e19aca7a87d70f2a02944f880290a0a0d0cab3945d00ba142c740434387be0d0c153866b29ea1f44956869905ca0fc417b87070922125442693bf1efd213634c8e17109a3e3a70bc05d054e1a6470b95070582213479f8697290e142c73e4e178b9e0f7c12785e107da0dec70b835f0da6349442684fc9c2f21347af470787be0a9c33594f50fae204c172802907e20bdc7d48707109a3dec270871908c91c1e7d4824f07be0fb47cc849b1ef6013c1c08eab06c614f46934343854e19aca7a87d50f3a1a640a282e5005219d41a180e3000a552cab3434380520d0c25e951e89c71a649df434389c219d433586990d7a0a9c24584b12ace01747bd4307814a0b944f883df07e20bdc1078211060e0d0c2719337009a19e413182c70e0e1bd24e7c1731a891c1e1f383ed0e461c341cc46f58b9e178427e820b0dea34946008d450e3e05cc75f46f589c23d7c7c78ea906c2) (q (ReplayFast.packedGroup 6 0x26be1ef83e714aa27bc195843b144d24f605283f107be091c32a9336920f19f402284bf1d852336b55816907e20f7c1f388cd048e0924178969d133a241c170893d1f0e267e2858310927b092472683e72d0238fc18189a0920f082c49d82471c96037c06a89af0a36232a466c90707be0fc40b488cd00860bc402080292d5a5aaca0a8e471dde3a741708e970faa1f5c3f5881327ba3bec2648cc310de14142838f071cde1c047d0490782d2233402196ad05523b82466d6ad02d2083c1088027119a0acc154893d016e1914483493dad5a08441078027119a0acc3228169014a0fc41ef893d09925ad41788ee908863bec3a18f0a927b0aa415980bd120f3b8477483bd04e5233632284532d5605a449e8273133e233448389ad135721bc7774907899214a405889b7120e3bec2cc89b2933f05a41f3813d016e26ec1a089aa927b082c49e84532d5a0fc41ef82f1133e394cb49848f135a5acc72356b58ca6191429286e8ad67037c06a89b10a4a2332b58c48d1f655ab677f96ab82d202942f083f10bae0f9c33984cb0d821a6434f869d2d4f0c447c38514ad474c1c230569b80820642b4bc0432d4d4fbe72d82e11e55394e9f78e52acbb05bcb2e56959dc20a947745403a806391ab49c5e10bae173c2ee8e5505c251eab48ce8906063d2ab45cf19060639caaddcb1f155a037c574550595462b6406f8acea8070b8477053ef85c23c7a9aac3f107ce0844106813b0a220c424d5d2e71355267e1078211133a267c013533785e21ba27b4c68f2aa93abe1e482cc9d4f19cc9ac4e378d3e1afa719c2c1293538be17886409c47183cadd4e1f9d5e07747534e1ba90615e2709c08f27164f9a40ec05b103a4f9a702c15115a13806107820b009a0dbc0fb81889bfb0ac47b4416982d23bfc71980a507e2083c1ef83e7042219cca0182f1048e4fbc6fe8e2f1c0a5a2c70f86bf04be0af40138e1306220c14aa58f9313de4d547004e059c5e0844107933707e20f9c34f869d0d36273c709831104be013418295071c0a38dc70f8e1b0bae177471185750a76153c6c153efa7de38cc2f085d72a0a1a7428a5505a7de0fc471983df28060bc405286732d165412b46ce4d1ea23d0c7c98e74ad17091c107821108a612c4013825f0d814fbe1ef83f128060bc4052867327de122c362825f2d13273c35e5427805600c472953ef8a0e084410783df07e2500c1789337014a19cc7198eef1dea391c018805d028a4fbc4108797011e0a741588ee51dd24fa634f93e8a7df3c1c2838ef50d224fbaa01ce33014a509c28b867307e20f9ca0196030621553677784911de954fe1ef83e70875500e71980a5284e145c33994032a0a1a7435e55058bc2175c28a54ff858e541aa22d44528b62b9c1908b1ca8b70c741958af2a88b2b8c581833715ed50ee68a8d79066e3592a13c6410149505e348937ea7d30b0435f53558422083428f813aa6334d540714f27a55e09f2719c0a51c663dc47934fdf9fbe12542488f7e9fbf3dec24d8f989fab00bc0158e4a9ee319cc04a86990a2e1af2793c1691dfd38ce0b48e331dfd3b6e1f883e71c1d38ce34c80a50d9e0f7c1f882f10cfe0f9c35f82bd1c1f142c183c30f0df505a605283f1041e0f7c1088169060e27fc99b82f11db527fe28289ff093a125c7b849ff9c3e123c70d430782d2122c052830713fe127424b8e0f116e394a707ca031c1e22dc7c54e0f8a0e0ad445b87011e3e39f4170953f0fd23e82501c8b71ef527fe1838169091602946fe8e2f1c1e1c0417082a92a7e1f543f58fa11c02141c70f848f1c3622de33e9318860f05a41f8820f07ce084499b83071bfa38bc70d8701091e387c2838e01062a050418488b705260a7ca818e12916f0844107824708a6009c1058cd91606306412f8d1f01be146c6c0477781be2b8a183c211041e4cdc12382b5093a125c7298f8b1ef61c0422980270a0e0134754814500563e2c1f8820b07ce0c5473e80c500ae0c245018cd9183227fc1318d6302ce05ac3bb8791011505a67198e0b056a3c9c183802b028a05a47ea969f116d3f560b48e0b1c663c9c1838211041e4cdc1238453004e01340a282b507e20f9c28393231fbe1e3c3ca92ad0f5a21b47dc84af1faa3a3c02b88951ea21aac9a8932b0a9a3b627eac701289a35e41848e7c9db33aec7ea8ed89f733ee4a268f7e9fc7015c02c8e85265639b27efc02b2ac6517404781c91d0a01648548e6c916f05140158211041e4cdc15a8fa51ef6513443687952ac6023c0e4805b00b2509c7a18ed11d56075c70b41699c1638cc7938307028a00ac108820f266e029433f8247056a082c3678fdf1ee21124331850b0a0a3a04062805728ba1e443c793150f364ab43d0846308c2225408c84db1e860bf437486a505220b7c12f825d01c2009c0c88eab02d205cc45b87769fbf382c7198f27060e0514a0b43078422083c99b8e591ca63f7c1838e609fbf084410793371ca600c433182b50e021a24a26943b10d239549b193ee860f00c41834f279c163c9c3808fe31c96398401783078a0a39547ef83069db719f476d4fdf8a163f7a7f1cf270e02382c15a802b028a54142828f069e4f382c15a8e33014a4fa40158145288a53fc7f1945b1e4d3f8e1ef83f105e2082c28284af1fc630f46a180df0a36376aa22c68b00ba) (ReplayFast.packedGroup 6 0x38147c98fc7015a2254040819500fe1a9442e82fd27712176781800b1c0a0154389802b011e1e3c3d0946c851722540528055015a1c4c78183f107ce3f54501808f0f224cb442e828b10cb0a34187485d9f3a5a4c4288f228517226405687131faa3c0c44a8a032d3e029404082d1051601e405680550e263f5478188951406023c3c793630f224cb400c8f2b1cb63a2476b95752ace3e4c42e8f830cde3f1c7e788651f95280e052800b1c0a122c7ce849d1405381624b849509223ecc78e8f829c0339cca068f329133020405687131c0a4e44056808102a22b3c1908ae0912b0204052807d112a0b441f3807707e20c3c02a800b0e263c0c2828e5311323d2c78c8e4d1c023cfa729c4a72bf12266052805511323f1c7998e611f16380624e956491333f549c880a500aa02b49f387e30f2a023c761830b197a394c24e93ee912b029403b807d00f6015405680811e06226416985051d661c4c70088951d1e3a2473a94891cf922566fe878f0f2a4ab4436931f112a54647e3531f9e963d44a268f3e9d67129c45f4e018e263c0c24588bf284e3b0c759849d11b63cfc7678e01112a3aa43f18795014d3acea138ed71e965a447c1849b1d653b0e744849d1cf93ace7618fb30f1e38040538eb29bfb517472349efa63e1d6a45fc4f3265d2266052807700fa1c4c44c850529bd22661f380a500ee0fc403e830f015a020470247139e060a4c45f940311324d5c70d80a500fa0a4c45f940326ae386c052889900ea500c2f085d70a2a1b3c45f829307da177444c89ef056a0a9c795867f1c36029400d800b271e09cc1b8838d0e2527be15a8dfc917f510414986730c9222fc36287670a461b9245fc8bf1c16510434f89eea8830a4ca4c4e1b8092386aa04c04f2811500e45f8e0aa6af3b841578efe9dd319f42334ec9836e07fa751c1e7016d386e33f82ef04e122fe70d8ee500de22fc14980a529ae5a5270dc8bf05363ba245fc2931d4607e445f838d1c364d5a763c4f92741386e3398e36917f3a8c0f681f90526175c2ee8ec7117e19cc25c8e1b26813b1e45f8ec91d8e50ec14984cb280550ee0a480a4a807500c05d4ec785263b1a764c29300d601bc0388ec7917e175c2f094409d470a4c2f085d71d463b1c035806f00e201b4765829f288d3b1e7518293041e0834052803f017a535c7648ec7038e0e3ca1d4ec9ad3a0e2c76482a91dad535e1779696a88f3b5ca20d49b0a2950ee2eb85dd097213342ba4ea39d4650560059403807e0292751cea3029e029404d806f05261b1445f4ea3920e065414985d70bba02fc05b84c9099612cc037857728123a8c14f8f831d663e74a018fb29d4717742eb81950aee3d1c7a18f3f1d46500e2a8853b039e2f129eed38328ad12d616384b4a79b0a7418181d12ade4e2c13c538595ca037c584537d809613d49d0533787e20f7c10582110206041c02482f29f43124423c4f99829e00fc05d4f87841e0844124807d004d3dfe338803d270a4d7a7adc67909693cbe14b808e9dab013c0c84ec3a55a09e2725c60f046138be32f82a30d6d282e2fc840d0eb527be14e8f5a939f4a8c21b48db893a127c7bf48d180fa540a466c59103363b5245fceff053e3b9244cc29d056a3d2a437ce970fd31fa41a347dba88e226a3d5c30528824f9a0bcc7ab02f1098633986c082d3074c2a8937c815b02947238141028a39bc0358e0a814b02940b48907119a098424584cb09661f6c05682bb1c8e3bbc77f8ef51dca05043318fad1cde142c78340ad82d2098426480a5120e233405a80ad09160a4ca048e471dde3bec7708e9d006e535a3edc0a502d2241c4668261016602b41f8820f07be08443ed8027048e0bc4a0188ce8fb705a413084b30992029448388cd016a02cc245829307e20f7c10588bf118a391c77a8efb0fb60bc44f780df11a11f6e14982bb11323b92130c0a502d2241c46683f107be0f9c3ed886f05e2098412f825d0dc2091c16482c5139e3cbc32d84531c5e10ec4d5820f0422236c5058a271dd202bc1d3891c9c5f02940b48907119a0f7c1f8886f05e2097c4e78261048e3cbc3ed86e10cb6114c16282c907ce10ec4d58a550682289a437c0a502d2241c466820f07ce084443782470cfe010c15d82c904ea009c2298e2f252e26ac5138335139938be2298907041e084471789ab11b538be1f883e7029a39bc187929713563b94181943a90df02940b489071dde05a40528907119a0a4c3ed8e471c5e136c1f883e7006e3b8417095750faa1e7475f886e9c5f136c4f7cee11dde00f433896a32ae921be7378f870a16141c18882c310dd26be21d94448fb702941ef83f102d21f6c0218e2e927b26bc49e848f09323e624d7cf7b1f06124c7bf493dad623e723edc20f04221f6c3228647004d1f6e0528169120e23341f8820f07be084449e80270ca61f6c16493368fb70844107893d004e194c05286e91c8e0844107893d004e114c0528169120e233414985e107e20f7c2eb83e705be0bc415d82c5135e1f6c7bd8f3f0d1601a4b5389071e7e142ca788e7c935f114c7a58f9d0d2e01a44d7850b29e23a224d7c4530bc20fc42eb83e72d4d1f6e22983f107ce26bc1888f8729be27bc2478f431d023e94a2787010fb63e824d7c45307e20f9c285830f135e123c7a18e810d1a53da4d9c0612799))) (q (ReplayFast.packedGroup 6 0xa43898e1f0f224cb431c8ea91e3e55547af46399e06000c13e869f001602949dc830d0ca2004c339887909f20254078877505be1bc40248047009600a43898639028637f442f46398e2618e47bf8f228c731c4c781808f26fe1e4431b8695262a4cb49af8f1f0c723a8213ec27d0ca23c0c00187131c2e002c052804b1e7e3d0c24880291ea2225434895411ce909f6328800b014a012c00187131e0609dc02d8a031fbe385c44a94df1c3e1e3c95693e704fa1a5c7d24e1f801602940238029011e02440a1885f03b23a1270bc6cf0d323b6a501c2770ca23c0c46d800293ff1a5c9eb48db801617842eb88790d32145444ac3f107ce0c440528211041a052c09d465180061a743288f0290cf19c4ab6485d8ce253ca40ec81d152205b4554481d82e605bc54347ad8d3a1946339828b89621af2001c0810e263c0c1f8820b07ce0a2c001848b06da3bfc24b849d11b613e47bd8651001600a4023804913fe3aa478f8f8b0a0e0c5433287011cfa015c0a1830918322174045881d0f221e3c79f932d0f5a1aac9a88259265615340b381a31d9d21760e481cb2a3d194622987131e06082c1088f871d8e042479f814b05be0bbc3468e7d1e3e219c01792af10a109d61238049004d000e0018efe812719f402587a080070a2c0408f030006114c0498029006200bc0168f871c2e09d2049c0030a0a0a2c001809308a61c4c3288f870096011c0248f8b0e0221740a185071cf919461458003012622543898f031c2e3cfc328805b1cfa050c501808e9c2f19f4a924a03a9be280a44acf0309f21c4c005805500fa01dc9d0813d1ca6023c79f955d1cf9024e001828b0e263c0c105821108b2024c44a800b00aa01dc27c85051d8e042409e82df05de023c7bf968b1405225600185050126198c22c800305161c4c32894df112a015c5018e138286023a501c78f0f2a4ab443694af263d225673a889500b62282328c14b26a9024e001845305163e1c0238093028619442838e6a8ca314142298f8700921aac33187130286225450186890e0221ac436946b265a1e5429d86510122141c7f14dfd9ce65334742485f828639aa049c28b0006114c7c38049008e198c389885f012651342828eba81271c4c00184531f0e0a2c02380490cc6217c04987910f1e4c543d688090a0a114c7c38049008e02041f883e71bfa0c5446882d507161aac7f1807d08b251347dc8ed9095e15349a84dfd821a280a049c4531f0e011c024866310be1aac047809300ae07647f185111407513444ac5e10bae173c2ee85072665217e005886b10da4c54996879508c6023c04980590392194474c838b2152387a328c6511c55217678f8ea90cca3e2c34486b710d621b4996879526a6029cb474639a6d618e2328c16f04b118e67998f391e6e1b3c386867b271d09d678f8ea90cfe386c177827506de0b4a001c28b1e06000c31c8029006200bc328881789f63bba328c20b0422042417794931e3d18e678186390ca204f476346518c7219443898f030416084427c8ec70296042474082df05de015c791808f0fa621423d0c4fb08dd18e678186cf0f4213e431c47a18092002c38982df01e21e8499688511dc11e863ba881928b23bd23bac211041a017402d80571e863a04186813a8c730124023804b0e26082c083813d0c721e44047805d00b601647bd8eab1e463d0c76886632ada385a31cc7131e064cb431c8ea91e3e199412c86e906c619ec7c74639a62a3c0c3288eab26d63ea433d86e880070a2c001813d0e263c0c105863900ba1a2c3ba84f91d8e041c014804905be3ccc428936508f11dd634587131e06082c380877509f24e8408380290096012416f8f1f0cca5a623bac68b00ba1c4c3ba944c8c731c4c781820b1f4a13e4763937d020e00a40248f7b05be3c8ca26933110a1000e1458713041618e412480030ca23e9434487010f4251344368795011e024c02c81c91da20e2c7b181d727e23aaa3d0c7131e06083c1088f7b08a2012c01387a100aa54e2328c7132d3d000e12487131e06083c10582110052000c018802f10ba1c043d094a5102e01d4013845129b60bbc32847a18bc2082c2eb85cf0bba0844a3d87a11ef5217610582111f161e8479948178416084473e8e730f4313ec17781088c731e84783868d00b61c4c18287010c724f9a3d0c28b0e263c0c10582111e863d44380940f1e320bbc024865189f20422145c7131e060294056800b00aa2254145807500e61e8450188170ca239347a18ecb00561a2c047878f0f2a4d8c4369453263e3c747a346518e26029414580750f423c0c44a8a03102e01cc02a80ad0d1a2174a13802b005a395472286511cc239047d6920d0cc23944a038e6290bb029402a80ad0e26023c3c792ad295e0c14389868d015a4dfc7d24817814a01540568e5b1e963f1c0158e128f43142c14546519cb639147268e67092e217a145c895014a015405687131e060a2c40b8f9d1d023954062885d28ba1e3c95687a1289e3d0c08c82fd06123e94781867f014a006c3678651271d2176245849d117e3dea40bc0a500aa02b4389885d092e1a2ca9b868b092e1c4c71f88171bf93a2626d8e058cc6118242ec0a500aa002c05687131e06396c744802b1c0a023c3c792ad10ba3b5c03c8f4b11331a5c433485d9e063a2472d80a50016) (q (ReplayFast.packedGroup 6 0x17e4b305213a59217e49799660a4230fac17c520d882e0892854c25d05a93f8e16b82f29fbf0a9cab34fd59cf2581a7e7c0392aa526ae24789aa9f97016c9e64e2f8d1a38ba713c05b1c4d27c624a89f09f8f179cb104fb9855255927d9c03d299d3ea602d92b89f4b016c90646eb801a1baa7d0c4252c01175e33785d69f3b0ca4a2d4f8f80ba3e827c5c4072cb93e1e04e96589f071834b4340a7805a029a7bdc4172bb93db620295b49ec71054aed4f5f807255527a8c2a92a653d2e157940e9e8f00eca694f4380c2521a1a4c2450691134e22684d29d8710247614ea18c1e3a82715c40d1c55233603888cc9e7f01a4ab4426f8d0609ba79cc49b27f93cde01d936a9e671064ac84f2b80f654b2791c29f289d3c7e21693f69e331bfc34883091e0f1b2c37b4ef5a4261cdc39f873d2421212e105884a9d0b186c742446f8d0211ba772c4531f0d3b6e02894c09db30b24ab94ed7898a5212768c07d26a13b3e02893ba9d8f109c950929d1d8d3b2e21696709d8f183c750822f0e5606542bc4ec38bee5a1275dc5ed080a169431193132cfd3aae307889d25424a74754c2311d4f0c24b1d4ea1884e1d8a74ec40d0bf21eec95282172baa4ad274cc5f102da103410b4e8f850642f2700c5f71c013a162198139047915b6353856d09113a0630386229cfb1064afa4e7981e658da73ac415041603cc96385cd045139ce30285ed0c4539b60e194788327064c1174e6b87ca399e1ec82f282f3031401981789cc718340cd822e9cc31824312934b10aa1bc495093ab021a08c272dc61b1cb304a49534e558c46394e9a387629ca310bcabe4e4d835e10c41cb4e4587d60f6c12e82f29c830c4418a80c72b9d38fe20a95b106f538ce20095ac9c5717e410c4e1f8bfe089a70bc78d0461380606b82189bfb165c6dc4b238bd218924ffc4d509e2178a4d7c67b282526ae01886630d1626ac04887910f1e4c549b184630b0e50a24d5c68b0062198c2cf859327da118a46dc05b295d23362598f9890bf4cb4a34446f809e11ba389c03d0ce2118a383c677299509d6107821104e9194633d93e28bc318cc3b340a180f615cc05045d786c60962084c67d2a7502862b48706812b198c24c88a08007000c04a8e0a81370f2c1664095812a026c035943a81373c0c084809b014201c4483828a81435054050428b9dde3bec2468ef481370254a0a81090e263c0c05083f10bae0f9c2ee820d00e2026c037806d0132025c187857719a6522c46d4095a82a3c0c04a80a18bc2029204ac095282a04243898f030bae1774038806f0142027c035806d0aee0a2c1f383f1061e08345688a8b15722b740cd88da812b1c4c0848651014a02b41f3806f07e201ac187885f012a01c42eb85dd00da15dc781820d119a236c56b809d1645236e76583031cd92336483893c90bf01c42eb85dd00da15dc1068af915a22bfc55e809d119a2a3a04ac651014a3c0c753807101291946a0a885e861b19c418643778ce200f4328410986ee04240389415014a217e2f08f02902f03dc3724637817202ec0fc82ce8213000c7059415102e18dc0848f0307e20f9c48385e105160294037806b061e217c0358e6e90bf01bc4d58ee529ca0c0c04c8af8902f042477f47a180d227fa186c03d061919469b5836329b118de26483768213000c08484cd1c15042678186732c063c0c753871307e20f9c188810906ee01aca6f86370ca21e8404c86c48f4302b41f883df15c62b4416482f08ca302b41ef83e705be1b1404c82cb135d18de781810900160ddc2f0c14f1d8d0dde0018e0a84fb00f4338935e82133c0c46d8f030ce65a2204ac5e10bae01ac28a40039e0602540848651000609f4aa6428b827a3b1c05641099e06000c33981090d3a0a2a084cef5012a000c107820b0c6e00ac0168109284e3f5472093f92a3a3964728819106ee1d1c73141099e06000c04a8637005e00c433981090f423c7a084cf03012a18dc018820b04220bbc40b81088c6f017404a80030e263c0c10582110c6e217c13e84f91d8e052c084813d05be0bbc047878f26c638047bf8e7d281a3e2a501c2bd1c35217e31b8f03000619cc36784f90dc918e600d93988c6f3c0c00180a510be18dc36786990c7201d476d46398d321b3c1f883e7060e18e4a4d47758a2e1b9231cc2bd2722145ca19463780ba1c4c056808f0f1e4d8c9568f03000619cc31c87750d3e4dfc31b86911cc2559c70082bd0d7d217e78180031d4e017438980ad011e1e3c95686730c72580c3bac4712d1a537cab4463980ba02b4047878f255a029403a8f0727ce3b92186c461260e4d7a13ec4bd2bf1025600580a50092011c025802900061c4c78183f107ce194413e869f012a0c3431c831505220b043ba805d1406217c0eb8dfd012222543c793631c0137f67c58e7d0286540242fc00b014a011c0148ebb10be505a501cf6d1cf21a44aa0489590ba075c9ea87d68eeb3dec7558f231d023d8c33881432ad918e6105800b014a012c02386511e06000c13e830d0c72052c27c810705be012401487131df63a7477094cd1ddd18e6781800304fa1a7c43c430d8d3e002c052804b10f23f7a04ac00304fa1a7c328800b014a012c78188791fbe3c0c001827d0d3e002c05293b9061a1944339887909f20254078877505be38cc02480470096) (ReplayFast.packedGroup 6 0x4ff69fe96b91ad95a4630685892d215afe20595acad7b17c43aa45c38a82170c27256bb8226388ab5cc329063e34daae7c8b30f9a398aa52d29d1d41505633f92faa76f4edc60b80cd063e301a9dbd3b7019a4ff29dbc0cd276e505469b53b7881e4edcae794a4a76f03349db87c3115256ac6c256b78c16156ab5ad2bd25695ace21692a6ad6305b4b0556ad876e078a94ac42d25295aae30d92b2aacf564462754a5884a0d2c18f94a4a983530495c54a5819a301ca529566ad4f10b4973568d8f865a32b51d6a3063e0c9466556a399ae0cc468e569f876a24ba969d2d3086d064e3068192ab1f563c0f256958be65a529d8d3b100164e8a9b5d36b19e20cfc6e9569d835a51e2b4cc23b19355a5e2f983ff2d2b05b410b568583665852a35d46b19e20edc5d953d5a7aa5a12b49c16d2cb5516e20a826728b5577620a82672bb959660098025031510fe216843eac0f183c213834b07325a3ca99c72b032a54ca737c325067e3632066c0cd085e39baaedc5d32bab03a406754df881a38029bfd6590f913f663978e229e7710349604e6f819a10c49bf8e6f1ada326cac88dd29cdf10a40664a338ece0302066ce6f2bb64dfca6f8a33146e033416b813d077a0eec1468bb31fb233c43b596072ba939beaed937f29be28cc51b80cd06960a3414782832baa5a4c67882691cde1db479d56918a5e064aaedd37f29be0334b4895db01995a46a278c9aaa5b109c307952d2c75537e1dc96909fb31054a6f8fd8ad2757543a887530cb5513e213944ea9cb1034a724fd99fb202dab48d47701995a3e1a58396acb31ed40f140cda6fe59646b6832526fe596467883bb01995a36454875cad0f08e403992a6acb30ee40665573882a061c07c8220a9bf00fc05b4e199c320acc71454d98b8e172c28a4e6f882a5962144c32d064a343a066d37f082a04f421d8a37146635b4ab9968704ba0d2c14382891ec60de4b4682d50cea536464d80cd02263fdc7378e71028a537c1fb907b0cb6011c386939f02b20e6aa6cc34b1ec6097416a8675082a0de49bf843b146628dc106967929b2537c6e785b31766196c2c9870d0e5e468ab46d37f2d0e1054ab98287087635b409e82c32d1a326c066811321a2432439f8e22ad1b097420a834b06f24dfc21d8a372cf2373ca6c8bb30b66164cb45c76b23495366106834b02fa4acc2ea94d8ad0f105421d9685ad0a35b2ab9c415087635b45198a372d0e097416682cf06960e641cb8f6306f21a6cab9806d0e1a19d402080270cb60844a6f5689807e02e2b43c41508765a161928cf0acbb4a743b0565984d219d41bd4f3b9ef23f4c1568f3aac17103496087c32c1558ce03580bb001b003409d562b89961b12b10c4252bd9581e0418e3c86d70dac1fb5601835e580472655538c3608e4aa992a6ac030e6c354829100ea08d2afac41504ce061c1bc559188465642aeec03f05e1576e16b8139061d575609e92c7299e084400180ad004e1b5407e9336a9b310541fb94d9030a4e7aa27c2d7061e4be408686f1289e392a71fc2691c7d573e216843aab6b01bca5055b180820dfa9bfc43526fd564637993d7289f4a7cb1d537fa89e4dfc1059569258d55f63058fa0a58710cc961545b81f20bc2a27c4210802513cabe88a9100e0ca4a2d8436aafb4f54200957d26fd560604285a703c955f61dd834b1ec61c543ac87570bea17c436a8deb01fe5572ab9c34d02b20de2ab6c4010eb155a63b58f16aacf31c49eb8d1caacb185c768555d84ba0bd2aaac3bd1d91554e0d38134aa9b098c1bc553b830a0de2a9cc3ff1c01513e1de944e9e4f0194793553780d601cc0fe5503a6ae22d2240c1b5090215eaa27d503289e10841a5842f066a500c1418e8f073239340ca872b18e2183ca99cea12a5b4a7c11755259d425604117551f8b92176427e5519849a505aa81c41526fe060c9b5825d29454dfea2782d708024dfaa80d63b2c56392aa79c1b11d094dfe1a0936b26fe313c96886d50bf203443ad94f1a5e638aaa72d2a50f7617e4715875b01a21b54a7454df8ea60b6c1fb53d78c1e4f5a17dc1ad05f5536e03580baa81f03fca0754d9882a0fdc1bc8267273d4ede68e92b9182d04d609a93b6a9af17e43ad54d3884608c2a2ac13728a9533e107834d258553362fc840d2982085a099c5ad040504b6099812ca9834bcc95a54af8e420deaa52ce9d0f8d524e03c8290a9171c841be548982fe061c01354878e420dfaa42c3eb062151ee0d78e849ef73dec0c1837928db1a0c390546b87660ed45bb5469883a107c640545d838208e2a2dc3b51731513e19483411b19511e2f288dea8830fac1ee837a825b04b4013543b82fa009aa19c7192375277e4ef89e30cb550a63db880495072a0c542865aa84f1b646a45417869a009aa0ad2b90f8622a4ad58dcaa81f17fc114540782fe009aa01c33b066a332a9f7c22527de089a9fec329066a34729f8c801254a38ca9f7c04702094f8e1138225008e4eb2066c0cd27624b429ebc113046148469088380a7ab0cec1948cd6a79b1b5c8d953bb90024a9420095ad1bf14e6613382f4a7233c54963537f882a0ca41a0936b1b1a09747f1537d86de0bd29b5c33b0682343a9abc807086d4d5620f8230a6a31eec7005333883203fc17b532b88620fda98fc6d72c654c1e16e8e50a573))))) (q (q (q (ReplayFast.packedGroup 6 0xc9418d8ae6af1f56b46765501a53a4a8416b842f2a015c7e0949672ae33005c0058190aaf310c472d4af1a28e55e48b9455b8ab64bf2144c28908264eea144caf11cb20a246478c252e6a2e9c6da971f19ca5c64b8983271ac15c666da8d2b2592229c3c5971885130a241d180c0af1b22bc7d05735878203029ddc42908810a3e14786f906250a269dd828895e35c7c0d08b392e6a576456f833315e15cd60d08b3916020c9c56f54d7881a1eec9528e2b29ae0344b9a578b8b26066ca038e62af133e84978931e9cb3186c2168e58ac1b0a0cb065787a5e21d6a1c2c3f7070a0c3abc2c6830e455e0e37791bb2e031c6cb8048958062225231cd7670c72196a006c06b001a02e2bc0c0f903020882b97c01d002e04ea31cc639004204eab91c2cf059a02d435e545d8792098c05482cc844717fc0c08222a81f06a4b9153fd8c3251729b5c419281d0a260c6972f2215068614481a126d50a269fe81a12bb20a22bbfc42d296d4f5e21293d6ae5f5d3cb978b4eae9f05acba753fd83424ff29ddc3c122f91ede36c87b683430a4c0d08341019a36d41fd93bb2e49088e07d8222aefb06bc0ff577b83863a12bbcc4010eb55ddeb039688ad3b04d4b4e8026a6df1a9c9b741a1834203346cb97758e365dce37791baacb705bcb2d57718bea4bf23dbc71b0ead1d76203875c86cb1edc1b255cf884e573caf656f18c2e5bc2a99c42f0506109c3078e8f2a660e620d0c1a12dcb104c21e549d88265272a13d6e50dae509ab72d6e51aa95dbe14183c31c995c9e2029726aedb05cc883576b85e21b3cbb4c67f0dc95d9e00f801902755d5e12797358daa0bd2b8cce991b595c0638c8dacadf31034b80484581fa0bc20d0c0cd2df233945fb840503422114bab97192e5233c2b8ccc5f17ee5c4e21584112e255be642281a12df25d5c066976517c6323c64d9735080a108421b92bd2e315d96141842f289d5d8e141842f25f15b7621096dcaec312cc05c575f916a1d92baec14520595d6e2fc9748aeb3050c816575784760682baac01d001e040aba9d2a1253a5402b7cc8452df20682ba8c13927555be62089732aacf1d9caec47f587f65c920d2c4292c110686b7c80cd0342305c6b0974b1b0906860d08425019a309464793d70f8e4a943fa41a18342559c5f141a1884a06849eb92ed0f8d0686ba58cb2800f069400381a0adf35be40669751182e35846b683ff2e515d4619480cd1862365cba58dcaae9f05bc623574d880e4c7aba5d70525e6571a45ac40d11695d261d392d31ed922d645788b525824d5aba1c24704920b3ab7cd74317ee17e40668ce5085a5d241e096f916ed5d269758844ae8f00fc08157458c7e1beaba1c845085a1044b04574186a20e6ab9fc42d08221102b9ec5f92df15c962109724ae771ffcb9cd29d2bd95cde950929d1c9658ec08686f106315cd61d48c9aae6710acb04443d88520efc21e57318d3a196ab97c16b02e62f1a972c28325c95cb62178283077e5cb43e688b31d4258ec39586f12bad5cb61df84270c1e392c117810d032a5c56b8a8e50ae570c441e1971587d63a3ab81c42f2e2921164229703180e0cd46185703819a5c0c6cb83351a555c0e20697032e531084b93d2ed10025c961d48436a5831034960572386a23a3a422c8452e431d9cb8fc3bf01811fd6ad58dac8f6f1edc3fa478182ce05c43c04845908a332ab8dc2f10cfe5c6ab8ec67904e55c6e0218272ae334b5c6475717aa4a227496b5715a5424a74a9283eb2a015c4e16b8889115e1f1ca8057118f8622a497e570fa5ae5c3697895ecae1719d435f864b0e455c2633c82f4adf35be496b52c18f764a94960970786c24ad2422c0cd19ca1c6c4225705880a17cc0b98216ae075bf469b4889881a17e43dd92a5111154062139500ae03537cb7fd2f3263d5bf638d94c0911338ac444875aa98f0144a6356fb8cea1c8ab7cc8a70f163db2b7bc00f002e02dab46c5f9081a5a347154e6f809253ba144c2891cde335ab7ac04d02155bce024804706f15296a5287feade3145423f852aadaf002c0c55607802a002c082553b84c654ea9dbc60f084e08ba725c4271c9503369db823b0199555e20b9556a8075b5c0218378819b0334ac396070776500ab03d587019a5bc4b038c71066a326ab03d3b7085e581ab78d587019a500ab03c2832c0d555e0c195572c6d5bbeb7785a70b3e377ab77cbc70b362ee2b73c6b12dce56b2b76c76b22f95bae207939aadd319048d956e78b3e1c64aca56e58dba37ca2adc5bd0ab55b8e16e80eb09ad5b7e27c8640a807500cb6f8d36adc31bc40868312adbf0cc467856ddaa061d92b6dc2dd2c715b661258249062156e6b1d84270c1e56e2b6bc3792d8609c2b6ac67f0dcd5b4e33986bf2da3192437356cf837e06e401356cd808e01241bf53fda7fa332c19c8d0ea7fb0cc419f8d54a76f03349fe93b6ad47408c80c8299202d4ff6b5183c527f95b2e2cf8df4908b53045fb4557908a155ab64c5330bc5553620b81872a99501e3e487b503c11bae20b820b0bfe52cc42586eb280e4832b63c71502c6596a531ca6314ce009ab62c20b11be17fc5335557ad86555c1bc56b9913a1d6a9dbd6b90ed610a49db841708755496307842725424a74a9256c386f21a0c1be56c18e5615fab5cc0cd01824ff2995c34b2655) (ReplayFast.packedGroup 6 0x39ee3a985df07ea17542e682471cf6114c44d868526de3dd244dc75307e60fa444d8f61289a3dbc35193230df5226e22987530bbe1d441fa85d50b9a091c44d936f0cb61a8cc48873f1f296246a26873f1fc93fa67eb944d1f11226e33f868311361a343a28f569137226c3a28fda9cf70fcc1f48fe91cf6142c1874e7bb1223d9479e850b288639eac49c68b0d1a3d12c48c75331221a8437d58918e7e1d247df85e11fdd623e39f8f589eeb623c3a4873d1ee9623ec478f671eea4f6439b8f72b11f1d14c47873f1f7d623e9ec873f1fd53fa67f48f651f4e51343a287491efa3eac9ec8f9a9fd3623c7b787491f7617847f4588f8d161c04a2686b70cc2623c9c68f40b11f4e3479e8f570e924f647a4588d9f3e3e142488e28b117198c3308f90b1131a5c14a8f43255e09f2c43c06f057e02eac42c2e326bd42661719098b10701bc02182bb017562063178564b0ff1b5c4f7587d8db21b74596587b882608828a2d6a3055e0a8c8a25855884217acc2a58798b2e179c74058778de64d2ac3ac40b0db227bac39c60913dd61c62088888b0df18542168238b0db00c4334846284b700e4337825a9cdf0dc4737542b80da0104a15586b87da0f9c1cb58699e863afc3ce87dea89700ac14e944a9e5f00bc797586780b60a7404753978d2e4e5a438c4e1006e21c44455865807a096abd1d7a32c21618e3048625268e3a82c30cd4f0dba37b2b8cd7192c85617e5e48bcf0b2a2eeac2ed4db0a29394e3038e52b0b701bc14856d7802e5b5aa31c5a50b751886a318620a7fb10b49fe58598bfa08a2908c41504ba4842c2bc5f90c3e4c4495a54019e765004117585588023a04bf4885710c24a944039853aada1cec21b4893912655b226ec5970e3217d429786052c4a215442b8835254a15043ac875507a213743fc5851882252aac27c437088a16eac26c4272bd95b6e302858b0c4558feae3871f2c7d5b6621297e8935701744d549f1805e27c2a07c3c3281d10fe209843e8baf00e42eb53e98cea4fa2b3fc4052cfd598e09896da87e30fc400186d507be0bda730c4271cc13906b6c8e40ac83183cb3148ab8c1622aaaf2c4192bc952d60ca94b4a5eb112497a49ef8bd627ba03dc07b2c81569e21095a6b097612c6dc85991755612e2d18595175d60fe1ff983eb0932cf42c68bf49c7f19d471f4eab883a3aaa9a4c6072692188ac18c5693061611e2d28b54b08b102c3ac584388120862c20c3d9073551ce1249472b07f4b4c10c47c582fa1f124adc71912b560f6979961cb077107c731529b9d3a38ac1f5929aa6d3107c9b458398c12109c72a54d38226534ac1bc4a90b6d60d630e85b8b067185c2bb548b8ba2522ac18c07b091160be355865ab02b1824b3357d190ae189283dd7d11fee051483d57c3885210ea830d7c308d141269269049302a4182c16c63f09115e8ebd188b29ca7394c312582b8c0e5842c14c3e307b20deac13c1830409007600e800f020960960ae818ab037091cc0d582388424d2ab66d6cd2745601e03a9806a65708349954e199c320ac415a8f6ab0435224112581f9d3a215ac0ec78d1c955eee1ff8218a49b5eec91b84912499606e12582f2b0331eec4009817884210dac0ac48f20a95eee24b849d24555e9e2f485e71af55e56bd397bb06765e52bddd7bb1571604e33f86ecb0231b54001580f884225f23e2c5330f8960361948d16b0171eecc04c8570b75601ea509510b00b165c56d5803836e5a3ac00d61d15755ffe30e95870ed55ff69978467269a1a041bf57fb8c0e1892bfcc6090c4a598c42a57f7afce11a2bfad7f5175e16346e457f58b32160c5d857f3a6221d62418c83110095f0e02897c2afe3162c2cb8cb0afdf17a42f38a5cafdb2674bf5c33513515fa63038e54afcf105c0c3804b04415f962f685e71561546620b951906fa0dec1239488afc7109c7e157e188025a92befc4232f955f5e12397d6afbb035c5e957dbafb2234c18e88ceafb30cd419489bcaae3319c7618bd8a9cf19fcab847c5869a539a116c6090f8a08b2bcacabb065e5e9abc7d7952f1d57a62d095e8afaf092416657d58f763b0aa1dc041287602f2be9c3a3086d5f460a181411fe15f3e99b80a4af3b1694bce57cd80e2010c05d57cb8c121f1411757c981b203545ee579d8b165e72be3c04329b55f160fe836f04055f0e20a804b009e4842be0c4890c9614d2bdfc1b10b5a15dabdec07300ea5a3abddc33518a15ee657d831d15d55ede06b8bfeaf230c7c6b54cbd997a5e42a0bc41704164b7ca0b83f6a2cb0c241819164af4720ec31257938b2e16845905791af265e44bd18cc0af27344c668833115ed32f665e9792af6b192c31f8720af63091c12697b096c316942cb8b609d5f097475757b3af6a5ecc194833b18a55ed655e8ac106462ae2bd9cc77064a315a70fc0f51c3d5ec632c8647295d5ebe719840125a95eb6952961caf57182420f8e16af53165c56357a798ae319c1988ac0af3f1694bcf57a588463f0a6fec5a11bf95e8e18d831f15a95e862cb8aecaf3f165c5d756658c12107cb32548b8bb21452386c37d0e1a522abcec59717895e6e41d85baaf275e4c571832f15a132f619a8329067632f2bccc5a30947021425156c386520cd45bd548bad86522abcbc40b1a255e562058cc0af270c741918aceaf23)) (q (ReplayFast.packedGroup 6 0x120e1198269298e010cb8e845900da01bc245863d029e02fc778848f091a3ed40fc989284d30a04245823307e60f8413480bf029e3bdc241848f1de23b6c48382f689070a0422c806b003617543a985df0ea2091c2418f0084d3116403585d500360a043a985df0ea2091c13486831f3e120e33c84830cb51a0e22c806d050201bc1f483ef0f023d940fc868284d311641f4806d00de0fbc134848f0d4e1e061d183968d4f0f841f7868303f207d47b093d906f91a0e140848b2a5239fa134c45900d6175414085df04d23c04241c6990a2909a61f483f308b201ac037830f012e006c11987530ea2091c32d826925ce32f222cc0430502122c119848308a21914326827308b239fc3608fb51f3e12347c24459891602f432683e107de11642f093cf1fa63a542288ef08907122c119804301760fcc2ef84831f32053406744838466010c24580bd07de176c12380271f3218f4a1d81a902c10a062458281090608cc0218071017a5f3422983f30bbe0fa41f785db048e2334282814d062a033c46880270c7a50ec3e28161073e07b47ba463d84660fcc1f0826d04e619fc17b42818c7a60bc14098971f0918f6140848b093e54a43a88f810ace1a9c7ca45678e7e1cdc7b098a31f21121e39b8fe089070a04c4b8e1c8503114c3a98751048e0a0432d8487048e1d443a984530502196c35185d50b9a177c1fa936f2a623a2c24c849d091608cc1f983e90ace385471c8e310906141c18c8e0306160a7c3978cd48acf091c3a8875308a6196c351953104660fcc1f785db00865f3413882df0ace4f4ca1f8161004e57fc08f4567827a3eec0a68e871e921c0414f80610f551166a1f81f906f90a067458499093a122c135c6830cfe198c224850704d6015403e80711c2a38947168e351c061a342828e310d960c2c1408eb31c710a0612087090c7a1f94140426b8c7e141c341867f0cc6112422c85df07c217342448505311e010c026804904d638947168e351c0638c470382291bfe13f4c1885670d121b2c29f84e1018a382471c8c3f1b4a295c02f87090f0218f2c47c63f0912141c341867f311a389471a85670e6e38e2c46c45304660fcc2ef83e1048e233405e80cf05ee009c3e2826c9d1760bc780415384820d5405e81c908920fcc2ef83ef0bb605340a78e8b1cba033c03080272876054c0b08eb502f24f4c29d8fb4b05f091c33c97309d6f3adc76855318ea61d44229982ea6e31d4cb6a86e505de136c6ff80371c0908ce9b88233057a3c02a36c3e107d218cc21d876aa86350c40485371a6e208cc15c945f31223fb2a2fc75128d94dc611982b90e8a626a767c04d2a613ace3a886a6846708cc7734265891e3cda119c26504663acc7678e3c8d4f1a9c2b387349d9f0efc3b44eb3b11a517c759849700b64dc2759d45f255a21a43f187950fba4c54c46823305263b3c75998a33116016cbc28031093a118ca9a944d0b3e3eec2828f9aaf0b3e443a18f809d671d44bc2988f1d663eac3a18f9ab11f54a424584a7311e3e8a767c233314a0eec76758a58466517c95688690fc61e543ee931500b662343a998a5091612bc7be944b311e00c47028e571f46136c33f82ef0dd9629614998a52a6a07242dc86331e2d62967cb93eb8c660efc3b54ecf9d9e01441f983e127d5517ec46829300b6517ac51c7512f09623e3818e2eaf0b0dc4bc2588d84660b1c780554b8dfe1eaa9f5d55f1e3a0bda7d4c7510e6a15349f54233b14608cc7804f6f89166232119c3e907de629c12386792e62629477598930ea61d447b7865b311e552c7a281950ea23dd439587350ad6070c0db8f9b03ba3ea44818ea10c1e08cac47c3e907de623c1cc58a98e5e4faac47d8a909220a4c3a883e107d21cd42a693eb311e3d729f5d3eb272d62a6c488f96b14b628c13282471c5219e4c5283e907de629e34d8398b14b5cc47108e150526552c9f957318ea61d442299730b147099435682d2b1431d4c2ef83f50baa17347ca8f7d08a64dbac4fc7510e4162763508e30b13762447bc589989c21182c4bc48b2a5154d624e9534b12b125c24e8f7cb11b54a4c46589387de0fa41cb589187c20fa4c47c43b0ed13fbe7f78e251f3612447c04fef9fde387424a8f7c9fdf123424d8e2084cb0fa41f782bb058a09941cb44799ef21cfc7f7426584ca122c16282bb07d20fbc23c857307313dd61f483ef073111e61328f7508f139ee73d8ef69eeb122ca948f3d9de23a562478ef69cff39fc24784931f0139fe7cd84991ef939ee2498efc88f30b2478042658592099473d84791f3d39ee13282c91eea0aeca468f4c88f3099416482931eea4ab415d8f4d0a0e3a2c13cc30300c209e2132c2c505760fa41f7839705260aec1628e7b10d64c5423c86870d1a0994c49447985263dd49568e7f04fe39fc15d8f7526c63a5423c8f449d2b0aec1628f3d1d2a623a132c2bb08a6010c3a98751048e3dbc32d8f410d0609947ab8f371d4a079c9d94e95896615ca73fc29305760b147ba8e7b10d64c5495687530bbe0fd42ea85cd048e0004c48989508a61a9c25b936f1ede1a0c73f8f491e824f847ab4e7f9e4609ec18298971d0e39fc9f08e94b12f142c784589585763bdc0348ee6b1230fbc1f482bb058a0e627bac869058a0aec16482931cf63c027b7c7530ea2091c22886850cb5) (q (ReplayFast.packedGroup 6 0x19e413482330ea61d4412383f50cb60ac44d643f587d20fbc34d869f0731054e74580018002054a138c06d1d45054e0a9826f8a0a3c22135c0430de208cc2ef85d530b9000600286d50466054c000804300e212ccbe6814d0d066234c1682708003054c34480050dfa197c134823307e60fa40008e1d056a1adc43492ad04d61f947a0426b860a236a000c153000a197c134823310e20fd41378dff1cde38d4000931510d651342308737071a38e2000c26904663cdc703863d04d64f8439b80011c7222841c68e1484d73894257826a84df09a432f88710daa08cc15a944d10d64c541378e6f1e1a09a43a18f371d3e09a4119836f1c0612bc77e426f84d208cc1f983e105ee09bc7328f371c860dbcac143f5800a09a432f887102a61ab41198e19289a21a443d83f508b20bf418288d11c9d116634480050dfa3c1a1fac2690d5a3864a26886910f6054c34480050dfa1b2c11983f50dee0bf418288d11c290fd61198269000a1bf4a2680310de2054c436879508b22b840a1886910f61a2436583f307d21bdc2839323060a0fd222cc3f307d204f40a59867011e0c5402b83f591a239da0a9c2651ded001613281531efa3e8c11980051c42539c16f8e1b1cae00dc1fa8f9f04d211e426d8e05101e1e7475f8e83029a5f1c29187671f6100161198e1b1cae00dc1fa8f9f0cfe09a43a882b5028a0014a268fa708f2116426d8f451c0a4e0cc334459a826145c4d640058cc608cc70d8e57006e09a4435886d262a1e6c3ca848708c6558c04782df0392001402c80e11da6084c0b696f51d590fd61198e1b1cae19fc134875308b2136cb6a82df07ea38843518f450a2e4d0a351c145053a016cc3387910f1e1e6c9568ebf27ce3a0c2858fa687eb08ccb15415384d208cc3a98751048e114cc1783f51f0a3f1470d867f1cba54c432d80371e9a1a1c3518fc9060a159c714804300e212ccbe6815304e5159e14e814500b65434c3343f58a0a08cc1f983e907ea1f94230c29f1dcd0fd61fa8460890f09a411996350d5200a4744446184ca091c7c4867f0ace62821fac45304d21d4c2ef83f50baa173412384611fd2513433f953126de226c7f298a3090d118643492ad048e11847eb867f2a623d4c79185071d21118643593150cc609a4119870119fa12bc25987ab0cfe11e49b884db006211823d5c2331f6e20243a187aa8fcb4c8c46846a98ea6604a23cc7532ed10e5638c8cf6872700dcc4c4265a8be11e413285812f0a09942c08479072a0e4c2388269046626ac354880d19ee133c02187e50e861a2c760880910164d8c7f6876728a614a4a5e8edc901b14e429d8e350fca3b02354c80d08f10e561c983951f0a09942c084710d52133c134945f1f9a1c6c3a385390e7236747b58fd106de38f21cac6a904ca160423887510baa176c3a1873d28be38d47f582a3072a3d5a354d45f07263c0413282690d16622c3548f911c12514c76e880d07160a7c7ab480d8d5220341324e0984d2206498a8f471d821f94406c7491ee51f96119863d06de1f9433f86832b051aa63a1826584ca1aa423c880d0e8a3d9a406c4790d520994406826528d920363a28f788d53517c786445f80ba00b40eb809084cb2034c5182650bc23fb2132c45f1e2220341c982690ea217847048e3d0d161aa439a854d0ad60e341328f411d4a3b3479b806727d91aa640685e10d523d744068269072617847048e3d04cb2034c5185e100d209a4a2c8819262a099271ecf851d6a3cdc40593631c7a1aa49128f4c9c7b1d4439a854d071a4e5c7a64e09872609a4119863d06de07dcac1863f0cfe0e347348e3d1c5238247a64e6989921a0c05f4e3d9c7a3d741518fa8901b117c238826904661d442ea85db1f023efcc518fbd101a3ac431e863f274a1cd2406c4710ea2176c2ea83951e92203479b4e0399ee1c7c66e47e580860dbc0f996f7031d1a9e4388e5c88f30e4c780445f88be178477e445f87263f4c395845f314611e2132cfed1f2e0994762463d809a546a22fcfd30e6e3fb21c9c6a7098e18f433c82690fca627c1c98f811f7a117c758951d0e763d9a22fc69500ba3cdc40593630e5e11ea1c9c7e50e7218f43f286a7098e1cac33c989f0e820e4c40c931504d23e447b9845f2a3a14ec760445f806261b422f8e0309b611623f2c6a7098e18f433c82690466627c73f80310fca50148d88fbf1fd6386c79c8e691c6e20540a28f590f2e619a73fc4710ea217542ed8f950d360e547048f408fcb19e411994050fc9382614e8fa88fcb1b5435384c70cf2627c31e82331f7e3fac29c86bf0d32382437f87e49c131a7c684829d1eb1380e7ed8fb714af1ce48d847e584d208cc7c68fbb1fae3f9401886690726206498a93e11e8e3f84aa28ebc8f573ae4aa28fda8f031b5c782463d8cf218f422c85170d4f08cc362463d8c7a19e423882330bbe17542658ed909061a0cbe385148d070fcc1f086828c7b19e4119863d1c6a1b1435f84c70d36389439c8e388c7b19e4c4f44598ea61b92140c5e11f6109a624595290466116413482812a0e3fba241c6990d81116622c826905023dba22cc2690502122ca9498951c42123c70e42698502122c11983f307c2010c22c82692e3a09b4a6382730cfe120c7cf8e7f0c7a02fc341c14f05ed18f6037806d07d20fbc0fc87811ec9) (ReplayFast.packedGroup 6 0x114c70e919099ef21c42298451233212348c64a838c2a17f431a466b8cd66212531c2e12d1926c695693fa922b0b8c13e490b85c6622245cc5c7044921c64388e1d233521c6438848f08a24602438c453231d204617090b8901f493424a849f093648b23cec48d0926412a3c0c6530c9a191432b8a830dae299a336c45308ae52e226fc49920ad11e62859064888f1c648d7428b8c8a195c39042418e323c320b2c51d02ca00dc12089510bfa115422b828b06c3184c2f1428b8a3a059452a86530c8a146452086e50f01090610586450cae256c3908f0a82cb114c2288164806f114c2288479006e0596438824102ca26c4145424188a63bdc2478e1d1e0105960b2816788aa115c31686310bc505964388453233212344d891a4806f11e4245845308a2387401b917f2306125c249901d23020d8426f85bb10ae1eec9528f3b256a282c38a816503f21d148b641658daa00cc0b180d108a2114c8bf84470036004c05c80bd029a432c1728063018a1e74120877f02ce059448a921112150906120823f0cd9137e1b0803708a2114c8bf84791c3a460c2499181092e407424584470036004c45c8cf7137605348658063018a137c05e892f0f3a203c87e80331e9d203e23c8451006e114c8bf8e1d2306125c80e8493230233dc4dd84df042659623cec7e30fae3c8c74b866da2b60aec8a444df88a207e4057916d056626da1b0c03708a2114c8bf84791c3a460c2499181092e4074245801b002638ac84387bb0f86053c42b88a9285e02e42dd92b521fa07e44dd836122d900de23c8e1d0916006c7128491091a123c8cd90231c5245cc01b80d1029e38aca1787bb0f86440c42b88a90b764ad41b089ba806f11e4712848f1c3a122c246919b0922408c71491730036004c84680371c6a1e74a1794f90172440c89581c902aa137c42b85bb1bfd137e26f92c1102219b23cec4791c3a3894247908d0ca619143ce82df05ca1b9c8d3479d88f238942478e1d0922408c0a690d1211a38d401b848d004a006c00980211d7e1e74407866d10ae16ec28d8a628cdb4a9426f92b50cda119271ac6530c8a136c27086e5234d38a600d801303f202e405e814f029a0b1415f908d21a2453c8b082e13111389623c8e1d0916114c00d8013232212743318499203e463c712916f03f202e405e814f029a0a4c16282bf211243348a5915d1e464abca7a4e258c8a195c390847908a638748c8874523293876245864d0c8a1af2704c3a92d49247648e8f3a9c070d2c20a9604924760f476148e9877a600a3bace0329bd0f5e121824507ad14e62fc87fd141511e64918e09136211e429484790a461dd470e8e250a7223a2712c631234938763ba8e1d0a723bf477d861311bd387623c852311d3297447496f914f5248e70e89230a2e11e270ec7751c32215c3dd92a51c5613845054e198bf25fea491c4790bf2248c3ba885709be2972701c0d72b2d1dd623c8e030a3e1dd2701c8711c1211e42fc8e2b0f7e1eec41788570c4a170427385171247189430189228eeb21c470484790eea145c47188f7081a17e4c3f931f0dae17043fe477581a21dd406b8e028eeb11e432986450ee9380e23c851710e2382470182130c01248e22984570b761894ade85a50c12297c49197bf1309380e22a845109fa380c453883b0b76165c52e487190e2114431686311de23bbc46f4e0988f2147c6ff4e078f7a20dc2a14e03ab5629726ffc9bb19ef5d2c53b49bb91e2033450d49ad8b2e162c539491da5e6282a466c60111bd137e3dd92a51e7614fc95a447989be191432b8451148a1c8438c960b08f2468229bc71502c6533226fc4df148a153432686450cae1c8439a87190e5e46e226fc581119a29044d685f9040e292448e8a4f0c46215c3dd92a51e7638ac95a8a0b09be1df429b8a44935b182c52489ad123b16ac48e96b1148926c63198f151375233646689b1130208344dd89ac9363182428c8a4e935b181c52748cd919a26c44dd89ad149d26ee319862b0c5e3c5c46f49b1935a293c3198f14935b17e4311985710ae1eec79d853f148923364668a4f0c6621c2466d8570e32291244dd4f1141514e629c853b299921c6228918c90c714fc23243898712519a406c63f0c921ba2404c16f02d62fca3f2cce117d605b45b547ab80de4f2209fc13f01151bf602c86fc8e13199435b46fd805e074415580908d53016ca25938307251a9e02c933c8d47104cad14687a042050c867468388161b642f5875a872719a41c945df8bbe449c2a991968bbf15442a79130890f11e487e8539220d11e629e853b23110fd633583f488c71b3cba286e488b3116468786af19f5116635886b51bcd0fd617182a526bd0a0602880011dca5522000c00100a21a1499a426f898254a2135c40d25aa282a134cfa71fca153c7dd42658c3a1d9a119c05b053a552a0a9c5a530a900160fc80bc800309941348233000a1b54000815304d63e7c7c28e290cd22334353826e84d708cc33c982f1c42132c76c84830d0609ac7d341538002001413282690466054c7be8f9f089219a433c82812a3a628c7568fab1e6e202c35f86870d321a6c34f8fa71f5e3d1436587090482218a140c2651eca0a047cd83f50d361d047d743f584ca0fd47b28679000a08cc3a98751048e196c15889bb0dae145c4d843f59eca)))) (q (q (ReplayFast.packedGroup 6 0x47aa782d08922960b9c8c94edd878228ca4f3c4251f42266c4f38fc29db75d4c9924e439c865cd2766c12b06253b162d286229caf181cb354e4382ca1d9a71ec60730e9274e28b89d288a30fcc2284a6d94da1b9271ad63b1c3b4bc4b0e4a5f8be214bc0b7963e94bb10c411c48c5806e231252ac16502e929060938e6c944f0f04a3b498f881e293a495c45308ae24ac30c81c30afd2616c05967e92b7215c952895b0eb124e608695b891bf5e1cb1d473f8e7e237c942873b2439237e39b874524511cfe913928d0e7e4a0a466c3cb1d8114260868e4a88a3000417943df927214241ef88cd0a3a146431786331c7a38d446f864d0c8a1af422984511e7a3c02466c8cd0c9a194c37d83df0a1224e4378823b02ea16042dd8855253a390c11d845308aa59044cd833f2e4225ba466c1750a121bc44c285170ede233478b8f15288d261649c85810c9a194c37d823b0b76215428486f12fde26121efc6530c9a142437d89390de214840ba851b04760f7c4c748cd9c3a23324c7c5812fde16ec42a898588a611549a59641301d2336c118a2687bf194c32686fb0a4223341ef8980919b193432986fb0a12146c290898107c2104c46649818ece568a4aac40905ca08624a8c00107e60f8417949398de2194c32686fb1272254411d816502ea145c303895511661f3441d8b2302ca05d4303845308ae2614213822f032a60cc52f8a5d0bce395a4aac16502ea115c303875f2c761cac9e0884f131d254611d816502ea059c52a89810c0e58ec45788b3254a20ec5918a41251e1a0c4e6493982ce24e428b89509273194c32686fb047605940ba86f112aa3b1428f86530c9a1bec11d86f112aa181c9a58625079e109c42b88c912724d444c24ec582ca05d40b38981084e4d2a760c4130875279e4f388f69d73100498f4e95b0764a8cb5248fd806e23f270ec4511c3a46324a3c037128d3a0e4c797a513e92a16b4a816d2b1d29fe417885a91e3122c478489387521c6c395889294ef111421b45b18b62059a533d7d510ad28de2d991a4925316942cb8928943700dc49c49eb928e59fc4f549fdab66215a4f1d1e7052a481a4aac5ed0bd225524efc5a50b1624aa4ddc001299126560db857a92cb17cc38e92ca925f606410b483dae0a20f42a248f18b72059a3c0c3a90e36100497e95e311520f4c9ab44fd88265f0a0bac1750ca619343228657006e259427e8401080e102c51b8a1b1376277cb1180f30dca1e04882937d298913f601b89650ca6191447884fd2c461b943c086450cae1c8474a91ae89fb28dc01b8965150a195c27e8a1b082e26544548807125e0e8cb4f834b1ef52656ad68a7689fb28dc478803712ca2a14329864d0c8a195c1d4892f10024a944ca89df01e61154228871b25fa4c7c3ab85e514ce1b5427e4995950a28dc1d4892f10024a943db48f191e22654542833913c526de38d91ae932b26ec1aa803712ca194c32286570e461c6c94786e50f0246ba497c6530c9a191432b832b086e5a944fe841b132a0d0419e833711e226dc4ef812705064dea361c487220105d60ba8a7f02ea24bc0b186450cae1b0c2e385cd0bfe5b1453b816f143626ec20b87210e323a0a743d2bd2d493a0e3298645044203cc74386ed235d1b0e0b18175125e29dc0b786c2912f225c3a74e4f88423b0253fce8312c9293e1dc94a88d87483450d46a7881e3a420c9c5ff2c9505d67668eb9146e393c2c0816302ea1a9c0fd81950d86293c2d68a7f14ee14bc0d78995083e1cbc0c946c3891606dc2d846a78c9a191405880af149e26dc36186b5076645ca139d17f0aaa462a0bac175077a286a0bace4f03f207c4766813d0392191422980130cae0d54762848b14ee1c9c1e1871d02ea40a48ca912f136e09cc353915323720a5c1c691669d8b07e452783550c8a195c7624ecd9d9a0f0c76d4ec594ee1c9c38e845308a240a476291949db73ae44788a37067626da769c6b520453b364dd8eb9146e0ea41aa86450cae1c8c38d91789d8b12448c44ec187f65cecb924ebd8ede068275cd4ab082600dc4b24eb58e5e4bbc7504eb3a38a0a7481b4e9f878e0302727ce9f1c9e3ac620994aa9c9f28dc75889951d3e29dc10984011c6622a440396a507460ea47274e9f92ca058c53b81731d3d3ac67598eb1078228da759c1632ef93ac61d18a7708a6115c0b38a4f1d4a29fc32286570e3238cc39088a30f0e161cb0d81af24a63ab62aa913e9d4b1864bdf4e9f82ce293c74f89bb1d4702c41024e9f9436059c527864d0c8a114c22883c9137602c435f84ce9c8b39147b14e958e3229da748c34b07720df2745d79b114d3a261a583b908520e5a743c6dd13c5387622991991c3a123c8d64e8394ee05b44974e7f884a4d2273bc4212fd139a68d0917106be4532732c1951cbb1cac2bd4e4f82ca286c4b2835502ca059c5278e4f1375395e2c186229c9f02c4c134e43ac76232271eca4114aa194c322845508ae1b9436b8f031fba178a71ac01b00264e840524e2981b2423a536d28f0dcd254601b895093cf266c0898a0493a7274c53686dd13cd274e36b86d913a538962ef91289bff18442bb4cf7885a553a49ec4112b5d21c6215937a82cf21c471284931bfe33dc22984511c3a24f47c2816710e216842cd8a769c4b11446ff845322fd37fe438848d0932) (q (ReplayFast.packedGroup 6 0x9e009802684ff1a3402d82ab04fe016c33282ab005e1f743f1932d0f2a09641d7809094371d9c0d04a05829a536a4fac04d0a1d27ae9ee955893cf17ac30397e90c460f3cbf949df8be258fa4e9d4a10735217e0ac81e70082217a4e6d33126a526b61738cbe93374bc4750497d9dd60d7c78646d392fa1b4c692497d8dba1b646d542699e2e09a4c48496f8ea619cc37249478ce61b9a350c06f058650fa134c94704d23c5c000896f08c21a8404082d112fa266c3b3852115ae050c2858e70933711841f983e90622334c77383051e1125f62f0849f1df925ce02d8f2e92d702e402082288d431a84134896f0a0a25ac1f983e9062211840008e1505a238c4380830519b125ae78b83e10ed252ac78b83bf12d602fa350c6a11e2e178473d46a192de1a8477b8ee712de1184c5446a188c200043508e151c2238e471086651f523eb4c4e46a188c200047888ee70d421994331865f1e42241c79846a19dee3ea47d686a11e1125be78b838d0bc23c4439e8efc92d714843b3494784d23c024a0c2bf000924cebd6880092570aa414a8f4c91ef1a2c38445d580023b8a134c269060f0b0436242699e2e00043a983f307c20fa4134869d060e178428393bf0ed21b1435e8319078a0a4c165867305e624cc47b892b09363eec7948f491f6e1a1c02d85d4925700047a08f211f1a24ac7c44933800238547088e311c5a24ae18286ff05c6347a183c69d0a220c1a2eac2e32a9509a678b85e10ea60fcc1f482690d32383a134c00107e63c5c4958ef70d8a0f843a9893305960a4c13487670a324d147f7938d1dcd09a600083f307c20bcc2ed85d50aea38c47dd82691282125469f494180023cd41718fd6926719cc37386e509f20bc2495c5d50bb624ac1c785e10aed1fb634b80690fd924ae3a8869b0e6924a60a182e31efd24460a7968888af050422b406d808201b40f380b891fb18fc39a48f78dde572c78648e382ba4b341ec822490df0ffc2f69815043121961d38e94901305b410a417585ae394421783f71d1e000c03986d502ea0bca3f2c013085e0b5c1a592c7299e08441f896f3004e5ef443245b187d60f741bc445785520b844374453802603bca0843df87be2db41d48b6a87bf0ebc1da8cda851720243f24275802619fca094175802609d40524167801e4f1a0b2c1832c09004e0b2817500260a2c2c081670b2e2912145c3df0e5616c4145845308ae06dc4e648c9877a53b22d8c8c90b620f7c0b2858b02e90f7e0b2817507be181cb0888d5af3622ca464c72f0b63059400985b1149119b61d197028027004c28b81652fde05d2009c16502ea0f7c303862510aa4a74c15872b119219b40b28175135a059446480132d1523261ef816502ea181c3128855253a215c952828b0b5a23247198a7291930f7c0b28175118b181cb0948ab8aaa463a44ac72f2b4d20b609396748caf20dc41643df802628b444a897d084e05940ba85e700260f7c22985971f865f2cbf4810d032a1cac3978656912b5aac1454657a8ca28c2329c7190be222aa145ca5512520a2a326c7ff2d490a2e145801330aa18743b59433145919161da86398bda3a0422280248a13525c42b41c787f6071a22ad2a1253a189c7329610838f0e9c21b40378866566a012c3ff302d00861558894802700dc20894ab128205940ba80210c0e189442a929d004a004c01b83df038e3e84ae18972838f25040b281750c0e189442a929d004a11547d081c688ab25040b281751cc200da0e3d2a108a6115448884272c82398c30b89f4804b0094009803702ca05d42f285ed1e6625aa012c0211336109c0b281750c1200dc1ef8625269621549508231021a4eac1848a04802705940ba8013038e238c2f4802511ee00dc1ef86070c4a215494e8fa12ea223520e3c013006e4a3c46240258026232447b803702ca05d421385eb1cc261dc46a401b90aa16ea009c0131d62004c00d816502ea00dc94797ee8037006c010c165006e10b47a9401b806e05940ba83df0036181c0128855254200844cd9763067e25ba012c1650c4a05d2010c3df006e14249d5401b82ca05d41ef86530c9a191422984550cae18e428a86030c2e00844ef8e8110aa4a8494e801b004a044cae789f4804b3e0c741401b82ca05d44f38972802705940ba8e430026006c47e85eb14361694c1c401b82ca05d40098e4307be114c22a861b0a2a04e447e85eb128e1694b6c40138c9a194c7ab86570c8a004c31c872b1c860f7c22980250036115401089eb0a2a185c0e389038852274a010c9331206564448840139c8624ac7218f5700261cac21689eb07724ce2009c42d006e1044012801b00260084b04947293d705940ba8a1f28c6215442b929d0f7627ac7aec6071f4124ae395872f1255287e0b28175126625ac50f8f598c0e3aea7abc037085605947a9c4111e9f1d9c2204f45884a61da53dc42b25f10c2e8b491b5061643624adc0f305e125060b285eb02e923c6453883b2ff500de0b2817511e2181c01b89410bd6102c4ad862493b31024b4a49d3877254424e6c6170afd262e38c91a091e305944788767293923c6721816511e205d42f5898b10ae4a9453d89cd13b21c644e9936694f705940ba85eb14f6262e31298790c12262a53dc857254a1a0c20595ad14f53cf62138e629e0f46fc15282a9052a) (ReplayFast.packedGroup 6 0x415c2204e4785c6391a82bc75d0496093482b83f720ae10ec12382492d42082c32380110046196477082e3133a4a5c04d939d1c921c8c87ece47220d415e21c840f0492196412390571e0e5bec12382491dc63aca82bc4392fae267436c89b89fe30344453878b04313ace82b8eb294c7049c187475d80061d7496f493fa3960b84853475d8eba0a4c32786470492091c35f93608ebb104c20786470cb2091c3ae893f127626944ce87230e36298a4f4d10f223a0d7c886493f8826103c3238011004619644f48439273a24fc391913493d31954124801104961964123801f2e8643f4b7d8947020205248ba915122c646bc18790d306be0c0c4f4493f8826103c008802308724e7449f8ff11381298e5319152927f191c32c8723048e1ca23aec413081e09240088023048e1d744e0899d127e0b3404d939d225e24223aec413081e191c124801100461964123875d059a10e49ce8723226a3fc67f8889aa26b091c3948948a25f1954323816b0dce44123aec413081e0fe449d89a50bf244bc3e188a90e361d72897c5f90caa191c12382190dce411a04dc249048e026a87ec655128e1964123908f22ea454482396fb13820d7c8d750cf8022006400f820b02020292866c24b049a1044c0d981107ed287638d8a1ca0af0a9c14a90409227244c0b988f8a09705ac4ab4fe9a28a5a8c8b08297229d265eb528341132d3f96124824d28493f7605797d69faf1084ae392bd038d3c2e0b6816f12913b9e89b913523a119360ca93b6843b1014ba440b7827a19543238249002200641268247003e1934773821d0e2a3c2c7ee8397016e0dec720837f081e04040f39081210a1b9c84782e3209502de7eb89c11fca02dc7738fd7138208ec12689752a663f9618f89e89fbb3f5c10e87151dce091c21498291fb93f5e38d821c9e1b193c12486590e6a0e72785c0b71dce5f5a27ec73b22f9087610e86470cb21c8210ecee70c9a04f4008824b00320934123801f21223c2c8bc8f0d22a6040427e8e411fae0fdc10e910706ba3f764e08335140d3f5e1249167086210bc7eb4ee7816e191c32c83bb0e463b9c1df876923753f5ebb390d72fb60c0c4f64ee7816e0eec771c71b1fd1392638d89c09c8f2704484816b127d02de05b8fdd133902de326824b049a0cc405b8e491c8e0cd44d4842907ee103c77144fd84163f9205bc13d0022007c0808331016e13f4bf540b786620c7c4d0842f0c9a02dc72483a31dce0ee47eb89a89dcf193405b8ee3934a191c32c87230e36424205bc13d0022007c0808331027a5fac10586470492004412580190cb20934123842908260f041dc83f7016e3b8c7738e0d0e460a5c7868fe18e362692326cff120ae3f844ce90cd07760efc4e089c707f6433c87e823b12e21934124824b2e6d43f67f0899d219a0efcbec89c6a19f04f421797daa19b4334b5789bca19b091c82b9147049245647f0899d0caa191c12682fd085e3a3c1cc90cd0fba4cb412b86e722e943369fd827b22de1a340a2857322e612e480d50579fe20e8c09e8249049a415c1cc8429085e5f6c4e350579fe20e8c82b864f0cb21cd43958249049a39344b881b7217a5aec4de50579fe224241d186470cb20934123904b075e270420794aea09724241da89c69fe33fc4123904785ca0b848a84ff18caa191c3734fef832207ea7f5c3d9072d3fa638c8a0e9fcb10a420992de9fc30cc47eec33f13c93f5e00f80190022092c71c813d0202092412390852102420c1dd83bd016e3fc414b833513393f5621782d7062a082c20c83f706a20d4c13a80e901f2009a7e9cfd3241e1ce490f4fd38e761d049384fd1b0fa2bac36b8af29f9361c442b4fbf819a2c927dec79d208d3eeea2789349f6f5d4c42a4fb5859e3c1c4ce445186961f943a8800108a226bc1bd4fb1802a002c08149cf939e08ba7d7c34b2c293eae1a583bd06f93ea62fb80d7307d3e9e2f8877c9f47066c2c697ca9f3f1bc49a54f9b825251e27cbc433024e08d2798c4331e613e563b486349f231084b9c4f8da62258927c2c675262d3e0e2dc91a49f0316343114f75882617f4abb8f7504493dfe3028e829ef716347394f79abda4a440124f75b0de3bdc78f4f738c12534a3c2c6070bce1e14ae34f6f8842071a13ac2d704e93dae16b932104eb0c3c96e827505e13d9e16b80e9026258e27b2c60d0bd218947b0c855253a6132497c3ff125d3d5e0f29429086d3d4e95086269e9b10847a4c3fb2eb53cd600084511dc625bc1548f009e6318549fb801304713cbea03822e9e530ffc1da92d32d2920f62f9817310793c860cd969085d30ba417683f69e1302ac04f80269dfb0a749f340e385ca038a77bc0c7008e004a775d2a71ccf0f641134e1385ae399c97c434980ae384a09fcf23271655ba015c057005604fa0abc15706921ebc0d14e838bce188a73ec8af11661eec3e6823102f33cec0bc8e2a9cf7052c9d64e718a321d9a009c0132551399600993fc9c87004cc104e418026546271cc013282d38c600994889c43004cb674e1580265a7217dc01305f51bae00986ea9c23004caa94e0f8026515209ac013026904b6009812c997f004c7204a738026504a4d7c013135d29560098e7c8383004c0e04a4980264ffa522c0132bfd28c60098fd4945b004c9cf4a1f80264e3a32dc0130cb5))) (q (ReplayFast.packedGroup 6 0x254413482f1091602943724189804610e4124824b048e0624126841110e2052c178424d848e092c4848925129625e4124824729ae22bc3e389d08313008c21c824b048e0624109824d122e0c043e188a914161b54949973d140d0c062fc824b048e38ac7b680d1259e281a126c2fd04920044125824714f62964208887112a209a417893a30916029626d84fb0a2202941248247049a1e8478d830d1e810936792830d1ef9062621c82490496091c0c4842b14b21044438895105e21954323824902721b9407f8fba8313008c21c86550c8e092c12388ff1295008e21c8301120a084c12684350496091c2fc80230daa282c453878b1c560344178841513aa3db445d89308047092c109843508c20044011824705ea4a4c068818913aa38ac3e188a9256a1c543b68728920b1954323824b048e23e447fc41930360bc41ccc0ff0dc909361258247121223e412683ff048e108449d424d924a09341cc88cf076223fa126c3a3048e092c48497d7016609a44b083a3049a10540ba4399876a2412180c4390492091c1cc8301124a24d4210894907463f744b6892b134a22d44e8494987fe091c49dc43729ae200249ac247049624244928249127624d47ee83c9074625241fd83a0922726e41e1895a86030e64126824712260c041ff94d7100225c41d189910682265cbb789b893230f0c46549718c9e191c124824712b60d04b9188ca92b7193c3238249048e5c8c4dc493987925ec2489c24b048e106417880ff3036195432386e487330cf419d88f30496091c484839907fe0c021ccc2470496242449288cf126a0e6421094d7132222bc40086072c2210dc39583a31fc9242620c895a919f10bc48444398136271c21c899d141e0c8c46789bd0136271c4ce8925080225c412483b307430e84b5249098492092c188830f0de224e221cc9090c8e092412589132e86456421c848b26b245dc18289bd085e0c42489c24b016e233c48989c1885e5832489c3bb1382026c4e38913121226f420e84370ffe4a8494e8e4f13b659e44b88e879d4e392a484c3a31d0e242405b8fdd119d3a1e1da809b138d205e32a86470496091c17888173035392601a931926bd288e3578a22942f459450b4e478bee60fa537c64f0c8e5d0cbeb80b30d7929a6304878d8f1a3dca52cc42b2199285e863830521a9284e1a0832d13d9283ebf6833b0662271a0f6c1ed03f215e24eac961140d02962088293049229ec215981b219a526c052496188c2258450b8a0f130f165cc2a496191f23b8c1d483ff0842278a230c39912c211840c5c6470022008c32c82470316521a230c39908c223e24b0c8f9073210841d183ff086e278c40087150f764a9479d816308c22584ad5851914b2248c4ea49758be624ba1ccc399142623e41de83a31dc60ffc4ba89e30836107cb38898692eb0ffc4f1974b0836107cb3889749427284c1cc85ab0c8e1964391864f0c8e092412397230d7e1b1a509c24907325ec41ec9802934b535c3e3492b934a267420a892a91770d0445d44619dc61184a664961849a091ca1b495d8a5e20f2495c24d048e0dee1bd853706f10e6647c84210cb2193c39a8249049a24ac1d183a9073a0e640ca83d908625ec44ba8a132bda4a7c9db492b884224acbd78a6e925710847bc48f988420c0447c83b512550e863ff92a1253a2742180c301078624ec19e896686030e844ae81b70602252438d83a90c8e196439184350ed2489a180c249077a0c04b4749578bd6224e20083a91d0e4bf21d0c249049a255c49a8e4d2b7e06bc21883bd12c20e844a485eb0b16224a4abc9570746107c4954a63a6225b6a4abc54d1e1a0654306841f0802255c4a483a9139d255e3238659048e255c39085f10a5e38cc38c858706fe228c0b19616943b411c84782e505c642024f2c2e11f65278eb5a843693a3392cb70963a939318242d289bf8bd6188a495d7af12ad2496124824b0866298a489c3fb07fa2702487c90f2cfe250a3aec5991d051186230891312491186785904b141d10e6beb97430996272204dc42901350c061ec97b083e74a743fb83010ec90406184830521c5026e04d83e11e9e0404ac386470136195437381f30a3229a20f9c6470cb21c8c7718fda8203561c323865901361c8c32a8e4902021b9c4f28fdb0dae14644e84101ab0e191c32c809b0e4639243b38fec814b0924123846112563cb204dc09b03e6104c20780a50eba3b8c32386590e460044123801f1c8e053c08041f3814a1d74125824d07ee091c1718ee0814b561c50e809b0c8e0924008824b0032196412681f307ee0294867872302920c3c4df8e491eaa0c0c74941f38c8e196420984390e4639240f989e3133a0f2c87e41f38022008c0f9818893c7092412389e2943b026c3278647143a3acc12482471f69287621d8a1d048e092478382930c9e191c35f4a698dba1b645344a1d81361d743238659048e0fe42078413143a24ec4d285f90e463f8496b8ff11c8d287636c86592e865bec32786470022091c00f8a1d0d7a391c05981009d67132c35e4e4785ca0b8c84d409b8eba415c88680c10826103c04d8e470c8e092432c82470e463acc4ce82e323cd391e12482471c923f841719039053a471a04dc6470022008c32c824701364e743918e471c920b8c8ab4e47848e479c723911ea21b) (q (ReplayFast.packedGroup 6 0xe4153814503b201747e7808b23721e449968f5f27d245ea271c2e10072506c81582a7028a017437a82c122f60a547b44345812646c214ac1dd03ae468c9fc910884ef023c8bd4095a3464f64047c745237100d6047902b006a465c04a918b0afa46ac33282950a0a241c8da91b1060a1c0417188db21b23c8c3ee87df10e64cb43f594190cd609541a285f500721e02127c511232d025604a88db21b1025601e8035232e023c8158071052a093c13b830300c2138c849803f0e2604f42598505236a1a4c9f387dd0fbe4cb443e866b04fa46c416f833909f21b248d58637012a468a364c6730d921ba2389c03d011e40ac2719093007e018401a9197052a14140a791b50d264f9c3ee932d0cd609f48d882df09f2041406189b289c7018401a9197052a138caba408f811e462c0178035232e1c4c3d6410991420e0a047c05b006a465c14a810923561a3404793e71e4646d428890d8811f00bc3ee92ad265a023c74b866b0916424c1b691b091b700d4406c507232d1eb628390d88e270c0c01a9197052a1c4c33591b1101a1eb48d5480d80b60a54346849d11b64ab404747ad806a1eb48cb471380b6138e3e892ad27ce0e0a084c035232e141c86c82952a46424c08483838a0a46d2084c69329ed00d614a80690e26244c01a902b092212548c591a32a46424c170814509c646d4aa58109236100d6489848b0e261a5c03482951276462c01e8671091a468c01a838322f6250c3ee932d29ea19ac13e9515212646c416f91b909f22034a8b4943a7ce3d0c8da850b21b124ee489848b28fa1c4a49ac50b2369244e23889128e2746ac49a871329a23a5a49ad1ab0d2e0a5412782770916125c24784932056462c8d180350e26011431b8e9700d61f4486c92ad1e851c4e8d590930e26122c24794b123151c4e34b8069052a1c4c815948d011f00bc332878f0fa221a4047935f06721ada389c6650d2e0a54a4687d1101621a435b87032362241c8c5803d04fa1c4c12c82df0e3a05369f291b8806b1a5c14a814f029a424c86c82e1006a3d0cc3498890fba136c8c5932d1dae21448d549139226465a498c57b0bbe33e2489c29527e5243e28383128ebf1d248d147538e9245ea11bc237046a171c733437186e253ba301c49b287917560aa81cd0345114602194fc85d718cc26385b68497083c52283f0847b10bcb4082d7061e0a342ea8fd52642114448786f11ca208f41f883f70822092cacf8e6d2cea1d4c3018b6d16d60bac5bb475397da2fdc21085eb30924d22301c5f90c06336c6728ce3084216349a446038bf23d347b68cf119de4c4c7bd42eb8842181cbaf424b885e5a0416b830f051a243c2ea823d07e20fdc1fc8fd52642114472882eb04962f44b948c54849710bcb4082d7061e0a3448785d5047a0fc41fb83f91faa4c8422886f11ca2107c12589a3134e2fac30787652a5a54942fc88b30f721ffc44e82170f9a009471981551c96073402f8e7c84970ea412596a485d710bcb4082d7061e0a3448785d5047a0fc41fb84111faa4c842288e5118ae336cb8b8bec847b10bcb4082d7061e0a3448785d5148a083c1fb841105d60fe407880e701ee03447ea932108a21bc472889130ea6567c710839b047a1cac301875f17e22fe4c3f8bf68ebf535c457875e8ea731845e8875318b524ae1d48e469227244c49586d719be2fc4ba58cfe92572fe4673974b1a11244e489892b11362fe2495c89b17e22fac98f88a9100e3822489ccf319d62fb43a9c6d7113517564a88753085e4c8416b830f0ea2287c37183e11e6a0f8421787511ed603444a8932105ae0c3c4d786d500022424b4084511ca2175444d8bea921f10bc1ed835106a629147b54451882a1142482c3ff0ffe200495087bb0c4e073c10b48ff9cf25792174c00105d121961fd8864901317cc40445d592fa1752479c00113e9234e0b989649183083496148638076218a3cec4950f3922ee02d944a910f0004aa4486780025482287c0010a1d1a8602d8efc84e3010413844cd899a1a823d5c2bf0f5507a60f48ece902f19c4c32425b86c6096a3dbc00129c10e1621783848f4309dca5a47299dd24182289c4171c85100e20187b6887300d47ef43998556219a186c6731c7d0c061e4953a849b3d84ade424bae061ffa0c4ca770c4502961a881a92179008e21c802303120292080c10121ea0c0c90241898822606c125824705e2195432383990496091c20882f101a2606c36a889b1286205c460832d12cd029621c824b048e0294c0d82f52526106406889d5049a06244a5424d93aa034447c81898bf25c4471540a5804610e405286d5031209345008a1311a50936194832b11e50626123824b1212205c47c83f9082a27540c4841d06560c8c2fc9749122624c20c4c2470496242423088f9140227e419e8a0b1342229c3c5890f078629ba052c6d50872195432380a506021b92052c4390496091c17884390832252c20a8a072e9628a2011c43900460624052824d049200441258247061a384cc0d82f507b21064068830f2746252c71587b90272135428985112c8225e2186c8d90daa195432382490496091c3728a39067e26a418082f107b21064188894b0de2535c44387050d5a0b4405a8a228603034407f889b1295029617e84390caa191c124824b048e29ec52c841110e2) (ReplayFast.packedGroup 6 0x1ce0378e5f085e53b41cd84cb008209240378351004e0fac72f842f1e1e3c448e48a49023d0146047902b00e646ac028941b22d1014602880732356023c81584c501c650ac898803522aa54743d0917a81c701cc8d5808f2056024e164811880e7023c81584bf00e5023e04791ab0126455425e95288127014404791ab0cee013c04994cb232d024e1538051011e46ac9fc91a3092a0174238802f012644c42ef81d32861024e01a916900a2023c8d593f923460e2c8bd8093237212f495840938cde00bc4f8835f05565542047c05100e6023c23791b909760382047c0730916014425d84f509e6468c84991b1011e455415783430392074c0859130811f023c0719168811f01cc24580510d1a0a8c04780930f221e3c996936304a612ec25384f509e6468c8cb90932362514c12b913103d24552129d53d0231024e0498119806a4552085c159009e13d427888ad0215024e039848b1176424c27a953c811f01cc245917b0d5a020402881192126023c039848b0126465c02e8fb901c64552047d16905a609fc8aa9545011d093e8988ef721b10466127917a81c70144342811901c645ea127c05109ea11bc04740e381c61d7a08cc2b90c79038e25d8072814f3bdc849409380e612a48d180510e921d0c8bd95c1237101ce02892b123721d14039917b0126014495891b90cc2013c05380e3006a45a415f902b005e4d34afc84db236219ac38182e30faa4cb443a886b0dbe18ec35b40e3814e02540288f0f1e220afc08c902a814f01447878f11014e40ac01a916901c6046624f84972346465cab28ed10abe27fc9a640e3812601449588395237103863a191a2814f01443d58095806a45a2049c0510526024c8bd809522aa0abc14c902b0f5645a204ac6850c79024e1568073aa524552002c29305660012028c09322aa1a14028937300e646ac02891a30126455405384430129029e08c91aa812b1d0c8dc4051814e4364406902b00e646ac24b809522d2016c15a9109005a024c8aa80a721b201448da80e123621c0c717824f1099038634284f328910146346805b00a20c1445085670cbe424c8d884fb05de39ea04ac07323560ad4884802d0126455404a91b10cbe1c0c07091b50d12038c8cb8497109a017435b824f828a21b484987952abe515c8d140e3814e1eb2070c095236201cc8d5809322aa029c86c910922720ae48bd824f056a125c34587db08bd025603991ab012645540288f1d23461d0c3a491b922f60ae41b84093814e436403991ab221200e404a80e323620384435932d1d2e024c84940e1a05646ac1548507232e0384380893481c740ac8d582a900721c0c335932d10d62034070c49711ed025601a916923560aa4332804501c21f54996887510d6241c8d8870305c6038c8cb868b012a1c248bd848b057e2812071d1b1008a144425691b52832136c23440e185523a5c428866b21260b7c8d884fb27a1029e07180a7097e40aa053c0e3091603848aa80732356015c0a18fb9014e0d1484940e381c2455401a916900e646ac15491090072038c17e8309236a094c8d887030cd64cb4435826f2056050c053426f80e646ac9c4917b012a465ca38808e812b1a2c38484930129029e03991ab01c245541549109007219ac3eb87950e0600d48b48349014e3d2c24f9131232e3cac8d1425381c2455401a916900e646ac884803901c60c248da86a505fa0aa4332867d06da424c0a080c51d2e0b8472487d709b61e54235800b008a0a4481582d5014e05a61c5913081c7038c8158057028605a48d8836d2126115c7dc8701092e46d4282919682d30aa4381813f8cd60b8c3f440e3808a04fc0719092827f0aa43328141018a115c1708e490e06136ca1c91b081c7011401a916905520db48d887030cd60b8c3ea87eb068e04f423698870d0209da070d1090d0a0384019802d212640ac25f846c81c31a14028807323563c3c070902b01c60aec03782811376465c3528063236a04fc24594591f26206c849887d1c363c648d8413fa65e146cc4140e381c240ac3428073235645a479187dd0f3612fc483932f08da46c426d90930282031407140e18d0a014403991ab2212050c07081d7039645ec898838b22d23c8c3f187951d1a619a070c2b51e1e04fc8b4952901c2465c44384a9057204663a991a281c354a424582b52ade1e3c9b1805728b101ce884807321b205a48cb80e122d200d4255915481c315f48158143005a015c38384ab0096455484982a705c20314070811905fa2344160917b052a3d7c3e9956e81c3031401687a30f4a1e6c996879301c2094c0b5802a82d301cc86c91092a4612f4849803302d245a41378ed7265e40ac8aa84e309f2468a137c16922d2548c84980c5028212f433b84db09e646c407187990f3e21ec3eb8f19236a120c14982bd04ae45520b4d523212603140a084bd0cee1a5c01a9155117e4cbc8d884db05ca038cc348799052621ec2418f19236901ce88486c900e601ac03b8075226240ac8cb9169006a4554016829d02d209ba364c6c922aa1ba4137c26f23450016002917a8dd31b248aa84ab0dd2465a255c4ab2a511ba636491550dd240ac787886722d20a7488481d9005a016c24a93f48dd31314a9446c9a21200d48b495230a0e12f4849919709c6468c27c902b0586011450244f985c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51341a491b521b214448cb89ab00ba1a2c8d1847b2a6a15340e485b70c6646f2002c005006b17848de4005804246ac01a91692346001415f8752800b468c0318005004246ac039893129c61d4a002c021235600141549154800b0a4c039803522d201bc01091ab00a2010c159800522f6468c22194e30f56177c243857b1bb901ce01a916900de00848d58073011a0aa4002804322a9023601a91691da201cc2b4806f011e234404691550086620c2288941025608f4464826c811b01cc01a916900de023ca1f910911a23b442b4808d212600fc4a0917b29da544a047c03522d20aec8aa808d21260afc8bd807300de00848d58051231614140a791b5285e51344e69108811b00848d58f51070501ce8d18073006a45a415f917b00421d248d54073a346018c01a91691da21534ab2806f049201448c580212356198c7878f1111a210bc05e80bb036e232409591310af2436402f853325ea009c8848a492cc5018e01091ab00a2462c01f80410086424c88491550a762792024c3512c8900d601091ab053e00d48cb804928864362024c021235601448c58663006a465c7d68934806b012401a90d8809301448c580212356198c0308108806b00848d5868d00a2462c28891b5289a0c1443492ad04f5008601a902b2c5600d48158021012645a201ac02122d201448c5806322f60124248849b232e468c01a91550cf212d2024c02122d20a74031917b00a2462c010916900e6023c884809522aa0b1c024805b13d619a4046409580b619c414b89ea811f018c8bd802122d2547408c408da93646c2024c02122d20a748da807300c645ec010916900b601248aa951d2212515c3c792ad0d4101ce0109169023201cc898806322f600848b4805b00a2462c018951d058e44240e5829d01221e443c79315255a3cdc35091b9236a39bca4d90930d5246c2039c06322f600848b480730092455433c82c70d42227c8da4073a34622348cb8021284245a2031c02122d2016c028918b00620a8404680630fc61e5440f8e270122468c0e89131111a01ca046c051231600c401091690922126c8cb91a3111a141c8988fcb21b1018e010916900b60a84047808d232e1414031408f811a465c01091690a221a848da408d804245a415093fa80e748948cb4063a2d246d4185950e80930254010c05123161a7c010829305860af4160902b22aa45ec01880490916124424d919723462234283913121b20744ab78791265a5454a8b91b88093012488480512316008415e91550ce20b0c81582c122f60a4c1248063232e017421c9093011a1e449968072811b01448c5803106921bf4127407380a2462c01082bd22aa19c4161902b00c6465c02e8439212600c4160917b05260fd413e91b105be5b7a031c05123160084161902b00620b048bd82bd22aa0a4c0318791265a0fd413e951523620b7c0a6406380a2462c01082c3205600c4149805986921eb2024c05123160084161902b00620b048bd82bd22aa0a4c0eb808d0fae1e54ab790d9101a124422f4021809245540398063205601448c580592212050c15390d90a0e465c248805d00420ddc8bd93e923710126039806320563c3c0a281432126436402480750a1d0236155885c80e7023c031902b00a2462c02c91090076029c86c805700e620543cb956f011a0a9c248849b22aa465c7ad91a280e7029c047806320560164884869f00a2462c07191b104c201cc24584c722f608141cc82b115164554501815081c7018c81580a721b2015c047805922121a7c028918b1e1e19a4aac91a3098e4f3c8dc88631e6e3f3c270849122aa424c8cb804900fa143a053c08f00c640ac028918b00b2442401d8507232e124402e808d0f224c5479b91b90cea38da047c0632056016488481d7039605a48bd406380b2442434f8f0f0f6e45540319093011e4364265826123620b9c028918b09c200ec75f879f0fae4f3c12d91b8811f018c849805123163c3c3db91550ce21a7c02c9109227246d4265826123621384445887710264f3c43191b880c701bc2658f9880b3016434f80512316018c815808f098e12c48d191970bbe01741c5917b0562180c8dc86750d7d023e04795072345023e031902b00a2462c02c854d1da2465c248869f04c246c41248f0f0bbe0e2c03c949322f623cc08582b103ba455486c8343014d018e02c854d099a132c9a091a32856177a02cc0632a3a455402c902b09961eaa02cc051231600f41c5913100b201cc40a87972a0e468c24d81d3054e0242039c0512316541c9f491a31e7246e2031c08f21b201cc031902b22f61a7c13091b1021623448cb82b101c5042e34f8261236245ec028918b1e1e3c44158810b232e01f4ab28ed111e613fc217915503d2126c8d1888d1d6e4f3c2af94ed07b60fac1a891b9043e0d7c84982f9135907a613091b100ae0144494918a82171a7c13091b101c701448c5849100620d243c8878f265a4d8c48a940d22aa54248da408f80e6018c815917b0d3e01448c58f0f00ea44e447991b5056245542838261232e46c4248805d0d2224549b2847a80e701cc258919680e7018c815805d091645ec028918b098e468c23b881910424c543cb8f3913e246e4aa2915480c7092403780411cbe0bf4039942b02b209c424584b9004e04f408e919701864364031942308ed) (ReplayFast.packedGroup 6 0x136c224844b2c9e1314377918122fe462427f857100a1120e0b1899909f208241bb8a78888724042d384a28637148426684db06da144c18d84cd09b60db4224851d0a22144c227844d11861b5c22180b909ca0f4447d88291d961fe430784828a2723d44b48449089a1dd2288c4cd0a3a253c18d8a5289f3183c4cc44cd89f2133205cc449089607242d380b889f3146428e8a3f0d5e12bc28e84f9147d12be224844b095d143e203844289c720bc06884e688c3166c21c430b89c6118428c830a89f720c4158430b94b6166c18544f98b36296a279c9012c9e25da271c51d08c2138a278c2690bc5138e28c8a3e899b146453544c5a69a550cc2c44b18b1e114212bc4190f8203a411280f904ad118626284610961131e224844f2b8e1c7c9bb40b9810a40848c080b9231d1316262859b0a3a118452944c588c229e2251c4490896128a25cc60f0ff112d62348467001660b2258c30b14f112b628e84490896237425686af0b4e12be8c0919b10fe463a256c521117902e60228071017112ae0bd81d0894f05bc7ab431b8892113418d4483889211344c1831b126d11ee9528eb888df160422f4461880217d4221445f8842114222bc71d1079114e224844f0be605b4703969688a3113c225872f2bda182c2ab44438892113436b87fd263d0d0e2fc8449089e1c641a18e98887317e4224844f2b561c649bb43f5889e112c397855c8733183c2138e630b120e621f4c3b500490e6e104844f089a17143e7822e87331f2498682ba872b0ed4bf04393876a5eba1c1d2a10f9a1ffc45996a50e8258421bbc449089e11342f887190a910dc62008209089e11343fc87ff113a5a943a3956c86db17e42fa895286931b5c505434584120d121a3c20914e20d1630782e0868756943de431b8dae14e2185c449089e1c642f893771c650bee200841f30a50b862f882e085f31c642f8854085c31124227844d0e320af6ad288468577113c225819b0ab10ade20793928563151c2de854a855b0c3c65e42ab885e0a0c18883a107d60e8ca9942a7a5424a7474342a1885e595a14fc5992b8e277c45385bf10761d7214ec247292a033a0ebc61503ae08e214cc3550e361bbc8bc429788421004c2a85eb086e1d043a395a93055004e30d84d50bfe04b414b83e907c208e40098224852f082c47185e2852b3a642cc980a852317a4bfd42819f7e368213fc419044d09de1f192e2824f049c189427184e209dc5a38173176d09de0b5816f186d09c660e8b9f02da3672125c14f007e01ac9d1809b12210046008824a84df004477b426d80223c2212bc0111e61094e0088fd4849f00447ba424980221f92123c01108a5004e0088012847b0044732421f80225cc20f4c0110a2507760088e3083af004471041d1802238520e0c01105f5062e00886ea82d3004470841358022383a096c01102690466008812c81c700440e040b78022291204dc01114a9009e008865a8047009c008c09b0022008c1978331063623644f68925119e25e2047c7d30bad004608c80e3016e023c1dd8010816f046407186470cb21c8c771809b0caa191c123915300460b8417182df081642448d78757016e1bb44a388a902d203d4ba188072fa62362071c09b01c607440c58461122e252cb588a2883a3046432786470492091c1e197228317091c3b5915700460b84171889a82d3108446c8427084a25e449289ec8233026c0c581690231062e4b6818b1352026e0b4809a831705a44ce831d119e26820b4c2df0045053620893ba823326744d48a0f063a232c49289a08217105c70f410981ea17fc30d81291dd5038e47c894a80334c7c00c889c803f1b5c1354019a53a58f2008c6470022006432c801f0e4239040c54063a53a4a843078063045d03863978004817b38cc7c8889c814f17c404ad5a93099024e0ca96c0811f105c49c408da5424a749db8063abee3a8202cd02d053a45aa028c739000900d602f80c50ef5001601091ab00a2462c0028499006a468a002c0512316018c815803100b200848d5800510d221b49b18795069243642858507236a465c3448f8e80e722e411c400580b200848d58051231651348da850b004246ac03991a3000a12bc8cb868b00a2462c031902b00620164aa090d880e7016401091ab00a2462ca2691b50042014403180050b0214142674063800a00848d580630d1612cc8cb4063800a00848d580630e021c0c8da91b1237a1b3c26491a30e8646e433d8e710dc9018e02c8051231600848d586630d6e01448c580212356198c435931510d24d8c02c8005099212cc8d191970e863d1ca2991b9221244c40f3885f02b21f648aa4059804246ac15a82a9056640ac8aa917b088646e401091ab000a1324070400580e6465c0478051231600848d58663011a001481580932372018c98a809523620e4c84980a70d6e21b43ca803100b1029e01091ab05260adc157917b1cde455204ac093237200848d5805123160014815803100c64c5470284db0ca1024e01091ab000a40ac028918b00c64c5479c87451e6e468c8bd91bd221218cc0fb85b8811f00848d586890705023601091ab00e6465c2828701236901ce01091ab0d1601448c58005205600c403193151c0a136c15a89ab234646f431995610a55018e43588190f2201448c58005205600c401091ab056a)) (q (ReplayFast.packedGroup 6 0x1d6417c96231dda3be477984a92fee4cbc76f934d00963a6c1b1897685f317ac311885710b6209441a83f500960be21fac16307ea11242258eed1df23bcc25488e72f32290a0c3c18702590aee23085eb0c0e0aea230d8551455117e4fe86228637181c18d8a7085770aec3114451a94e1dac78943f58892113c1fa423d817208f2170c48528c908f60288a7d00a259e44c9860f041201441708a7480971864224844b19ee10b4c3d80c7047208f402591810ad245fa1eac3fb0e3a13ec21b436d84de08e217cc2f913110d0e2f88a748617113c22682090c12529a15ec533037605fca40423580a2258c11a805112c6181c227844d068602e44af9679126d03d6304845e817303d415e89372d5602e215ec0f5057a08ac18542bd81ea01444b182358bce256207ac0f504690a761d48a18846b08d41ea423781a20db211ac0510bd617d453241b3835206cc1234193824208da07ac0b900a217fc22880f52576064c111817b046a0a744c9860b14ea286410482bc853b058c23084a0846b089c1ec8121046a3bac0d6829d03810486090811b00451286227898913be25da228c4510171117e104845e88a3114447394b30872235a228c4a108a22624947822313ae0cd42518a2a88a31144250928f2966088c25784391412128c4bb44af8bd6131c19a89c2894710b40b444a188a21186104860508bf113422785eb294d114602894b3143210e453a44438866046411a44398be2131a15ec449089e11342f8871f05790fd62f386210a8502e605c8051125a0f542f38926868f0484b3743438412529a05cc343033602e41a3845f032a25ec21894b6873317ac53192fc86db0db430f434783360d1a1b6ca7f09cd0d1e0ca977f13110d0e1a1844b089e18142ac930d10b226fa1a2c72f09410d0e05c805114e90a762e9829c817301441cc80b912c6264c1a3834306da23ba1a1c05107ea29942f884390b8e17341a184c714310d0ea9e8449089e105cbf393a7068620cc2a18163070208841f183eb01ca5a1c71c43438a9a0d141a144398be20144224844f089a3ccc4f086dd1f16286420b920d044e058c06885430cae13aa1fac05106da23bc70f841714be28621b6c5f10a9a0144224844f068a03341a18a19106605bc2a143478a9a014422485b3230102e605c854d068902e62f380b8868b0144224844b1df23bccc1b8eec86373a0c15dc34510ad014618d85f105760c6c028851d07ea291c2cd8461068e0db21fac31b0b0e0f5605c83d508a10c2e49b820901710aee18582bb12320fd4adf897a87eb0c2c213844285770c2c0288a2f05762534103831b0be605b4224851d144a1614227854310660d0e227844d0c161fe215dc31b00a20c2c517851d144a1614224844f07ea0aec420883506850aee028830b145e182c18d851d144a1614227844b057615644bd81950c2a29721fac5fd06360c2c0b1816f241a282218dc05114e20c6c28e8a431312109c258431b8636128c21c805130de093c0ca895f07ea4c34458823b2c422512251c30b145512861d7874c88870144517851d0962289221cc0510c16183c1b6c95f049e263218dc30b1456147418d836d0c16081c227844d0bf202e43be858f115e110a1b6c31b0426081cc378195087214641b64443b09a25fa21cc44f089a182c42183f48637014453840b9889e112c226860b0e5e5142028c0b900a2396418d4051888601442c08439094202e422180510b56249c0b595871421128622184a30bee081c227844d0942262430787f90f723cea256c44f089a12e218dc443094617dc103831b00a216ac2c08449089e113447388bd2cf205b44638543097220ca251c4a10a32296a250c44300a2160421c44438636110c25085211185128618d80b900a21604224844f089a17f498491df01a2058c29088e70bde139c32b854288870c6c2218839104a128c250852111c1128605c831b00a2160428e84490896588c46e84a10d5e23d2251c31b12a6149c461444380a2160422182f912b1110e18d80b90886296cb1188e6888702e42fe91df02c601442c08449089e0d0e2f88542863701442d5858106360d0c2518a5b08862482251c343017201442d585810892113425689270946208c41584af12b24c2406885f509cd12be224844d01ae17dc27344ad80a216042f784ad10720be2256c343017201442d5858108921134412882f0946139c06880d7261223ea1a1c31b017201442d585810a3a11242268a3f1236290c2f7834305f2253c41c84e326110c6e028851d0636290c53c85810b56249c2518823254a1eec2568959251e0ce44eb44ad94f2290c3578927010a04f42fc8f6d1e7638acb3092b5141628440b180d113ae1c5436a9211090702fc3629022863701442c08439063601442d585810a3a23ec4a784438946208c1a2c83505f3112422782f8863702e42fd91df02c64a3c12780510b561604224844f0be2150c41c8837104a228c18d834508850c6e28e96bf139502e6028830b14561604b3c834512f50146028830b14760144185851d144a1abc257859b14550146290831b0bfa477c12784830172014425640b9863617f48ef824f0906133428e84c512fe17d428780b909e5131618d85fd099a477c127848326120344227844d0412183c2fa86d7104d014618d85fd0826082c28e8269099a) (q (ReplayFast.packedGroup 6 0x434b2f833b1a1513962258dc888c31184271c6070bd6131e21c862488c305c423086070bd61db46e88f151e2e61d43128d3510ae4a9496384c59b2a571c6e4446181fe181c27284e3098e4a3c2628d6b08021182262cf7306524a842628dc2898f17ac2638d6b182a139e43781412f55131e21385eb02260ca426344e599320ca463f44e381fe12e625c8352899b16646c144c7afea3f0a25cc3352f210d4e68d83291a6905c607f817106a610ac65b80cd1b6212e416b97132ea6312c44e928f2ee237ba25ccd51196e5cb41988d0a88df0334b7e8db086a703fc6c48cb72b2237ea0b8c0ff02e211bc1a944af88262602237c42b08de12e45a684af170e0b5c9479753177e131642a829089731824b898b872f3a59aa237c42b08de0b5c7db89c889631694b3544519112215a0b8c0ff02e20d4c2288b9727ae4a8442a8291177e4a3c2578b8688c3112c6c1445181fe12c41a9417186a605c45a68b970bd610949eb81130f8e3f0c3dd92a51e764ad429e8bc482e30d4cac3845127ae4edc72589f3182a05c46af43538c0e2d8cac3846084eb4b74178827506a60ba2228d2a108a112c62f589c910aa215c950929d254a4f5c9db8ea125fa065439589031abd12be303840b095b112c5e244a9ae062152237c46f0c0e5cb425483b92e062154bce89be895312a419884a119c512a669484a18bd627f44e4446f8c0e31bc205844b1961118664685a50bd6117a228c85513910e6e637831f18fd0d0e2cf87192b2a56aa0ebc5fd2aee0894023843103ae031c9fb41a388520efc76040ff8686181c59a80ff1592068c559839b08a10dee20a825d06960dea0d1c3430c0e2cd407f81a31591114e745931e889b4a94201434381fe2b242268b3506862acc0d1c24f16321084b5581a315351146adf8a9a8687113459a80ff15922cdc11d8aff06865e32227c3b503111136227844d1631113e597844b080e561c586444d81fe2b24c2a96ab291d112e7c695ac8893200414b44458dfe608a21cc445052d0fd61a583b9303d0d0e20692a5263e0d0a1cdd6b1165d0dde3dd92a5009610342fc8f3b04324c7c0aa803329f50d8e1dc840f06963a7414e40ff86c62c3407f8aff054e22741fa436381fe2bfc59b832b2b0e2c621a7c3a9074103fe07f8aef166e0cdc199836316310c561a583bb2a6503fe18a8377161a101c59b839b05ae10acba9889d263e2cac07f834f261217ac59a439b87362c621fad5c7165d0e6e16b8427085e5d94ba98add0ffe0e9421b437786162c64bb28add067a2cda18acab306ee2c64307842707ea2bbc16b839b161a22d43b286f1062a222496083d9004a5d4c3ff43158f8e392c086842f06290fd6559837716320cbc1b68add25424a741e8c28313a10e6e1ff860f084e105444488af0f8e20043b193b7086e1cac0ca83a329d90dde55988eb2e262bbc1858b0d06da0dc695093b702e2392a1b6c5f90f7222744aa8a0a86c75cb456e434f88560b5c99997530daa5ae21a6d7532bcd0d0e28c8b2a8637299c591430b87725baa17cc41904ba3f8c16b945b25a2060c1e4837f06f20f8c1a6834f0cf6513c5398cbe83470ed4bd78b2e82e3012c38d805f2e7a4b5ca6688a702aa05c43c581a31c5651fc3d7429d8f8e22bc75093b701731cac0ca890280a31a04233404b80a2181c02585ed089e1134b3e97d080a3012c02880b9146a0a744968a750b3e114a14ec051017228d414e860f0c16264c53e971f29e623bc19489fa853b0a741d18051017228d417c804a853b014405c8a3500960a744da83b305f30be43ff802485f301440258207089e1134185429d80a2012c14e89fb063623bc057834313260be40258051017228d42108207089e11343f785c511661f3c754434380a202e451a81af086259c4101846f14f90c6e02880b9065228d2185c7f905f317cc53a429d80a202e451a804b07fe10bc14182f911de033450c829d0752264cb6e976f0de2521217cc051053a20b44c9429d8506014405c8a3500960ffca9983a106960a7205cc05114ea01440258449089e17cc05c892d02da0be447780cd14325c143de883706150be60258051017224b40b685f30892113c17c88330617167c2a142f980a20be472c899281731c64025840d0bf20144224844f299a5d2cad681631432228c1e380cd106e23bc2a085810b363a8c526404b80a202e41858993009629d42c3967914f90c2e05c80510096183c18d892d061628d41a18370863702e4028804b0b3e29d2185c0b900a2258c0258581089e113453a858714fa3b2c4c982090c1e0ddc7d38163115e477c75085c90b8e57c217cc209095908f6216861906da33da11bc41901e608a207dc0a9281e027401140eb81d603ec01140b9809602e42c5859714e102e60258597017108d606381fd2a6e00fc01140f583061f14b1b8247036a025c0fe40b98172181c2f58051089e113407a8a2b0ed60a5c789965481eb113c2268ecb13120824213839b0ff21df40ca889d115e4bf43b18a110e56240a05cc04b0b4a012c2cb8926802704bc009404b817208d411e85eb0636012c07a96790616240207ac5eb0c0e0144227844d01ea08dc7658450846f17ac224844d131210e44bb94b32c6e08dc4c142bb8832574a025c31b0bd6181c224844f0896113418582bb294e188c1e88857254a) (ReplayFast.packedGroup 6 0x61e41488ca880ef17acb38841b2ce606c430c864f057a4aec0c196370b9203a411a80230b0201dcb6097e88cf717ac64b866f91e2571a334c5ad0a5513a62cb84e8835706ac01144e98bd21c6436b9367114622944538837105e20ec30f85c10b7e13a4b148fc68cc7008c074827e8c8f185c303864f25761f14b1b85c901d2008c0da84850afe191cc19465f85e20bd4339958a83a3193cb3883e32ce606c409781d1095659120b2c41902c9196e7ae934728c519162158ec08ba7005c005818e8aaf5e74b658bca8a930b5c1b494768a8f1c743a744b98f7620043fa43d5874e167c0b783d488735e7451b4021a38600821cdc5a50c890d3e1a583bd118259d40d78431300e393218cc0f9004500269e2800882bf1c440af853485f317b42f48c4080f303fc03c82f906320d3c32d842b0a924ba41ee8283133e39421a7c4b908720e6c1a795bf07860a0c2a38401066a31bc18a83a1075234a22a3cd35185e326495c97030f710d3eb278439073612e4adf82830a8e100419a8d29069e31ba2a3c283078634d464c840b084e018c2a3446f885e589a21cc33b066234d21cdccc9066a33ba18cc07930a20c6407f839b047610e41a09765197110e611d839b2eca32621cdc55719de0cfc6e84319887203fa17cc07901fe0be42e9839b08560c646a883311a160f2c760846f18950c6617c80ff00f2174c1cd842b0a920f2c76083188a93152466483391a19152619f83311aa50e6e1cd8d51063e36221cdceb10cbe5aac2a4839a8cbf301418f8c148cb7196c6c583391a35196e196831f1aa5174e2e982f88a9318242f598151c560504c0e43ef8bf2139a17cc65f01fe10e432d83ef0a9203fc17c84388cc310cc16b84190c9e01cc22181190382576c9534073834e05ec039465fad5601e232dc335067237421f7c3ef1a6910e621c8d6b0682362a21cc329087119663048b228caf18242f4878c8cab17a47a245238bf618b429184f08c9f1064bc046478e56160472a463b81d64c2a310d2f12b8d180e07485c903a207040b045d3b0a201e218cc0ff04760c643048cb918de484c5f043198bd6189418c8857081a59a43dd92a50eb24bf479d87151a52058c35344e5ac62178a258c7672635120e24184b086333134c3a8c0485f3373c6e882f909ca0c6217ccdcf01fe374403c8dc304765be436b8c99185e1824c399875080e34d46ca833f05f233ba2e2c5eb0c4a4c44b0e45bd8f764a6a2dbc42d1d8113969478c2f081a373c30384e48b0b1ac41d6874e8afb102c22545678816181c225455da9be1eec42b82908893060c0ff43538dae1b646a3407981fe01e41a983410891155e1a0833b1a19150e3a8933a86a701e42a1835301fe15261a0833b19725d94686454384760d4a12bc5fd04ad012e2a187d0806b012c01a4179809605e2004c04b0011150e02587728963012c424448380961dfa1f4c7bb10020fa21a9c35300f1112619a8d5280f301e428c8449177e03fc5e684832df22d32241c449179a03fc03c8bb10906093c5b184b106722e1a258c60f084e104c1058bcd177e17d416b947709624a743b286f10346561c53d8b75174a0e24358871b0dde25444b78fcc8963227419f92fd16ea0f145d24483889203fc5cb832d17991126224848300f2146425845118dae13a2258c4b10a225ac46f4451181fe5be428844b180f2146462680ff18821b5c2588be10a86310407f8c050c82041c7144543ab22305421582d72ea6227498f840718465bac1e2833f17e912c619684b08907112461796b11b911126224854300f2146403c85490aae147424180ff1bca0214b968d0d0ab302fc3628ed2890703fc241972d017e1b1467c80830d62408a241c0ff010a1abcb9684828aaf01e428e80792b4216d465185a7194632e465586d719624d3438c845b247a194491c454981fe147498480d10a92155c04285590226362c19f81a319a9156672587cb028d155e6f295911ae9152665c832d18fd151e44e95ad1b91150e03c851900f214746dd8dc31b92167422d85270a83550c9a693de8a4f463427dc6332301112611d8448898b105c0eb444980f2093c6b580ff049e10e61968dd0870317e47b6407980f2149a0b8c439052101e603c8171066a03fa0b8c07901fe05c41a9843302720e041f7c3411aa50e062f582d7264e608a1a9c0ff068203fc1948d8a80f30d4c27d81710892374403c83199c7a34d203ccdd10bd6181c3128857254a13143038f671d0a04e4219820d0a8217ac3128857254a0b5c20c86d730fe1d541e7871526961bc418c8079258e07741f78001070115069478dc2889313ec2f584488a7b102c272453b82325b8a29cc4d92ba911266b58f451ba10d4e27d80ff02e20d4c5d8832904762e5a1a9c4fb01fe05c41a98539047614ec194833b19aa3d346af825d29ae112229dc6070a763a646e4453b8bd61eec42b97f50c4514e66178329096308ec60a43538a7208ec25883528a7330bc19a8c0489f713ec293cbcb01fe37d42d9859f0e320334289c6ef234112c630384b08a235ac46fb450f878a42a227dc4fb178a5e743c29587174913ee3b385a5146d13e695a81630e2a1a9a279d7ff131d13ae203987e88c336ccb3f8c4c82e303fc0b88461179632dc6e780cd1b620e9c200841f0c1e0ca4b6e81c71b121bc43ff92a11c96)))) (q (q (ReplayFast.packedGroup 6 0x3c5426a85ad04d2159427e84f701224252071cda30e3a3782048c1f92eb900a60f680070b0218743b780e2800f07b430b802d0a9a52b404886ef01fa15dc29991a5233246ec03a800700520a5a003c007295a1bbc01691bb00ea03f48d280910c2e15dc299857b03da135c0c8866303fa0274362861889af14c429c87330cdd03f600394ad08fe12148d28dfd01fa135c331d1a501da04d433144d788fe09a426a861700ce13dc26b40fd81fa135a29cc0fd00ba547a26bd0950282141c86d447787b2530a048c1b703d9019e10796c880bb011402781fc800f07b40e4854d0bd611d4245847f295a06dc8cc91330a72001c03387b08053122c0e48293016a40b402e847710421e5c04894570052064488544758c3a14aa12dc2032d3607fa0f6c4d70a2e187426b81ed0ede00b416f848b031a442c23f919903a2206412d977283a3153423a84770d2a019c0e8425ba62a4cb479b825b231a54f48ab41ed89ae145c30e96790bd61dbc8d2979f03da2d8226bc02d0c3a1a2c2dc84d68d1718742dc802d031a18743b691a52216612c13885950b460d045e444d7831a5e4c342910081db135c07680228d0b20745588a9902d62c2a33ed3872ad919ee3048e168cc70d0419486628c331d0c8d6457f86820ca4641448180721824312885525423dcc1b7c5971ad10a5e19d83410b2e34220e8c0050ad644ca071c669234901d638d87191b2501ae58b95c7160900b603a806b0c3a1dac01685eb2f2606ecb3986070c46215442b92a1253a4a940c38ea12c764edc39586f1032a038c1de88c906960e740b288d128c906eebc9861d0ed63e0a03ac06b005a082c03a85ad2ce606ec0db847f03a108b62cb8b1712ae2c2a0e8ce5d2f5217ac9e181950a7106ee016806b041601d4b3986070b5a18743b585eb0c46215442b92a1253a4a940c38ea1276e1cac0ca848100ee06ec377822c837710640c187c5037501de2e494ea80eb18743b5956900ea4b1c07140758bd639b408c86070c46215c952818710aa4a74950867b0e5611fc9db963b032a19f2035c075021a18743b5802d00d601dc0714075805a046430e876b1f0601ae23f802d00d601d430e876b2f26469203bc02d0bd65e4c03b823480eb043401685eb0b0201d40e882358c0e188c42a885725424a947258187958e38cc5604075b06a01ae086807500d6061c016823504df18649594235846a5ea4711872b132908d6377861d0ed608b69c39278830f01d40c3406b80ea122c30e876b005a153411680e901f201ac0c387c5035608d20c3c61d0ed600b40c3422dac6e18743b58187a34a04662cb85a5153101d630e876b005a01d4071c6ef052d01d60868581005a17ac0c380e301f203a4245861d0ed610642a6806b044a01d42e485c72d81038e016819501c608b4c2a8ac080eb19ec08c868480d709bc0ee9199226601ac03a902d22d61a5c9cb8fa5104245f43cb836f12e6455a0c3c1870dde18743b5802d052f4e1c8dd41878832088401685eb0b02043413f85c90b8e061c303862310c2201c342872b0afe0654116829715811a16303862310aa56dc2138e771581061e0bf81868cf739dcb6c8af68cdf1b8c370802689af135c01145458e321512331c5971b0d0dae000836a81c703a4071450d825a14cc2869832853f05bc14f44d7945a135a071c0f901c5191e2e580ce85c3191c170948a8c8f60cc2bf85810e5639da22ad48b30650c660db88c8835706d40d542e18de2608a0f6c6170c3a5fecc1197ab10aa1bc40868ec70bb25bc20ddc22900ab03a418c402d805a06ec02a81ed0bd655cc21386090c3a0b84b3286232fd24d24be5810d10aa1cac378819528ca4f6c22a42e18b02198a0f6d28f03da179c2f48da50fea0ca43ff95011af507b630b84270c12187433781ed0c465fa4be588550e56065476382bda7b615fa0f6c6170b023b1c15e4055837600b4213861d00aa5e7c2f597e926925f2c7e1872b0de20654086946527b65ffc33d40558bd6109c947861d2f3e19bc02a97e926925f2c7e188550e561bc40ca810d0c2e51949ed8ec6837700b40dd85eb084e191a0ddc64f083200b4304928f037607b42f285e70bd209fc1128da501d205ec1fd83a90fea008cb6e87ff036a1bc4950929d1c963a84086872b05c119f6378946483db00b40dd84270c3a1dac37791bb0c2e19f42c096652fd24d24be5810d0e561bc40ca94650abe1cac27e81ed2eb119f63278663857a115630b86091d8e11542e48533090a198a29cc61730661764bfc42bd90aa5fea0ddd28f0bd6193c213861d0ed606ec7b98e4b276e0af4086819505ae14e433d85812fd24d2439586f128ca12142af802302f605841f193208cf7109c8d28dfd08fe60cc7cf948a8cdf10642e4853304fe089407c818e883701c4bb042bd8bd6355c3378d6883771f1c95092a510aa0a440cfcdc12b8e3642016d679005a067c5b09854833f325c9478c95083213a464e417786aa1dacbba41198c3210cc95382390376046202ac6070522188c6e08599175900e62cb8c96805b074432781c9251e084c30e854d057a106c33d81830f8a58dc3b5910b01d2008c02a81b5226605540cf87af0f5205dc0168039007640b48ab918d013e4cba33dc9871915106e0e882bd0c0e325c64285e708960f3c32342bda51e19ec3fa88051076) (q (ReplayFast.packedGroup 6 0x5f7c42b872b032a4a9448196471b5517066448ebb17b915765de95c7174106f62f585a50c46215442b92a1253a4a940de93b71d42591c0ca872b1206356a21fc29f1921046621f811901b217a42e04119887e1c2408c443f887e1c240a68b7b1a3e1b5ca318857254a4d9c38c8d18887f001c384843e82335874453883b023216ea21fc14d0bd2181c7a2862510ae4a943918a690e220c7c30e87670aba591c6048d2d077210fa391d61d15e51c8606c97dc8e2723448b24711ac3a31ca37ec6fd263e32447ac8be48e13147c384447f88fe024a0ded2a52cf2561c0de45d98bd218243128857254a08ac2ec834909d6302a035c5a100d51bf620686fc8e172f4c6328f5916a91c2634682650dd91c1e03f80b68dfb101c5eb46fb86922cfa37ad61d17151bb630e8f8284ab1874c2f85a304a917665cd85bb10aa4a749508c19190626149db8ea10172358a049d29d2542185cb2093b71d42176404946eb98e63b0c5f246e98dd2035c06c8bfa8dd31ddc55346e5884a2d5a371d1a50d1b16942d0962e8a13073428440cf945a033a288c5f50a21092e12593d08957060425546898bda24121bac68d027a1a221b5c37506d511261e3844882cb0f240b246e18b063dfa15bc429056d1b7e33992f68b13162452f46cf829a01e2364c2d71ca114e609e85388d4b0ffc4f145d5883e273a145c1c90515092620a8248898f0e6c5ee444f8de603f20b8c5eb02e10bee0a68aea854f10040c441718802055e2d2844e822f1c6461640fd8b4a4d22004c5e90bce37b2003c11702ae1534b3c97a702e2002407e97a718f6108430384010c4a171442b886118c64a94403800701e65de40e384370daa31d41d8955d18a505c607e8b5681a7215c06988608013054c00440fd8c12189442b886101fa034e952880705f500265ab841f0c122e4c4868b410bd21894bd5885510ae218495087bb100e08bc31497bb004a055402f85d50066034c0044157822e181c6b385e90c4a215c9528d690e324d9c36b8d6e822f055c08b841d0d49055e2f586070c4a215415396791e8a327208bc5eb2cf2055c0b8854d022d05c60b88b5e85ff181c2634157975a17a47a28bb4822f107c304862510aa4a841178861100e215c95297ab022e082420087592fc20bfc3fd870b06b2055a361c15500691afe30485e90c4a215c3dd885525422024b4a80dd079e19ec117819700691ade5ec8f6d190917062e2961d0dba1704ac946a9975a17145bf46a781be2b9a2dec4150b791a9620085a5076a613a274c41909d2325a34ac31f171d1a363468d6f0672344a346c32d063e34e2345cdc7067234c2323d2a707ca191c775468986823e7419a8d1e8a030994aec4003800614041f845bda54a16f233fc69d0ae919be021866e8cfb3bd4935466f808216c4aee4669881a61fa332c18d220d16f6aef85bc8cc71bcc73f4619882206920a6c265029a001a2edce970d120c1479342a3a05a0a8c8b545bf8d9e1a6437d447d8d2e11f2129c871051a094a29cc003015a140636a933689931c6464544bb8ce65c22245c3eb02c228b20ded64718e901260de804881c70b4c07182cc8903050c8654475a1ae050c814434f8002178a180d0fb2012406c0ed902085c318fc8ec42558b32378211ac6c3234214fc8c0420f841e4ca2116c25d28824b420e8cfb12d1106ee834814321e106c628085e2830f0bdc33f82f0819f008c02a80ce80c708b48d6402daad24e42003c007005a1874ab494ad272100b6031802d030e2aac26b8b16830f018c01681b103a206ec2dd88552542061c7b98c0d09ae35a20ddc06303620744016800705c206ea0e8c5171bf906c6a56800706aa00b416f8475091611fc8cc81b1234a132425d81d1205a463440c932d102e455c1338145028642549d190da836311d42f58063000e5e7c0d88480837717ac2dd88570f7606ec7a28c0d1ad23a645c741bb9866373474c8bb4830f2f6426b8c9681db1d749898e9880c752b400380631e2e4e42031c2550a721604016834f2fca001c20a861709aa0d2cb3c8607046a188c086885510ae145c0dd92a50f8a0ef40c3841f2c82018c24288d1060203b2170c7c5082a59c4b3983e5025a099c42242558a721874334802d000e0d3c29c85812fca1874a5684750916185c9ed919903a2206499682552cf25ecc20f96652f9604340ca82e084ab0d5416f829304ba455c12a827d0cca463426091ac8a7352b48d2834f0b2e2bf41958b328a63119c340872889cf0d04194833b19b10d3e2738007082a0d3c2288e1889cf59e41a785ed09ce001c20a832918fa0cec629834b077609747b183790e2a058c31487bd0f7620dc42b8fc70b7e5892286c69d0af513f62cb8bbc869f18740169569000e1dbc78a92c709f906c62d6847f041a10540d88ea50b92176c1a58e6d069e0c0428644fd868213de1948c1889af56ac2cb8e8a852f325c642970517b109be2f685e7185908b6247919883db05cc49740fd8c0e5e8a071c6790d7902461948d8680d732842cc8b5c80530114a1c400783da001c01485ad295a09bc8d2822d2f5100a60039793005a5f94c0492a50cfa01aa003c1ed000e160401494ad0bd61bbc8dd80751cee1bbc8dd85ad0122466427e81f103ee07e41a09133221640b40718497010e46b43f086c5058245aa048c6ef2376) (ReplayFast.packedGroup 6 0x142442b861d0ed61a26207863987723a722ecc06b17b91706284885525423cf42e042f9800e181c09382f91882370c0038127195602e621385a51d765fa4be580b91b4d14263028f80898f0dd4a22443981065ab21c3c3cf1c010df630e843885d30e1c17442dd85ba13f21bcc34b077609741bc96c71ec509fe07984192ae609fc11083470b9a05fc516932a813303cc1dd825d25a216c416c81dd01320a1cafe415787d60f741be4127824e001c2d2843502ad12c62c6872f1ced034e1fd80d288c34eccba0818e8717082c96385b31f81055e30e8156824f049c00380790b1a18743b38a368637001c03c4275879e57b2093c31b024e001cabc86070bd20e2c230858d00d6187c42a929d1eba31dc09582750e21118630385e91932109cc318b231e8a19ec9a5872b10aa35ac08686f1254254049db8d35032a4b941998cee871732740358dd08637049c0a9c61d085212c2093d579000e181c2f4838b0b1a01ac0938153193a188c18d8f4510ae319c31c8c768717181c2f4838b02a6374464c831b16463d1469a88552a0235aa1c5c5a50c0e17a4311885510ae1eec952838b19720d245f0438ba53a4a84214861d276e3a840ca872b120611847ae85d92ea60f744c041278b1a17a403585e90c3e215c95295870df900de7cb8037024e0f741c5939a82af1dac51b4153985e2f64035c4271f45001e03580070bd6036c17f8bac800f054c003806b01b6371c2d285bb02ae34c2003c0db00d6001c2a686cf098e290464a44c7898e16942a686cf000e09d42f5810d2fc5131e263868900d61424557814d066a3002284c06b0d12131c00381d504760534562833518d5131e06d8689029a01ac0038b151a6230ac2f696610f76215c11d84c7192907561ff85ed0c12107c0ea862303121424be546898d122904003468981b601ac25780db000e01ac2f584c710aa215c952950102a634c46e392c91855131e3048ec4895f131c64a40db81b601ac5e18607095e0534c3a8b82895f187400380db00d61a242578b488d1301ac06d800714822d7c213813d0c0e247c17e85ed1cc2189433d8b8310aa215c20492a10f76085c10c93b700661b0a06dc0070476036c0a6806b0c0e1a24657987518d51a2606d85a50c3a1a242dd46a99392055e988868281b7001c215861d0962001c035860701b6561c2e040db827a0bf4b9685a50b76215442b92a12e06055c3dd93b71c960ee40cb86a90d7e307c5068d250bda610c06d80348d7f3d64600833317e11aa66228f591b550dc696b8371113919665578f6d161108a65ee8f6d191100260048c0082af181c18595010b8101ae003823b00d5034e303842102ad01ae069822900d617a417f8b5a80d7034c114806b16ce034c114814d16aa140619c8a8880d7034c114850116aa181c9a7851f00d5140628080068b8b2cfc19b8b4481a708a42f485c50cb2053406946598cb221542e2861d0ede1874049851f27b61b8a2e2c2290b891a2634488548b8b196442a800710ae4a94215975305ae182430e86f50962171437d40d3884e18243128e5301a61aa235bc3c529210f7e36e8c7284530a4435f86b710ae4a94114814d07bd1afe35f870b06721c2c0038229029a215c3dd86b70d7e1bac209861d0e4a0efc3b394908e17001c114814d10ae1eec35b86bf0dd631cc19881a318c11bae375872929ba0ce438547298e4a3b0c1988bd08e4b0cfc62846bf8d6e215c9528229029a600235bc22910aa1874344c47f0a550f7ec0087250c0e1c4419a83de803b00740c744fd885e4e4a274caa101be2aea0c3c41905ae03cc0c3436b85ae2422114c36b045217a45b08e8087bf611cc2a436b82a60daa1e8c3b5302d0dae42b822907a213f41b592a52c3a13a4633436b845213f464e4123823a048c01142298e9e001c27e83d110aa18741144275885e082c20c82d701e609d499042bd9cea0dac4844229a53a3a84395963b0de24a849db81951c9604344e8842f2e060a3414197532cf60f341ee81dd0092091c11485c90b8e0af403b41d587fe0f7c34496a50f7207547a946398f762f64a7286b687bf18a41ff868903b65a921e8c72909fa18e4003872909fa187409e876f0e9e2154950929d07a2218440388570f760bf425483a307760f7c35f96a507fa302419e8be68d7f2ffc5f6833318650f7e7618025138a1afc69943d187a20f7a3a7c6090bd23b12394c00709fa1874ab4876f1e2a4b1c1ef872385ae270231cc5e90c0e18e4b3387228e4b5874c234723876a55c231cc5a50c0e17a4311885710c21eec4039571084210dc31c83fd17a51c469a78c6687bf0f348be83df07561c9227ec007085613f4132931a8e131bc4766465b8bd24c9227ec0070c3a1d9caec95a3081e19048d986d70dba1b4cb9e8c08837b2dc494b8ba08233565497e40078232001c0de8d81029a38f468b41bd8bd60464003814d037a2a5c27e865b17050bee7458682837b046400381bd05f6169432dc40b0c0e188c42a92a129a659e4227c607089632a217dc40b0c0e112c59441bd8c0e053417d85a50c46215495094d32cf231aa004cf6d1a49001e08c800700122e4c72c8c7b0c1206f2004c44f0bce04645de844f0cb60022227c425000e396408c8709195e113c5af470982321c247a28bc28e13001c08c8425089e10942d289c92fd2))) (q (ReplayFast.packedGroup 6 0x2bc0be81fa83270b5c1c288fe82530ef41cd411f823e04a407880a302a104860798121032606b406743858832193c0798221070a05ec091444f844205ec227445781e61064110817b0c9e28c4227c15105f20494011411f9cb63e6c1f281a7035a070405b811e806b082401a40dd816e054201ac3ff0842009440083d70c1e0ffc2fb8421004a60fc2ea892f0ffe03740aa92a1006a08c21c5c2d507160b32223c83711a6372a201c09700450e6e1a5955687171a7cb544385815e05420bec17d030a008a183c33d0656335a17cc2d9023d0916297858708ad090e12182450fed0ba6305872f2c324c3cad64257884e1b92120c4270ca508b638d840701290866305872f2ca258620f4c6f31109075e297854483ab3874af641c384ba4b4411685370b6106f6a819610833f1be4355890e81bf41244078fbc8193037c064876681fb1bbc8d740df81922f045e786d72dd203245e08bcf0dae03f406f86a317321bcc17c40df8192068407e973f16ca2f045e78b4f2e260752064c0fd033e19040648bc31706037c19c8a9681bf2f0c36c8321172610ac06f889d0666100c0de40dfa53a4a845e1959f16be070cb8140c981fa067c32080c917161bd436e8923113a2d44950929d049e2d9c9db8ea1032a1cac4818bc90dde111a064c19f0c821b5c29080df0bfa4c24209824f27de4f8cb0380c921a6075c0f4832106722a3a0f4ca8d065a2dea0ebc1d70a02587444e842b2ea5075e36b8a8d0a3a24440e2c1432049037e36b80de83872744b1d8701234e14a418340df820e423c06f80d901ae2cfa06fca8701be2a320cfc521033e2f0c54b81c3065a2e4a0e1c1c304762d7a0e1ca97178656445c9842b05ae5c4cba9800316922274ad08f67038604dc0ee855c838751dc16b841103460e1479a8b70833f14840cf8a9f0bea070c2fe9309049e03a45b381d71736044c9eb8e230f8e1f3439592a511664bf4b108ba9179a07a40e2890283af093c5b395a1041610ac16b975328ee227497e8ba904320dcc120836883872a7c5a894df0f8622a40eb419f8a42067c12b81c3049e2a241968b568387148412b819f05d20cb45438a89081a61bcbc4860b038603fa17cd1b308c646da174ca8f2df22d0212bc19f0a42095c174832d067e068c5b442e98dae17d4547963d115e4a943aa87191531095e12b8b412b222a1a12bd6f903a9067e290819f05d20be412b8a89067e068c5a942f984762cea174c521033e51dc00182d708561b5c20896f911362a24068986f260a0ba4178419f8a42000c16b842b0dae17d4ba9889d2e9a1d540cf95a10e3208665d1842b1d820b5c20894dd06d23cd45b941d7ab562f220eac60f0dae10341a4889b2f12227445380dd121a4a843c593b71c961b0c79d419f85ae10acba99713113a5d341858b4282f305540bc40fd833e03f40ea821917662a4c17c8b5b0862075c9fb841916fe04e434a42f995260be419c8b7e85f32a4cac88b8f2eca0cfc5b6421983aa08640cf41d5833e03f40ea8bb3175a57ac36b8641045107560cf80fd03aa2f04af58b830c821b64114c769236507562008421263e0cdc44e88a90656201c21b83a303aa55e4b818b652bd62d520eacb992bd62dea0cfc0fd17862ed45e7819f153e0cd45c5841903ae2d9c1948b9b2eca0cec5bc419f88021084af58b8b0dea22744548807063a10dc5cd83a32b3e5c0c5b340fd833e075410c80fd175908661a08337151a0cac19e8a8f15165d943648139151107560ea8bb3175a2d141a48923113a2dfc94e821916b6567cb3c8b8f2afa2ec210cd29d2a0258f45c741d583aa2f0419b8b8304322d7cacf832b172508661958b932eca0cf45b841d58802108436b931f066e227445388a906560cf43c58807086e0e8cabc81d5167617145a09765167907562fa889b042e0374950813d03aa5c0c5aa872316a507565ab890d276e1b0c725419f97862ed45a8842112462e2c0cf8a9f2a720ca47d487b917360cec1d18b792e061b2409c8b66833f067cabc8b66833f2d444918b8b176a067c5cd8eab1c662f220cfd5012eca1ffc5bc83b32fc103f654996f9168902e605c8c1f02de30fa05cc16b02da3692004c5eb0172049c003861d01fa002410c876d024e142442a929d0b1a215c95282291eba001c30e868303aa34c46b3838b024e067a114c2ff1b8d08660a9800881fb01e46f88e591b860cac11d8d7c817317ac07e80b883ab1084bbc86ff269103f603581270a12215494e82188173001c09380b91956109c6f8861d05fe1d9c6e180fd0d461bcc6be40b98bd6049c05c806b0a1232bc42a8857253a1eec7ae822918f60c2c25740b98bd6181c0938007188232ac0ea80b91b850866af683cf089d00de2d2845e801300240938007006e12c46204037873600262f5812705f21704004850910aa215c94e87bb254a00dc61596211c56282c6b380d10daa53a44aa8d30806f163401b872f13ce1c6461f40378a12215c42a929d254a1eecaf683cf09f2085a004c50910aa215c94e87bb254a00dc7b69621109e103437880091b2100de1cc8c1e80133db410c8d5b01a2282c36a930500124ae401b86588b83049c0038dc3000e049c62086070b4a3aec3118da710ae0d2c34442f985f2049c2f586e3024e181c2f585c1081e176435f8a4e8dc701ac25746bf8696) (q (ReplayFast.packedGroup 6 0x1404304833b066a0de4663458daf420cbcc024501886a08ecbca44a98e425f2463542b584ca0ef4254403980720ad419a97a8854f182420f82a68953099425482030c3a14048d2853d836e1a52280d6eb0ed512a6b7584a885bb084416e44a98b0208ec2f597950c1212a431144f38b2e34ca26fc33706662b5226ec35507161874016c30b0ed600b215ec42f05ae082c15e402d861600b21b7c00109f90996132800709e60dba132c5170d1a099428b86ec888310ac20782650881037e82480df101e1e7426f4453866a3332131c2632b6110e61dd9714804f1ae435d80268807103c35b43f5a5422154ade438b81ca1bd409343878bce19621b7c61d0d110d4e2d08d3c868f017c11740e5ab0e039218dc0a308050bee20686091f865f2c311931300bd0aee573857d162d0ad62cb8c6c848f5ed4a8b417181ee0bd2077c3c9015e0974854830d0715039609380ef03160aec07284e30c1205c4619840d089637320b8c60902e21be428d85970cd237020b8c1270bd6198a077c18b024e0aec07280ef06561afc5f240ef97b200e42068c9d0a36114c64a40e581ca0d1c0858e7900122ec4191809916e9039617d861d01ca1dc40778171296619048d98353063a354a0b8c4230c120cac0b88bcc81df182429e8d3481cb182415a831b0f8a060cb1b80f50bd603bc07282470b0206ac04b862303f621841d188072fc10ad630e87710c120c6c3e281832c6e03d42f580ef01ca091c2c085ad0356025c31181fb205a215c1e492a52f1e1b1415a91ac85f70bec73c836f065610745b3839319690dbe17d8c9d064e026462b43479cf2042c00342fb85f60cac18e8c7285f732741908c66857701e40a684c6824f0bec15d9851024d0bee0bc818b18ea182417d8d56857705e415d8d1085f7100437242bb831631d4304840b0dc90a567b096da842f0d2c20b81832c6e06ce0d9850082f3561c2f582ff06de062c09381790c1217ac3118857254a0aec0c182951ad239e49b586cf09ba359a0bcc4e318ed017e02f8179042d09d67b08e7284af0ef40db8733073a1aac2bd412784ae049c6af8257171a062cae78c74824f095c6b18b8d0012049c0c58c750c1215343548d110d9e588c2c642578316049c12b800904ea588c17d85ed0b4a103c30383f50c450bee2ec8bd484af09d412b82fb168217b432c8b970637146c00342fbac46001cbd38659172d09d613a8009063609345ab42758bd2103c17d814d0d9e0d1c3028275168239ccc2b88570e2a1eec79d81631d2109d613a85e905f605341a386cf081e066c214834b07724a5c2dd885710b21ed474e8aa708722fa213ac5e905f605345ab827515790bee20783870c1216dc2d289c910ae0d2c1dc8e9d05f517a62f4814d0d9e4dac1a386050bd6058c311885510ae4a7441a984d03ae31f22f4c3870c1216dc2ecc5a50852006e1a583b92a4a006a2dbcb9b30ea2dea1c3cb5719061c2c6314127824e1d3215dcc0d2b5635a2093c51b000e0aec09343798802112a14acc770c120a5215dc009172e5e9c2ec42959ad25e5c225418bad56138c15d818b052a39646ab4295852a396409342959cb22e3c0858c0d2d6235a20c5c2bb0316358c3038af50e9e187419f8ccf0ece61d468884110879062e3a782bb031508f660c8e3d17f5062e0c5800700122e4c5cb8a8f0bd218142c5861f10aa215c1dc929d0f7616dcaf683871681062e207818b0c0e004c5a085ed07ea18920c5c23d068e062c94786cf04ea2a9cbf28f7b0cb2215c1e7829484eb0d1c2dd86cf10ae20d42078275069618e213acc191826179c19f837917d1062e0c5823d15c603fc0098aa71ef6215c3dd89d915f9062e11e818b0b76215442b929d0f760becb368d191a3609d4b4a42958f765a5457e423d881e053411e85a5052a2a9cb588afc852b16ec42b87bb05f659b414a8d1885f7306417d8bfa824f2e3c0938d668b1b302c0768d5c831716340c5474f85761d36271874d171e01e439785a513ce1c646b4474d829a344c303840b089635a2394d5ad1b251c9606b80d51a491c46b588dae8e17169417d46fd8e323082009c61b0826212c00996b285775aac15d4683829a1a0a37dc5ed0cb11be62cb8c2c8deb5884459883b2b790aeeabc82ba8dd71c645f945cb82c6194a15dd67900f25e7415d40db847a036a2c6c42d07725ef4b3742bb91aa588211ec5ff23be08f4113412185763ccc327817b0b960482266d29d06d90d1e1a3858d09990d1e5ca8583172d06be2d293b4823710c41a59675077a06bcb0083470235168e2d185ba8dcb112c6ae46e38bce2bf22ecc5d92db51afe2f682fe8bb3176442a46958b1601e2344c76f06f91a0e03c8659adb65ce442a45d9a53a23122adc71b0e9a223c448883f254a156a2e2c767051117063b691ba835306a4ba045b18bfe3cca0b0c3db02c115768ce902503b244120e9d10121ee074c8044547844218022a2d701244d03c607893988a6f274c1cb45098a120c1e1838d8d0646343a284cd6d1ba60c9c67842d983920b621f5c3e507d60f0c1cb450183f602bca0144f9884e1cbc79044b9915e1f1c74344b187b63faa257d4a5004907b62f981ec88bf12e4b82439b8b3e151a1c2c0af256d094612883ad0d622bc216cc5930aad06b6395831882fb3e1c16c817c826702c4099411b8236) (ReplayFast.packedGroup 6 0x49c14f8d86821f136c6c384270c1208242f385830a5e5fa47e19349294e1cc4087835281d7168c25085d9049a1b3c03c82dd0c1217ac31288570f7617cc11e8609084e17ac1a08603082617fc312885526961bc433d810d09aa185c23f831704d2019c0754603824e2e3c14f8d688be70b74093967f2cd22dea2d1c5eb14d21282108c2110275128625085a30d9e0b745478afd053e049a2d1c6e3052912862ec860909422c447d088b3107617cc367851705ba2c1c2d18a908be722cc41d86e1161517a6bf2865889430e6436782dd0bd63d142508a9e8bb317642f480070be609346be45f3800e3d9403c45e9800e044c32b95911c461cbc6f845d9800e093407f45d18832015496e43f587ea3dca2d0c335068231ca096c12d05b9001e003814d05b914eeba58bae89d70e6436744e385ba006c5be8ba90a022d6226bd2d9000912b62f584d68943128456644abae7a2ada225ca872e962a621f1c44b1531089e1328a9082d31a7c1ce412d82d205ec255812d002a01520b4c64f02d20f8c20c82210c060892096c61b030205ec255812d0c8d03ae075822688675edc698440987b661021acc4e317390d5e28d82fa8213042417dc0e505f618241ab8007001209945d2840709590d5e17d80e5001215f414a42fb81ca0024abc826516b2001c1cc8b628557393c5c741ad87fe081c0d681f30f722274b838628835b0d5c1ac94cc81cb147c16e861d0556559c07282ab05ba06b4416840905ae10bc17d44098bda1762155c2dd30a2039497f81ad0bda0aac32c82f90d7e28841b88d8e855703940d685ed2af21762072c2dd01ca1874ab382aa85f7181c2f68eda8557181c072882d035a17b40e485a10c3e215c95284eb0556109c17d42ab8bda174416e40e5886606b42f681c90b420aac29d812701ca109417d42ab8b4217b4303840881cb181c3118861100e215494e85e90fea231407282aa8bd332743318c768bb30bfc64945d185fe539464244eba5ae06b20f9c42503e509be1de8248835b0b74c2881ad08ae0b720d6c1ad09c617a45ec8609186613ac2ec41ad89c6306c2f48bd90c12109c13785d10a3630ac5918855253a06b22e8c5d1183517a6271882d181a30cc32a85d98a3630aa2e8c65905f1111620085eb0c1211144f742bb8be20aea2dbc58711290e6e1d7839a8b4b10bcaeb41d78be2075a01cc1830071165e2f9969281b7104c06d45958c16594a2c6c68d2ddd062673c8188823720b408d457d8bd603222b3c1271ac1152e0e4826487170d541c542f986aa03920bcc35502f1039e07382f880130724004453d87c23cd229dc82d03151406304987484db09b4955802289e73f4c8d844d793fa1892221c5950885134ec3a8dae894b2274ae34443810e1acc252444188820b9484c444190224772099c1b7026510e6610899b2b590b7616e84338c3a3b72204c62325da215a1f7c49d055e54aa1c1c1b7256d0de60db838486a71b3437b84d311010b76271861d0ede006c03a9772847f0d04696404b807608fc025885c85771c7cae393750a950ad663e95c7024d0aae6488f5d024d08e6b1d86f10555088e05796828383154c03c41a7983a2c1cb368d2282c3160c3c24073844601cc0d3853b038101ce2198443047205ec03985d102c10a9eb3c8078842f04ac0a841adb09a3a840d68c2e80370d5400d818b01ca181410b85eb0a9a5fc41538622842f17ac10b42a790aa4a74b108178842f0d5400d80e502f2108c32c405fa5420824118824300bd04761e4834b0506503cb42945d004604749834039882e0f2401c80f58002528a00dc4e3003500e61e484170696503c16e96852a9a008a00dc5010036099401c80f50d2a06261de821681eb00e42c08265003603d41a94117883e0ff43048623031219b442a40398c1209942f5862310aa4a8421397e9276e1cac0ca88c8803708ec13285eb003600e4b0f82ff18cd00e600d85eb04ca00e4b0f82ff17fd00e600d85eb05fe103430482652c3e112c699401b8bd60bfc132961f003608ec30383788037006c2f582650072587c2058609022e112c61641178c12188c42b92a5308a215495096650c4e0cbc086819508721baa01cc01b0bd61024304862310ae1eec95289550eb5006e00d85eb047609942cb961f05fe325a00dc01b0bd60994b0f82ff0df1006e20485eb1246165c220801b05fe146c6e0401b8c12006c11d82bb070619342c0801b04ca5e4c08b83c9016a080a00dc13d056a00e409e801b07de0a9cbff840287df099409e801b07de57a405a83c90b0214f410143ef80721824b344039827a08ec1328117056a5fc401c842b050623a215ac2b506a70c5408b42fb8c12188c42b8209081a112c1eb82fa856b08ec15a83530ace2f7a1a9c23b1cae0ad663684d717a50a9e27983ef0b2e300a08bc26500360a9c11d961f0575006e15a8265022e0ad400d857d06a6099430486950f8a1634b3495e886a709942c580790b4a165c1a945a58f8a163613696630a2e041a00dc2a70476006c22082bb85761824560401b84ca0ad400d81178306105c1a583bd2805006e2be86090bd6188c42b92a5054e045c215801a822f1634b3581173089163669995ab17fd15f615385018c0e099411d961f06f3325c2be8c66854f0de42c683790a02182420085eb054e0ecc2258ada86f3))))) (q (q (q (ReplayFast.packedGroup 6 0x106416b809b0a860fdc00b828d026e14d40d8827681db3ac43b497748037001c00d8b0f01b7001c50d401b9d62393c003840700261c6c06d8dc500e6006c64d40db800e17d4116969880d70a0cb954037884206f2009c013006e593c06d80ed049e568463a806b1ab903b600980372c9e036c6ab80bd1ab9036e01b964f0026036c12795a102c603b4ad081632c9e1094329832d1b5d03b655f8b0b0846194a06dc0db2b7e00da06dc0370026036c19485fd2c9e321421195ed115e4a940768d212d7e364a076c419044a172c6c940db806e593c0098b05019b02f45854037800e004c01b8567022e2c0201bd6ab1d62004c076841703060d2c7d580070e2a004c07680db08020334003803681b7001c58d80db02ca4f5208bc007019904560038b30821f001c6e540ed800e365c0038329161d03960038dac81b7001c69b831f1635034ec3086d90dae3512009d6ab0025029e0038ebc8027393c00940958be2224a01bcacb000e029c598401b812a17c46e540138026006c01b8c772b42034c63e40378036004c01b8519080e03b40878d7a806f006c00984c701b635a200dc013006e0394ad08163022e0454ad081630c163e8400d88af089a31b208ad5a102c6045408bccb5084a194a08ad28f2b42058c203860b084a5e243298ca8806f00dc00980e508460454ac880ed1a9e075428c8dec822b101c947959101da37b4087c71b0bea0252076c0d32b41039601b8013098e036c1968dcc81b717f420c822501a7058c00d4037806e2af45668ac70c1618847d04037802600dc57b95a115fa01ae0b18240806f004c01b95a102c61834035928f00362ccc1908aec80d7101c00d8b332f122ca201bc013162e17f400d8163044a10642634013800e286c009401b8a5e161c4ef4013800e1c6c58d8b391662571c2c388a308521e1c2c288cd15bd00261448007800e137400d400786ae039400986070bd601ac00380d3022a134c01b8d26800f01ac2f5860701ca001c31188570f763cec06d800905ba1a14b358d2701da2df206dc06b0c0e039408a80ed021e089c06d8b9c81a703942cc858301a61b3c113966916f904565858d93068236ba087c0e500d617b4303862301a6215c3dd8007002651ec13a8abf19220d0414b406b81ca001c6108c2700d6043c00380e500260454bbd8bd6822b001c07285e7155205345fe83351836181c312885b104a215c3dd8855002611fc04981a708e25cb42218bea821f03940038b430c0e30842f3862510aa4a846118f3d021e2f5a035c0e5000e3084009800701ca179c069947b052a2f5a01bcfc90c49002600986cf082211447394007822a043c01b80070a960024035928f022e0cd411f406b80d6001c2a580370c0e00246489875251e3192035c5eb006e001c2a5806b0d9e01e40a986070bd61894093885482a736642808d20825b13549d74117800e152c01b8009251e004c55f8b0b15ca179c2cc8116824f185c003800909aa17fc23f809304d21214033863a806f00dc0034115800e146c00440db84ca0d045d440078026001c06d80e58c0e12b2003d28f000d036e11d84e2800f036c09e800701ca18743b3837c821f08ec00940eb877e5c52072c0e501d50426105810881d703ac21085eb0cb2034a075c2dd251e004c16e80eb0cc20b5c20c820b1d623214084c183077a0dbca5140eb80260b7433085eb01a627f408740e58bd60a5406940db81b603940a9826506b2054c07285eb05fe5e7c3c28bae81b7036c1138607080e0f8a06dc01305ba034c33080eb01b6587c1268abe81b7004c16e8661041618743b580d30c0a0b742c585eb0c46215478b80da81d70e6406940db80264a74963984d157d034e16e80e50d9d004e075818b01a6181c75d80d301d6004c08a818b053e304a069c013022a03ac0c596ab16825d2c5ca401381d6036c0048013025a04540c585eb01a6180a06dc0eb025a04545ca80eb0212062c09380db02c201e2093c11501d604240968a8f171e049c36796c2824f03ac0c582ab022b0454a3180eb022a002409380130316215442b929d0f763d74b3f829f1891049e08a80090392049c28b984b06560952093c5bb10aa4a74075818b022a21844038f6f1eba0a7c6e64115824e04540bc842501d6062c09e819d0df61b3c38d974b29822e120cecb4b035e1e12093d6ab01d5045608a817901d6062c72c81ac822b04541948179024e03ac0c5853b1689049e08a80eb031604f4093411582f203ac0c58115033a146c075818b02f206b608a844a833b101c2f584250c0e0bec54b8a871526196c10381ad03e624bc1ad86a4822b1094072811505b905e60bc813d01d6067406d8079084a04b4009857d0cb106760bc80eb025a17ac7a28329176905e60a980eb0bd6042409682ff1525036e76580da81d70d5c075412789d60b7208ac5e90d9d043e14886e1195100de2f58607006d03ae075810f1906109465a85e7022a1a0c16e4115871610fc5b3410f8c0e03ac2f5862510aa215c94e92a51f420ad2075c0eb02f20be4211810f1ee61f3445995ec821f043c075817905f22ccc2118386821f03ac0bc82f907ea006c16f82f902f209943048fa10de622bc459952d0f9a20ec0ca819d1c961b8408a88e50bd6198c22283770b022c5c2248ab081d7168c07585d90942043c36782dd1736) (q (ReplayFast.packedGroup 6 0x240b2854307c6160c75a84c88137033c284407f85f21b5c18b40678a3e1162029c1af0511002e0db800a809b16b4024c6c508b246b2005c14f0c2e146c28f800b03fa012424284ff0a0e037404d860104d2019a024c14f001607f4026851f0c2e146c2bb857b0a664d34024805305ea052c383405385c2014c13080df0299014e36f82d080930e342bd400b809a147c0a780e703ee0124029812502a203cc28f83bd0dde002c377950704a9002e00583c9036a187c2e04053816e008c17a88b700a501360a786170a360004026801701e20bbc17681510a061de403381f70a8d01360a780dd00fe07f4be29833009a06442e48f3281bb121428380dc80ff53fc28d851f029e039c03f80f100461944133825f04a901fe28f812500fe054415c8e6f08b209541e38771235903c628d851f265e053c073817b016e008c0a880f1009a097c095850703fa541c377818082f700444a886170a3614cc02481f702f61804c1984ff0bc5060630f8459248649648368491053d053e05880af01ce0c6c04b93c90091028e518851b0c02039c18d8533014606ac0a781f5306613fc03383e107e606044a8414f829e14cc05180972c8a122c1ed818105ed0a7e13b829f064e0d4a12ac4590c3e1d9c94141798c4e36cc263825519221894613824f02f23662313c2552cf23242312c6230e222ea2311c4c704aa56fc6484007800e51a2310c0072e9d0c1e00383068a13001c28440c9800e0322140c0070501116600384588343001c0d0461f800e5c0230ec007284d186e003946a8c13001c5b24607800e2772302c0071711180e00388ec8bff001c58045f3800e34722f6c007190117ae0038b988bd3001c4fb45e7800e2a022efc007167117660038b1a8b97001c53045c5800e377a2ddc0071bd516de0038cb28b4b001c5e345a3800e36122ccc0071bc5162e0038c4a8b0b001c6f74583800e373a2bec007194915660038be28a97001c6564545800e323a2a1c007193514ee0038cba8a5f001c5654517800e2eca280c0071b8913ae0038dbc89c7001c6e944dd800e34aa26bc0071b51134e0038b0e899b001c5d344c9800e365a263c0071b6912f60038bce895b001c5a744a1800e2ee223fc00718e111c60038d4888a3001c69b444d800e3552225c0071a9911260038b76888f001c6854445800e3392221c00719ad10fe0038cca8873001c62f4423800e33c21fac007180d0f8e0038c3087af001c61d4399800e310a1c5c00718490e1e0038c4686fb001c55a4377800e341a1b7c00717ed0d6e0038d0086b3001c6874357800e2b7a1a9c00719f50d1e0038a9c862f001c6bf42ff800e305a17dc0071b110be60038d8c85bb001c6b642b5800e37ca155c0071bf10a7e0038de6852f001c5254295800e3762148c00716490a260038da084ef001c6bb4265800e350212ac2651b660954613959d1b5d099612a8277184d09560038db505122ea41328b11052209546cc84130a3a368c042843d0ab2339a12ac26516220ca412a8d628523001c1448ba91b6a18cc6d786ef0b3e262a144c0071b6a0a246d9852100250a260038db50b5636bc37787192342166c28e8da284ef001c6da8daf0dde5ac4ad587192c162ea444e81630b564a748d08ea10e7a166c24391a9097a368a13ac1a90321099600385211b69095619d833519ce5d94696405d80ba11a2094c4d7025109362d7820284831b242859762847f40b40e5910a82931da4ad08766818f031c0a49746847b0b5cbb592dc845b3ec47cc42298a324d32113c32706462c72104c20917ce03645f8420981aa035c66240e381c61b120bec25d082a4b440be94a283e701c424441b58796005c04e81b51fdd075649f82e305ca425a0dec5fd241906c600381651862373c0038d9725ae111c45141af800e30ecba58dde83171a642d24181815e053cb8d4165800e062c0b281811b62312c1d492d71152201c9b4831d196e20b46c44181831605940d78c23124614646d3416582ca062c00381b10302182c2db8c468363001c2108c25099a57b20c0c4212e1d0596adf818b1c9e0ff40d8820703921084397860b2bda02f445788b30f764a941eb87cd256a06040b241b187fa2f5c3978438835b177c4558004833b5ebc61b418b833a062c0d681af88425c9c0038521189506b61d483fb08421cbcaf688af11624a943c3871b0eae1c0c3a5418b800e10840e4852103150676290819d000e10840d69727189506b6210970f034f001c627419d800e10840e4818b9b6228546958c250e5e182caf680bd115e22cc3dd87cd0302047c6474181881a17e421083471c4505e605e8dae82cb1c6c264416182c219f477a92190e824a020b0c71510a63bd49368747243504a68d081292351054e0039782829b001c7f48cfa82531cf40024127800e365c38e8dca8213001c377854481db1064516805505e1033e00385c4819b3ac4039409b830205ec0674073803600e62fe801300f218442d58f948037001c37797010b81004e00d8073002600e409440738036105c00982d70211006e75880ed003601cc066928f0135033607680cc80e7006c947801300e603b464293bd084e57b445792a50e51026e05e83351a4d006e076801b0c821b4c114401b824e006c009854d04d2026a09bc3351a79049e28e801a8137184c21785fd0416) (ReplayFast.packedGroup 6 0x1d9c4c744338ece10a498d973d034d03be1de80ee882f0b2c36243ef85aa580c166434398ba34146708eb517e50a2e32188fc84c359dca1a40cfab0e033a0dfc6ef0251039620b81bf0a42561c1e083bf0746098407280c884c31bbc1df83c10a4a55ec1f740e58c3e4ad4453878b04c20d0c1c080e484c3084ca66828b0d6209820dfc521082e1d9c35183bf06de06fcaec81dc884b4a94ae3838686c317ec26a8360882f148451943f587ea0a9415991e087eb485c15491ca87e710bcaf743ef8c3e16e42c6845924d504de59081371b710fa6349946087bf036421980d5185509860bc816b04c10f5606c95ba875b0cb41a08d68871b108421282dc86f3128414483a709d50d160b680e481b3035c06c81dc863708ec2ff42f787fa24cc21b42d1af5e045215cc5d9022a0ae41be817309a50ae6073837d12ea0452084c76b021108069a68469008a080215ac51b0c3901361dd8e028033103400c804c806b0cac01a414b8b3e052a026c60f0099072e8969025039644120e9c5652f81073e0e981cf0396076489441cfa042073c80a41c38572371c2149585056a070c29081ec8387070c06482b91b8e0ad40bc82d1188a56840b183af05ee376cac087b3254a571c6f642f78a3a0ad2172c3af2f150b460e1973d01910ae60e180c908420ed4bd78dec853f10840e180c91e5237b210cc3e92d2d070e15c8dc7056a070c0bc83bd053e1da48be8219076637c468185ab06f10ae615a81c302f2593c62295bf06c632ba14fc1ed053e37c46e382b5038605e4b278c4507fe182c397803707660cd41948d031a9609046c0429f83da0ad46e3829f2b7e32ba14fc2b5038605e4b278c4507fe183c19481b706960ef46c094ed1d1e1cac68183b3006d070e1aa81c3053e371c0bc83ad1a060ae46f881a3188a09146f642b988520ad498e8d4b2b7e32bc2d581b7070a5cb40f6831f1b01070e14f8dc70782070a14fc179056a148415a8435007231143fa88010f765c146f642198a420862133d64f02160322130c17902de312212ad57903d9086605e82aa83db09540bc871b04322c740f68acd166617c471988a3106e098454f965b045d09860f68acd2b7e177a12ac5df03da2b3459982552b7e2a7a12ac219163a38cc453878b03da2b342ef9697098a2ada117d67901fd0866ac381790e36086454f83af03da2b3402a8ab72cf203fc2c9962c843307b45668055156e177cc3781951d9603fc10c8b3283db095454f81ed045e3ac455b422f845e5d2c59941ed845e2c741308ab7075207b4599426184aa2a7c117835500e5095612a80ff033608bc108c3af042109561178255163a177c13081c906aa12ac10595a12612011c0c7863304cd063e299818e84cf177c308822f1d8e227497e85f5165a13bc2914261845e1c6c1aa9772849f167c0b7871d074e107c1fd860f0fea569c797880110060f547ab872d03321fc43c3803106ce0e6c33883ee845f08bc58e84292b0a05e2117c41f02f2177c1178ab72c9e093c54f4255883e093e1da97af166508be117841f2e4d08be2fc840d02f208bc3dd92a51c563cec95a875b01a20b940b187150daa2bcca74921116060c8c570422f82f21f1c20f880126d20e8c307822f032a22bc25c876316061caca7640b7816e0cf419984508487090c228832b0be5090e190833705b9081e1938321087d013610386d700990846305872f0b26156a0eec3f503ba148455241dd981207741a08bfe83bb0fd40ee8bd304863014305986f032a1cbc604824f03ba2f4c7d08210849f22c498696191805090e0ee967917a5084611d8bfa83bb08445ff8c0903ba2a94ac88bfb2e5a0cfc5f3421183ba2a941a08c0883f721e48d641dd8a420fd20edc60f084e4dfc11741c3853205e20dfc333034d06e6002872f00f106d683e90a703b642e20d9c6e901aa30420d7c593068906ae31f96d083030834108417b8db230020a9c6d70db231aa0a7c3df195d053660486dd18890156b3c8054829756543aa412f808200fcc3d41258b0e169202ac42d296e396403c8013037206fc9c08e5900f2004c0dc81bf0c760324127812f30f601549e885b306020ee4092412f837e396403c8013037218ec064824f025e0774092c5b305b2187c289411f869658dc0c18e79082e06ca087c0e701ba032428b83a9099a042c06e85170752133407380c90c360e8c256810f0c0a0cdc25e410f81ee070a078c245021d039e07380dd01e20d1c1d48117099903c600d80e7022e0ecc1ab96ab0a5e0c542ff832b0bbd03be1a580130306105c03c94a30e1a06dc764839d03f616b4c4140e7814e176206ec3b5075e132406e81170bb10376abc83b50a860ebc26481c90c36138c06e8315039a0b74b1e88af0f764a9479d83e301321144b0e851b0a0103761da83af0a86138c26483152a5a1bcc16e40b7884610fc19b835881630fd417f831d07c5026e17f832b034d01362068349123a226c44e80332542090c11786c30461002e04d804d08ae06c4058800b0a3e02dc8548eaf061a580a05bc51f001602dc1348248816f026c28440b18136028e05880af00931dc4024404d81ce185c026831b0f8a028a026c09b0ee2054c00581b70406026c3b880ef0099026e519800b877a002c04d80af079606c432780f30832113a04dc00b023e0ef404d81930ece))) (q (ReplayFast.packedGroup 6 0x3e61bc87550e323752075c60f084e22749508231276e0cfc086819501d633d2074c32d067e069466940238ed2008a046c6d504d20234af5841901d20154ad086d7163e327cac88d7108560b5c107944f051a1742074c0830dae36da011c5210106008c0748b13065a10bc6b240e98bfa008c1ec822507ca573421580c101d246cc04682f32a3a03b638191ac81d30b8423191b70e0207ea011d31b0a42020c589802327ee04e41968d648047020c29082691b6e1b5c58985fd0416324cac891b31aca190416b84190f8203a41fb822501f2513c0ad833f00460a14674408d8dae1b6469d4083811a020c0cc8d42811b0cd41334083826e000c947828104ce023417b8083086a04dc0018249098a042a046c1370006082c134826701060a4c0cb825d098a4b1c1a583bb009a57d47b1817f0e2a0de4ab6889d065203b463c828701190de62f885f51ba9065e140826705be0ca40cb42f78676337209bc281033205e409b8cfd053f0eec1bd4137826e4b6a140c1370842020c21a829f00720a0214fc29f1fae06646f0429f83322eea140d7270005099e09b81ed03330cf409b819906822b5a0ccc1372602090495f41378a42020e0cc82810106393c09b408383320a0421a8291022e099c03984a10842071c3ff929d25420de42be93d7276e392cb1d8ea104ee065408686f10e564b941a980bf01060f3480d42678006066414087f510021eecb8285c48333046c0cc800b066e09920ccc421086a043cbd785c4826f59e42cc410b8842099cbd785c50842100413384370ffe5ebc09b95eb021634f465081991ba904de65092a1041609a421a8e4b1642044c6b992c7026d099e21a83a3021e0ed41d984c516de099c1a58b5d152a54cc1948b9084e30a7c941827125190a7e14f87370e8649ea14fd2850e7249ba138c73d24f10666210838905ed065e6ac8cdd0482348a062c34101ae0a7a02fc1632b4209c2019c401084210dc3ff929d2c76183c95093550baa200495287bb2f5e3cec2fc8a0b256a5c9c71586670e2e00cc257805f0332065c062872d0d96120a1c4c3a32c3a0c7419b889d2e0635e21c0caa901b2307a1bec72527090dc625484e915890d1606c8c3f01aa35120cec1cf019105960b283b1075613220b2c423074e111207bc0f7095a13340b985a481ef18841a2838a800703dc61480032b0e3072001c003187205945a38589186d05961eb81652b7e2f6a0b2c0031872109cc2695cf115e4a745a392a5186e000c61c872f000a0a2c32984a52b5a4c5c0b18c1d07f23eaa001d67902ca2ab45ed8c3d01ee30a4ac88c0f085609a41eb8519186a1b5c0ce841105ae513ca3b800307110676083864107aa423a0b2c52107ad03de61e837101ee2d1c21083b5033903de21083d701ee16ac0db838517de0ecc0ce40f787ae30f4adf80f702ca0cdc195833d1a2a047466140f78a4203dc1a0930125b65d9456b437186822ab2124d5eb007103de07b8ca304920dc4af5801286e3092407b837102ca0df21b8c269065609bc63c40f781ee0dc41bec34115850dc619b8c6906560cf463c872318b1092619b8c6881ef03dc1248371072a1ffc950983b187257ac19b8d3e86e32d1caf583371701092603c831b04d2100474a886507460d0495f930104922c1a07bc41f08020cdc07b80790c1a0c6c7a4983b03363a543e3940107621eec95281631c564ad4505834101a21c5436a8ae9160e484456b431b8a32032207bc3370bf209a418d80c9170203dc1f8832b17224b1c4498b9e8637107c19b8f4906361f1c400983b2fc20cf469f8d9f07460dec67c431b88024a9475c83b51d2a14646eb42fb8b3e2c5a154c21304e23cea117cb5d1d323282035c42f00d505de0bb82ff25ae229c3c5822f070217aa117c2a902ee0bfc96b889d253a10a44518837078252ac1ed831b0bda3ad4750822f05f50c6e765831a855305dc17f82dd071a5c9a0bbc17701b617fa0bbc1771d6217ac1d784130e36101cb1183170bea4bf445187f30f0e069422185a302de0e6c154836682130f0c084431b85f6234c2d142b989ba5cf430241a7822e0096012854d034e14bc1be860305720dc42694025804a10cc1be80ff131e0c6c26942b9880a009608a80e70bb20df401288010f7610cc8be969705720ef41a344338ed60df40d3852f080a134c30184319d6a0dc2202c1a70a5e0d8c1be422f836e55fa0d3c37d045e17641ff80e7034e00dc39782a68637091408a422f880a134c1be85f925fa227494e822f063510161dc9294845f5884117436d8e3605e2183c3e30a02248c22842f98802102c22842ab855613241ff838a85570fec20283e284ab11fc18f85ec834f182c117411f80c24ab41f4411b823e046c0bc830709c60ea414c411f823605e418384291d82069cba582aa8237045c0f683070236069c08f84328237561c271834b060e046c29d841f04aa10c41b684bd0c1e4edc7258ea10eca065439588c906120be208dc11703da046c219c25509790db6457929d06d910c63e392a106db3a741b6841508990d661d78178860f0c1c2188433014e396c0f643078866138c2f3853b089e07b412a84bd077a0f0c0bc830702ca069c2a68370860f0d64183832f03261132227c0a708670f0421984bc84ab10cc27180a701ba095429d841f2f5e0aaa219c43302f2) (q (ReplayFast.packedGroup 6 0xcb46064323827a139c086417782ee159a15ec36d068201d213fc27f06760cfc1988d3884ff09fc19c8341198109fe2298cf2846f08dc8c18231232108de132828d22fd071e19f8c568327364c19d8ce0824304841a0833b1a1104866e6833f19d90426768839c813304dc1be809907320424b9384d6821304dc04c83990242042418b412181320e642e5823b0482152c1ad83b300650426191829f06b502661b9802302120af404c831706460d6a084c373004604842a5837d086a135c1d481c70192064c18b832302120d6a0e3c71b075203cc20081c7112620042f287f1254a08dc9ad816306cd0486090827f2cf203242dd84d70b1216121bec41f083a152c11d831686cf5d5c1b3437386e60ca418b437384820cec1ad41379a8a0df406493f106e62bac23887f50676349409b8cc52b7e0c54635437d86f235121bdc3fb094d0de6210839286e714842384369abda054c4578163254a568418095ac83af0654c37417f83ae05fa1abc21115e90d4e2fe80132ba201e21a6c357192e0d34636861906a50d3665a834d06722b1a1abc34d158e0d0465a4353996a31741a6833f158d0d3629085b6868f58f421c4325ac7a150a180c40d0816077217bc4b30af5075e0eb8ead24ed0b461e08294855307ec0f6407780ee574211ac48704690a9e1459404852f0a5c8c8919b044e460a14ac2950d8a0a440fc8519297e1da414ed1a5231a0a248d64297852e0924144917e852f463c1179180852b147414841d78aa2153c8a1410d852a043456a81d715ed0436086832d19a10a56679810d03d900de264860b0e5e00da148c3c1077a006a001c49b00050a3624e8002851312640014087810e000a143c59b00050a162d380028503117400142778b22000a133c58f0005099624b800284a7125400142498926000a118c491000508be2478002844f1234001422588e6000a107c49f0005083635a800283f71abc00141538b0e054a0b5c13d02d505f61e4817c826f04dcbdc418989824d12077c18901dd075e192822680c301841f441c1827a00e2039c13d00e5057e2b7815e81eb0f8407a41bf8bfa4f7c02088ac836715143048f490ab106b626b801f071506962ce8002834305e47228d38833b068401141998996105a0cbc1ad1c4905fe9319253227615ec0e0416d89ee30ca042c0850005054e32981d70e3217c41e788372bc1053e0a9814e82d706cc06c8d1682b7187c8bc413986fa0e0209bc3353019045644b87f4821b0cec19f83251add042e1028301019103f60fe819c81f30b2436240638006018c8c640eb82d605b469340df9eda05acac740898112000a046d6dd07c5020e1c58e4f07c5017e06f800280a7045c011402588b6000a011c0230bb2009408a80bd054d009601180e70bb214bc20f82d08047561c01180250bb201cc1a384d31fae0452011c11b09a604540128023068e0ebc3b384072dca5b9c1ab40239d620092001c0230006014c041808d1b76017c6498db909d61c6495a88a32b7e20dc2cb8baa811b014c041805f2cf2324a02fc053010636e40758b1309d6008c001805f1b76184438c82692d6256acba594c1175622746c78d2f0b564a8476393d70bba4b1c6b2405f80a6020c011964d0005014e04680f900be008c00180531d3214646ea94df2af22c82029c08d00a60c6a07cc0f900be014c01182a9000503e607c802306c6000a07cc05f00a6008c117800280bf03f407c805f0f76008c00196b119420a746ce40fd811a1ee407c986f032a3c7c30a820d107e148407e863104d2140c2f196790a5a01e42c9872f2d6d03f604685210f72017cc378195107e59e403c8595131e367207cc7c31152014c01195c90005017e046835500a6008c02f818d0dde572c883408d8046000c02984a12d621712029c053011a56fc07e80f902166144634410b8046000c1b1810b14a210c4311410b884e5be400c40fd8046000c51e8c9f08620d8c6cd40f98046248c001408d80a6008c001829530a2248c13240538a32014cb3c857d052e008c001836308620a22029c5190b321464046857d2d4e008c029408d8046000c1b18eb50511008e011851900460234b118291023601542be959104ee5cb4148833f06a5023604184eb0a32008e041808d004636fa046c0eb00aa023420985fd0046376c6538b2701f20b7c9f793e3063e35e4215967b0de238d207cc0550046329c6ed808d2b42082c6a180f91af210ac16b94770bea09a41b4834d1b4503e620981a5004603ac593832519f903ae290808c81d30edcb7340238046023604180cf09d5008e04680e90216008c07c961d2e9a2c1caf58d228047227408580e90046015404680eb1586321caf5871b0c8203f2075d29d2542042c0748023011a09a4725963d021a03ac32095eb04a62be2085c02300aa02340858c9f01f24a9414e410b80460de40748055011a042caf58ac31642571414e410b80460de402a95a1011a190408592a5053a32846348719235e0c841b9864518f1042eb0e87550e3234f2075c6ef2b9646ba074c0230826023407480eb08565684134820b0bea042cb0e87550e32572c2a48d3c821704f498480d100aa104c2fe820b113a2294952882f0a220cfc268929d04d25ccc62c86c50c263a84c269641053a1cac03c8565037d03ae0468023082601540748c9f01d6) (ReplayFast.packedGroup 6 0x29e0538053017e0b0c16483bb02ca121420d942d04c6528c7c283d92671059602980a7017e01242e385c91bfe15d40368f8502c9064e233934d297e5ff434081cf071e04a20c2d1a5000640b20b2c3bb05920dfa053c5210091014e0248521009216ac0db85c90b8e15e42fd83bd040215dc3e282031d9201c40c2964300a6029c0adc6310539029e1de91c91f0a3b64c1488e880a70d2c2e785cd082a09747b18a2d07223e14167404980a601243b3898f014e045e08796ec814f029c3b3898f023a002c01940b1931e020c14f8242814f17343b3898f0092046c3628459243a043c284826f016d01261dc83bb009100ce121811a8023029c04d8421002211fc02981170106146c0198470814f0cdc08d40118126004204dd57900a5024eabc807280230044053808d8a36008a008c08d01261084041801102ee090404d833b0046002c064811b02ca020c2fc821d0359026e2228f4d0192002c03940118106108408b8011053e0d6c019c0190235004604180530016032414983b1002217a40194093811a10842a585ed048210e400880830a8a06cc1d2800b1f52008a008c2d7085e014c09583f3051e0c3c29e80112a8d0236041842105be026419480230016043c00f811a8107020c0ad83e301620774120809a810702c40ee80830016056c0c98559095a0f8c200836f0762183cbf08e95011a1ffc2c586f1254254040498e4b0e260bfa0c9d5790107056c011811703261564b3c80830b15064e0ad8023016207741f1832905fe5d9419d836e8163056c16f8193047602c20c9c15b03260e2c1f18559063a0cbc17f831506dd064e0ad83e30752056c1f1842107fa10dc212880083033b34011415b83020bfc072815a830306040d3836f0326046c20380e9070d069e21483bf034e4bac0ee41a78642046a0c9c11b095a61440ee815b01ca0c8417f4181ab0e0e2a07bc0f70c3e0634377910682ff1bbc07b818d2231056e06d802282af0c6c08d41558882094c782414187b2507a04cc0990a0104ee0ca821081f703ec1a0833b18c104c6837828920a5049e144901c822341a4837824920bd03ee0e38c9c81e3407c113901c81c7038c85b90b3044e42ba071c0e3215a08bc85840e384920a2485540ad86be05fa043c087015a04f402980a702ee5cb4053813d00a6021c75880ad30a2038c07883312dfa1112078c0530c0e10c426e40e383ba0cc41b740ad827a014c05398512d5611fc2f68545066210ac21c83cb1d825bf42ac4087814e6144b5582fd04aa0c7c9eb87c7010e3ac40ee4087863e029c9529851027a014c96b84dc806f021c2d7813d0b5a0194056807900a60aac0738037010e16bc09e85ad00ca02b403c80e30682046a071c0f107c502b609e80870b5a01942d79851027a046c03c8339089607740d3824509b9021e043813d00a60014c2896ab1d62187c056831f066205dca60836f2e5a1562056c4dd08965d2c0ee4087800a021c31980c0810f0f040024065802601e2025c23700c90016002804b010e0f2404a837504ba42a418683ee810f012c00280a7038204f42d58079010e02561e182832d06038c34d86990541021e04a8341010d02560bc816d048a02460488dcc810f0cb41d68d57048a0d9a039c0530035019680e9023045e407a002c04b027a019403985ab012a021c07d9029077a406c0568cbd0e761d140029023061a520a056ce0d2052382c09e807903825aac96380ad066a1c6466340fb812a0ef404a807300ca18cc0a18145038204f486d90950a325b32056cced17da567462b40878096025404380ad077a406a07ac20d204502b6159829b054a408c80c950b202d025603981c10b56019402585812d5601d404a80872051025609e8079012a064c05e8cda812b01d409e8079015a0d0c4ae809517a102b6676895d17d901ce09e80e700a601cc032804b015a40a48bc808703ee0ddc222976d06dd02b6093833b06ee1c742224065827a019402986ee80cb09fc37783232f6a01940f881eb01ea09ba032c5ab04de23243a88734809704f40fa81ef03f2012c03285ab038203ec07a81112f6a04c433780bb015a14647d840ad815a4b1c1914131827a32f4a1a88c8822304f41bf81572f8e620cafd83d9082a0ab207dc06500961bbc03a8633237501d69bc833b00e9032e8c49195045e46a2025c04b00cb04f4073805300c9030e51682f280cb07e4377815a809702a404e81f903de07d409e85ab038201e407d862f0c6618ac09885190a720444025814121b5012e14980cb23924d04164915d21fe449c8b79089229601940aa81030186012a065d09502065d5406591991da25f041a78636822314e409e822f02760504088908d22563c0408197550aaa032c272800482230504149813d23920b24088907f2246448408382df311104461128555000a1b7c088917522b2242c8a341118282455c0889105121643e2088c155027a012c42e80c302221f44ba392ad1e7e420a09dc22f0526430c86490d123920b2486390c5293e4abc42e4131813a03ec315862f027a16ac03c81c1015207bc28c813d0a7252fc77890cb224a050484381032eaa032c2f181d32c6209ca07dc5ab013a07e4b55813b026203ea09dc13d2e5e060409d84d904d2184c31786330bc614d4b18870f0c86192c35e873e86e712dc08443679866)))) (q (q (ReplayFast.packedGroup 6 0x19d431f86432a7e07140fb814f02ba056410884ff1bfe01e439a80ad1dcd053e0d1819080db510415b40318ece01b400286790ce61da449e85190a42001433b86bb1fa200c40d18107029e03241429170829f02a4251814f065a4214b96816a826f1384173813683ef1da449e86d280db001433c867500da07dc08d86330d76001433c86770cea00c4161811b0a32070c8b6802509c207e48ac8e692192089c181916f0a0a0c4c6c341f98a0e092c85082272145022e7348003229101b600286790cea07dc35d86750cee07e408d852103da01b400e808b0a0e1d1c343401d803a141c23a406d83f201b41af86790e8e4532036c6750cf2454c16186bb0cea19dc002918906ba046c28c8521038619d4012910700da0ea4a0e8dcc83f318cc08d41f782f20716c1492970ed1056e90591ed239a242c872411f805e1a3ca8a406980d241e2078d0790006492a045c08b2042149c118918e811703c4001825322fd00c68b8901b000645b200ec031003901a6925823124c9016e02d8253000648d202dd05f044e414a018c03120a2089c82e403784624952018c253000648ca00ed23d24a608c483340058ce60b2c01b8031038a00c401b8005058219cc282801d06120c0c900401d800a141c16085050626007435d805b023e009457e405b80b614642908afa80b7008c28d8316806300dc00e82c1059619e41498031202e406401dc915255e09e2018c05b0cf200c42f09156806300dc0a18057003a016c149891500621f440e492ad006e0b04149827922d618cc01d405b806e007400282c10cf21aec02d8003028645348af82e3046614148cf405b800a00dc00e82c1059619e41499017203224543e892ad00c214148134037800a01a402d80370a0e0b0433c90c5218e0b8c119933e80d3141c33990d280b70074002850705820b2c33c867305263fec7fc9001122a1f4443d8505044a400a01bc0050a0e0b2c7fb86bb003a000c002850705961a1c01b803b0c66436a00ec0050a0e19dc00e8481003a001416086790cee19cc8c2914922b60b8c1198505230d00c6017868f0cd5007616586772039001600e8677000a45fa00ec677000a0b2c80e86bb04a6007433b800509f61d9c00ec005059619dc82992350ce619dc0029247000a19e433b91cf0d7619dc002801d052600bc33587d1255a1a8444c90e70a16492200ec2c123e60b048f782cb2076094c9f591f0800b0b0433c86730d760a4c00e8231006201a400291c123ee24543eb879500b647e48fd86330076142c0e4956f21c1016e37f811b0c6647ea002c0690d76007411886790ce60a4c0ad80050c66498435087dd265a078a002c01d00b601a401886bb052607dc3c8803b03920f2c002808a83ef046c034801d0d7608c433c86730cea0a4c99681f924ba474c01d85d703ee44520fcc9150dfe47520adc069003a00c435d82310cf20a4c285815b0fba1f8c996879503f218cc11b8915043a437211bc069003a00c435d82310ce60a4c875821d80760724ab741f9803a1aec11886790ce60a4c0f1d1db122a497a0adc50b0d760074118829302b609e4876415ba7d601a635d801d0462000c16082cb0cf219cc149815b23ea474448a87d1255a1a84928850b04f243a200ec2c1059619e43398293003a40c481e9059046e245201dc6bb0b71007601d82c105961aec113801d00d240fc0fb85b905960b043199042803b00ec16586790d761f4400e903303ee08742dc401d859619cc35d865d052600f413e891504b253d416f906306aa3fcc0fb85b9008e148428c801c80d30a4c4d8403b85820b2c33c86730cea1aec1498069007607e40f1905d208241c4335890b272a1f4480292ad27ce142c83a4069a01e4034805901100d200f4335890b0fa23fd495693e70a16404a0fcc245078607e2122c2c1059619e43398293206240f482c85d7046f1f44956887b044a416c28582791ff9089637f86cb060a1a4c37b41f98a7e00ec16082cb0cf2197414981f908ca202c40a92ad0f06175c81780690d2e3d0c9f38ff90a1640d20fcc6bb044e136c08f852b03f20b2c33c9033043b18cc81c41f989b61aec08f852b044e0b0416586790ce60a4c2eb87d1255a4d8c10e815b207e0b8c03493e708f207e210ec2c105961aec31985b50a9a410c034847c827f1bfc09f41f99ffe40fc819988920a907c6a9385b483a70af49c3411f8a421aec0f883c50ce60d540e9828105820b2c33c86770cba0a4c3b886d723c6061490182590a0e14143e890f3023e4a1a0f8c1f10a4207e2108c63109e107e628382c10a0a0c4c50b817683e3074c36b82cb0cee19cc35d8521030a1dc41e585b902b507ae095814082b7056c82c822720c50466142871b0231078e8eb8231206d074e290811a826f04dc69841cf8c660a5a044c3b70112078a084c39f0211071e2d58382836748ec9188253209d06b60d681b30492099483141b3a0b2083c92741ada0d649a41299256834f40b48c68193846246620c2d07324be08c4923417b82f648e4107924082f70a34001926882cb059482c9063044e41320b2c15b2472094c917415b800608c4927414d82b23b52075c14d03ba1b6c0bd40a781d60772029d34522250126024862f009217ec02980c9014e4d140c940a78092029c0ad4127a046049c81040a7809218c405381852319) (q (ReplayFast.packedGroup 6 0x11dc65e4073802216ac02481b700e6080c76480932e3101ce00885ab009206dc1e082d103fa16ac28c934d00e501d613f80c309be07b2039c6ef0ed201d4078927880931484008c0110202012405180728093004408081b7085201f4024407381ce5bb2024c0870045004676e80730016004400d83190065004600d811f0ac21dac134804901de3c54008812d060d047e0db82910405046636283c3021700140854115841e000c9224097826241a203ec097015e039403e94aa821703a40b486bc82030f0c16840e98d8a034e00292f680eb01d49c3406b83da103405b85f70dae4c7c44e88a5253a1e2403588df01a659e40748abd02022ae43588704820359e4ac38abf016e0904061821b069903a605b85f7081a1b5c03588df263e227494e80d32cf20c8406183270c322ae2069c84f01fd01ae00c86f30de202dc206931f11461e1c2fb82130046034cb3c8abd2b0e147455f81fb01ba03241e081b7144e01ac0618251157103761d7811881a703fc011958701a6032406e986f047606541ab40dd957e1c6c0d740d3ab0e03fc05b86d7004656fc1e08abd157e51dc397871b020e19041b8803d04c242fa00cc0b7084e006205bc0b71612042c0748aaf01ba2b1405b8b0901a60ecc56c8315053e5ee2074c0b71612008cb2780c9076a034e06e8ac5083e034a05bcb2901d2008c0808aaf0072032458a80dd158a1c7428e80b6820303a458a845f165103a608080c9075e07b42038b29053203a41df8ad882032ca4011810101262aba080c023080e0f04ad688a3106e227494e842906aa0374562821311a603fc2d581b71d92080c75080410e5609d206ed67901fe045458481010192008c06e8b15027661ba08ac0dd0217561c58a4101ab7e008a06ed67900f202f459440d3af5e2ca2066d13d0aa6499a061caed014e2b9c20080232b5a4a940618a8d0072077401184212f5e5d2c1d98ae52b7e2b3c55d831509722b8a061d5ad1152201c1e840b78b3e0ed408a81fb049d029e05380ff2cf22aec06181dd06c607740118aed2cf22aec213860f0be202dc44e929d0ec61cac2148ae52e7a2a342d581b7078206a412d40c3814e03fc0118aed2cf22aec213860f0be202dc44e929d0ec61cac45187872612568402395871d62030c5728aed0852008c3088a8d031e11841cd8579077e16a41068ace818706dc9d940b7a5fa561c57240a7814e2b9c576802306d20f3c21382e903ae2aea056c0050d89029e05e8aec813703cc20c836b030e18f41104093ac9e0332045c3a709b901f61ed853680db5a244b54061813601b4b55967900c101b602a809280c3187c2d9806102fd01a638c837680c30b64092855680af00942e1403d9fa219048d8403b881e0f1494b825d30521944ad74031821a0cf40f6402f816e046a00ec06d2491001600e8005018200c435d8269003a19e433b86730cea0a4c01792472512478c01e95150fa21f5c9568795007643cc283850b030a497c94382c329aa480a01dd247052600ec0c2925f0586480c34b8f4280773c0c149850509fe4a1c030920305863b4483980032ade02b4939402f80fa007401886730cea1aec33b8679000a00bc01d8193205900ee02b807d003a19e414982c322d600ec8ab405780fa0074018808b0a321aec33a86730cee19e4002802f0526030c0e184e101ba1f44956887b014e142c02b82c30496427c11290c080af1aec00e86750ce619dc33c8005006200bc045851900fa030c0e184e1052603743e892ad014e034c171850b10f601a4036835f00ae4662069d1db213a08c406940dd83c6245411890df213a034e12590388187007433c807d05261bfc06187dd265a245486f850b23c9030e03e801d0062022c28c86bb0cea19cc33b8679000a00bc37f80a70a1601b48f2824b097604dc86040a7803a1aec14990ed0462401c16193fb21c501f600e8031011619d433b807c81170674087851b0016187203ed24b0e8e149a02bc0050ce619d436586ff0d22046c0bc81a10dee14841868f9c805f0a4c283850501160b0c768807d00ae414c8e790e72492050c0178309027d015e27f850504d2029c37f928b23ca41dc87a8fe70006050c02b9275023e02b6c4080dc814f13fc08d85190a425f3c0f6988103761d1c078408b85260c4c080808b014e471c903920506be0b8c37f8d1f1c8a05e2053c0a7015a1a4c13d40ad84f243d2053c7dd0fbe4cb443e8915044a4792045d1f321ce4924112888300c101b6930823120ed00c635d8269003a001433c86770ce648249108f77239a0a4c48a87d110f600c416190450462000c90592150a0a13fc768922331021bfc08d4031a3da089491185050a16056a00ec7670ed2068c3b48673003a3c0c35d8269000a19e433a806d0ed210a43b480050876148428c86330ed219d4339801d000a19e41ed8411011600c400286730cea18fc321873509e5022e08380c9143a063408381b5014e27a409c4031838e06dc1618396803b17843b385190a4200c400286790ce619d43b4801d06fe042c0a481f7011602b40838fb12eaa104406140ad8cee19d425d823501a5022e05483af019100763b3851900621aec00286790ce619d40568041008e07140fb85190a4219e433b867509763f4400e835f0116405a056c7690ece1464290861300621aec00286790ce6) (ReplayFast.packedGroup 6 0x4a6208dd1ff23fa1cec8f4411786820cac55e410f87960b42079c02f08d1027e04f80b5009102ee16f8641020e075204fc0bb013e012205dc0f3017503de34e805881e702ac02440bb805a004405d408b81160164074867e81270164074850c8003024c00040f184220002077c1cf000100e601c800081db0c6c00040e7837e0002072c3610001036e0de8000819f08a400040bd83820002059c541000102c62938000815f2a0c00040a3ab42000204dd88100010266abb8000812b4c24000408dab9a0002045c6110001021e3158000810716ac000407f8c26000203bc5af000101ce31a800080d318bc00040678c5a0002030c5fd0001017e2fd800080670a1c6e0402f8a320002016c5210001008eaf980008037325436b8c9c80231474000400b899e017a004c4fb0003033c00d80012b0e002c0e4811680030eecac38509005a036c01182b50066000406d80230ece0234320801124fe00242018066802319040178001023601842a185010eda0be42fa801124fd00ce019806902360ccc190807f146501a601784510002046c06d802300d2588c30e8641234e147c0fd40698106002cb58844a805f10d4005811b00c200bc1218337050611fc18a808b0135002e00580c900d201cc06d85b1004501ce08d800b0c0a01cc19b85168017036c011800b01b601cc000811b004600bc111824280e701a406d80232c460324039818302923a7a039c0db00d2008cb1180c930a21bbc30f807680d3033c03080690c12020c000811b0a2e043c3b8841f01da09aa034cedd01b6008c00580db00460004043806900e6088c017408781b6008c1de808700e6047401740878ee200bc00080db004602bc169808705a901a606d81b10045004638088de8003000434f801100b31b1400286bc8023036c28f802280030004b1580010592036c01180b3015e0b2c002801102361af407486990ece01a4a3a8909016205dc08f80c1021d00463b38059002201a600080db0046001416580b30d7a03a40c54011802200ba02cc0330023263c004400788524a64a55400180b200040038011077e036c011962307461ab408d835b01de1b5c2fa8095078e03241bb806902950256222970b136d004600380590002004404a985101060264224973d2b0e111204cc00700b20004008809530a20f1407b4095810601fc08d820706420f141e582b880ff110c1e28176800f004408d8243000200441d1811b00c201fc36a80950106282c44e929d000e0c9416e400780c2001c13540958ce6036c011841901e6028ca8e822080ff1dac06d80230a36025408d91b3065601fa04ac11b279a1402008c00100b2036c0118011012a0b1c04c8e6b2c1d026600080990746036c01180e50137018423f82f90742114204cc00100b2004408d86d90ece46ca04ac06100b210e4000801107460254b1d88af254a1d9c04d86990132282c04186a301cd026606d811b00461b5c04c835b0cf203c204dc0db030100461d1806101b6008c36a8673002210e404a963b115e4a945058083013629b40738f710da2592204ac0db0e12008a008c67300223dc409286e680230b5c06d89c10045000606d8023002202541668001017a04ac17782ed04be0544091835102e904aea0a96d5024b1b4423740bd946600442df80db0eda008c04a80bd2bfa05dc08f800b021d047e911830523d902f65198032812b004436a80590d5a046c03080db004602f470d8151023e0254a3b844303d20d1a08fc0db004604ac28440bd802219cc06d8023146602f432081ab01e3149436040bd81b61b5401180a30106226c06882170a11028e06d802314da0b6c4844095ada6004602c8095059a026400880f1087e036c08d80230642110c0f5939a8133036c08d80230dae1b641ad8171087d004604a82cd00b2108c3b8917d021e00441bb80bd088d02565198771012a19e408d86bd0d3246cc37f91b6812b036c01185251466026406d80230ee2028c019810f005e147c04a409982360b7c5198771279a0262078c0db0046531406880f31136020a077c2e1293101663b380588023036c01181330021039e06d80230eda00bc20c80f3251e026c11e92228147190430e922081234b5475c408d81b60232043c0db0046147c28d8ed10c821874997818480fb036c040813d010e0c6c1a9863300f9021e28e808480fb01941e0940a80ef190430e91ae80e701cc03b807d0ed201242d681b7049a0bdc05a95b5283901f61e0876880ef1d9c039c0490b5a01cc2949735036e0e142844073809214740ce4049802216ac0db80730786071c76480a900920304318826929563ac4ac38409032201f43f3404980ee01cc00881c701520f0c0db811904d2021c03e8631009246b2043c011036e16ac28c80730786080414b407d89fe15c4772986a80ef00442d581b70ed201da024c07d0022012403981b70b5614641e182010e9245b203ec011009206dc2d5851900e60f0c1009180809306dc03983c300fa12c41f5986b0022071c05485ab1d92146402494ab007209a4043940f09fa064203ec28900e600442d5851900920a0c0fd807d010f07ec0f681c3004a024203ec5190c323ac4ac381ed06da070c08386ef01b242ea039c0110b56146402481b700e60ef4b2782572aaa080c0209643045a2814242806f1f5e115474488e92772))) (q (ReplayFast.packedGroup 6 0xb2c0854043a2fa0734885403f82020b1405f403d805201140794029807a005c01f8029008646b2014c03d00d2005c2c082690d5a013c0148e3b03e1013e14680b0807f013c076823f226500f601e805b012649bc01f906904ca03c492a4093807a024c04f8111041e094c92d409f81e2016a049c03d00b600fe07e8270807b00f4016809f012601e401f80e924f5027e01e802d22661544094403d805a03dc049807901d200f201fc5550a9e4502007c00f007e039a010c02123350276016812700f2065c04e802d01a602fa04ec07b052d025e0e180df02f1023e0b781731675022638d92fd2b3206ba041c16301b501ee00b85b480630a4c191803080ef0a14044406bab1a0bd2032c4110cbd017eb6b942c80bb0044142403783ce002a00bc0070ed201dc00b80650392017c0328077034d005e00b807701063b44050809c802f01dc00b80f7005e4d1403285e1034d005e03b808300ba01a4032806b00f6047c00b85071da25aac003802d00f200e42f0839d077a0f0c8d682a3006d01ee7058eff051a3bba035c0770106023a02ec5e100ca01dc02e902c80cb07bc00540178ada005cb18405f805e40b40c4811500bb46b413291988017001c3b48011005e002a01ec0cd24a9002e08c800b007a025c031403d80ba0a72005c09f0016067c0f9400b805a019402f803d013e01e4034807b0a0a065c0358011001501ee01e96ab00ca01a4003829503fe0044b21963300e25362032c065011901ae265869b015a1b02032c03d013e01dc3628065096e0a2c9b9807700c5019601e80770d8a07d40038295013e0dcc204839d30b6620c325863f29461c9c9b98064807b027c05a83c3021202d408c803d078607fc14b92b10d8d00f603c80b5007a0e7c070403d816a046401e806280cb001c0e980ca800f0f0400380c08087016434e81a6807b00bc04b40078bc2001a01bc6ef00f64de423a400ba97e0a5a003c133005a019403c8037000e52ac20880a703da00bc05b81070016422c19086e8801700bc0354007847600f4215800b021e10ec1ee8311028251dc01b8133005a01e40328007014a0a2c97d802f026a010c05d403d801600b401b810f28ee5bac099807900ca00bc3208fd1050652ec03d803d054e0fd203dcab915463ad45694037805e00dc099802d00ca61440834037826e04cc005802d021e03040328037015202ac02180410d8a000c17a81ff00f60364067833f038501ee099800b021e038c21494ab07b601ea01bc133001600b408780c100f200dc00194c50276099c845413b8266002c016810f00f20194180834502a651bc1744037801602d409d80370016043cac386ef214a501471b8006806f04cc005802d021e01e40329851068a0c040a982e902c6065401b413b8266002c087828b0c7e02d421481a9000e09b4b31985a826f002c0228133021e12fc235828b1dae011425f846b0d02058205dc107026d002e00583c12b0e3ac4102814d0405002e09d81330016004476883c1040615cc003403d8c82041c053803d02461d0405d413b827a04cc09d413d802203a209dc02d037104de03581228267004402441318e361bf2095c1e107a60d9206fc5f701bd04a60498078824b1a9c555412385ea110406140cf84125412027d409009d026e2e9942e810f00b403c406d80c2028c20985d300d901ae2c3806b156101462f0902c805700ac812809b035a178493f826524bd013e0348087269a013c27a84ed2a5e13c4321805102ba020c29a409b813600ac0b285e10309026e33b809b019e00bc970855d0191033e04d802b204a033ca91802d0d8a556c10282c702aa0bd40a280c2819f548c85a82532172026e017818880a3013c0ae88ad304900ae01580f7204a0a348d3402b805e00ac0288fc51f1219dc10f405180563c0c27f80cf00a212d404d934524d203c452b927c819f00ac07b9240805700ac82680cf20e203f6017805081e300bc2b9934d01f9033e067874320c5033e0478569019e4d340e58114819f023c2af8e2d1e060392015c0f1019e00ac047411f80fe13fc278402b805615a4017934d0395033e078802b005e4d342ae408f805e12d2015c20f023e54a48ee82af2a524774a5890b90a0e00bc06790ef00a2445c015808f24e1047e01781158192020c25a40f18d5a05ec2f09246813b01a404393cb09fe158c2784097898652fa01bc07703fd007637f801c8013002400181650dfe00da033c69900b1016e04b811524de0a3491f4037823e06cc113812280534664014822f04ca414a014d06f04624912004c05b247e00dc83440038bc2049400180c91dd20a14004802923360a348104029805213fc0338ee9013a03c432880710ada04a204eceef1df60a2477f40299dd20a5a001cee9052e00a47748002805300a404f809d05c21222093c16726b9000e0958003024d04ae2f0812b024d00a63b4802930a21902014c0c900521b142f081312046466c0ec80032b12440a098c0c900521b142f0802d0552021445b8126805300b436285e1005204c405f82d10ca2057c0b040298262178401486c5052e02fc168806709fe027c07883ed07ce01ea098c0bf05a200a436285e103fe590c0388296825b0cac568412b841e0a340044003a336000c8c1412585c20162091c23120c9047e92881b30006416a08ec43d0852) (q (ReplayFast.packedGroup 6 0x9a407297710385002604586c501e9000e0018011005e084c02b8009000e0324042802b00b602240e180b503f6345cb96801c8057030c84a40098426015c004802b00824252015c0090426015c05f9094801302bc03a800907fe02ac05040098426010405880c30bee00ac00b88af11661eec3e68215276e058c004402bb09a002e0248086801306540054003802200bc060800300120a1414380c90066024c6e64009805e000c0608009019200cc01580a50f8622a420695ad1b9900ae06080090192024c019401d8d8a022c81140098182000c004800301825ac40498dc08013021413481c3003a029402d87bf0f4e014c0548073258e35ba001c003000e032404282850456012c0688009204607ec0e1801d041a143c05287bf0f4e014c039830b19b100761ac80968013000c02580070192021414282130d8a03dc03380590d3e548c1708a7b204a026402184d90056097c16683a3078a025c00485e10039012e208806b0096016417094c500ca0b1c362404b8096141c04d4003800e1044109808b019a0314035800304be02dc0314003800e084c066841105ea0bc400193a880d74cbc03540c581f20192061c0c9010a0a142f0908b019a4082060c4350ed2028495093b7032a004401440a18f72028401181c280bf017c06240b9882e030202fc023018500f636b80b8800b00f40024037806e0012016c02d00bd033e016812680db00b4036407d80fa0012066c02d03a101d601680748197048400240c586ce0012061c16d000902fe0628004810b021400240bd805a50b205dc02d027102de016841a816b0cb400240b386520012058c68b000902be1ba8004815b0cec00240a98a720012053c31f00090296a6f8004814354e4002409ba0f60012006c02d0019026601693b081275be40024091a7ae0012045c02d017d022606a800480ff0cd400240738226001202dc0d70009015e016810680a7051c002404380fe1452015c02d0205009e0168104804b0ce4002402386820012010c5bd115d003e002802d00b6003c9ae401f8bc2463a00cc0030bc24672009c02d017e026c01d9776800b0044016800501fe00bc0098007019202dc2fa801f0112006200fc02d03da001407f81fb00f600bc0098007019209dc05b802509f2007cac380990d0a0634029401f805e004c00380c900aa561c0104005800a17840028013000e00a42b5801f0146104cac381590045007e01681ed03f6004c00f80590d8a1a7c049401f8026561c04c400580fe00b4009802f000e03240f6800500e60a142e4808b03f649ba002c02d002600bc00380c9016e07b400285f503f6037400cd58716150016016802f000615340098007019202dc0f681a5004a00647e881fb003e48dc074805901ee1b141238067000a192c324869f24560a4c01387ed0235007e009802f01664d142988098803300b401780b7004a004c00380c9034a00aca5f9238802700b400c8b17003e00bc00980c9016e07b417d86d70e321d5445188a5106e20bc0088056803f00b400c802f016e17bc58b4013805a006401780b703da007c0098aab00865c341a44043ad56010a00fc02d003d015e016802f016e17d40f686d700ad01e600880248073009414280b0806b59e4008807a803300b40f6802f016e3ae44548807080200641e880c8804f00b40cc802f03da009c163800908da048a018c769015d0066b55802d03da006401a401f826601e200cc02d086a00e400c8aa1006207b419e97651545006601681ed003210d4021802f003e02da00cc02d003200c404881ed0766029455c9303006b0cdc0614019805a07b40178018806300b4050809103da10d401780b7066e030c1958117006200d41d4817d15e902860168435007207b401780b715422a9cb1e847b115d027e11d8030812300b401780d103da02dc04880a7005a10d401c80a0812300b401784350072041c04f841503da02a41a583bd2de64e8c04883b315461b241958aa68123107c04840a9805a00bc06881ed016e029e1ff85f72dfe5eea04fc02d005e03440f680b7013e029c20f80a907fe17dc72397bb06560ea43dc8af501574a7411c40a9805a029c04f802f086a00e408381ed06565d9455340a7805a034421a8039005e02dc21080a51c8e0282052c02d07525aac55f4091805a100401780b7012207b204fc02d086a00e406881ed0842027a050d6ab1541027e19e802d005e02dc551892b15a5008601680ff0b261cbc55f871b0042468204cc02d000e1a140168007270e1bbc0c6911a81270efc08e406381de018a038c01705d5002e00581fc8067001c0194069800e03b202dc007017900060168000809f0e9c1bd40458be20ebc0b792fd258a0792021c427005a10845604023804655ac04c4041805a0f7c09280b6807f0ebc172859303360f3c095403dae7a00f41aa86ef187e04c462483af0dae0cfc5f983bf0c32190490f403d8e3e05bc1aa86ef000e199201bc0fb0b425d8c2bf4033802e1da40088033234900c6191802d03da00c4096810c8053011401b802d007a00a489981c9017e010401f82bf039202fc14980630a0a01c448891ad22d6455c8db85db212901060e48037005a00f401480430082106c0314043808644ca01bc02d005244cc01b8045039202fc1658042808b00a400580ec806f00a40168037017e) (ReplayFast.packedGroup 5 0xcb55800100060044397800a800700140764001800200440028007000632745ad834d050e0022000c0010de2001c001803680030014001800d015a108403f87f50ec2008c0ab8c6118e605e400083c900422f92006c4212cba1ffa003c069000b0044042800500a2004404282852042001600881c90116001c00280a3012a04bc0369297017a0f1400a806f001a0b3c12e802f004d003607c8247305100160018285000a0d34007800d039200b400983a3003a016407c97b506fe5ac45eb401380060a14002834d001e00340e4808b000e004c5eb8719078a007412391788027000c002834d050a02042068a84801f000c00296b117c9003600181c9005a00141a6808b000e0d541d7808f0e3a1bbc1df9110800b00340038055000e00bc002400d805e0034003842d252e0034003936d00aa031c30c800700aa190436980bb211d00360e480110115001e001800d069a0de4001800d005e0d34007800717b2167c04180030e32006cb5e88a3106e325403c82b0801f000c017800d069a167c0078c85192a05bc03c82ba801f008c7eb8178801b00440068061001e1da4046400facf201ea006c007001a07740078007004a0772007c00700fe30ca006c007001a027c120805e801b00d40184007800e008c00380932d6200bc6e04007801a001c10c807f1a9d0036b588dcc800f001cb9e8178800f0a7c10c80ca80070044001800101da001c001800104560a14042801d01ee00bc006854d0026003c76b80710139004e01480cf2059003e2f09020801b001c142801d00b21a7c01786c50526021400180130fda0034007401381ee466407b801e801b000405180952032004c8af40038022005c003800304560a14042802b003a1b140338059005e1a7c00680b920590036042828503920064075803b000a29ec01e818d1816285c0069008803b07ec00e402b850a07ec015801d803a46b2015c02f268a00ac01c8023185500ae0118c2c803b07ec2f0919a802f005c09980ec802f001c008808704ce03b4004c1fb002e00bc8cd91a500ce006437f919e800f000c0048157000204cc0438007183201cc7ec4007800e04cc04380011866393c0bc8315015a2fe2004c003039200740158011010a0024b968c19010a0a140398e230e5600cc0ca8903189201140bc403381221f243da8085050a076c03b81df075e2fe40b18179009a029c0ee402b9866107c0e48011050a0214624804f02f202cc60c8315001300245fc401d803a0044007c0850056003c3b4802880571da4816401d812a028c023816300ba01f410581c90852561c760817907461c6c01f81e5010e1ecc008818f254a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39567 : (runProg 6 (evenMask 217) (s39567,get4 s39567 0) p39567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z6743,(R u1 Z3 1)⟩,⟨Z615,(R Z4406 u120 120),Z7623,Z615⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5093,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2381 u106 106) u126 126),Z5958,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z141,Z3824,(R (R Z6932 u16 16) u80 80),Z141⟩,⟨(R Z962 u27 27),(R Z4693 u120 120),Z7840,(R Z962 u27 27)⟩,⟨Z1800,Z5230,Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6134,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z294,Z4055,(R (R Z7195 u16 16) u80 80),Z294⟩,⟨(R u24 Z1152 24),Z4821,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5385,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u24 Z2847 24),(R (R Z6328 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z496,Z4216,(R (R Z7446 u16 16) u80 80),Z496⟩,⟨Z1358,Z4956,Z1358,Z1358⟩,⟨Z2242,(R Z5555 u120 120),Z2242,Z2242⟩,⟨Z3327,Z6544,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z6786 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z718 u80 80),Z4513,(R Z7726 u64 64),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5120 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5996,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z177,Z3875,Z6983,Z177⟩,⟨Z997,Z4751,Z997,Z997⟩,⟨(R Z1839 u40 40),(R Z5270 u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2612 113),Z6178,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z4087,(R (R Z7293 u16 16) u80 80),Z331⟩,⟨(R u24 Z1205 24),(R Z4861 u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5432,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6364,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z535 u27 27),Z4258,(R (R Z7471 u16 16) u80 80),(R Z535 u27 27)⟩,⟨(R u91 Z1412 91),Z4982,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u60 Z2259 60),Z5612,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3382,Z6582,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z6815,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4556,Z7754,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5159,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z6034,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3978,(R Z7033 u64 64),Z193⟩,⟨Z1024,Z4773,Z1024,Z1024⟩,⟨Z1858,Z5316,Z1858,Z1858⟩,⟨(R Z2677 u120 120),Z6224,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4132,(R Z7382 u64 64),(R u24 Z356 24)⟩,⟨(R u24 Z1221 24),Z4907,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2157,Z5468,Z2157,Z2157⟩,⟨(R u60 Z3062 60),Z6412,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z556,Z4318,Z7492,Z556⟩,⟨(R u91 Z1445 91),Z5024,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2303 45),(R Z5718 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3456,(R Z6652 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,Z6863,(R u1 Z100 1)⟩,⟨Z922,Z4601,(R Z7793 u64 64),Z922⟩,⟨Z1735,(R Z5204 u120 120),Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6086,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z4015,Z7098,Z268⟩,⟨(R u24 Z1107 24),(R Z4795 u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,(R Z5345 u106 106),Z1943,Z1943⟩,⟨Z2770,(R (R Z6294 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z455,Z4170,(R (R Z7417 u16 16) u80 80),Z455⟩,⟨Z1323,(R Z4930 u106 106),Z1323,Z1323⟩,⟨Z2218,Z5516,Z2218,Z2218⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6496,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4351,Z7552,(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),Z5067,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R (R Z5770 u106 106) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3503,Z6692,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z6749 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4427,(R Z7696 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5098 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z5968,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z161,Z3829,(R (R Z6937 u16 16) u80 80),Z161⟩,⟨(R u91 Z971 91),Z4734,(R Z7847 u64 64),(R u91 Z971 91)⟩,⟨Z1815,Z5238,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6146,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z4062,(R (R Z7200 u16 16) u80 80),Z298⟩,⟨(R u24 Z1158 24),Z4829,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5399 u106 106) u120 120),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u49 Z2895 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z506,(R Z4227 u106 106),(R (R Z7450 u16 16) u80 80),Z506⟩,⟨(R u91 Z1391 91),Z4961,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2246,Z5572,Z2246,Z2246⟩,⟨Z3335,Z6552,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R (R Z6790 u16 16) u80 80),Z35⟩,⟨Z722,(R Z4526 u106 106),(R Z7732 u64 64),Z722⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5138,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6008,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z181,Z3879,Z6989,Z181⟩,⟨(R u24 Z1002 24),Z4755,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1846,(R Z5278 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6194,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4096 u106 106),(R (R Z7300 u16 16) u80 80),(R u103 Z335 103)⟩,⟨(R u24 Z1209 24),(R Z4869 u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 Z2074 104),Z5437,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6376,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u91 Z541 91),Z4270,(R (R Z7476 u16 16) u80 80),(R u91 Z541 91)⟩,⟨(R u60 Z1426 60),(R Z4987 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2273,Z5620,Z2273,Z2273⟩,⟨Z3413,Z6590,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z6841,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,(R Z7765 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5174 u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3984,(R (R Z7071 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1031,Z4778,Z1031,Z1031⟩,⟨(R u104 Z1862 104),Z5321,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2681,Z6238,Z2681,Z2681⟩⟩,⟨⟨Z380,Z4138,(R (R Z7401 u16 16) u80 80),Z380⟩,⟨(R Z1278 u27 27),Z4912,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2161,Z5476,Z2161,Z2161⟩,⟨(R u60 Z3072 60),Z6424,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z565,Z4330,Z7516,Z565⟩,⟨Z1453,(R (R Z5038 u106 106) u120 120),Z1453,Z1453⟩,⟨(R u109 Z2314 109),(R Z5732 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3463,Z6660,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z6868 u64 64),(R u1 Z104 1)⟩,⟨Z927,(R Z4606 u120 120),Z7818,Z927⟩,⟨(R Z1760 u106 106),Z5212,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),Z6096,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,(R Z4024 u106 106),Z7138,Z281⟩,⟨Z1128,Z4803,Z1128,Z1128⟩,⟨(R Z1948 u40 40),Z5363,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2783 u120 120),(R (R Z6306 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z466,(R Z4175 u120 120),(R (R Z7421 u16 16) u80 80),Z466⟩,⟨Z1336,Z4938,Z1336,Z1336⟩,⟨Z2224,(R Z5535 u106 106),Z2224,Z2224⟩,⟨(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),Z6510,(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z594,Z4370,Z7581,Z594⟩,⟨(R u93 Z1492 93),Z5074,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R Z5796 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3546,(R Z6700 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z6759,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4443 u106 106),Z7715,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z5976,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z165,Z3859,(R (R Z6943 u16 16) u80 80),Z165⟩,⟨Z985,Z4738,Z985,Z985⟩,⟨Z1822,(R Z5243 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6156,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z303,Z4068,Z7245,Z303⟩,⟨(R Z1196 u88 88),(R Z4834 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),Z5418,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4234,(R (R Z7455 u16 16) u80 80),(R Z510 u106 106)⟩,⟨(R u91 Z1401 91),Z4969,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2251,Z5599,Z2251,Z2251⟩,⟨Z3352,Z6560,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z6797,(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4532,Z7737,(R Z748 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5143,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u104 Z2475 104),Z6016,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z185,Z3883,Z7002,Z185⟩,⟨(R u24 Z1006 24),(R Z4761 u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1850 104),(R Z5292 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 Z2646 60),Z6208,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4106 u120 120),(R (R Z7305 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u24 Z1213 24),(R Z4884 u106 106),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2121 109),Z5455,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3016 63),Z6384,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z545,Z4280,(R (R Z7481 u16 16) u80 80),Z545⟩,⟨Z1430,Z5006,Z1430,Z1430⟩,⟨(R (R Z2289 u106 106) u124 124),Z5638,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3427,(R Z6600 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z6845,(R u65 Z71 65)⟩,⟨Z894,(R Z4573 u120 120),Z7778,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5193,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6058,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3992,(R (R Z7076 u16 16) u80 80),Z247⟩,⟨(R Z1038 u88 88),Z4785,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,Z5329,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6258,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4152,(R (R Z7406 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4917 u120 120),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2198,Z5494,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6434,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z573,Z4334,Z7532,Z573⟩,⟨(R u29 Z1471 29),Z5057,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R Z5739 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3488,Z6668,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,Z6875,(R u65 Z118 65)⟩,⟨Z932,(R Z4651 u106 106),Z7824,Z932⟩,⟨Z1765,Z5217,Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z4032,(R Z7157 u64 64),Z285⟩,⟨(R Z1142 u88 88),Z4808,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1961 104),Z5368,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2787,(R (R Z6312 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z476,Z4194,(R (R Z7437 u16 16) u80 80),Z476⟩,⟨Z1348,Z4943,Z1348,Z1348⟩,⟨Z2232,Z5542,Z2232,Z2232⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6522,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4388,Z7590,Z601⟩,⟨(R u93 Z1496 93),Z5079,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5803 u120 120),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3564,(R (R Z6716 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z6780 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),Z4451,Z7720,(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5111 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z5988,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z173,Z3866,Z6952,Z173⟩,⟨Z993,(R Z4744 u106 106),Z993,Z993⟩,⟨Z1832,Z5262,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6170,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4079,Z7275,(R Z323 u39 39)⟩,⟨Z1200,Z4853,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5424 u106 106),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6350,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z517,(R Z4239 u120 120),(R (R (R Z7460 u16 16) u64 64) u80 80),Z517⟩,⟨(R u91 Z1408 91),Z4974,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2255,(R Z5604 u120 120),Z2255,Z2255⟩,⟨Z3372,Z6574,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R Z6805 u64 64),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),(R Z4538 u120 120),Z7749,(R Z773 u80 80)⟩,⟨Z1645,Z5151,Z1645,Z1645⟩,⟨(R u49 Z2491 49),Z6024,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z189,Z3954,Z7017,Z189⟩,⟨Z1017,Z4768,Z1017,Z1017⟩,⟨Z1854,(R Z5299 u120 120),Z1854,Z1854⟩,⟨Z2664,Z6216,Z2664,Z2664⟩⟩,⟨⟨(R u103 Z346 103),Z4124,Z7318,(R u103 Z346 103)⟩,⟨(R u24 Z1217 24),(R Z4894 u120 120),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2150,(R Z5460 u120 120),Z2150,Z2150⟩,⟨(R u60 Z3055 60),Z6394,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4298 u120 120),(R (R Z7486 u16 16) u80 80),(R u91 Z550 91)⟩,⟨(R u91 Z1440 91),Z5016,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5710 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3451,Z6638,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,Z6851,(R u1 Z90 1)⟩,⟨Z907,(R Z4594 u106 106),Z7784,Z907⟩,⟨Z1712,Z5198,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6074,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z4006,(R (R Z7080 u16 16) u80 80),Z263⟩,⟨(R u93 Z1076 93),Z4790,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5336 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2749 62),Z6278,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4163 u106 106),(R (R Z7412 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1311,Z4924,Z1311,Z1311⟩,⟨Z2211,Z5511,Z2211,Z2211⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6444,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z580,(R Z4344 u106 106),Z7537,Z580⟩,⟨(R u93 Z1484 93),Z5062,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5756,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,Z6678,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R Z6882 u64 64),(R u65 Z128 65)⟩,⟨(R Z957 u27 27),(R (R Z4659 u106 106) u120 120),(R Z7831 u64 64),(R Z957 u27 27)⟩,⟨(R Z1788 u39 39),Z5225,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z6126,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z4050,(R (R Z7189 u16 16) u80 80),Z290⟩,⟨Z1146,Z4816,Z1146,Z1146⟩,⟨(R u104 Z1966 104),Z5376,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u103 Z2832 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z483,Z4210,(R (R Z7441 u16 16) u80 80),Z483⟩,⟨Z1354,(R Z4948 u120 120),Z1354,Z1354⟩,⟨Z2238,(R Z5547 u120 120),Z2238,Z2238⟩,⟨Z3320,(R Z6532 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z611,Z4402,Z7601,Z611⟩,⟨Z1500,(R Z5084 u120 120),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5843 u106 106) u120 120),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3591,Z6734,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z6744,(R u1 Z4 1)⟩,⟨(R Z616 u80 80),(R Z4407 u120 120),(R Z7626 u64 64),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5095 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5960,Z2382,Z2382⟩⟩,⟨⟨Z158,Z3825,(R (R Z6933 u16 16) u80 80),Z158⟩,⟨(R u91 Z967 91),(R Z4694 u120 120),(R Z7841 u64 64),(R u91 Z967 91)⟩,⟨(R u103 Z1808 103),(R Z5231 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z6136,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z295,Z4056,(R (R Z7196 u16 16) u80 80),Z295⟩,⟨(R u24 Z1154 24),(R Z4822 u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5386 u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u24 Z2853 24),(R (R Z6330 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z497,Z4219,(R (R Z7447 u16 16) u80 80),Z497⟩,⟨Z1359,Z4957,Z1359,Z1359⟩,⟨Z2243,(R Z5566 u106 106),Z2243,Z2243⟩,⟨Z3328,Z6546,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R (R Z6787 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z719 u80 80),Z4514,(R Z7729 u64 64),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z5121,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6002,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3876,Z6985,Z178⟩,⟨Z999,Z4752,Z999,Z999⟩,⟨(R Z1840 u40 40),Z5271,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2613 113),Z6182,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z4088,(R (R Z7294 u16 16) u80 80),Z332⟩,⟨(R u24 Z1206 24),Z4862,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z2067 104),Z5433,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6366,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z536 u27 27),Z4261,(R (R Z7472 u16 16) u80 80),(R Z536 u27 27)⟩,⟨Z1413,(R Z4984 u106 106),Z1413,Z1413⟩,⟨Z2260,(R Z5613 u120 120),Z2260,Z2260⟩,⟨Z3384,Z6584,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z6817 u64 64),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4563 u106 106),Z7756,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5160,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6036,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3979,(R (R Z7038 u16 16) u80 80),Z194⟩,⟨Z1025,Z4774,Z1025,Z1025⟩,⟨Z1859,Z5317,Z1859,Z1859⟩,⟨(R Z2678 u124 124),Z6226,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u24 Z359 24),Z4134,Z7395,(R u24 Z359 24)⟩,⟨(R u24 Z1222 24),Z4908,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2158,(R Z5469 u120 120),Z2158,Z2158⟩,⟨(R u60 Z3066 60),Z6414,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u91 Z557 91),Z4319,Z7495,(R u91 Z557 91)⟩,⟨(R u91 Z1447 91),(R Z5025 u120 120),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 Z2306 45),Z5719,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,Z6654,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,Z6864,(R u1 Z101 1)⟩,⟨Z923,Z4602,Z7794,Z923⟩,⟨Z1736,Z5208,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6090,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z4016,(R Z7106 u64 64),Z270⟩,⟨(R u24 Z1108 24),Z4799,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1944,Z5346,Z1944,Z1944⟩,⟨Z2779,(R (R Z6296 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z459,Z4171,(R (R Z7418 u16 16) u80 80),Z459⟩,⟨Z1327,Z4931,Z1327,Z1327⟩,⟨Z2219,(R Z5517 u120 120),Z2219,Z2219⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6498,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4352,(R Z7560 u64 64),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z5068,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5774,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3505,Z6694,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z6750,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4432,(R Z7704 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5102,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5970 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z162,Z3830,(R (R Z6939 u16 16) u80 80),Z162⟩,⟨Z972,Z4735,(R Z7850 u64 64),Z972⟩,⟨Z1818,(R Z5240 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6148,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z299,Z4064,(R (R (R Z7201 u16 16) u64 64) u80 80),Z299⟩,⟨Z1167,(R Z4831 u106 106),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5403,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u49 Z2902 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4228 u106 106),(R (R Z7451 u16 16) u80 80),(R Z507 u106 106)⟩,⟨(R u91 Z1394 91),(R Z4962 u120 120),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 Z2248 60),(R Z5573 u120 120),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3337,Z6554,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R Z6791 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z724,(R Z4527 u106 106),Z7734,Z724⟩,⟨(R u93 Z1581 93),Z5139,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2466 104),Z6010,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z182,Z3880,Z6992,Z182⟩,⟨Z1003,Z4757,Z1003,Z1003⟩,⟨Z1847,Z5279,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6198,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4100,(R (R Z7301 u16 16) u80 80),(R u103 Z336 103)⟩,⟨(R u24 Z1210 24),Z4870,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5438,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨Z542,Z4272,(R (R Z7477 u16 16) u80 80),Z542⟩,⟨Z1427,Z5002,Z1427,Z1427⟩,⟨Z2275,(R Z5621 u120 120),Z2275,Z2275⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z6842,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4569,(R Z7767 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3986,(R (R Z7072 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1035,Z4779,Z1035,Z1035⟩,⟨(R u104 Z1863 104),Z5322,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2682 49),Z6242,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4146,(R (R Z7402 u16 16) u80 80),(R u104 Z383 104)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z4914 u106 106),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2162,(R Z5477 u120 120),Z2162,Z2162⟩,⟨(R (R u60 Z3074 60) u64 64),Z6426,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z567,Z4331,Z7517,Z567⟩,⟨Z1456,Z5042,Z1456,Z1456⟩,⟨(R u109 Z2315 109),(R Z5733 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3464,Z6662,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z6869,(R u65 Z115 65)⟩,⟨Z929,(R Z4607 u120 120),Z7820,Z929⟩,⟨Z1761,Z5213,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6102,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z4025,Z7140,Z282⟩,⟨Z1138,Z4804,Z1138,Z1138⟩,⟨Z1949,Z5364,Z1949,Z1949⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6308 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z471,(R Z4176 u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),Z471⟩,⟨Z1341,Z4939,Z1341,Z1341⟩,⟨Z2225,Z5536,Z2225,Z2225⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6512,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z595,Z4372,Z7582,Z595⟩,⟨(R u93 Z1493 93),Z5075,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5797 u106 106),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3547,Z6704,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z6760,(R u65 Z23 65)⟩,⟨Z671,Z4446,Z7716,Z671⟩,⟨(R u93 Z1529 93),(R Z5108 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5978,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z166,Z3860,(R (R Z6944 u16 16) u80 80),Z166⟩,⟨Z989,Z4740,Z989,Z989⟩,⟨Z1826,Z5258,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6158,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z4070,Z7250,Z308⟩,⟨(R Z1197 u88 88),Z4849,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2023 103),Z5420,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2942,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z511 u106 106),Z4235,(R (R Z7456 u16 16) u80 80),(R Z511 u106 106)⟩,⟨(R u91 Z1404 91),Z4970,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u60 Z2252 60),(R Z5601 u106 106),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3353,Z6562,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z6799,(R u1 Z40 1)⟩,⟨Z750,Z4534,Z7738,Z750⟩,⟨(R u93 Z1593 93),(R Z5144 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u104 Z2478 104),Z6018,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z186,Z3885,Z7003,Z186⟩,⟨(R u24 Z1007 24),Z4762,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1851 104),(R Z5293 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2647,Z6210,Z2647,Z2647⟩⟩,⟨⟨Z343,(R Z4108 u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),Z343⟩,⟨(R u24 Z1214 24),(R (R Z4885 u106 106) u120 120),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2122 109),(R Z5457 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u91 Z3045 91),Z6386,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4288 u106 106),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u91 Z546 91)⟩,⟨(R u60 Z1431 60),Z5007,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5639 u120 120),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3433,Z6630,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R Z6847 u64 64),Z87⟩,⟨Z904,(R Z4575 u120 120),Z7779,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5194,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6062,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3994,(R (R Z7077 u16 16) u80 80),Z256⟩,⟨(R Z1040 u88 88),Z4786,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1894 u39 39),Z5330,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2731,Z6260,Z2731,Z2731⟩⟩,⟨⟨Z406,Z4155,(R (R Z7408 u16 16) u80 80),Z406⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4921,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2199,(R Z5495 u120 120),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6436,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z574,Z4336,Z7534,Z574⟩,⟨(R u29 Z1473 29),Z5058,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5743 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3489,(R Z6672 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R Z6877 u64 64),(R u65 Z125 65)⟩,⟨Z933,(R Z4652 u106 106),(R Z7826 u64 64),Z933⟩,⟨Z1774,(R Z5218 u120 120),Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z6114,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z287,(R Z4034 u120 120),(R Z7166 u64 64),Z287⟩,⟨(R Z1143 u88 88),(R Z4809 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1962 104),(R Z5369 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2796 63),(R (R Z6313 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z478,Z4200,(R (R Z7438 u16 16) u80 80),Z478⟩,⟨Z1349,(R Z4945 u106 106),Z1349,Z1349⟩,⟨Z2235,(R Z5544 u106 106),Z2235,Z2235⟩,⟨Z3317,Z6524,Z3317,Z3317⟩⟩,⟨⟨Z605,Z4397,(R Z7596 u64 64),Z605⟩,⟨(R u93 Z1497 93),(R Z5081 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z5807 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3566,Z6726,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R (R Z6782 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z696,Z4452,Z7721,Z696⟩,⟨Z1553,Z5116,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5990,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z174,Z3868,Z6956,Z174⟩,⟨(R u24 Z994 24),Z4745,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z5263,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z4083,Z7280,Z328⟩,⟨(R u24 Z1202 24),Z4854,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5425,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6352,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z519,(R Z4240 u120 120),(R (R Z7468 u16 16) u80 80),Z519⟩,⟨(R u91 Z1409 91),(R Z4975 u120 120),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2256 60),Z5608,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3373,Z6576,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z6808,(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R Z4539 u120 120),Z7750,(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5152,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),(R Z6026 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3974,Z7019,Z190⟩,⟨Z1018,Z4769,Z1018,Z1018⟩,⟨(R u104 Z1855 104),(R Z5303 u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2670,Z6218,Z2670,Z2670⟩⟩,⟨⟨Z347,Z4126,Z7367,Z347⟩,⟨(R u24 Z1218 24),Z4904,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2151,Z5464,Z2151,Z2151⟩,⟨(R u60 Z3056 60),(R Z6400 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z551,(R Z4300 u120 120),(R (R (R Z7487 u16 16) u64 64) u80 80),Z551⟩,⟨(R u91 Z1441 91),(R Z5017 u120 120),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2297 45),Z5711,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3452,Z6640,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z6852,(R u1 Z91 1)⟩,⟨Z908,(R Z4595 u106 106),(R Z7786 u64 64),Z908⟩,⟨Z1723,Z5199,Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z6078,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z264,Z4010,(R (R (R Z7081 u16 16) u64 64) u80 80),Z264⟩,⟨(R u93 Z1077 93),(R Z4792 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5341,Z1924,Z1924⟩,⟨Z2750,Z6282,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),(R Z4164 u106 106),(R (R Z7413 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1317,Z4926,Z1317,Z1317⟩,⟨Z2212,Z5512,Z2212,Z2212⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6446 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,Z4346,(R Z7538 u64 64),Z581⟩,⟨(R u93 Z1485 93),Z5063,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z5757 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,Z6680,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,(R (R Z6886 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z958 u27 27),(R (R Z4660 u106 106) u120 120),(R Z7832 u64 64),(R Z958 u27 27)⟩,⟨Z1789,Z5226,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6128,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,Z4051,(R (R Z7191 u16 16) u80 80),Z291⟩,⟨(R Z1147 u88 88),Z4817,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z5377,Z1969,Z1969⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6322 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z486,Z4211,(R (R Z7442 u16 16) u80 80),Z486⟩,⟨Z1355,Z4952,Z1355,Z1355⟩,⟨Z2239,(R Z5552 u106 106),Z2239,Z2239⟩,⟨Z3321,Z6534,Z3321,Z3321⟩⟩,⟨⟨(R Z612 u80 80),Z4403,(R Z7604 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z5088,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z5853 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3596,Z6735,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z6745,(R u1 Z8 1)⟩,⟨(R Z617 u80 80),(R Z4408 u120 120),(R Z7629 u64 64),(R Z617 u80 80)⟩,⟨(R u29 Z1506 29),Z5096,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5962,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z159,Z3826,(R (R Z6935 u16 16) u80 80),Z159⟩,⟨Z968,(R Z4696 u120 120),(R Z7842 u64 64),Z968⟩,⟨(R u103 Z1809 103),Z5236,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),Z6142,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z4058,(R (R Z7197 u16 16) u80 80),Z296⟩,⟨(R u24 Z1155 24),Z4827,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5397 u106 106),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6332 u16 16) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z499,Z4220,(R (R Z7448 u16 16) u80 80),Z499⟩,⟨(R u91 Z1388 91),(R Z4959 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2244,(R Z5567 u106 106),Z2244,Z2244⟩,⟨Z3331,Z6548,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R (R Z6788 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z720 u80 80),Z4515,Z7730,(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5122,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6004,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z179,Z3877,Z6986,Z179⟩,⟨(R u24 Z1000 24),Z4753,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1843 u40 40),Z5272,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2614 113),Z6184,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4094 u106 106),(R (R Z7297 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R u24 Z1207 24),Z4863,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 Z2069 104),Z5434,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6368,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z537 u27 27),Z4262,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z537 u27 27)⟩,⟨Z1424,Z4985,Z1424,Z1424⟩,⟨(R u60 Z2261 60),(R Z5618 u106 106),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3385,Z6586,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z6838 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4564 u106 106),(R Z7758 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5161 u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6038,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3980,(R (R Z7068 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1029,Z4775,Z1029,Z1029⟩,⟨Z1860,Z5318,Z1860,Z1860⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6232 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4135,(R (R Z7398 u16 16) u80 80),(R u24 Z365 24)⟩,⟨(R u24 Z1223 24),Z4910,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2159,(R Z5474 u106 106),Z2159,Z2159⟩,⟨(R u60 Z3067 60),Z6416,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u91 Z558 91),Z4325,Z7498,(R u91 Z558 91)⟩,⟨Z1450,(R Z5036 u106 106),Z1450,Z1450⟩,⟨(R (R u45 Z2312 45) u61 61),Z5720,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3460,Z6656,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,Z6865,(R u1 Z102 1)⟩,⟨Z924,Z4603,(R Z7795 u64 64),Z924⟩,⟨Z1737,Z5209,Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z6092,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z275,(R Z4021 u106 106),(R Z7127 u64 64),Z275⟩,⟨(R u24 Z1111 24),Z4800,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1945 u40 40),Z5347,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6298 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z460,Z4172,(R (R Z7419 u16 16) u80 80),Z460⟩,⟨Z1330,Z4932,Z1330,Z1330⟩,⟨Z2220,Z5532,Z2220,Z2220⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6500,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4354 u120 120),(R Z7563 u64 64),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5069 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z5775 u120 120),Z2329,Z2329⟩,⟨Z3506,Z6696,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z6751,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4433,Z7712,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5104,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2395 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z163,Z3854,(R (R Z6940 u16 16) u80 80),Z163⟩,⟨(R u91 Z979 91),Z4736,(R Z7852 u64 64),(R u91 Z979 91)⟩,⟨Z1820,Z5241,Z1820,Z1820⟩,⟨(R u49 Z2579 49),Z6150,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z4065,Z7210,Z300⟩,⟨Z1193,Z4832,Z1193,Z1193⟩,⟨(R u103 Z2016 103),(R Z5404 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2921 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4231,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z508 u106 106)⟩,⟨(R u91 Z1395 91),Z4966,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2249,(R Z5577 u120 120),Z2249,Z2249⟩,⟨Z3339,Z6556,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),(R Z4528 u106 106),Z7735,(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5141 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2469 104),Z6012,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z183,Z3881,Z6994,Z183⟩,⟨Z1004,Z4758,Z1004,Z1004⟩,⟨Z1848,Z5280,Z1848,Z1848⟩,⟨Z2628,Z6200,Z2628,Z2628⟩⟩,⟨⟨Z340,Z4103,(R (R Z7302 u16 16) u80 80),Z340⟩,⟨(R u24 Z1211 24),(R Z4872 u120 120),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2083,(R Z5439 u120 120),Z2083,Z2083⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6380,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z543,Z4276,(R (R (R Z7478 u16 16) u64 64) u80 80),Z543⟩,⟨(R u60 Z1428 60),Z5003,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2277,(R Z5633 u106 106),Z2277,Z2277⟩,⟨Z3422,Z6594,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z6843,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4571,Z7776,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5179 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6050,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3988,(R (R Z7073 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),(R Z4780 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,(R Z5323 u120 120),Z1864,Z1864⟩,⟨(R u49 Z2693 49),Z6244,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4147,(R (R Z7404 u16 16) u80 80),(R u104 Z386 104)⟩,⟨(R u93 Z1286 93),Z4915,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R Z5489 u106 106),Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),Z6428,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z568,Z4332,(R Z7521 u64 64),Z568⟩,⟨(R Z1465 u124 124),(R Z5043 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2316 109),(R (R Z5734 u106 106) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3465,Z6664,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z6871,(R u65 Z116 65)⟩,⟨Z930,(R Z4608 u120 120),Z7821,Z930⟩,⟨(R Z1762 u106 106),(R Z5215 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2530 49),Z6106,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z4029,(R Z7144 u64 64),Z283⟩,⟨Z1139,(R Z4806 u106 106),Z1139,Z1139⟩,⟨(R u104 Z1951 104),(R Z5366 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2785 u126 126),(R (R Z6309 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z472,Z4190,(R (R Z7434 u16 16) u80 80),Z472⟩,⟨Z1345,Z4941,Z1345,Z1345⟩,⟨Z2229,Z5537,Z2229,Z2229⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z6518,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z599,Z4378,(R Z7587 u64 64),Z599⟩,⟨(R u93 Z1494 93),Z5077,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z5798 u106 106) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3550,(R Z6708 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z6764 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),Z4449,(R Z7717 u64 64),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z5109,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z5980,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z167,Z3861,(R (R (R Z6945 u16 16) u64 64) u80 80),Z167⟩,⟨(R u24 Z990 24),Z4741,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,Z5259,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6160,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,Z4072,Z7260,Z314⟩,⟨(R Z1198 u88 88),Z4850,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),Z5421,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z512,Z4236,(R (R Z7458 u16 16) u80 80),Z512⟩,⟨(R u91 Z1406 91),(R Z4972 u106 106),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2253,Z5602,Z2253,Z2253⟩,⟨Z3357,Z6564,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z6802,(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4535,(R Z7740 u64 64),(R Z771 u80 80)⟩,⟨Z1606,Z5148,Z1606,Z1606⟩,⟨(R Z2484 u80 80),Z6020,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z187,Z3886,Z7004,Z187⟩,⟨(R u24 Z1008 24),Z4763,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1852,(R (R Z5294 u106 106) u120 120),Z1852,Z1852⟩,⟨(R u60 Z2648 60),Z6212,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4122,Z7311,(R u103 Z344 103)⟩,⟨(R u24 Z1215 24),Z4889,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2133 u106 106),Z5458,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6388,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z547,Z4295,(R (R Z7484 u16 16) u80 80),Z547⟩,⟨(R u60 Z1432 60),(R Z5008 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5643 u120 120),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3434,Z6632,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z6849,Z88⟩,⟨Z905,(R Z4576 u120 120),(R Z7781 u64 64),Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5195,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3996,(R (R Z7078 u16 16) u80 80),Z261⟩,⟨(R Z1041 u88 88),Z4788,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5334,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,Z6266,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z4156,(R (R Z7409 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨Z2209,(R Z5499 u120 120),Z2209,Z2209⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6438,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z575,(R Z4342 u106 106),Z7535,Z575⟩,⟨(R u29 Z1475 29),Z5059,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R Z5754 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3491,Z6674,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z6878,(R u65 Z126 65)⟩,⟨Z934,(R Z4655 u106 106),(R Z7829 u64 64),Z934⟩,⟨(R Z1786 u39 39),Z5222,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),Z6118,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z288,(R Z4035 u120 120),(R Z7169 u64 64),Z288⟩,⟨(R Z1144 u88 88),Z4813,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1963 104),Z5373,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2805 63),(R (R Z6314 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z479,Z4202,(R (R Z7439 u16 16) u80 80),Z479⟩,⟨Z1350,Z4946,Z1350,Z1350⟩,⟨Z2236,Z5545,Z2236,Z2236⟩,⟨Z3318,Z6528,Z3318,Z3318⟩⟩,⟨⟨Z606,Z4400,Z7598,Z606⟩,⟨(R u93 Z1498 93),Z5082,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5838 u106 106),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3569,Z6731,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R (R Z6783 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z714,(R Z4454 u120 120),(R Z7722 u64 64),Z714⟩,⟨(R u29 Z1555 29),Z5117,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z5992,Z2435,Z2435⟩⟩,⟨⟨Z175,Z3873,(R Z6958 u64 64),Z175⟩,⟨(R u24 Z995 24),Z4746,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,(R Z5264 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z4084,Z7284,Z329⟩,⟨(R u24 Z1203 24),(R Z4855 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5426,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u60 Z2962 60),Z6358,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z530,Z4254,(R (R Z7469 u16 16) u80 80),Z530⟩,⟨(R u91 Z1410 91),Z4980,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2257,(R Z5610 u106 106),Z2257,Z2257⟩,⟨Z3375,Z6578,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z6809,(R u1 Z45 1)⟩,⟨Z776,Z4553,Z7751,Z776⟩,⟨(R Z1654 u88 88),(R Z5153 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),(R Z6028 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3975,Z7024,Z191⟩,⟨Z1019,Z4770,Z1019,Z1019⟩,⟨(R u104 Z1856 104),Z5313,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6220,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z353,Z4128,(R Z7369 u64 64),Z353⟩,⟨(R u24 Z1219 24),Z4905,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2152,(R Z5466 u106 106),Z2152,Z2152⟩,⟨(R u60 Z3060 60),Z6408,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u91 Z554 91),Z4314,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u91 Z554 91)⟩,⟨(R u91 Z1442 91),(R Z5022 u106 106),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2298 45),Z5712,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3454,Z6644,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z6853,(R u1 Z92 1)⟩,⟨Z920,(R Z4596 u106 106),Z7788,Z920⟩,⟨Z1725,(R Z5201 u106 106),Z1725,Z1725⟩,⟨Z2522,Z6080,Z2522,Z2522⟩⟩,⟨⟨Z265,Z4011,Z7086,Z265⟩,⟨(R u93 Z1082 93),Z4793,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1930,Z5342,Z1930,Z1930⟩,⟨(R u62 Z2754 62),Z6284,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4166,(R (R Z7414 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1321,Z4927,Z1321,Z1321⟩,⟨Z2215,(R Z5514 u106 106),Z2215,Z2215⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6448 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z585,Z4349,Z7547,Z585⟩,⟨(R u93 Z1486 93),Z5064,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z5768 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,(R Z6688 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,Z6912,(R u65 Z130 65)⟩,⟨Z959,Z4675,Z7834,Z959⟩,⟨(R Z1791 u39 39),(R Z5228 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),Z6130,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z4052,(R (R Z7192 u16 16) u80 80),Z292⟩,⟨Z1148,(R Z4819 u106 106),Z1148,Z1148⟩,⟨Z1975,(R Z5378 u120 120),Z1975,Z1975⟩,⟨Z2841,(R (R Z6324 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z488,Z4212,(R (R (R Z7443 u16 16) u64 64) u80 80),Z488⟩,⟨Z1356,Z4953,Z1356,Z1356⟩,⟨Z2240,Z5553,Z2240,Z2240⟩,⟨Z3323,Z6536,Z3323,Z3323⟩⟩,⟨⟨(R Z613 u80 80),Z4404,Z7615,(R Z613 u80 80)⟩,⟨(R u29 Z1502 29),Z5089,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z5954,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3613,Z6739,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z6747 u64 64),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4426,(R Z7631 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5097,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5964,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z160,Z3827,(R (R Z6936 u16 16) u80 80),Z160⟩,⟨(R u91 Z970 91),Z4733,(R Z7845 u64 64),(R u91 Z970 91)⟩,⟨(R u103 Z1810 103),Z5237,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2575,Z6144,Z2575,Z2575⟩⟩,⟨⟨Z297,Z4060,(R (R Z7199 u16 16) u80 80),Z297⟩,⟨(R u24 Z1157 24),Z4828,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5398 u106 106),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2893,(R (R Z6334 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z502,(R Z4226 u106 106),(R (R Z7449 u16 16) u80 80),Z502⟩,⟨(R u91 Z1389 91),Z4960,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u60 Z2245 60),(R (R Z5568 u106 106) u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3333,Z6550,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R (R Z6789 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z721 u80 80),Z4516,(R Z7731 u64 64),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5123 u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6006,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z180,Z3878,Z6987,Z180⟩,⟨(R u24 Z1001 24),Z4754,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 Z1845 104),(R Z5273 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2615 113),Z6190,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,(R Z4095 u106 106),(R (R Z7298 u16 16) u80 80),Z334⟩,⟨(R u24 Z1208 24),(R Z4864 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 Z2071 104),(R Z5436 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6374,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z539,Z4263,(R (R Z7474 u16 16) u80 80),Z539⟩,⟨Z1425,Z4986,Z1425,Z1425⟩,⟨(R u60 Z2262 60),Z5619,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3395,Z6588,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z6839,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4567,(R Z7762 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R Z5173 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3983,(R (R Z7069 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1030,(R Z4777 u106 106),Z1030,Z1030⟩,⟨(R u104 Z1861 104),(R Z5320 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6234 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4136,(R (R Z7400 u16 16) u80 80),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1224 24),Z4911,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2160,Z5475,Z2160,Z2160⟩,⟨(R u60 Z3068 60),Z6422,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z560,Z4326,(R Z7500 u64 64),Z560⟩,⟨Z1451,(R Z5037 u106 106),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R Z5721 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3462,Z6658,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z6866,(R u1 Z103 1)⟩,⟨Z926,Z4604,(R Z7796 u64 64),Z926⟩,⟨(R Z1759 u106 106),Z5211,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2527 49),Z6094,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z276,(R Z4023 u106 106),(R Z7136 u64 64),Z276⟩,⟨Z1114,Z4802,Z1114,Z1114⟩,⟨(R Z1946 u40 40),(R Z5348 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6300 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z465,(R Z4174 u120 120),(R (R Z7420 u16 16) u80 80),Z465⟩,⟨Z1333,(R Z4933 u120 120),Z1333,Z1333⟩,⟨Z2223,Z5533,Z2223,Z2223⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),Z6508,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z593,(R Z4356 u120 120),(R Z7565 u64 64),Z593⟩,⟨(R u93 Z1491 93),Z5073,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R Z5779 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3545,(R Z6698 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z6755,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4442 u106 106),Z7713,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5105,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5974,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z164,Z3858,(R (R Z6941 u16 16) u80 80),Z164⟩,⟨(R u91 Z980 91),Z4737,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1821,Z5242,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6154,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z302,Z4066,Z7243,Z302⟩,⟨(R Z1195 u88 88),Z4833,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5408 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2927 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4232,(R (R Z7454 u16 16) u80 80),(R Z509 u106 106)⟩,⟨(R u91 Z1396 91),Z4968,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u60 Z2250 60),Z5598,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3351,Z6558,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z6793,(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z4531,Z7736,(R Z747 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5142,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u104 Z2472 104),Z6014,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z184,Z3882,Z6995,Z184⟩,⟨Z1005,Z4759,Z1005,Z1005⟩,⟨(R u104 Z1849 104),(R Z5281 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u60 Z2645 60),Z6206,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4104,(R (R Z7304 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u24 Z1212 24),(R Z4883 u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2084 45),Z5454,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6382,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u91 Z544 91),Z4278,(R (R Z7480 u16 16) u80 80),(R u91 Z544 91)⟩,⟨(R u60 Z1429 60),(R Z5005 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2286,(R (R Z5634 u106 106) u120 120),Z2286,Z2286⟩,⟨Z3424,Z6596,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z6844,(R u65 Z70 65)⟩,⟨Z883,Z4572,Z7777,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5183 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6052,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3990,(R (R Z7075 u16 16) u80 80),Z244⟩,⟨(R Z1037 u88 88),Z4784,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1868,Z5327,Z1868,Z1868⟩,⟨(R u113 Z2708 113),Z6254,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4151,(R (R Z7405 u16 16) u80 80),(R u104 Z392 104)⟩,⟨(R u93 Z1287 93),Z4916,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R (R Z5490 u106 106) u120 120),Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z6430,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z569,Z4333,(R Z7530 u64 64),Z569⟩,⟨(R u29 Z1468 29),(R Z5047 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z5738,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3467,Z6666,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z6873 u64 64),(R u65 Z117 65)⟩,⟨Z931,(R Z4650 u106 106),(R Z7822 u64 64),Z931⟩,⟨(R Z1763 u106 106),Z5216,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2531 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z4031,Z7153,Z284⟩,⟨Z1140,Z4807,Z1140,Z1140⟩,⟨(R u104 Z1954 104),Z5367,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6310 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z475,Z4192,(R (R Z7435 u16 16) u80 80),Z475⟩,⟨Z1347,Z4942,Z1347,Z1347⟩,⟨Z2231,(R Z5538 u120 120),Z2231,Z2231⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6520,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z600,Z4384,Z7588,Z600⟩,⟨(R u93 Z1495 93),Z5078,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5802,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3555,(R Z6712 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z6779 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z694 u16 16),Z4450,Z7718,(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5110,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5986,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z172,Z3864,Z6948,Z172⟩,⟨Z992,Z4742,Z992,Z992⟩,⟨Z1828,(R Z5261 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6162,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z4078,Z7273,Z317⟩,⟨(R Z1199 u88 88),(R Z4852 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5422,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z513,(R Z4238 u120 120),(R (R Z7459 u16 16) u80 80),Z513⟩,⟨(R u91 Z1407 91),Z4973,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2254 60),Z5603,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3359,(R Z6568 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z6803,(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4536,Z7748,(R Z772 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5150 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6022,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z188,Z3922,Z7016,Z188⟩,⟨Z1009,(R Z4764 u120 120),Z1009,Z1009⟩,⟨Z1853,Z5298,Z1853,Z1853⟩,⟨Z2651,Z6214,Z2651,Z2651⟩⟩,⟨⟨(R u103 Z345 103),Z4123,Z7313,(R u103 Z345 103)⟩,⟨(R u24 Z1216 24),(R Z4890 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2146,Z5459,Z2146,Z2146⟩,⟨(R u60 Z3054 60),Z6390,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u91 Z548 91),Z4296,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u91 Z548 91)⟩,⟨(R u60 Z1433 60),(R Z5014 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2293 u124 124),Z5708,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3437,Z6636,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z6850,(R u1 Z89 1)⟩,⟨Z906,(R Z4593 u106 106),Z7782,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5197,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6068,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z262,Z3999,(R (R Z7079 u16 16) u80 80),Z262⟩,⟨(R u93 Z1070 93),Z4789,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5335,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2748 62),Z6270,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4162 u106 106),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z420 1)⟩,⟨Z1310,Z4923,Z1310,Z1310⟩,⟨Z2210,Z5510,Z2210,Z2210⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6440,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z579,(R Z4343 u106 106),Z7536,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),Z5060,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z5755,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,Z6676,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z6880 u64 64),(R u65 Z127 65)⟩,⟨Z936,(R Z4656 u106 106),Z7830,Z936⟩,⟨(R Z1787 u39 39),Z5224,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),Z6120,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,(R Z4036 u120 120),(R (R Z7173 u16 16) u80 80),Z289⟩,⟨(R Z1145 u88 88),Z4815,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1965 104),(R Z5375 u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2810 u39 39),(R (R Z6316 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z480,Z4203,(R (R Z7440 u16 16) u80 80),Z480⟩,⟨Z1353,Z4947,Z1353,Z1353⟩,⟨Z2237,Z5546,Z2237,Z2237⟩,⟨Z3319,(R Z6530 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z607,Z4401,Z7600,Z607⟩,⟨(R u93 Z1499 93),Z5083,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z5839 u106 106) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3589,(R (R Z6733 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R (R Z6784 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z715,(R Z4456 u120 120),Z7724,Z715⟩,⟨(R u29 Z1556 29),Z5118,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5994,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z176,Z3874,(R Z6970 u64 64),Z176⟩,⟨(R u24 Z996 24),(R Z4747 u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,Z5268,Z1838,Z1838⟩,⟨(R u113 Z2605 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4085,(R Z7291 u64 64),(R u103 Z330 103)⟩,⟨(R u24 Z1204 24),Z4859,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5427 u120 120),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u62 Z2965 62),Z6362,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z534,Z4256,(R (R Z7470 u16 16) u80 80),Z534⟩,⟨(R u91 Z1411 91),Z4981,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 Z2258 60),Z5611,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3378,Z6580,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z6811,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4555,(R Z7753 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5158 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6030,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3976,Z7028,Z192⟩,⟨Z1023,Z4771,Z1023,Z1023⟩,⟨(R u104 Z1857 104),Z5314,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6222,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z354,Z4130,Z7380,Z354⟩,⟨(R u24 Z1220 24),Z4906,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2156,Z5467,Z2156,Z2156⟩,⟨(R u60 Z3061 60),Z6410,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u91 Z555 91),Z4316,Z7490,(R u91 Z555 91)⟩,⟨(R u91 Z1444 91),Z5023,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2302 45),(R Z5713 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3455,Z6648,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R Z6855 u64 64),(R u1 Z99 1)⟩,⟨Z921,Z4600,(R Z7790 u64 64),Z921⟩,⟨Z1734,Z5203,Z1734,Z1734⟩,⟨(R u49 Z2523 49),Z6082,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z4012,(R Z7094 u64 64),Z267⟩,⟨Z1095,Z4794,Z1095,Z1095⟩,⟨Z1934,Z5343,Z1934,Z1934⟩,⟨Z2757,(R (R Z6293 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z447 65),Z4167,(R (R Z7416 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1322,Z4928,Z1322,Z1322⟩,⟨Z2217,Z5515,Z2217,Z2217⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6494,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4350,Z7550,(R Z587 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5066 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R Z5769 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3501,Z6690,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R (R Z6917 u16 16) u80 80),Z139⟩,⟨(R Z960 u27 27),Z4676,(R Z7836 u64 64),(R Z960 u27 27)⟩,⟨(R u103 Z1796 103),Z5229,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z6132,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z4054,(R (R Z7193 u16 16) u80 80),Z293⟩,⟨(R u24 Z1151 24),Z4820,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5383 u106 106),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u24 Z2844 24),(R (R Z6326 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z491,Z4215,(R (R Z7444 u16 16) u80 80),Z491⟩,⟨Z1357,Z4955,Z1357,Z1357⟩,⟨Z2241,Z5554,Z2241,Z2241⟩,⟨Z3325,Z6542,Z3325,Z3325⟩⟩,⟨⟨(R Z614 u80 80),(R Z4405 u120 120),Z7616,(R Z614 u80 80)⟩,⟨(R u29 Z1503 29),Z5091,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z5956,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3614,Z6741,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39567 ok39567)
