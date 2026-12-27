import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 12416491657) (lf 7527091331768779194412) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 15838961772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 114362497499206) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1122439) (lf 1008900885470511148) (lf 1122439) (lf 1122439)) (node (lf 131403384938639) (lf 139650057355316) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 1130512370469748792) (lf 16040730767) (lf 16040730767)) (lf 16577880247)) (node (node (lf 3422724115) (lf 1008918473160097859) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 882790748243132424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 6124994647185017716744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 121506572181645) (lf 7822338307344378200092) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 698140415546802196) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 90170020102166) (lf 876645) (lf 876645)) (lf 3375437))) (node (node (node (lf 1597579) (lf 954852741669879836) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 7527082325669036064814) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 891802896575283236) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 17181769832) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758472331) (lf 11677319203) (lf 13758472331) (lf 13758472331)) (node (lf 12953460911) (lf 139650191573046) (lf 12953460911) (lf 12953460911)) (node (lf 184724396580936) (lf 1130531062973005892) (lf 184724396580936) (lf 184724396580936)) (lf 17249001657)) (node (node (lf 99516339626131) (lf 1008923977362178134) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1130484879725854732) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 9371720695450234617886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1130531059751780372) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 7674728322658879438870) (lf 1925283) (lf 1925283)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 864780749256523806) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 112161863598126) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1130512369261789222) (lf 1663051) (lf 1663051)) (node (lf 1648386740300070958) (lf 7674728341350577111096) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1215997189164187654) (lf 12080144436) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8929043885775664726162) (lf 112163608428616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 1098987171132375110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 25502253116)) (node (node (lf 30238650327059) (lf 7895918118056491204636) (lf 30238650327059) (lf 30238650327059)) (node (lf 11584834534455200006170) (lf 1062934733606715404) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832804045) (lf 127552744914956) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 12148056197) (lf 100066161770526) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695665) (lf 882790749182656534) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 135250937036836) (lf 16443580645) (lf 16443580645)) (lf 3309929))) (node (node (node (lf 4764852231) (lf 1144003926154002462) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 7822284277342989189172) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 1130511270421233712) (lf 130306155323589) (lf 130306155323589)) (lf 7852564565)) (node (node (lf 9597722761) (lf 918839888039215168) (lf 9597722761) (lf 9597722761)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 1130534363923857512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248821441)) (node (node (lf 3825393673) (lf 9371729701549977747484) (lf 3825393673) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 1130504671069667342) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 8781587005880947834894) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 100617059360903) (lf 9371909846634584522782) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 11141341222) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 17181311024) (lf 7449927719) (lf 7449927719)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881009) (lf 8265006130714777223212) (lf 15637881009) (lf 15637881009)) (node (lf 8486466154191170060422) (lf 16846323828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908967) (lf 135253218738246) (lf 1908967) (lf 1908967))) (node (node (lf 9597722763) (lf 11543273516) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 9371810780636921724982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966907023) (lf 1071957876786708536) (lf 14966907023) (lf 14966907023)) (lf 16577781943)) (node (node (lf 14161207443) (lf 13690830915) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 936833943771676680) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255881) (lf 8559964864919107715080) (lf 15101255881) (lf 15101255881)) (lf 3162383)) (node (node (lf 990895282651873420) (lf 116558702215196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 16845537300) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 108861718052886) (lf 942147) (lf 942147)) (lf 3244369))) (node (node (node (lf 1089541) (lf 10940022812) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 7379517380278345973806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 1130533259848810532) (lf 14027399367) (lf 14027399367)) (node (lf 130307497500845) (lf 17181802604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988677) (lf 819754099167117364) (lf 11610988677) (lf 11610988677)) (node (lf 1450157) (lf 7822338327135587500096) (lf 1450157) (lf 1450157)) (node (lf 1712329) (lf 1130534361507938372) (lf 1712329) (lf 1712329)) (lf 2105589)) (node (node (lf 117110136348821) (lf 1144031964036055126) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 738675560435449868) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 8560172030501967134728) (lf 1827019) (lf 1827019)) (lf 3227941)) (node (node (lf 417827) (lf 8264925058224903012382) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 1130534358286712852) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 8707800033984021921814) (lf 1876069) (lf 1876069)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 117659421818926) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 1130531060959739942) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 8707800052675719594040) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480967) (lf 878307492667850806) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412501) (lf 123158724870216) (lf 64324987412501) (lf 64324987412501)) (node (lf 1531270608053633044) (lf 140754334302278) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1720444884026638398)) (node (node (lf 118209782145171) (lf 6641602571436743295004) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 1130537656284774412) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 91268994875406) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 125906229502117) (lf 7896071241543333707806) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 936833944711200790) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676933) (lf 108862791794726) (lf 15906676933) (lf 15906676933)) (lf 3309933))) (node (node (node (lf 9597689991) (lf 783720897659125804) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 9371810779537410097204) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 1130517867491098672) (lf 130305886822541) (lf 130305886822541)) (lf 16443662517)) (node (node (lf 14026924169) (lf 1008911880586788928) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424759956) (lf 698136016694919176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996332616565440534) (lf 140754334580840) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3195139)) (node (node (lf 1269787) (lf 9371756723147742019612) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 1130512367651176462) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 101165002326036) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 12416508069) (lf 6715398563727063498796) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 12349300792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 127555697705016) (lf 16577798375) (lf 16577798375)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 878297595318222876) (lf 1335429) (lf 1335429)) (node (lf 1044936280432230564) (lf 7822338316140471222316) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 40136939708425) (lf 2097307) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 130855843250256) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 810743601377476654) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 1130538758749208632) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 140204310192311)) (node (node (lf 29139004465171) (lf 1144026468625399884) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 1130533257969762312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 114358336749576) (lf 1843413) (lf 1843413)) (lf 3375389)) (node (node (lf 10551960965571011592206) (lf 123155772080156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 1130504671472320532) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 130851950936086) (lf 1876163) (lf 1876163)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 1144021518205829148) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 9371765740242601426990) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399365) (lf 1130537657895387172) (lf 14027399365) (lf 14027399365)) (node (lf 130307833036972) (lf 17181868148) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 13758734477) (lf 918833290969448500) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 936857584546742342) (lf 1728595) (lf 1728595)) (lf 17248886969)) (node (node (lf 954862087049461892) (lf 17046986878) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515701) (lf 828747552983023628) (lf 1515701) (lf 1515701)) (node (lf 2056403) (lf 8707908112678497615880) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 1466531) (lf 7084360459103108497438) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 10403102742) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1153035863883120662) (lf 7047258149) (lf 7047258149)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 954849988058832926) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 139649654702126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 1130534359494672422) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 8560226106682844512324) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302671) (lf 954863182198366262) (lf 1302671) (lf 1302671)) (node (lf 64324987297813) (lf 117661435084876) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 1071971070926241872) (lf 117112149942421) (lf 117112149942421)) (lf 140204310388927)) (node (node (lf 118209782145159) (lf 94568469331996) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 1130485979371716622) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 127552879132686) (lf 8523604055) (lf 8523604055)) (lf 3359031)) (node (node (lf 10846928735012479320070) (lf 109961766567966) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565315) (lf 1130533258909286422) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 17181229094) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 7896125296833490157620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 1071953478740197424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023543)) (node (node (lf 14027202701) (lf 1144019869408149568) (lf 14027202701) (lf 14027202701)) (node (lf 1499191) (lf 1130485978969063432) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 1130537662727225452) (lf 14430134423) (lf 14430134423)) (lf 3350935)) (node (node (lf 1302683) (lf 9371765730346996776988) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 1130531059349127182) (lf 499765) (lf 499765)) (node (lf 23623114832) (lf 129752305074196) (lf 23623114832) (lf 23623114832)) (lf 3195205)) (node (node (lf 11879637129) (lf 9371729710346070769708) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 16845930564) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 108864805060676) (lf 16040911047) (lf 16040911047)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1335431) (lf 1335431)) (node (lf 1044936280432214152) (lf 9371909854331165917228) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 792723704772952100) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 129757942218856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997285959254020) (lf 900827139535339566) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167130062790700) (lf 117659958689846) (lf 167130062790700) (lf 167130062790700)) (node (lf 1712209) (lf 936856480001851419) (lf 1712209) (lf 1712209)) (lf 2023669)) (node (node (lf 3556941829) (lf 14228414548) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558581) (lf 1130538755527983112) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 17180983304) (lf 778323) (lf 778323)) (lf 3490077)) (node (node (lf 855771350710796430) (lf 7084324430306089467934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 1130512368053829652) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 7305658333195195957270) (lf 1892547) (lf 1892547)) (lf 3490135))) (node (node (node (lf 2483200005) (lf 878300893987373086) (lf 2483200005) (lf 2483200005)) (node (lf 90673421184014633310388236) (lf 9371810776238875213870) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490495625) (lf 1130504672680280102) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 8781587019075087368230) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046286980775231620) (lf 1008905279020490804) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1062958374113345606) (lf 14295916691) (lf 14295916691)) (lf 2089211)) (node (node (lf 2080563219) (lf 6420178592157042720796) (lf 2080563219) (lf 2080563219)) (node (lf 499755) (lf 891797947766325260) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 101164465455116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309863)) (node (node (lf 10773348927598900822020) (lf 9371756724247253647390) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702576) (lf 1130494776001740822) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 107763145932836) (lf 7852564549) (lf 7852564549)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 1130538757541249062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9224480056519836713138)) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 9371909876321398472788) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295802005) (lf 1130538760359821392) (lf 14295802005) (lf 14295802005)) (lf 9408965512754617893054)) (node (node (lf 963870385950048390) (lf 7527055294175667142684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 747682759824424974) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 17181032462) (lf 17114603743) (lf 17114603743)) (lf 3391803)) (node (node (lf 12282355879) (lf 116558836432926) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 1130538756467507222) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 127555160834096) (lf 7047274567) (lf 7047274567)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 900827139401121836) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 9371900851529957670964) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730827) (lf 1130538758212337712) (lf 16040730827) (lf 16040730827)) (lf 13798732086116386390070)) (node (node (lf 936845489046913160) (lf 1144024269602144328) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 65424767508503) (lf 1130493675550572552) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430036119) (lf 1130538762373087342) (lf 14430036119) (lf 14430036119)) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 105563585773596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 1130534357884059662) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 8707691946493453205524) (lf 17248821469) (lf 17248821469)) (lf 3162439)) (node (node (lf 15637733513) (lf 8264952087519248678956) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 13959913552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 130855037943876) (lf 15503777959) (lf 15503777959)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 15637880997) (lf 7896026213243641315372) (lf 15637880997) (lf 15637880997)) (node (lf 14430052551) (lf 16846258284) (lf 14430052551) (lf 14430052551)) (node (lf 1621353597059760200) (lf 127556637229126) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1122437) (lf 1008900880973979692) (lf 1122437) (lf 1122437)) (node (lf 131404458745999) (lf 7527136373262611120182) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040681671) (lf 1130517868027969592) (lf 16040681671) (lf 16040681671)) (lf 17114783975)) (node (node (lf 3422740499) (lf 1008918479804039244) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 1130511267736879112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101255893) (lf 7231799291609604079624) (lf 15101255893) (lf 15101255893)) (lf 3326217)) (node (node (lf 846763051944411276) (lf 7896125283639350624284) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1130485979774369812) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 96767089967126) (lf 827459) (lf 827459)) (lf 3440973))) (node (node (node (lf 1335443) (lf 963856087936163868) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 8264952088618760306734) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 1130512369127571492) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 130857722298476) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450159) (lf 7822320312737077985344) (lf 1450159) (lf 1450159)) (node (lf 14027432137) (lf 1062957274601717828) (lf 14027432137) (lf 14027432137)) (lf 2023657)) (node (node (lf 117108525670547) (lf 14362632278) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 698140415009931276) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 8707691939896383438856) (lf 2056413) (lf 2056413)) (lf 3490079)) (node (node (lf 303139) (lf 6641611579735509680158) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1062934734143586324) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 8560172038198548529174) (lf 1990851) (lf 1990851)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 864777994370547742) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 9371864819434403758126) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 936839992360697894) (lf 1679563) (lf 1679563)) (node (lf 17114718443) (lf 8560172056890246201400) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 13087703092) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1130537660177088582) (lf 1744981) (lf 1744981)) (lf 208914994790460)) (node (node (lf 47832447049751) (lf 86871887822876) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 1071941932861472780) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 129751768203276) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 15369412773) (lf 9371765731446508404766) (lf 15369412773) (lf 15369412773)) (node (lf 869299194305118384) (lf 1130511268676403222) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 17181212708) (lf 15638241477) (lf 15638241477)) (lf 3342697))) (node (node (node (lf 2617434119) (lf 1144001175226966046) (lf 2617434119) (lf 2617434119)) (node (lf 61027123601455) (lf 7896071253637961613364) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724033677) (lf 891809493645049904) (lf 114912724033677) (lf 114912724033677)) (lf 7852433461)) (node (node (lf 11879440525) (lf 918839882200670272) (lf 11879440525) (lf 11879440525)) (node (lf 134702322458773) (lf 139653010145376) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1099005862830047336) (lf 1761367) (lf 1761367)) (lf 141304291655872)) (node (node (lf 3825377289) (lf 6715425576528734748700) (lf 3825377289) (lf 3825377289)) (node (lf 1548349) (lf 882790748645785614) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 82473304375316) (lf 2089183) (lf 2089183)) (lf 3408193)) (node (node (lf 127005875364007) (lf 123155906297886) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 16845684774) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 107764488110136) (lf 7986798663) (lf 7986798663)) (lf 3277175)))) (node (node (node (node (lf 1106053) (lf 711654507528044572) (lf 1106053) (lf 1106053)) (node (lf 15637815433) (lf 105564659515436) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 16510050422) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 17181491270) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 8265042165009354391606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040648847) (lf 1130534360702631992) (lf 16040648847) (lf 16040648847)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1130517864806744072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843415) (lf 101164197019656) (lf 1843415) (lf 1843415)) (lf 3211535)) (node (node (lf 8117414155484147122316) (lf 9371900838335818137628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 738675560972320788) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 114359276273686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293521))) (node (node (node (lf 872488965) (lf 10469531676) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 7527091332868290822190) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1071946881670430756) (lf 15638012103) (lf 15638012103)) (node (lf 130307833233612) (lf 135255903092846) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13758472325) (lf 878301994975412276) (lf 13758472325) (lf 13758472325)) (node (lf 12953460909) (lf 7896125303430559924288) (lf 12953460909) (lf 12953460909)) (node (lf 1843409) (lf 1098986071620747332) (lf 1843409) (lf 1843409)) (lf 2007273)) (node (node (lf 810733704834072708) (lf 15033720928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515703) (lf 747682759690207244) (lf 1515703) (lf 1515703)) (node (lf 2056415) (lf 7674737322161552801800) (lf 2056415) (lf 2056415)) (lf 3260709)) (node (node (lf 1351843) (lf 95668115193886) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1098963531162615828) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 8781587010278994346006) (lf 7315726437) (lf 7315726437)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 918821190502998046) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 9371909855430677545006) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1062940781927301158) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 8707908139066776682552) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222791) (lf 900819991971561526) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531287650685304852) (lf 1044949473161969744) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 141304358953199)) (node (node (lf 100615985488007) (lf 6715389547731715719196) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 1107970729880502284) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 96766553096206) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 125906229436549) (lf 105563719991326) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 1130517865746268182) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 129753513033766) (lf 15906676901) (lf 15906676901)) (lf 3162479))) (node (node (node (lf 10134560903) (lf 878297596391964716) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810447) (lf 7527172400960118521908) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 1044931880975925296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547829)) (node (node (lf 14027202703) (lf 12886237248) (lf 14027202703) (lf 14027202703)) (node (lf 9002839869819446395028) (lf 1130481580922486792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1071986464089030764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3219847)) (node (node (lf 237595) (lf 7084369465202851627036) (lf 237595) (lf 237595)) (node (lf 532541) (lf 936833944174329870) (lf 532541) (lf 532541)) (node (lf 193520556818512) (lf 107762072190996) (lf 193520556818512) (lf 193520556818512)) (lf 3522881)) (node (node (lf 11208532105) (lf 7527055302971760164908) (lf 11208532105) (lf 11208532105)) (node (lf 117111747322053) (lf 16845832248) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 129754720993336) (lf 15638257863) (lf 15638257863)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 810737553593761820) (lf 1597573) (lf 1597573)) (node (lf 1044931881714614408) (lf 112161729380396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874311) (lf 2097403) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 134154378182736) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932939) (lf 819750800632234030) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737416622125) (lf 116560447045686) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065159822) (lf 140749837656120) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9372058511608756486326)) (node (node (lf 46731190509587) (lf 963886879429279828) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 1071941932593037320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745097) (lf 127552476479496) (lf 1745097) (lf 1745097)) (lf 3391773)) (node (node (lf 10551960982613777399830) (lf 139648446742556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 882790749048438804) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 134150485868566) (lf 1876131) (lf 1876131)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 878296495940796446) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 7896071250339426730030) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 140748495478820) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 17181884534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049477) (lf 954862087988478004) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 9371900858127027437632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 1130517868967493702) (lf 5839167571) (lf 5839167571)) (lf 2105529)) (node (node (lf 7822230220957683957892) (lf 17046683715) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 1130504670935449612) (lf 1581241) (lf 1581241)) (node (lf 1728667) (lf 82472767504396) (lf 1728667) (lf 1728667)) (lf 3211559)) (node (node (lf 1351717) (lf 7527082316872943042590) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 16845553686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 8707908120375079010326) (lf 7852630117) (lf 7852630117)) (lf 3195235))) (node (node (node (lf 1105927) (lf 963857187447791646) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 7084369478396991160372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 1098969578946330662) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 8560226107782356140102) (lf 16577896691) (lf 16577896691))) (node (node (lf 1433743) (lf 954870335600754742) (lf 1433743) (lf 1433743)) (node (lf 93091568025198314593337364) (lf 123158993305676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804037) (lf 1130534362313244752) (lf 14832804037) (lf 14832804037)) (lf 9445881521099734106334)) (node (node (lf 819742003734659206) (lf 9371720694350722990108) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 10403037198) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 129751902421006) (lf 6376054815) (lf 6376054815)) (lf 3408183)) (node (node (lf 10847144912193109418018) (lf 7896125284738862252062) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 581699) (lf 1071941933532561430) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 101166881374256) (lf 1892455) (lf 1892455)) (lf 3342703))) (node (node (node (lf 13355835527) (lf 864785697394393132) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 8265060178308352278580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1098975076504469552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826975260759)) (node (node (lf 14027202697) (lf 918844288233209928) (lf 14027202697) (lf 14027202697)) (node (lf 65424767508531) (lf 10402988040) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967038151) (lf 140753326931995) (lf 14967038151) (lf 14967038151)) (lf 3416479)) (node (node (lf 1269907) (lf 7527136358968959959068) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1062934733740933134) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 134150351650836) (lf 15101321425) (lf 15101321425)) (lf 3227973)) (node (node (lf 15637815463) (lf 7084360466799689891884) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 13288128539) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 114362363281476) (lf 16040911015) (lf 16040911015)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 864776894858919964) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130500274499485732) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 130857453863016) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270128132100) (lf 918829986595848227) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702701) (lf 9371909859828724056118) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 936856485035114564) (lf 53331750395977) (lf 53331750395977)) (lf 16577896633)) (node (node (lf 5704687637) (lf 14227767363) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 140754333794312) (lf 3825655861) (lf 3825655861)) (node (lf 1558297153620230170) (lf 7305658325498614562824) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3522845)) (node (node (lf 999886538786652302) (lf 7527046288075924013086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 936833944576983060) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 7674593214670058078230) (lf 1892515) (lf 1892515)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 819744752982736926) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 8265042160611307880494) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 882796796832153638) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438291503) (lf 8707691961886615994416) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 1008913530995081268) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 9371954901322555981888) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1130533262130511942) (lf 16309215443) (lf 16309215443)) (lf 2056435)) (node (node (lf 3691241495) (lf 6641539521041959993372) (lf 3691241495) (lf 3691241495)) (node (lf 499739) (lf 1130512367516958732) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 107761535320076) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 12148121765) (lf 7527091324072197799966) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047669808) (lf 792718756635082774) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 108862657576996) (lf 7852564517) (lf 7852564517)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 10940039198) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 9371765743541136310324) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 140754334040102) (lf 114912724082885) (lf 114912724082885)) (lf 2007157)) (node (node (lf 96217938911367) (lf 12214362166) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416725) (lf 1062977065811017832) (lf 16443416725) (lf 16443416725)) (lf 17249067233)) (node (node (lf 963870386419851398) (lf 7822203199355556839452) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 1130494775464869902) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 7674593210272011567118) (lf 15101321375) (lf 15101321375)) (lf 3506491)) (node (node (lf 11745419399) (lf 9371900839435329765406) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 11006148635) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 129754184122416) (lf 7047274535) (lf 7047274535)) (lf 3342709))) (node (node (node (lf 1122313) (lf 918828892922937388) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 117659824472116) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966988999) (lf 882806692436803640) (lf 14966988999) (lf 14966988999)) (lf 13798700558169410289718)) (node (node (lf 114361021612172) (lf 954875282128011340) (lf 114361021612172) (lf 114361021612172)) (node (lf 30239992635415) (lf 1130494775062216712) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 1130538762775740532) (lf 16577650839) (lf 16577650839)) (lf 3178761)) (node (node (lf 1279038238836817932) (lf 9371810766343270563868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559213) (lf 1098963530759962638) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 8707745989688981749780) (lf 17248821457) (lf 17248821457)) (lf 3227975)) (node (node (lf 12416589989) (lf 98967589650476) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 16846028880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 134153572876356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 15637717129) (lf 100067101294636) (lf 15637717129) (lf 15637717129)) (node (lf 15503909063) (lf 15973179502) (lf 15503909063) (lf 15503909063)) (node (lf 197919140266056) (lf 129755660517446) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1646729) (lf 1008913530458210348) (lf 1646729) (lf 1646729)) (node (lf 7010555477762724118670) (lf 7822284278442500816950) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624729743) (lf 1130531062167699512) (lf 13624729743) (lf 13624729743)) (lf 17114783959)) (node (node (lf 10134659219) (lf 13690830883) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 891797947497889800) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150857) (lf 7305586267904576503816) (lf 14430150857) (lf 14430150857)) (lf 3195149)) (node (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864795044384964764) (lf 9932333076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 876647) (lf 101165136543766) (lf 876647) (lf 876647)) (lf 3457357))) (node (node (node (lf 1597587) (lf 1008895937198424092) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1044925283906158628) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 134156257230956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112710479093899) (lf 13087653934) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953460911) (lf 8265042170506912530496) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 1130533261996294212) (lf 15101206733) (lf 15101206733)) (lf 2023609)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 10403020812) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 7305793433487435923464) (lf 1810587) (lf 1810587)) (lf 3178789)) (node (node (lf 319523) (lf 7527055295275178770462) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 1130533258775068692) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 8707745990788493377558) (lf 1990819) (lf 1990819)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 878307491057238046) (lf 13221568645) (lf 13221568645)) (node (lf 130304812916909) (lf 116559910174766) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 1130517866820010022) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 8707755016679445807160) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1130538759688732742) (lf 64327135043605) (lf 64327135043605)) (lf 2089087)) (node (node (lf 100615985488019) (lf 9371657643955939688476) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 1130534357749841932) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 135249326424076) (lf 14832738461) (lf 14832738461)) (lf 3359023)) (node (node (lf 15369281669) (lf 7527136360068471586846) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 891797948437413910) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241445) (lf 96768163708966) (lf 15638241445) (lf 15638241445)) (lf 3195245))) (node (node (node (lf 4764917767) (lf 783720896249823267) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060943) (lf 8265006135112823734324) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 1130512369932877872) (lf 130306155323533) (lf 130306155323533)) (lf 13724904574675183108148)) (node (node (lf 14026924173) (lf 954868685058244672) (lf 14026924173) (lf 14026924173)) (node (lf 6936804533563976614036) (lf 698134917183275016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1108013062084804712) (lf 65426780905495) (lf 65426780905495)) (lf 3162371)) (node (node (lf 153933104447496) (lf 7084360458003596869660) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362575925) (lf 1130511268139532302) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 90169885884436) (lf 1826975) (lf 1826975)) (lf 3440961)) (node (node (lf 8486322024707295297670) (lf 139648580960286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 11812429872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 108863999754296) (lf 7986798631) (lf 7986798631)) (lf 3342711)))) (node (node (node (node (lf 1138821) (lf 878288799225069596) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 8265042159511796252716) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453701) (lf 16846340214) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908937) (lf 127557308317776) (lf 1908937) (lf 1908937))) (node (node (lf 11476787339) (lf 1144008874291871788) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 109963377180726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 1098979474550980664) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 140204310421687)) (node (node (lf 1220629) (lf 1144026466477916236) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1130531058946473992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761481) (lf 107761266884616) (lf 1761481) (lf 1761481)) (lf 3244303)) (node (node (lf 1302559) (lf 117658213859356) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 747682760227078164) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 127553416003606) (lf 1892581) (lf 1892581)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 7896026214343152943150) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 1130534359360454692) (lf 13490512009) (lf 13490512009)) (node (lf 130307833233580) (lf 17181818990) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11611119757) (lf 864790095440904244) (lf 11611119757) (lf 11611119757)) (node (lf 1581233) (lf 8265060184905422045248) (lf 1581233) (lf 1581233)) (node (lf 14027432137) (lf 1130537660042870852) (lf 14027432137) (lf 14027432137)) (lf 2007225)) (node (node (lf 954848892909928580) (lf 15033172035) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526453) (lf 792718755963994124) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 8560181037701221892104) (lf 1826971) (lf 1826971)) (lf 3309861)) (node (node (lf 1368227) (lf 9371729702649489375262) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1130537656821645332) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 9002947939163911618582) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 918841536971112478) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 123156980039726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 1130533259983028262) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 7674737355146901635140) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171591) (lf 900827140072210486) (lf 1171591) (lf 1171591)) (node (lf 64325255864357) (lf 7896161338824648720460) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916741) (lf 1130531063778312272) (lf 14295916741) (lf 14295916741)) (lf 141304358953151)) (node (node (lf 118208171532423) (lf 7527046286976412385308) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 698139315632504846) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 107761669537806) (lf 8523620447) (lf 8523620447)) (lf 3195187)) (node (node (lf 8412526040113556504708) (lf 9371810767442782191646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 1044920335768289302) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547845) (lf 130853024677926) (lf 16443547845) (lf 16443547845)) (lf 3211631))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 34637770711055) (lf 8265042163909842763828) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1130531061630828592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443416757)) (node (node (lf 11879424137) (lf 12885450816) (lf 11879424137) (lf 11879424137)) (node (lf 9002857884217955877012) (lf 698139315229851656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 1130534364192292972) (lf 14430134471) (lf 14430134471)) (lf 3227907)) (node (node (lf 253979) (lf 7896026204447548293148) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1130517865209397262) (lf 4094074925) (lf 4094074925)) (node (lf 23623114846) (lf 108861583835156) (lf 23623114846) (lf 23623114846)) (lf 3547567)) (node (node (lf 15637733541) (lf 7895990184446622285868) (lf 15637733541) (lf 15637733541)) (node (lf 112713432342661) (lf 13153894427) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 135252279214136) (lf 15638257831) (lf 15638257831)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 819740898585133084) (lf 1138823) (lf 1138823)) (node (lf 1044936279761125512) (lf 116559775957036) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 747687708499165220) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 135253889826896) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932933) (lf 878301994572759086) (lf 42333143932933) (lf 42333143932933)) (node (lf 167129056133164) (lf 9371900852629469298742) (lf 167129056133164) (lf 167129056133164)) (node (lf 1071978771065127054) (lf 891820488761327684) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17249001717)) (node (node (lf 3557007381) (lf 1008922875703066708) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 1130534357481406472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843401) (lf 129751499767816) (lf 1843401) (lf 1843401)) (lf 3440925)) (node (node (lf 10551960982613777399822) (lf 6420241643651337650206) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 1130511268542185492) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 135249997512726) (lf 1925351) (lf 1925351)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 783715955963707422) (lf 2483134469) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 8265006131814288850990) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455598217) (lf 792724804284579878) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307430383788) (lf 7674638259462424887334) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112710479093893) (lf 963877534721294388) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 117660629778496) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1044943975603830854) (lf 14430150867) (lf 14430150867)) (lf 1908921)) (node (node (lf 954862087519248516) (lf 17047249022) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516157) (lf 882790748511567884) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (lf 3227943)) (node (node (lf 10773348927599370608674) (lf 7822230222052832739358) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 738675561106538518) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 1153049058022850582) (lf 7315693637) (lf 7315693637)) (lf 3228003))) (node (node (node (lf 1006706695) (lf 963877533244899358) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 7527091336166825705524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1130537658029604902) (lf 59928551661581) (lf 59928551661581)) (lf 16443662547)) (node (node (lf 96217938911371) (lf 963870386754863158) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 139651667968076) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832803989) (lf 1098992668690514000) (lf 14832803989) (lf 14832803989)) (lf 9445881521099733975230)) (node (node (lf 963857191810515078) (lf 6641611578635998052380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 16845488142) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 130851414065166) (lf 8523603999) (lf 8523603999)) (lf 3424567)) (node (node (lf 10847144907794593103878) (lf 112160789856286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 1130534358420930582) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 107763951239216) (lf 7449944167) (lf 7449944167)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 864785690951942188) (lf 11208417415) (lf 11208417415)) (node (lf 97318524477583) (lf 112162266251316) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 1130537658700693552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975162455)) (node (node (lf 96766553849992) (lf 963880284506996808) (lf 96766553849992) (lf 96766553849992)) (node (lf 31339772698647) (lf 16845438984) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 140754334613612) (lf 14967038103) (lf 14967038103)) (lf 3449251)) (node (node (lf 1269899) (lf 7822284264148849655836) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 1130533258372415502) (lf 499757) (lf 499757)) (node (lf 17248821471) (lf 135249863294996) (lf 17248821471) (lf 17248821471)) (lf 3293509)) (node (node (lf 12416508041) (lf 7527082324569524437036) (lf 12416508041) (lf 12416508041)) (node (lf 7822338331541218279556) (lf 13288824902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 127556503011396) (lf 16577781959) (lf 16577781959)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 900827138327379996) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 828752501791981604) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 134155988795496) (lf 7315742797) (lf 7315742797))) (node (node (lf 10537246859) (lf 918841538044854318) (lf 10537246859) (lf 10537246859)) (node (lf 106114751783085) (lf 123157516910646) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791060552) (lf 1130517868833275972) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17249001705)) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543159) (lf 698136016963354636) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 7231952413996934955016) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 999903581552459926) (lf 7895981169550786134046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 1130517865612050452) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 8707655918795945803798) (lf 1990891) (lf 1990891)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 819741998096760862) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 109962840309806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399305) (lf 1130511269750145062) (lf 14027399305) (lf 14027399305)) (node (lf 1648378493627318318) (lf 7674728336952530599984) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9961448981879698046982) (lf 12080021539) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 139650862661696) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1071965573368102982) (lf 14430134419) (lf 14430134419)) (lf 2056427)) (node (node (lf 5838725143) (lf 6715326497336932417564) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 936833944040112140) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 108861046964236) (lf 15101305037) (lf 15101305037)) (lf 3375405)) (node (node (lf 11611185285) (lf 7896026205547059920926) (lf 11611185285) (lf 11611185285)) (node (lf 1441187618913452080) (lf 1130500273559961622) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 114360215797796) (lf 6778560549) (lf 6778560549)) (lf 3211625))) (node (node (node (lf 1543626759) (lf 10603749406) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349391) (lf 7379562419573154644020) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1130504673351368752) (lf 112713566560397) (lf 112713566560397)) (lf 7852679253)) (node (node (lf 10671480967) (lf 13087719478) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1130533264412213352) (lf 121510330671253) (lf 121510330671253)) (lf 17249067201)) (node (node (lf 1543675913) (lf 7895990175650529263644) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 792718756098211854) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 7674638246268285353998) (lf 1827031) (lf 1827031)) (lf 3522875)) (node (node (lf 12282290311) (lf 8265105202209998159902) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 11007123492) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 130853695766576) (lf 7986864231) (lf 7986864231)) (lf 3162487))) (node (node (node (lf 4899020807) (lf 918841537910636588) (lf 4899020807) (lf 4899020807)) (node (lf 131403384971431) (lf 9371909858729212428340) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040730823) (lf 1130511270958104632) (lf 16040730823) (lf 16040730823)) (lf 17114783987)) (node (node (lf 114361021612168) (lf 954875284275494988) (lf 114361021612168) (lf 114361021612168)) (node (lf 65424633258007) (lf 792718755695558664) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 81372987424776) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 1279055281468424212) (lf 7527172387765978988572) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953559197) (lf 1107970730014720014) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 8707754996888236507156) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511)) (node (node (lf 11879620745) (lf 9371756731943835041836) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 15570526312) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 135253084520516) (lf 1908841) (lf 1908841)) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 107214463729699) (lf 548871) (lf 548871)) (node (lf 12416589961) (lf 9371765739143089799212) (lf 12416589961) (lf 12416589961)) (node (lf 14430036103) (lf 16846274670) (lf 14430036103) (lf 14430036103)) (node (lf 197919140249672) (lf 134153707094086) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1006739467) (lf 11544059948) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 105565330604086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681615) (lf 1130533261190987832) (lf 16040681615) (lf 16040681615)) (lf 17114783927)) (node (node (lf 14161191059) (lf 13691543628) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1130512367248523272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761493) (lf 7674521149379438624776) (lf 1761493) (lf 1761493)) (lf 3244301)) (node (node (lf 990895282651873428) (lf 9371864809538799108124) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 10403086356) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 107762206408726) (lf 843843) (lf 843843)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880957468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 9371756733043346669614) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1062939682415673380) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 135255768875116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10537246853) (lf 1144009973803499566) (lf 10537246853) (lf 10537246853)) (node (lf 12953460909) (lf 109964048269376) (lf 12953460909) (lf 12953460909)) (node (lf 1712333) (lf 1071964473856475204) (lf 1712333) (lf 1712333)) (lf 17248985321)) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 16845471756) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 7674728314962298044424) (lf 1827027) (lf 1827027)) (lf 3195173)) (node (node (lf 352291) (lf 7895990176750040891422) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 1071941933398343700) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 8560226081394077073430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 900809546275553310) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 9371900848231422787630) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925323) (lf 1044926383417786406) (lf 1925323) (lf 1925323)) (node (lf 17114718439) (lf 8560226100085774745656) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171595) (lf 864791188510081078) (lf 1171595) (lf 1171595)) (node (lf 64324987412517) (lf 9371909869724328706120) (lf 64324987412517) (lf 64324987412517)) (node (lf 1531287650685304900) (lf 140750777180230) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1720444884563509310)) (node (node (lf 118208171532435) (lf 6420241642551826022428) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 1098963530625744908) (lf 1548459) (lf 1548459)) (node (lf 1008927826794610844) (lf 17181016076) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3178801)) (node (node (lf 99517413499013) (lf 7822284265248361283614) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1130512368188047382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 107763280150566) (lf 16443613413) (lf 16443613413)) (lf 3244397))) (node (node (node (lf 4765048839) (lf 783720904101576748) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 105565196386356) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 936845489918836784) (lf 121509793800333) (lf 121509793800333)) (lf 16443662549)) (node (node (lf 11879440521) (lf 954868679756505152) (lf 11879440521) (lf 11879440521)) (node (lf 9002857885867424759972) (lf 1130480481410842632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 1130538761970434152) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3187075)) (node (node (lf 153935386165268) (lf 98966515908636) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362575917) (lf 891797947900542990) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 96766955749396) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 11879637157) (lf 6641611587432091074604) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 16845766704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 114361557975096) (lf 6912794663) (lf 6912794663)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 109962706092076) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 2097179) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 129756331606096) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 1144021519279570988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 7896125297933001785398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 1130537659237564472) (lf 999913480043151502) (lf 999913480043151502)) (lf 140204310323383)) (node (node (lf 1946329107) (lf 1144026463994478659) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1062934733338279944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239497) (lf 108860778528776) (lf 15101239497) (lf 15101239497)) (lf 3424537)) (node (node (lf 10551816850382935736334) (lf 9371909845535072895004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 1130494775867523092) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 129752439291926) (lf 1925349) (lf 1925349)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 1144000075715338268) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 100067235512366) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 1098968479434702884) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 135256305746036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758603405) (lf 864790088998453300) (lf 13758603405) (lf 13758603405)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1130538759554515012) (lf 15101206733) (lf 15101206733)) (lf 2105577)) (node (node (lf 954862087519248530) (lf 15033983072) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526453) (lf 1130500272888872972) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 8560226073697495678984) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 1400995) (lf 6715425577628246376478) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 1130538756333289492) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 9076734915458884042774) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 954852741804097566) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 9371954891426951331886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 1071947981182058534) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 8560181070686570725444) (lf 1990771) (lf 1990771))) (node (node (lf 11745353871) (lf 954863187500105782) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 116561923440716) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916693) (lf 1062963871671484496) (lf 14295916693) (lf 14295916693)) (lf 141304358887615)) (node (node (lf 118209782210711) (lf 7895981168451274506268) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 698140415144149006) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 108861181181966) (lf 6510338079) (lf 6510338079)) (lf 3424565)) (node (node (lf 1368103) (lf 8265042151815214858270) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1130531059885998102) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 135251071254566) (lf 16443547813) (lf 16443547813)) (lf 3244399))) (node (node (node (lf 10134610055) (lf 810742495423397932) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 109963242962996) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1062946279485440048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1103514964915290292)) (node (node (lf 14026907785) (lf 13087801408) (lf 14026907785) (lf 14026907785)) (node (lf 9002857885867424645268) (lf 1130484879457419272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 1099008061853302892) (lf 16577650899) (lf 16577650899)) (lf 3293443)) (node (node (lf 1286299) (lf 100066027552796) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 1044920335231418382) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818512) (lf 114359142055956) (lf 193520556818512) (lf 193520556818512)) (lf 3178821)) (node (node (lf 12416589991) (lf 95669054717996) (lf 12416589991) (lf 12416589991)) (node (lf 125908377247941) (lf 13154607172) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 17181376568) (lf 16577847527) (lf 16577847527)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 878301993364799516) (lf 1204359) (lf 1204359)) (node (lf 1044936280432230536) (lf 117659287601196) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 1130494776941264932) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 17181573200) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 864786796906020910) (lf 42334217805837) (lf 42334217805837)) (node (lf 167130062790702) (lf 8265105215404137693238) (lf 167130062790702) (lf 167130062790702)) (node (lf 1071978770662473870) (lf 1130512371275055172) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577896681)) (node (node (lf 5704491029) (lf 1008922877850550356) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 1130537656016338952) (lf 1515577) (lf 1515577)) (node (lf 123159665344712) (lf 135249057988616) (lf 123159665344712) (lf 123159665344712)) (lf 3473693)) (node (node (lf 86441664369572064459407374) (lf 6715389548831227346974) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 891797948303196180) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 17181098006) (lf 1990887) (lf 1990887)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 810734798842003486) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 105564793733166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1130500274633703462) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 7674728331454972461094) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 1008905283517022260) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 9371909865326282195008) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1130531063107223622) (lf 16309199059) (lf 16309199059)) (lf 1153056760913526968)) (node (node (lf 1237015) (lf 6346391615862070296604) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 1130511268005314572) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 96766418878476) (lf 1663131) (lf 1663131)) (lf 3260711)) (node (node (lf 10773348923200854310916) (lf 98966650126366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 747682760361295894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 96768029491236) (lf 7315693605) (lf 7315693605)) (lf 3260771))) (node (node (node (lf 1543577607) (lf 1008893184392585246) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 7896026217641687826484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12248998395249496195084) (lf 1107976778201088038) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16577880275)) (node (node (lf 10671480971) (lf 963877534855512118) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 117661971955796) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443416773) (lf 1130537660848177232) (lf 16443416773) (lf 16443416773)) (lf 9445881521099197104318)) (node (node (lf 963870386419851410) (lf 6715398554930970476572) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 738675560569667598) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 135249460641806) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 10847144912192639614982) (lf 9371864810638310735902) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 1130537656955863062) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 108863462883376) (lf 7986815079) (lf 7986815079)) (lf 3178869))) (node (node (node (lf 13355901063) (lf 900814494413422636) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 116560312827956) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415751) (lf 1107982275759226928) (lf 14027415751) (lf 14027415751)) (lf 69826975031351)) (node (node (lf 114358739894408) (lf 13423370312) (lf 114358739894408) (lf 114358739894408)) (node (lf 65424767508519) (lf 738675560167014408) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650887) (lf 1130537662861443182) (lf 16577650887) (lf 16577650887)) (lf 3514795)) (node (node (lf 1286173) (lf 7896071240443822080028) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 1071941932995690510) (lf 499741) (lf 499741)) (node (lf 15101305041) (lf 17181081620) (lf 15101305041) (lf 15101305041)) (lf 3342661)) (node (node (lf 15637880999) (lf 7822230229749414133804) (lf 15637880999) (lf 15637880999)) (node (lf 8412634141899923931268) (lf 16845946950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 129755526299716) (lf 16577781927) (lf 16577781927)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 918820090991370268) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 6715425586424339398702) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 882795697320525860) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 135255500439656) (lf 7315742765) (lf 7315742765))) (node (node (lf 11610988683) (lf 1008901984982138926) (lf 11610988683) (lf 11610988683)) (node (lf 11879702701) (lf 9371954895824997842998) (lf 11879702701) (lf 11879702701)) (node (lf 184723389907016) (lf 1044942876092203076) (lf 184723389907016) (lf 184723389907016)) (lf 2105591)) (node (node (lf 46732801187861) (lf 1144030864524427348) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 698139315498287116) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 7674674271766769500168) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 999903581552459918) (lf 94568603549726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 1044920335634071572) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 1153022669743390742) (lf 1925315) (lf 1925315)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 878301993499017246) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 7822338317239982850094) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 891803996086911014) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1648386740300103726) (lf 8781587024572645507120) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1215988393071165446) (lf 12080930868) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16308920467) (lf 8265060189303468556360) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1130534361642156102) (lf 16309182611) (lf 16309182611)) (lf 25502318652)) (node (node (lf 5838921751) (lf 7084261378811794538524) (lf 5838921751) (lf 5838921751)) (node (lf 516123) (lf 1044920335097200652) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 114358605185036) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 15369347237) (lf 8264961087021922041886) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744817) (lf 1130504671606538262) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 129753378816036) (lf 15906709733) (lf 15906709733)) (lf 3228009))) (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 7527136372163099492404) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 882802294390292528) (lf 121510062301381) (lf 121510062301381)) (lf 7852679221)) (node (node (lf 11745353871) (lf 1144014371850010678) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025317) (lf 123159664394326) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1071984265065775208) (lf 134704470204565) (lf 134704470204565)) (lf 141304358772929)) (node (node (lf 3825393685) (lf 95667980976156) (lf 3825393685) (lf 3825393685)) (node (lf 2056347) (lf 1130500273023090702) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 7674728318260832927758) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 15503515783) (lf 117658348077086) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 16845668388) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 135251742343216) (lf 7449927751) (lf 7449927751)) (lf 3211639))) (node (node (node (lf 1188989884648439812) (lf 954857689941966892) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971407) (lf 123157382692916) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027382927) (lf 891813891691561016) (lf 14027382927) (lf 14027382927)) (lf 16577880279)) (node (node (lf 114361021595784) (lf 1008918477656555596) (lf 114361021595784) (lf 114361021595784)) (node (lf 65424633159703) (lf 1130504670667014152) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 82472499068936) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 1279055281468424204) (lf 109961632350236) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058221) (lf 1130538755930636302) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 8707908119275567382548) (lf 843877) (lf 843877)) (lf 3342663)) (node (node (lf 15637815461) (lf 7084369473998944649260) (lf 15637815461) (lf 15637815461)) (node (lf 12027736542807803314182) (lf 16846225512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 197919140266084) (lf 17181474884) (lf 197919140266084) (lf 197919140266084)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p27469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10da3edc73b0cca1d7c3ed4fab8ab215f221bc4d9086d1d5e3fe875706813e260d28f889f5316fc7c94f8585ea3e323f2c0671f0a3e322f2c5e51e72194433d87e50e753e9e34583109f4b019c79c8f859f0a1cea1fcc3d907f13e8e060870d0ef53e862a181848e8f1d1c3984f9f85ea075a233c3d90096119a7cec44309253ce60d28f389db7183c312442b8bd60f6c2158eda9eff16642cd80269db30f4c17f85e31f1a3dfc3be446788d20fda22ec46708ba14e22f4c3db0bd210ac76c4f9b8bbe0ffa7ccc05b07fd19f633e85a68fcb1d7c3f247b38fd61ecc2c54f978cf61f5c3eec7e90fb93e560d280591e73179479c4f938c2218ba7c8c3d100620f9a21bc3d9086d3e3e2f38f189e431c4c38f4227844e0d823b8cf210ee110de02784369f1b06942f381d6886f10dc1fc4f8b89b23be27c4c25f03a93e1e3be8f7f03a93e163af877f1e693e0e1d7856703391f0e3e1873a9f0313640964f799ef21cea7bfc7a30e7116762ce864c89eb16ac30144f189ea13c429c4f7d9e121eea7bdc26103a93de63af877f07fd3c3e1ed84271e1d3dde32985cd0b4d3dd62e684d71e2139be1ec8e6e9ecf0bfc7b347c38ebe1f0c2ff45e38bc6139420047018f461c02189c5f500da1022188c311069a0c4a77dc1a31df53d9e0d28f669ee703440ab4f71834a0bdc0eb8f1b0c093dbe39a870d8fc21c327b6c5a30b2e3b6a7b5c00f0016054a7b4c00b02a93d9e2ed806303ad0bbe342868702ad0bae177834505d53d962ab857c9d5f0eb4757415b86d60dd44f9415782b6005c0ab4635871a153c77646318886123a052c01d014a39c22c7c6350b1e18c27b1cef10c4608ec7b0c7f50e831f543a04f5f8bb2180a7aec21d04e53d6e2e881cc89a3134429c4f5981ae009a7abc3a506153d5608281549ea716342c7864c9ea31d7c3e14f4f8b923a527a6c0671e97180c7a4c6e70f7506de0d18035046606da7a3c10502613d162ae85389cfb05c473e85389dd30e7c7744f438a3a1484246475d86821db43ae47e7860620043aac7e70ea93d061ec85cd07f6150c26f8186833f0eac0cf418982de062279fc33307853cf61cf864c9e7712dc32c4f1980b63c6279cc2f703ad3cde37d86e78dce1de41ff4f358bce0ffe1e983fe9e6709e4367864c9e630f4c03384008fb31f443ec4f2f856a0d82796c34906b60932795c1ad0be6169a794ce6b0df53c9e08484f109813c962668f109e4701fc393c7271e431fac37e4f1f8f7e1d2e3f0874a9e3b18040ea8f1b9cd61eea3c5c7a30f151d1e3f487468f0f3c243c34f1987a60ffc03f87790fd21bea78bc21f05093c562638f138fe61e463f387909e230f6421c8f0f808a0fe2786c5a70d76195c29c47ef87160ed2379c7ef0de63c2e3d3856c87cb0f441f24f098fd21de2783c5250a6e11b2782c1a3036d3c0e034806d091d195635d86549e030f442d7841907c93bfe38387289dfb110c23646558caa14e277dc2cb0b6200e40dc4ef9820a04b277bc567075e1b5a776ceed0ad93bd635c855f0d221b52779c16d072604ec0c94ecf87163b3a778c3750c461b02777c56f1ddb0ee4775c7ab0f5a1da20cec17103393b9e2ac8ee69dd3087c14e828a9dcf1ae436f83a30dad0f3627581358dea1c82097c12f001e04d21e5c3cd06860f2a375c04f07e91ba600486eb0dd13b962b78ee38d923b863fd87a49d170a74745470f8fce1c3a76fc3ad0db13b762d881b69d770f6c75d4edb89f2102276cc4f708113b5e2ea86049dab15042384ed3856a0c32768c04f02613b3e1b583b89d9b1fa43dd4ecb820a056236cc6b90db13b261ec81ab00a2009a763c5410a713b1676086028f971fa43e544fd88ee11ec27e85389d872de45bb85389d833af43de4ebf8ba201441fb47758f461dd275ec7eb0e4d3aee27c842908111cbe082804d05c604c2378c6f10e5d023e0ba808e9d7314f422184a508d93ac623f847d05151c76758871c9d6f18dc14541e58d7207942f985f70db13ad60d681e49d67087c14d828a9d631ff43d24123824e048c013419f8aca05c406f819e9d4705bc7514eaf8d72158c32586d69d5b06b42fc81e49d570df41e44ea98ee61c1e3f087069d4305bc75047c78fc21f1a753c7eb0ee1001e00380010b6a18941f287c70fc21dca3c9c7fd0f253a9638987a68e7f1fc439f47999cca1e9a3cbc7ad0f311bd637a87969d471514750c37d03113a7e3ba87a30e591bde2a286f69d3b087c73f4e9b800e00042d783e51d33180c74bc7710fd61ef274ac6110c591d3e3a787e70fe53a4e10f82869d230ef43fb4e8f8122186c7424e8d8ff61fb2745c37b07853a2605a81889d0f06bc0d883609d0b087c1294e839ce60eda740c7630e271fc43894e7f83760dfc1264e7d8212067273dc3dd07be14e273cc4b309d539de15a8e75843e0dfc1b0417d82d605f2739ce650ec539c60c48185070204c2737c5cd07f139b63928e6b8fd21cc23b5c805076a1be637c876a8f631b9c3d8858a8e8b1ff43a24e69820a009a733c171033d39963f887ee9cc71d84730c7fd0e39397e40187238f5a1c8a3fdc7fd0ff5397604882529cb70cb472cc37907851c663fd87fd0ec11bde0b780b7070606221dec6f70e31061e0b7818687770ef419a83ba9caf05ac1b4817c9cab05b42a7838d0325186630c835b0a71) (q (ReplayFast.packedGroup 6 0x1754846cf5100fd13ce27984ed0a71422e2108784a11313643754fff8baa3d2a3dcc04f1ffd1e1602587b88eb71e143ad44898b7641d2242c48509113dee2f08f7aa10f17843da4641859a421a31fc63f0b0a190283dc5e1005641ea843c5bb03713fd62de8ff4a10b177c841c02b1e31420615a830ea0ff17840ea507d8bc2016483dc26f00fe3ca40ea50798826180283bc05f20dd41d601a822d1e0941ce01d82cb037141c603182f51f8941be043900ea0db019c2ed85af081e3d2a835c7910a35419601e840f20ca06e282ad0550f7941a615a83a5061d3c7e14a8f1f0c09419e1bf8e84a0cb3af43de8f5e9e8b12d47a25063a0561c92830c37b0786417e1a78252a0bb3bec82dc5b11d8941662d88efb20af3af43de85fea0ab3af40dc50538aca067280ec2f5203941461c0904f8a8a061a826c5b10c05411e2ed8fec8ef300f41f381b909861de278dc5db1e3511d618290471d5911be237852108e93eee2d78fbb1fcd412e14085f31d6941260828f591ea9411e0ec80df02ad3fce7f98fe689ab0e9c18744cf89aa133a822c44b0c55410e2b6874d0f4d3e8e0308f9b04ca3e8a820c1051da140fe15e8f3aa07b14b429b848e89bf137c1fd503b8b2a18aa81ccfe708a21e1a81bc3a107913aa62da8087006e08c404d8ea907c940162278f008f0f401424f449d9e6a1e1c24e5035898604b2819c3a906c140c63898e56a05f0d1c0c44f9f80c63e7a78dcf1b1f81181e3038fc0a05b1eec815cf091e6940a62b38e66a04f14f423550259d4e408e3de86048c0f39ac30350218c221eb280fc7c10c0940762d781d6a03716b43014fe7806e3f9a80cc5b907cd405e09f8400a02b13641fc50138b5e1f8a004c0090181404602285c307ed403e12f8f6ea01b1f0c0ea500b86fa061a804c3a10331401e1d381988fcb0bd43f2470d856e042a004c70d001140163c487728c0f1eec302c6070afe1812801c55b033540062e48fda9fff137c7374ffd80da1fc27fdc56703413fe66108c230a713fde2b2819a9feb11441f24ff39d2e3fb278dcf1b1fd93fc67f685af00761ef475383e69f83017c7e04fef8bb607527f6c5af0c013fae2f884089fd31eec2ff4fe788a23c027f2c0610efd1cee39d8f349fc317241fb452f820a3a22293c5270a5e123a7ebc3a506193e1e04e80269f0b156c7334f778a7e0e040c44f718a7e06127b7c0c11ede07523bfcf350bce097c39dc77f0e76075212bc0610bb2104c12b83fe9e3b16ac2ff4edd8aae18c276cc565075e399a744c15502b20e9c2b28e669ce31a9c1e547fd8bf210223f8c5eb08111fae2ed8f708fd305bc73847e38bb63c723f0c5db0c091f562ed8fd68fa3177c7c341e5835a079230cc6bd0c311ee61ec8fe08f6f01547e045e585ee17923dac0591f111eb61ec8f768f57019c76c45e387a6178a3d1c0671f091e860d18edc831f05b40c7419582da06523b6c5451d1106d60d181b48373068c0dc417f82d605fa0bcc16b02f105ee0b5817a87d30f441f4419782da065a0c9c16d032506460b6819083a306940e8440187a610020eac1a503a9074e0d281d28e371db438d475f8f5a1eaa381c75f0e051bbe3d186ee8efb1e8c3be47858faa1e123a6c7f10e991bb63f886ec8eb31ff43ac47518ffa1d423cfc7d10fc51e263f0878885671fac15947058fd61c12372c7e90dc9162e3dc858a8f3b1edc2c5479b8f6a162a28dc79f0a351d6e3d0851a8eb31e6c28d474d8f3a146a1a0c75b06811bb63ac834085671d3415940098dda0022372c6e500111bbe37780089f4305bc7d04f9b80c23e6a7b6c0771ed93e360338f8c9eb706ac7ad4f3b8d763cea0dbc5b7036d3c9e1ef8f269e6b019c79a46eb87b21baa745c39f1d153aee03b8eba821705cc08546598d761962114c1af04511b4e35c86d28dab1ae436a46d78d721b5a0c1c16f030506160b78184831705bc0c541cd835607321fac3d907e90fee1ec83fa88130f6c20442c183620b02260c3df0981066e0b8819a834305c40d0419982e206627f1c3770d7d0fde1ec83f687e70f641f94edf8ac63b7a7dac5f51f693bd61d48ef49def1ae477b4ead80f23ab275fc3d91d7d3f8623183f69fbf0d541a7830c84af1df43d187c10c09075e2ed81a51faa075a128c251068e095a7eec5210925160631e85810bfd0c4e21683db09ee0c4a766c51d0a42123a398c5d90e623b347af44678b92119a73bc3a51ced1de616181308e771d7c39d4731834a0f4c398877903ae100417884e302b13f6e22184709e3b06941308f1c9ef317647bc4fd98bb23d227ebcf391fab3c6c3014fd38d3e0f2a7e8c5af0bb23d2a7e7c52f0a013f36221848c814b15140524fcb8b5a17fa7e4c7a70f1f1fc43c74fc7835a085226ece810765134626e84d087cf0f441f34fc5834a075a7cfc1a50bb63e7a7c3c1a51f3609bc7c34fc38bb20ffa7bdc1a51ef53f062ed8f888117022c29c4fbf8b5e3ef62ea86009f773a5c7af4fb98c2218aa7a8c7031ea218027dbcf510e053b7e3258ede885701dc21544cf899e14e2244c4890a713ed61ed807709fe10222f2c0590bc93ece1c78ee58a9a3b923e2c7eb0f89125622185388923124429484949f6316e426286648e131fa438447cf8fc21f3a7d7c2310b6a115476d4fad8e8e0a523e9c63d0e761d7c3e944378b86) (ReplayFast.packedGroup 6 0x10cc1094703965a31bc29b81730a4a05d40d58ec9004e11cc62f83db08aa16d401b8c630efe23cc1f280850eee2bf438191568eff103c2088c6b040a2bf2373c34906b6094c29b817306a214940ba887916e61b9c142915903563b24013847307b645745958b1d166a2ce402f877f081e104459f820515c94576118915f10cd45661a8834906b6094c43c86e7050a2dcc29b81730a4a05d48ae823122b2219c01383d908e6457e43e84551876097c5b1515d96562c74594825f045e219a8acc34906b6094c5b98231110d1b9e5b9834906b6094c43c85370a4a1204238848b090205cc0ba9159046221f45d1845307b23b246218cb1004e36f42f380670b2606dc1fb872508161b9a8acc48102e605d48ac8b29045e21f45d183d922b7221c0135159890205cc0ba81ab1d92009c5d1890aa2ab021421f50ad9e5201fa667c38d076d21f60b9817510f621f40134ba39746114c2278b3497472cf422a8c9a96e70d241ad825310f205cc0ba8c4b1746009c0d5859316e6328c6678cb90bce2d040d58c27006a164c85683f708163c640428b0ea15b14dc2928cef894e11c2667c5370a4a333c85683f6999f109c212821296e70d241ad8253189606ac6138b41045a14dc29283e1217e11cc392887b1cd611446678b7308fa32e25b9c5e700ce2dca5d1c34906b6094c43c8c4b168214dc29283d907b611cc6518cb9006e179c0338ba3184e08b42de887d1e0a11443928ccf1cd62dce7c4848116e52e8e62583db1972179c1ec8ca3006e16440e68ba319b6081458784111e312e8e62583db1972019c2f383d91946103c2d78ba319de1df41ff4cef8bce1ce43e08fc120f22dcc0748cce97470f6465183db1972103c2fe8c4b00ce00dc587821705ba0b7c03f8ba319de1bf4753901890f305cc0ba81ad004e0f641ed91551682328c65c803710f2309c0f581ed161e336c20e91538bb23c6243cc3d9194600dc116887919b60f6465185bd006e0f6c65c81f9161e10448a9487987b632e41ec8ca3081e1e8443c872d010a1c04587915780b601fa8aac86b045e222a8a9c05b217521ae1ed83d910d608c4445486b82e605bc59a8b39165216d40f481eb03da2cc45728b3f006210742ec86010f7a3a9c1f384c302c604b458f486782e605d44358867004d45461178b28a29f05d40b98ec9166a17540d6914d004e0f6c59c840f03d63e64572514d808601345728b1f02c607a4598514b812e05fa8a4ce830d81185635e86150a71451e0a3814d004d45162a6816b0e9944ce1719132a2870f641ee846aa2830e9c2b0814f033944fe1d3814b033144f6752856c9f9f02d40c54339832a08f638e856c847308f419c82389ca715747e784969ca315342a789cc9a5f394469784111ca53c4e05d80fa8d87198c3618f13227513be2778538a27712cc26551398d0e0ea489bc5630da944be1b38293225d032e1a3834303b6032a89ac4a71df944ce2e781cc851b1a142af86d485130a341a78288a2631a1476f50e3a1c63bc2897c21d047544b60ec8310a25707647ef8286a25311042ab84ab019a123a38cc7190d8d432e10d90caa24f02bc0c25111a2221fca892c39b0aaa1b22162c2c50ead448e224808ea2430e7c15283c2a1d70434875459d8b2e167232bc1070983195c26043c786f20f1a7d5c6df1f553ade05d8eb6a23f14fc874511d873e446e19783c6866f0cdc18051198666433288bc6870da91d4e376875306011d0e1be83c682f31d0c1de81789d4702bc7515115888611aa889c2b10cc60b4a883c53f0db6156488351118f22132a87fc44921fd443e0f08f56a21b0e3c363510b81a60a123cbc3710cc61afa275c79709d5442619383c2a20f12ac2be510181524402882c21f053e034c32583ad0515440e0dd82e4a203027c01350ff818e023a87ec2a90376083a87dc2b505d143e62e483f8a1ef19c409b8310a1eb39cc36042d386e20b4c35f50f1870643c2879c4b90215032e0658284a1e314fc86450ef86ee186c36050ed83760b9a875c65b05d143a62558f64a1cf043417550e5869e39fa871c7f70ad71d7c2b550e187461b741e44f619ec208da86fc39d06520f1a867c3ab219d1d3e08a817c85a71d3c16950dd86aa093a86dc3a30dbe0f2286cc129030d435e52283e314794356152839f0791434e29f900aa1a319dc36350cf819e3e12866c2ad0795432e0e782868f2f1e5c40150c9815a0622863c24d044618aa862c04f1fc1430e1ce83211cb1430609b8671061d36660ec82849a3714fc7504d058a7e0622680cd991a0a019c0328d009a0b366468d80631a09366602b805900b6366285fc5bd20e93ff62178ffc9cd301bc73450bd820a3b2285dcf2320e942e60e680b7025d42de038904aa16b00bc79190a6a16715840ce50b18bb6413280cc4c5203142be2e884310f091cf62ed860284db16c401785db00aa1bf437d8ebd1cd61e840dc87b71fde3f14158836d04ce09b43ab873d047542b623e8470a123174484847798b7a1de2855c5611ccd139e3ca84e6a153012c1fa501588464052853c5b120e942962e8805107f5428e80f807ea143176420b802f213f16c4846509d8c2e08a280fc701203d426e29c810709813ef62d88fbca13316c42ea8ec520e93d467a890978056425602a807ea12713e421187fca12301441fc508f8056))) (q (q (ReplayFast.packedGroup 6 0x25345e9848b169d323603f80571919324e63d83db02e605d40d58027009a2c7e58f815d191b25345914c7b82e605d459c8c7b0bb2016c7648b3500622dca644c02b22a531ee5948b3918df016c8504c4b80fe016c5fa4c338a6e14b42464c1d80ce1f8a5d5c0871f452d0623e8c94961f11847c94aed82e605bc026812c9423184479549f5835606b410849eb8b921b9a4a6c17302e213e40aa489d8e021f0443cc5d70c051f4e2e484310dcf11841fb45b588323fca219c17302ea3dfa0fbc5950c6500165f280051801043e043809a800b10cc002808315e501f65fa840f17f900165928005086600a41a4835b04a607dc2da86e700fa043c2408b6e821f016c2d584170bb2423203ec05b07a608c401480870fa601f464f8051009e30945cf81a3036e1c9439486e50e0e043c04c407d882201f23e9c5ab082e17647a846e7805211f41188cb50dce1ccc3a4829504b21f4c0278b9709022d9c7e08c3f02ba058c2f98eb5178a21be1828c7e8fa714dc2928473192a115450946e78b5614dc0b9852d0a4a14cc0ba8ea71d7a06dc7fc8ec9192a115420e83e48d6332c4327c48b01f1186620f848b196916d603d80fe83ef08c4002843300520d241ad82530a6e05bc292835703ee06cc0d185b720ea1c94355861908e216d41e9805b2176104420a8c9b19aa013c1768b9b05a225244fa8093021e1b922dac07b01f2122c2da461983ee16dc83a872d0e020014219802908fa186485d909700b612045b3461986921aac118835b04a616d420886191956013c5d586b502c6323230cc6b5069206cc1ab82e710de1abc64945b58d5e331a0fbc23108660d241ad825302e605d40fb85b51d9201340e082030d56149429b847302de14cc270861913ea25345088663023e2eaa30cc45518f632ac5c982cf13f516d603d820f0d6230ca131c3e50ee201fa0fbc1f7000a10cc0f685b504c61bfc240848b0f1236f46108453082a127a2dac1f708662d5c04382310052098c37e87050136115430c41f783da07dc60e407d88aa3aa2002c07d04b210cc00280290c9e1f4c572804500862cd443c8b290b6a1b9a444cebd0e911f4e11882950e921f1475e8faf036e1f4c028804515ed1f4e5808043183d193e0418b12800b0d6c1a8807d050e09642198029000a21e432785b70dcf3c14003c7290e960a52002c35b06a201f4143828b086601340ba81731d9209640148171000a001c37387d304620a543a487c51f5e2e4c0ae816310fb2f0463d886b860a3daa3e9cb3508221f4a373c17502e63b2403f86fd0df61bfc7538f090e960a541188b35163e40645a3914f0d562cfa003c2591686329c11881ed19be107478f400582ea05cc764800500ae016c0ba81731d9205c4373800702aa054c4358305172e058c63f486b80ae13e4003c60f16462f041188455000d1b9e5d3816303d23222002c05b000a1f4c3738ca7197a106c408c47f19a11f4e59a8b39083611fc59e46e784620a543a487c50e0a3ebc04d8c9508fe2e8a327c879165230ac14a87490f8a3ebc30ccc1f009e2e2c2e0c17302e2058c0ae8c1d176a0c140a9407d8dce01f45ee4263805214dc29685250a66098c03f805b00ae3fe42158bb484c7058c0b08b8b176a013c2158c1f0822308203ec7d315e617041a4835b04a61b9c602860f10f216dc0db87290f8e1894229874b0f921cb414a826300fa18645d1407d834621e4219802906920d6c129853702de14b4027864f173612344a8809300fa102c2129099199501f6444816f12a2283c087807d0ddd193e1a4835b04a618660b8899f0956286c2f6c54f067117063e9834906b6094c21986e7180a21e4292852d0a6e14cc30c802916522b942db8f050e4a39ac2e08b2b0bd301647bd45c18c1e2ca42db80291e0a3af43de872503460044009834906ae204459f85ed03ee3ad4598886b166a0f442f487b10c9e169c2e08b4705ce21be16689fa8bd317742ef8b4b0bd22ce2435cb311652068c008801306920d5c02785c3163e0b942d382cb0c9e21bc4f387b10bba18ec5a5868d13f920462ea8601083a105c59a8b39009e424c58f815d16451f4e04184328f93099414a4703821e1bba373cc050a4a14dc0ba81731d9211cc219834906b6094c026804302ea05cc764802903821b9c118870316022e4c3e48c3b04c2178402c82950e8e07523e4c17502e63b240f4816318f51dd61a883570816105c20f8c9519363ab43fe85f91d7613dc1874703846205bc22a85b51f5e27ac4a689f50f9209843ba83e507d2047c5c68aed03da10745cf46e78c1e010c57286e7229a2caa373c2610bc201643e981d488670d241ad825302e60d440ba86e7086606ac0d98ec90e06009c43e8811046221ac5a18b2b050e0984452481187b6149429b847306b605bc1a88b4119d6328c65c8b0f050e312c130889d012e2042587c5df006e07ac0f68b0f19b61044613c05b16e701fc7db8fec90fb0d241ad825310f910ce1a4835b04a610cc43c887c95fb0f6c24b487d82e605d4445915a90f321e48a88b4090f308b41188c268eff1dfc132825f189d1dfe29b852d0a4a14cc5ac82611d8510ce1a4835b04a614dc2928c6f08662cb2373c34906b6094c29b85250dce31bc5968703086733bc60c823302e605d443e845308aa319c62f83d9004e06b42c983f7086a) (ReplayFast.packedGroup 6 0x2224013859f0c5e0814574462f82ea05cc44480270b3e00143178b2502ea05cc444802707b6001404c86f10dce2f9429b835b069214b4115824d03d622643a38c951876176403388670dce30ec240906f16c522661ed8c47196a179c0338899090241bc5b7489987b614dc29688668e8f0f6c1ad835111e60a1c074877f1132103c61f8b67197a3f043a387c891e70f6c24088f7081e30fc5b385db20ed2226002835b069206ac2d08ae88dcf172402284350dcd01f603e8bee90cf03a424b46f18132219c378888903f2332a444c09910ce06b458286f1193616bc59e8be502e605d40f58dbd20ea3af43de8083004e0f6c6588877881e17647f646f18132219c0d68b0517ca05cc0ba8b2503f207ac37883db11111bc63788c9f184a32d42288037045a16f4782840d0eef3a7c1f246f18a6e14b4292853310ee23cc7f38ff30eee176437890a71ff123ce64a8c1f0bb2416c85348778826106464a46c382361b0a433c09917ca0d6c1a4835111e6093459a8877050e219c58f8b2490cf020c433487781f621dc5944b4d8a6e14b42928533167208b47fc4b3581f621dc5f28b2917c209846024b2989162fd2589cb6f04be311a584cc1504be2d5a582c17302ea0f6402280269113020c013487791120ff41a4835b11e609345fc809917ca00145828c3316122c4c43b8413081a327a43bc08302e605d443b8026962705cc0ba8045004e2c4c43bc08510ee2c7e1168bdc96270d241ab840b082643e461284d709b208b46718b9f05da0b444364b09800a18441a4835b11e609343274b0587fa14dc2968b2b16522c1459f8ae509192c162098b01a05a42c257bc5a10c6522262cf834906b623cc12680050b2214dc29283d9111123ce5fc817502e63b2429b852508da06ac04c8043004e2bdc592817502e606ac02180271d922fbc228840d010a23ca57bc3db17e92ba6126862e95cb16fc74a49e7849a163a4becead0d160c3a444c46d0c5d21a603f8f291ef521960b9816f009a0b74095409981321dd45fe4807805600c459a47758d5e30422efc5df1e311d2677f809a8d630c94174464f8b7e18b2214c02f00562ca2089c04d22650266002835b02e60d240ba8113013210a43278ec9049a2c3a327c47d0c9e107420b8b408c9f2c142078b008853001404c861102262f941ad8173069205d41f985c91d9209342148ae515ee2c241168035214e104c3948b050e0e122c574810f089618ca214c1130132107c20b86b087e70fcc20e841f19350fce58484191601026604c80fe826705745cd40998226102c5f2800506b60d24099824d0852107420b8099166a2ce423090c5163d02660de8c0508fe026460f864f16c5026623f834906ae17243e98461009e0fcc26b82ed01322e2c5a6864f845a429c44487c881330d6c1a8847f051605bc04c822d16ae09944af8097022a288204cc02b0c9e1c1475e90a716ae021c02a82650132219443489e702221ba2327c74902ba1f2414a8b4f21261dfa0dec5370a5a14942998ff9037a32f2214c13317ca2b945898af7037b17542d89057214d04ce0898be506b605cc1a881751d9204cc5728b131602103c582847f15d20a2c132817502e606ac1ed802702de257c0de89ef012e129c520413382ea05cc7648be506b60d4420e8417166a329c64a85d508fe0a2c5b1808700aa403c61d81e90ee9044e579864f176a25f401581130852454c099442982262bcc5f2864f176a25f40ba81731d9206ac1ed8027009a0d6c1a8847f1d62201c37d87011cd61f042148c8916ee1edc62785f91d762f4a644cfbf147a09945b14bd3974e05745e9486f80aa015c75d8b4e900f00ac84b807f00ae25345a74133805605d40b98ec902e232f464a8fbf0b5e1ef43e08ea70e020f9c03f84c300b2015c5768c3f178a2e5c0a9816310dd044e579864f176a25f4015817502e63b2400285cb035605bc3088c8916820f442d7848108fa2d9c0438055212e1bf4753870507ce0f94261844b0c5e08ac0de81bb0132009c0998b970226047c40386e899132bcc3278bb5191225f60ba81731d922cd44be8c8d168525f60ba81731d922cd401885af0baa3efc4be87bb16723c247cc4c8d806211f48a98b38961f17245874bb58c9e2f945798005176a00ac6468cab06920d6c126816f085225fc5078097094e2b02646c5d900b631bc03f87010f8218047f685a90b5a307c6178c7b8862118426b83f2976b2ca42d8802f12fa2ce42ec805b1e9525f623e8b430baa18047db8c8c8c9f2bcc4be8c7b19262ca42d8802f191a1c043e086010baa193c5a1497d95e6328c4be85370a4a05d40b98ca31d9211b400285cb1f722f945798bb5194532e64a68bc099472f945798c891956328c5ee4cab8bfa14dc29685250a663fe485a909900b2015402b8cbd187e2d9c5e2904b184f0c1410c4a6b992a31bc60f497d805617f429b81730a4a05d4764846d087e25f48a98c9492fb00ac4be8cb10bb2309a4bec1ab02e605bc0ba84511fe623cc4be85d9004e07040268a6b022a2e5a5dacca307b605cc0ba81ab1d92009c0268cab194e2e4c76b87bd1d4e05744a68bb499570f6c65c87bd1d4e32ac7f3815d129a2f2265ccfbf20723342655c17302ea06ac7648027009a2e6c7f38b92976b05cc0ba8bb517923b247f38bc0994742d484c805500ae)) (q (ReplayFast.packedGroup 6 0x3efc0de41df80aa21bc5b541bd8a6e14b4292853310223b0a000c5e3017a00040de804b008e01240ef86070916194c2d786050b83002c3de87c11d4e3af438083e700fe015c230894d1701118623085c08ca705c460f8b930b62329c2ea86010f7a3af477d815d10f9181e24c807b01f9118608d81b883bf06f400580010bc6077c03f805900ae25345db41df817a06f402480470096004400085e30e021f040ef846100b22dca230c7010f821bf475383db180230ec4328b8d0c2217c480c8fed18a6175c2e38c570ca6169a0efcc1f208e30520dec0010bc60f6c05e8c0102e605d45e981bd089611a4303869b00fe1bf437d8ea71cd611847808c1f187606ac3db802700e6077a34dc17302ea014c02c802703563052303c5e307b62f4c03d81b3042506f62f183db17a602f403d8c0102de05d4060c0b90496084a000c5e307b602f403d8c0102de05d40008029006200bc01681bd17a6186423480b90456092c60a86f10182181c24581de8c33307c5c985cb0496073416e82168bc702f460085e3005200c4017802d0c3211a45f7461982de05d405c824b183e2e2c2e484d907f5178e30c85e322a630040b781751962119407280b916ce08ac1258055184201fc39387a08c33178c30c86fd18951866600853702de14b4292853302ea3a9c75e861917de3c0422580b90456092c3d091531ff11866600853702de14b4292853302ea172423483fb0172135c115824b0f423fe4617805b0bb216b403f8fb720f1178e0248047009605c42f186fd00fe016c02c8057172e30fc5e2816310d631fa2f1ca6b1d4e454c5cb8163203231fc3568cc088c3112c232846918ce3c0462f41bd82de05d40de4429849636f21ffc46508d2326a060c16f02ea329c0608c2a83bf05bc0ba8b6301822d5a0dec029006200bc62f8c19018311a412580b8817b300400280bd018201c40ef81bd07fe2cac61f9085189d0ffe00280c100e2077c60080bd037a0ffc037846100562cb459c8b2308522d0c60e81610b5a2cc434d8b4688c3176c002805300fe1bec7358fef08c2098478c8c6288c3176c78c8cbc87ff00140298c6b167e311c66f802b10d106f6002800b037a0ffc4f58cb487ff105c23041df8182120400280c100e202f42f181df196a2cfc623802b1f1d077e05e80c10bc63004308800500a6077c2ec8f1907fe201c015877b0b922cf43c49045093d077e05e800500a6077a2f1c6191996105c6584429967e2c8c5958b4b082e1eaa0efccb5167232c4015841f2145030605e800500a630040ef85cb0bc632d46318b671672021c23090970df61c240608265085232f2230c41f1962102c20e84611929178e00280530bc6105c2ec90830bb2105c58e8f371775279e2d783e48bc730046358b6f167e001400589eb1756337c0ef85cb017a10a630885370a5a18ac253848e83bf02f40028053180210a40de807f0dfa3af40ef8cb518c62d343d08c2083bf10a460080bd037a454c002807b0426077c03a80530852300405e81bd00fe1bec78486fd1d7a00646358c25167e2dbc5e690bf21762eac2f18c9f0b76337c672902119c506f679680050016279c0de841713d727ac20a8cca837b32d459c841f083a32c464a8b0f037927ae20b84110fa6327a05ec00500f601e405e8212884310844f5413398d6107462f40bd800a01cc03c807700a601ec6008217017a11f43d6813318e2317c61a8b5d18d62cb420e907a826704cc5898b7716de2d648098b6296272eec37d87011cd61f0443287b7210e337a432cc47189e3efc61d47ad88421182099cc0108161184589841d178221940ae8b92817b01ec0028079042e01dc00587ad017a102c03d8c011626107c1f98bc921f213640994b13979a21940ae8b9e817b01cc03b807900a62d3c59f8bcd16de311c58980bc969f01cc29b852d0926006460086110b96006c2f885a700e601dc03c805317c22d645a78b1d0bb600ac03f86fb0e0239ac3e08f670c022df42d6865316f52f8603c8bbb0df639ac7e08be09777425c59247ad800a01cc03c80770032300461a8b5d18d62cb45dd8c670bb600ac20f907d212e31c437e86fb0e0218442f88ea71cd61f047f38f6718be31dc3d6901b18e51e663cc86c088c3118475f4cab864a055a44cc04f113109d613a8496994703840738004992704b4176474782e605d43a34c8d82e605d42cf85a1004d322629b852d1e060012619c5950c5902f60159097010e02f437d4c0588220ffa5e9c17302ea06b403c8026976b16f401e8f231e091b9602c807e8bc301b40228b05084e164c1fb414184de17847b740bd834a1c2473581d503a202f42c381410dc92dce20f85db213d2cd62aa81948c33105430c4b2987e62dcc64d4b1f86ee1b02574ce63076d279e635841718c523ce20f85b1211d1d9e3a08766913305cc0b78f809113001c8534867882a4212378c2611f5a3dea317c5ad1e9902662268758800b0264042800501321bc45f2817302ea18bc0d5804303d6081401383db0dce0d6c1a880e916a60a1403e8be104be28f2317c00501321bc43738bef17ca0264378862f164a112c01b8bdd045a42fc3948707021e219a3bbc03d0b7a1ddc85f486781d22d4a317c00506920d6c04c862f0086279a317c17302ea18bc3a3c5910b26009a317c00501320d6c0b9834902ea) (ReplayFast.packedGroup 6 0x1af40f14c898aba1ff263fc66b03860baa3b3c767225d07060e082e498f70ee43b18e650d7d31de757869f1dbd31ce5c9880498e3100c2484c6b961e319e72f819298c72c3c860819298bf1d8c1dc4c5783622f22629d1251d6e2cd2627ce910d05312e73287130d061b04048861b20cd2f363258bcc84471af4111836083930dfc0e4866b05cd1a3e05b868e985730ac0be4c478cb62d1a06ec0dd1eb1310e0dd87278c36196c3934c3b82e60adc73a40db86ee30ec0be40d581b6035261fc1251f9d30ee7488fe28e2f1d0438b4c358a8639ea617c121024a009a615ce8107712eae2a08baa984b13147f849a987160e344d44c21a28e067260fc159033907960f28071205130661aa834705cd035606a802695fb0f7457e4c15833a39f40ac4a979cca1b024dfca97027a26fa442c13f1b090ae615c86589103220444285a6980b0c7454e4be1925624bc2d34bd38cb61afa5e6c3ad01be3aca5e4c2b7004d1a3e2a2818a8d1b1a3c3464b7d96fa0bb25e2c3611d0e088c2d34bc195d23bca5ddce6307652ede00e815897570fac2354ba7838e094216ac2d506c12e7e2b383af0db11a3634685a68d63150c3584b9b894611ba5cbc6871dbd2e4e37c83b6971b02ec7334b2d87022cb25c5c2b503b20c325c0c31d1bdd078e2d3868103c60c325bec35504a92dee15a8b468d1319743d946818d021a242d344d5856a13525bbc381030d2dce2ae849296df011c85c43ff88260ffa0a0c05f02812dae2ed84f496cf0dac8a44b6388263ffa5aec5bd20c92d662098fba96af176483c4b4f88323c6a052c40f1fa1003600680a4825319b40944865888621925a6c54b1cf116ee2d68878886716ec2194b4b80b63012361c3710d851d3e1b7874e968f0dfc8764b43806a3fd25a0c05f1f110ace0d482b2967f0dcc8a54b0f8aaa2c3a465c395119521be2ab886e8e1314f4384494d80ee2532065c2a301952cf601d9018967301ac7aa4b3187064322596c54321b12cae0279014965301dc8494b2387423e123b6c16f0ed921ae2b2886a8ca7172c32944df8b9a137a21dc43b20211ff603c87fc963b01447ad44dd89ba452a358c187031202240914129856a04a43584b138aaa1fb43fc8e610ff61be40ca912504ca3b3a587c39b0d8d2c261bb87131cca05f48758fe295e7045c535c37702f927ae0ec8f5691971544868487d8ab20ea436a486f88861294249486b8756037c0d048698a9a15b2432d00108d9211e09d8e5490231a1c18748078a9615b23e8c14f200d0f361e681928f6f154c09e81928f6b034407b47ab8aca1dfe0688e668ef715b477086c68ef30e946cc47758ace0ebc36a47479dd615ba393c37f0e4d1cee1bf833103761c9e86e90ec8e13110c252847089a3013c26890f88dfb15140c4468386ee05fa33ec6830cf91a6e1d78ffa8ca7012412581cc8c33110c29c845f0925181e02c8fee8bc73a9c75e877889bf013c26f45c19ffa157421785c31e1e40442a084b5092914de01e85bd07cd14ce2a084431e8911860358eca88670b440dc44298b9231ea1ffc0671ffd084e2d88f5e837b07ec1744169894618c2060c2f503ad01a60348ca2800b16f4060400182d20004036842d07b6084c5e9817502e6009c0028c0108ce03bc219840909f20c4c1ab8351062a06f464687470a6e14b4070849317fa2b94136c0b10c5506f65f78bf902e2106442388cb02762ec2000c00115e609b40de43f381a6123a136c0ef01020012109c00b007e00120dec1bd191102f603380bc818300f406041df80ce1f420dec5370a5a0384247416980022bca099c03d0b7a3c12000c775000103061f28e9f1e0902f62f3873a80a716f483940298d6a083a000c07b180202f4000840b08ce04cc0148417083e10741f983ff192a014c00580471726057465c405387b630040b7817517a602e461d80e50456092c2ed8b63183e1ed40178e6d0f4100a600080bd1802102c233807b02de05d464f8411083632d466583db08ca00a45e980c08053104465a800b008e2e7c0ae894d179900065fe80bd00f630040b781750bc60f6c0008053005200c4017802d17a60ffc30c80b903be10a2029c0010bc602f40de80530a660f6c1fe8bd300962d0464d4053817a178c0de83db00a62f4c02580470092194a029c0bd0bc600040de8053180205cc0ba81691d92077c6de8cd118ce310c2d885c082d330ec230805902d201fa0efc5c9211505a662f877f0c0d014e60083ff012205a40b781750016014c03c80730172084c1258421183e01fc61d826d16c506f600085e3017a30040b7817507c2077c0de800b00a601cc109846508fa02e4115824b00fe2ed460c8b090c0d084e6338213188506f60ef80010bc606f4299c47d18860164299847d0916084e5b590ad0f6d06f60ef85af07c200042f183db017a01ec0de8c3518ce016434d804904251a6e600846502e605bc0ba8027017206ac1158bb5183106f6230877f037a015403f86078df61c0473587c11fde21920decb59037a170602c87e288c301ec05d81bd01ca175462180591651077e05e85e307b62f4c02480470b5e00042e081df17363efc23e8ba683bf178c05e85af0002077c37e8ea71d7a11841f3453388fa319a230c07907b62f4c02485af08c1077e1ed8bd3008e01242d785c10bf201fc02a81df0916)))) (q (q (q (ReplayFast.packedGroup 6 0x45a609d839305b12df61bf81bb16f9459e5358f21032545963a78f210f6d1f9e15887e6a2231e5c3319110832f0e6c0cb512fa25e12427b7c3990ef533563ef867a897f0c9466a400d82de0032094c381025110ce01c843281b303647b742bf857e12fa1adc35b0002186c1a482528e63019c398504980de41222c0c5d50b0113761b984dca2c7126c2b84b1387162c4a771c54d1dc615b28b0c4f9226d457e1c7838b071228c28aec3750d7d456e1b9817ea2b30dac31a515786c61b023ccc7990ad9454e76789ac952f0dac54b51518a9a153c2a589e0a29f135c174514d871a1eda8a5c0751ea93976584868306aa39728a4c52b0a6a124a89bc07708111c7638e856ea26717e42d3512f96e61022891c54d1ddd445e2c684088ad715ac4014d3f88aa34fa884c107025943460d590d0a1db0f6c875c52b0a6a1232873c12d05d543766178186a1b30da40bf50d1835e093a77fc36b1dfd432602d80a483170e046178c570315431630d80008e372cfc38d87f91de1430685883f48b87170c1fc50bb871e31ea85cc54d071e42d61b58eec8ef715343bd50b1870204940258182a15b0e0462b82e905ce06ac61750a386d6333a850c13705b13f1e1cb82d895ef06ac7e340ab8156009a11ec59315ed07de2c681f68323153c11e8190a13f0e341dc4bc586fe2f1284ec3430db12e8e5d18c008e3b1c740c942d98a9e08f40c942d585b20b52819c6b9056a40ca84bc063018133ae037807119d52f261c0816f1d0e2f241b0509384ca097c6e64c7b86d631ea37ec0af0df9423e7328ef0a117153c0ca50878a9e0e345dbc56f0e3a0652426c3970bd920ce4268ef11065062e0c580270a3e042a19cc54f071a0ce200ac015176d314e3fd8e61043e0a7c1d28c52a10b150c5984e8d872e05b47465083888602c42538ed4a0fb2cfc7408f4ca0f70e9c3d5507981a23b6281cc3430da93a7e1bb87131cca1a0c360809120711dfe2b283a10efd3a3673087510eae063c133830098ff076488549dd9d1a1b024dfc9dd137d014e74f80528ef30cac0ec8fdf0ef130161988c7e8eeb0ebc3ba828d02b109fe13f8c0514c91dae3b588caa0e739cc3f74cb98aca32e21e3c32d078d30862b08c208d1f0e0c3474ff586f60e7c14e8ff49ff30e947fc506f86d61b0212dc25b06013c362fa8f0ca0cf046c89d5037843a0db4376501386fa40da65ec2b1063632f2635c3a503b20e6c2aa89eb18d60c3274ace950c22404a7cccf991435419618f8d68a0b70cac1864ff39fe605f2346c3a90ac61a3432186d8a0af1a1c36c430386360c0a825c6dd21bd41161bd82a721c140e630d82508d1b158c2d3868d0c8e1b627d1c39b1f453f7615e830c9eff14747ee429b853607641d28e928cb30e3c7bf44bf897e1962814ce610ff6314a169c66302360b4a810c39d22113fc67f88e910f2d406618f8ddd0e9d4056389874ea02716343264f3f86f63cfa3f3c13f0fcd3fee7fd8760953f0e241c78a9e992b0ea464a43c5873a0c9c1e250118bd6169a807c345061d401e3068216a0031b7436a4fff87521a1c36e91369e8b3d1438a427f953a0c6455c408d84fe02323f3c3950cee1f9c4654f3b83c20a12333c6671e753fee7308b349ff339843fd8c6306aa314a7fac21f1d1e1ffc38f8c529fe70b447f14ff186de047c0be4fef8ec63f461c483b69d1f0ddc3898e651d1d314e1cd8c529d1f1a0c74786c09f9f1c4c0be40498092011c1724fbb880a17ea11bc367046d06f60de82ec8c27184c24b4fb9801604b27d7c2e9009a0b9a7d6c5550736064a59ac39b16693e8e1db8e6319693e663118ad299b7124c66d84a31f693e2632d90e693bb04fc09d89dc9f0318dc05d8288839704940e582ea9eff31cc3644f6f844a448a7acc5cb0c59192615a866b0cd2078a113c6bd044d191632286490b4d086e3fd821b0c6e449210dc39302da39843fd8b351eb202ec3ab821b05153dae0a58145004d3d6e03a82849eb30e542aa8b0f05fa064a046c08d21391d9e3b38f4c987f15141c08c3e9ea312f429c41c1870204940e04f4d86ce0ee27a5c7211e8b1c3c0b34f3791fe240c0134c638aaa0e6c73087fb18c53cb61d491169e570b942e782e89e470e9c1864f1f87020494175804903053c6e03b81588e2f1c5c11d4f038b963a5277fc38f07713b8636e8774834315840d04ec38dc6378275bce731fc53aa62a0846a9ceb04dc0b34e5f8ace39ea6eece81076d0f362598553079937161b481c7822e05f201fc37f038e00fa6dec013004a04b26ccc5f30c9931ae338813718d5028e051808e9a97196c173467f897619fc33482b8851f192c1474c678736155463391249a57374417b8dee99df103c6954ccb8736332a625c377189533ae15a830a99cb06740378e6681670dfc09280b30305338e6e28d4b04de377266fc0dd0331336e22184968287154c1cd88cb0286319a16bc2d706c1335615a868706190ade15b806b02b100fe01f824c9997087c1428e93017618dc6658b3499a30e8472d4ccb9cbe44923bac6870ee9331e1d58e74998304dc73c4cbd82760c0a65cc137033932d62aa8ef29963114c3604ca78a8a3f6a646c2b5039239dc35d8c8c99470e2418e83b683cb159c1d781e4856f0adc08282e4993f0d541764c9b86d61afa64ac6910db1323615a8e77074a) (ReplayFast.packedGroup 6 0x16b45818b1709ae42420e8c2431eb1030608581ff06b20d4c18580430d761ae40e880c105ea2c62060c6bb0d72030462c82f58bea1002060c0c10bea0bd2060c05907b61af435d86b90356465c2d385a90f461f9420080c117b11f9635d86b90fc91e8e35d86b90f461f962008ce68f471aec35c841d195e100627b869283a3042c0ff835906a60c2c02181d1232e10048c687a3082e107464b47a380861e8c58344019a0210043f28b0d15f6407458147e582c2100635d86b9179e2f645e38bc323221a4c27184011efa21da0e8c04303a22bec298c1611771074602181d10bde2c6417ac16117b107460218d01021607fc1ac8353061617ec0e882f515e22f3c5e384171fb214c23d1c40b00862c34578840f02be2c0c57785e589b242420e8cb610ba63f1473587bb03fe010c0e8853195e22f3c5ea84171dad07460e8840b0fc90746546869f19d2105c58d410b8086085c30481ab06b20d4c1858043042e171435186bd0d7614ac29891970b4e0f6c28086ab0d5e183408581d10f46332447a8411178631f465684e50bc923d657f8af105ee139446b47a3963233142088cae83a32bec62084111879042e295853107b614041ac835306161ae446688f511f219dc6488c5905ea2f62021c1eb03fa08040e88a2916b6010c20583130216465c84884d90f4632045b88bc68f470c4c0858f7508262d442f791910d3e17fc3dd8e6b0f46317461c8c8b16ea3dea3d1cc5b00ce1e8c5de8f7b17a9042e8c8810b081e2f0c61e8c7d1f3e39ac3dd869905f3462c2ff410ba322295a021cb5b14520744205820103d6042c8c8804305f2295e6408c41178e325c5af8f9e8f3f15ec39bc3c30dc5197e261851685f3103c5f840438a5614c4280804306960d642e8909107ee3dd426184d905d2073434782f919222f640af8bae85f30d2c1ac82e906a60c2c17c8c39177e32045c882ff09ca295c08a896c85f3464432f8bb918822e3c62a82f909ca0b3c52b465f85ee197c5eb8b83178e16b416786510fb63e3232fcf9f0e6e1e7c32f84e516e3057c5cc465f85ee057c52b867b0cbe2eb2085cb5b1452074410081eb02162dc20a0c08702812cae2e88b2a96e32fec5f58c0d17662f8c20c85d71f3e2fc47358f750f763f2c6044b5f9cd616bc7f4410b80da11f41ed835906a608045ad81d1081607f4102804306ba14d41a58531035603a407783c3011e009c0858b5f069607f41a98201078607ac10286bd0d761ae40d58fbb0956169c37185cf0d6d2d7e35c84ab0a2e1b8c26d86b696b70744205820103d60d4c1ac806b16b63ed418684f91ee63fac0ab8b7122912d6e0fe81eb04020744514840b16be2dfc84884fb09b22d6a5bfcbf1081e2fda5afc35306b22d7c186846102ae2d6c5b88b7f0826106464b4b7f9966103c64e4b718a560d4c0748e6696b74644205804306ba0d2c1ac85d121220fdc7ba84c305d2073405882530c361b9c5b8841319b22d448c78b5b188a2e7466b82f70ca23f1416787da96e30d2c1ac82e906a60c346408c41198a2e6466182f7059e29625b0c69f19912d7e34f8c1296a316ac2d6918b19ae1b9c6784a29840a2ffa0e8c20103fa07ac102835306b246647358a29190a312463681d1179e2d4465b8313085a339c186919522c12d465148205233207ac8158c4883a3018c3d182f51ef632dc0e88b7119c128a68cc8f091cd608040fe81eb16be28a46268fc10bb62d845df8b5116fe2f6417b8f8d03a62f1c130848b17a92dfe1898f35178d2d862ed90711ece32441898f35190128a60f586050f7a3a9c51485d30bb630dc8c84a2983d607f4100919916be39ac35d86b9145231347e08fc505e22d845bf8c518bea13fc3494b7f9e1239ac7bd8fc505e21aec35c8b7f0d2617bc79a8cbe96ff138c2008bf696c346647358f7b04022dfc5b08c8b091640ac6404b7fa33239ac7bd8f091e722dfc67c848b1e6a3312626c1eb17c530de1ac835303d60804189830d07b61af435d81ab232e169c61e85cf18aa2cf45c784f908c128a6514831303d630da514c1eb145230de5fb806717c52dd6640806718712d6e6228067196528a60f5820114522f8c5f582f7181928a61ed835906a607ac100830d03fa46645af8e6b0d7a0d7435d81ab186e0a145148b5b1f8209845bc85f1232e169c5b285cb08fa3a6c5ba844f16d92d6e1ed86bd0d7606ac5ad826518a217c48cb85a7187a172c23e8e9b189a113c6224a29810a28a261bc1eb04020d641a9830d1ee52d7e735835306b230dc62e8f9f177a466c1868c7905ee3ce47c6805f18ca2d7c7b9c4f91ee5466e78483131e6a31928ccc7bb040a18145ff51978d7a1aec0d583d90ba2169a5b8c25f09162dc28cacc4905ee0d741a985f1050e3384130842d1451464e27a901b19e146462ec85db1881463e64386e71905463665b8ca108222c328c5c5af0b5a32b28c4c5e7168239b40995187845e3c128c2c37d03050ece1c6836505620ecc7468760a30721a48c0ceeb1fa145fe08b8f45038d45f61c6854f1ddd45ee3b491798ebe15b28bbc11714d645d67528806a0030e8c80051738ab60e840ce4ec788863b1a8b8cb41021e1c1c39a402b805601fa8b7c02f00fd3cc62f38f30a2db0ebc0ce4719871e154438c8efe8ad715ac886516b942a188c5674fb9802e3ee2610c3a11841)) (q (ReplayFast.packedGroup 6 0x7a40eb81bd0ba6465c02181ab03be126435e86bb0bae0be42e585a707b610fc47b42f9990e389c0b082f517a1077e17c8c7d1942325c2eb8caf02c22f0c27f81de85f315fc018844f0f0e0f920ebc04303ae2bd217ac4fb03bd075e0eb82df818207b45ff424380621f04380807e83bf1aec35c85f706121a4a060cbe3018206f60218af4818306f40ef80c1082e01647bc42038b5e10747c840c183be39ac3dd87390e0206f42ed80c10d5a090c2ff80590b5616b41018cc319e2107c015842308ce2d22121c0c10d5a077c73587bb037a176c17c41ff849618ca0efc059037a03040fd81ff083e107420b8331048631840ef8c6884873f047bd824303be325c23e8ca883bf077c58e424399a632cc2458b6c83bf01441ae834b03bd080e2d585ad19e2335c3d68cc283ff06f406081ff04060bd43f042038062080a0ffc1bd03fe090c16f82f580b203040fd81bd03fe2f9c3dd8f7b1f8232a45b2848b2056325a16fc1bd03fe090c3e0870100621b92121d18b0e79080e2d786bb05be173c33784c307ce3a5c39e41ff818207ec5f38059037a176c06082031ef607fc12182df05ba33dc5d485ad005a0b3e3008fb70dc9090e02c8f7b1f822de42e883d90bb63f1435e853506be14ac29181ab059e33e47868cbf203e00ac5a2865319da2dac3dd8f091e6204fc5ea806f04850b3e02c8f7b1f822de48cb86711ece17ec5ea807304862d1480f802a84870164329808919da3b245b581050f822ea4380802d00fd07fe0de8605037a01647ec91970bde17c47e08b69198a3d9c5e3901f00de0164015807f167600b404490bd1731077e85787d304a506f6060820317fd03060de80c117fd07460b18ba0837b18240d585c5037a077c5f586bd0d760d4c1ac91970b4e074462086a3061a331417b88dc83a30744208860d11ed07460e886a3195d07460e88c3c83bf03045f5804303562c342e286090d7a1aec2d381df0d462c620efcafb03a30d4c1ac867105ee0c3446e41bd8d7a1aec1ed901081832fac06080430bfa085c0de81d115f62c0c8368b0703be017c57585db008607fc23f8b0a83ff010c2da80e315cd077e021906d160e176c35d86b903be1eec7358f391f8a2c641788c5083bf16bc2ed85fe83a307440ebc4170c0a105c02d8fd883a306f402185fd042e2fac06081ab03fe30f402c85db03ae3e5473587bb1e3a074465241d7992e1aec35c8caf03be13fc2fa8fb50b521a4c20582f103ad07fe20e902501822fac0ff8243083a0bd416783ff18aa2cf45c743ff883a16bc35d86b900b2075c178816318a22e6217ac5af083a3e4426180c117d607fc121810505ea01640eb82f117ee13e478d42f5820a013435e853506be14ac29181ab188231641ed8f0d038604c2121c41d0b5e0d4c1ac86710bae0c3430187bd0f763a9c7358f951882315403b8b3d171e13e476541ff883a16bc35d85cf03fe175c30187bd0f763a9c7358f911f2a130c17a41ff8b9e10742d786bd0a6a1aec1af852b0a4606ac0ff83db0b4e3c342e986030f7a3a9c7c882cf09860b8c33741ff8d3233120efc6bd0a6a0d7c2958523195e325c1ed8f0c837b07fc0de841700b617445f586bb03be090c62a84d705eb19bc1718163171d090e8cb85d31e92406a0efc1bd03fe465c5f580c1048617bc34c91970ba6077c20b862f02c62eb20efc417232e174c2e88051020a13641fd909108620bd46698cd703be16b45b6806f0e610bd620b902b0f76406c67b886716d62d242348cf0848707fc0de8417232e174c5f5824305ea18bc67d42f58ba21aec26b866f05c60b3e0b18bae8487105c7d241bd83fe010c2fe821717d6030457d8067037a135c848840b0d321fac58c41bd80ce465c021834b06b22c5c2d682432122130c26c8aef037a0b3c58e82a705ea2c6479c86510fb50bd614886b90ce213ec5338a810e3229ea121c067081610c43ea8b0b16320ffc2f78b1483ff465c2e985d107b2010c2fe821717d61af429a835f0a560d4c29186b906b206ac0ff8afb160e069478685f1061a2c6458a82f703a22a8446d8b110b56183c78e87bd0f6619cc2028a9883ff010c2fe821705ea07fc0e88cba83ff0bd45f580430bfa085c1a583591656108c84884d7037a2c7412181fe85eb010c2fe82170ba201441ec86bd0a6a0d7c1a5852b0a461ae41ac81ab0c360bd47868b2b084642441fb84d7037a2c7415382410e12100637186b685eb16ac5f591970ba6310417a8b6119890bd63e18f9483ff058c5d2410b8d7a1ae432682590179030602186bb06a61ae41ac830b021607fc0608aff187232145df85db0802324429887e518fa3fb447a82f5190123d62ed80590f7639ac78490171f191f960218aff03fe321429880590d7a14d41af852b0a4606ac1ec85d11e1a32047ec804315fe07fc64285310f461a6464747a38bb6406a298c41d082e31f464085f5232d100602180c115fe30e45df810b03fe32141a583591ece39ac3dd84010a62102c20e841718fa32045958b1d229e4242298c5bb191e044c0ae8b908803042c0ff80c1190a30e45df8f671cd61eec2ed82431e3a321a060c10b03fe0304200853102c22f3a298c10b0182100429885d708023e5473587bb1e3a300c0e8c6bd03a110060ff8043161a2bec5788f671cd61eec03185db00861fac2ff840b0b5e) (ReplayFast.packedGroup 6 0x1de21dec31d06d646042b84309827a358a087c0371059042e1d58e6680c300dc030810f06120ef428a8061103a14fc08583db17ee173a085c06107ca167c2cc83db07ba0f7c2ab853921d6123c326828102162f8a1dec061021e0f741ef8c130a2a207429f81a285f314f48a141a38aae14e2087c16f0a2a2072030c3db00c100de1ed82f9006e018603081a3021e2fd420685ee83470f6c5fb840f0bee2ffa087c5cf09fe17ba030c3d917e237fc5f785ce806f0f6401b83db1be20be42fa85f71bea0ef42b887a70e2629ac20b8d0d1be6043c01983d907b637c41e780f301d237546a68061010e16e438181a5034611521dec10f006e0f641ed8df105f217d42fb8df5082e34346f983cf101203cc0748dd51a9a018404385b9077a35ac0198702877b0be41ec803707b637c42fa85f71bea105c68683ff1be603cc45d810f012205dc6de84db077916e639c872d1f82429c22acdc703d636e21ffc03707b205dc16183ff022a35aa1ffc025002604aa087c03707b20f6c6f882f90bea17dc6fa84171a1a37cc0778d3a806f0be42fa85f70bf610442078e0d1a2603bc17c85f50bee17ec2078d410822344c706859f0b2203cc6ec8037045608c43168e18806f0be42fd840f0bea17dc2088d131c1a03a46a88d4108aa00dc012801b0026008408787070ee60ffc3d38571094e3cda1ffce6507fe3f8c2dc83e888ab167c2c8844b08aa18ac70c45fb85f20f6c2fa8e010bee380c705841d1a1e0f6c34f86b30d5238246f28e070ca2175c2d7817707b617ec6dd81fd03d6375c6e483db01de03a469e90771a9d17ee1ed8025002600f416686410e561f647d88665206a35b22fbc3db0bee1abc70545f78bee10443578d190d461aac35a8e331c6237bc10281f91b863744695803d1f1a39b432045f787b21abc6ff45f585f213fc35785ab87b60f642d58df1082637d22d5c40d0832380a27fc3db07b237fc2068e0a89c3107467743bd8b3e16642c880250036004c2d1802109c23cdc27f87f7077a29ac59f810d11020dfc0dd8c9f1cfd13fe2cf85990b22168c58f8ef10c3616dc44044e187ba0f641ef854109c211cc086861b09eb13d453542f98b5613fc2fa82f902ee17dc2fd8dbd1add17ee08b89168bef12a447b45f585f217be1848bf917f6173c70b45ab91ee143c27f85aa8b6f0aa40dd825089ff0be42b884ff0b6e23dc1ec87a70e2639943418b1f0122186c5cd44ff89fe17bc3d387131cca1a0c22a8b1e8bdf0be42b845b785f215c427f88f70f4e0ffc2fa44ff91ee12a417c83d91be50be647b837705f213fc28685150a26248448b84b30b6d173e2bc85751cf516de0e381170aff1c543c884c889ff13fc298857e89ff13fc2bfc7a70a1a15fa27fc49907b21c4c7328683163e024430d846f15e617d217cc8f709320f6427f85cf0b6e0be42f787a70e2639943418b1f0122186c23785f58a2623f22f7c57f0a0a24722dbc4990a1e16dc47e42f9922e240c2a082f88b9f23dc2cf85990b22168c1ff87a70a2a14345f0857f8afe15b22e2c38f076d16de29e82f88b57167c2cc85910b462f82229c4531bed15fe2a589268a630ddc3898e6519621a0a27fc451089e0b7a27ace91163d0ffe3898e6514d613147f143e78cb6043406d43e58d72156473d43098af630442bd85730aee304c73d42f987ba0f648a1846d0c36024416fcc4f163d014e01d85bd00a60fa2167cfe708323a62125c055083e01fa121c37d0d61080e228877683ff16dc8c341d786ee3a0c58f41d18bb60b3a0e2c2610c0d06f60308fc280b7016c7e140c18f763c242ec8b4a80f32fdc20b8af480870d741a98359008603040f681e703d201e420583e70bf21ff48cb81c503a22c3420d81bd1999074620587fd0bf20d741a98359083a10640de8b0a838b102c3fe85f906ba0d4c1ac8b031942107c64e81bd9d6245844be407987ce06ac0608309038a173c03c85f903ae07440de81e903da07fc10182df04962efc02b82431f7e11f4645424b82c22eca101cc8302c22f2a0ffcebb199a335c1ff8b9d0c0a3a5c59e41d797e2075c06081ab040507460de81d7018207a40d581d10b9e0c24640824b03fe325a125c1ab018207442e7830903ae0be465d81ed196e06f435e83e508961144319824b16750f962d78031204a0f9217cc0c103da075c0d581d10b9e0c2424c80430a6a148c30d82f908d610fc64b844f15810be60de80c103ae06ac0e885cf061207a464081ff82c22f1c0b18b9903bf135c39741d1837a03040f481ed0356077c0ff83e70bf20c248cb85a9038a074427a86010f7a3a9c17c8c7d02c22f0a27acca1179e00c4227805704c5074603c83ff03a2321463e8c8f184a2e420e8c4ff0f161f0427a81d089ff127c227816317290ffe1ed8105004e14ac1a984f91eaa035c73343e783ae2fda17cc031200907fe0eb80c1035607fc101c5d106122fda0ffc2f903be06f406081e903fe172c0e281c3190e329467891930f7a3a9c1018b3d02c2130c5d28f4717a107fe17c81df037a075c06086bd03560c246618c97203600c42da87bd16763a9c780844b03fe32ea184c6bd0d760f6c89942f983ae03040f686bd0d7606ac65b8cdd07b617e418441df837a075c06081e903da1af435d81ab0ba6465c0ef82f9196e33741ed83098b96169a17cc0c103da))) (q (q (ReplayFast.packedGroup 6 0x2ec1ee848d0ac615242d1892f0bda15b41cd87a71cca194a239c59f0b2218b4304862f0b9e148c1ee83d901ca11ca304c59f0b2218cc02183db07b2182465d8c29194a33d435786b30d5233746438cf1059a2d72317c52b00422bf22e7c02121d9168e01083db07ba44642ba857b0919093e1ae824e8a8f104c20f8d248a5b12cc08d91108a1f0e9c0ce446b90723bcc45543e5819e1f42184cbbb22990c1e398874e8217033c08540df93ba4492010c0df00420c1a17cc451089e350a13dc3dd07b2151a010c0210932037c351827b061220b213dc27b05f10c2606f83e512160c2447b85110d460f6448e8dbd022e2042184c85f0d46009400d850f0a1236f448e8155124e045c18443e581be156435c8025003605c41d7819d0b9e1dd213ec6db0af909ee2cf85910c3618ac29e872b00020f92010c52d04f6037c00983dd07b2008413e86a308d602e425790268b331824714452d84f6167c2c8862c88d7167c2c8862d0d721564235853d0aee1824707446b8b3e164431683dd07b239ec239860918010fce1ff816685830aac1bd90da84f709ec13ec92f00fa037a13dc0df095615641ee83db091e0f6413d827d1216167c2c883d90c560a0e6f98d3f1c1d09f607088fd058109ee0588eb881bf167c3ed827d0b220f6c1ee83d901be09ec76682818c5a11aa13dc5990b3e034c32640df8b32167c32687db01be217c49a827d07e60a0c140827b19950fce1ed83dd07b23b34058846c84fb16642cf864d0fb60f6c1ee827d0aae0fca160c51511ed093e021824e84fb24bc2cc859f0c9a1f6c06f863707b60f74069848f0a9209f4160839f054a3aac3f5870307363b8a160c7e5125d09f63ed83dd07b6167c2cc864d01a6123c2a4852d0a5624bc2c8862b01be18dc01285a30dc61a7c359839f054a18bc13e82c10ad918be152839f050a0d1c89042c18c5e0dec127836103761de416047e58ada1e943fd89351dc644943f247eb806e20323edc4ab09521f6c37185f711ed1f961c788448fb716642cf864d0c6e067c25384ab093224bc3ed837b0c5e15c23edd0d50d664482383c373046205fa381c037106118be3d287030f4d16ae021835d06960a7412740df87b60f742b280df091d151e2a287ea89e30df41e14307925e01f6012801b00fa159c1d783070dba23e21e3c0cf1db10c1e03e85670d720f6c1ef88ef060e1a14286850111ee053c46e8777021e1da4447875f22c6242a183c8ef00fa20742b386b9124e152c183856d06d6043c3d3888f0a86399448e86bf0d821e5c32d860911860c945bd430780fa0ebc2b380250036307a03ec02500360f1c383807d02a6225442f854f11de23744618817063a0d9473087611fa101f603e9138845345347318cce83230cac896407d8ad2009400d807d02aa1a1c1d483db07b21acc357830f06ae06443ed851683231ae42b18e7b0a86043a03ec3df07b61a1c2af85010e0e141c35786b30a1a0f1c27886b9026e0ea45cb807d094e064203ec56900260094098807d026e16440c885470452060c3f2830701de03c40e6820e80fb0f6c1ec8e7b030e01f431742298b3e0084292854706c21f9411444f187be0f6c2af8501026e1ae42b483dd069213c441f888f0706064424c85710f4a1e9c7308e6510663954477419187b60f7424785ab01760644424483f8c5e151c25385ab8b560f6c1ec8df31c02103c70647078d7215a4012801b00260f74383834306920e0441f8687064a1eb476981551dea141c28684f10d5e1aa409685470c5e0bac2d581eb094e23f241fc0250036054c44a88b507fe365a383c83f116a167c012801b00420ea434383250f5a3b4c15a81550a0e1aa417482e715da1c1c81948b587b6009400d83d902a622541ff85630d5e232445a8d891b0e103c6c648c987b60f741ec84a9087e123c0708d331b12361c6c68b591b1522d64669169109120fe198883e912b0f6c1ef88b4907f0f1c44a83a9107e23ba45ac55f0d0a140241fc01b004a054c45a8b81107d22d646e813b063a367a44ac28d003600940aa87ad07fe009400d81551b2d0ffe1ff88d7027a20fa40bcef312420e3446443c790be1b747578fff078e0e4c44a43c78a9e158c80086710dba0e8c14686b912421c843aa86f5078e22d409e8b4d1186459465e881711a605bc61a48b591ae32f445a49219de61edc46b491786d645f22fbc3d90bee37fa488cef70d3e2e7a481c4171a4d23f61ed83d91c0237cc2088d1091f31dd40ce48f58eea45b246dceeb076d20760b8881c91770ebc1464895872e2252447c16f0a8a39ea445c3a906521a1c80783c490ab0e5c8b2481d8d72397a408c3e31ad520263318d728fcb009400983830fc91fae057846c8fcb02b4842813103051f8609d8d628fb712a48aa47d5855a33423c3c3790f0d1f4e2a291268f5b0ad41d488108f173a040be4787856a0c84174477786d6328a3b9c2b506420e7418545f787b6382c2fb840f1c411cc675285708e5f0e64771472b8b3e16441ee83d908d611b4123862c8e331e9c73287968e0f06ec0ec8228897f0ea425f47038ff63994329912510651a8e0b7853f07c9194e4888ef1111d18be01b881c8c13242c311888a8bf70e8485545f5873e3c5a2f7c22b0c5916e62ec85fe89ff175478e44559f9213221ffc13b027e21521e7c2a301a6) (ReplayFast.packedGroup 6 0x1edc3388637026e2a6415585011d5a00da43ed11910be2a747518b311522281436e883f1541006e1cf801a90bf1b8488c4849a11e1e9a422c7a50ad920fe1ba862300f11dc62ab877090670df429f8d051066061a41cc5651cce33942e7401b8666006a00ec01d002e1caa419d17300262c8a418c36b21ea0ee224bc21f050a3a1424b824c905b110c66d46d58ab21b7c1d186d48f170da43c583d8903b04343898a6a902f0e3c408c365203120360cf8a2e8fd70e347a581928ca70e3c3bd43cd827a0f32321c6470c8611c2124c41b0ca508fe11f824906c11f9632086510e4a1f7433d42478a4618ac31682471df909161228e8684c700c420d805904c5026e118809a8027022402380128fb7399c2cac3430311078e2ca8325056a165c2c681e28f3f1a1c43e47998c2217c423840b587da02d423640d7894a05bc22185570a7a1454285805b01ae14e47c286311fee04241d38f1a8ef312cc2a584e88eeb14f43b8c4af0af91c762a7871c8027004c73442438026090a39ec01318411cde00990dc8e57004c85646d380262f1235ec01318ad062e009818a8d63004c5e446a3802630ba346c0131ed51a06009868c8c93004c32446458026191233ec01319bd037600980dc81ab004c06a4609802632322e7c0130d6116ee009867c83c7004c0f145a780261a022d1c013228d048e00981228a6b004c880452b80264122238c0130b4d009e009802686b3176c02c85b1005e0d647e2831b20aa1cf21acc5db05ef16c47ea42f5808a01b421384091e1e14cc1fb4277820a13e478d80771eaa0e9c594827705170c94769427789b2410213ac4d91da1016e609869f08e2016c609835906a60c34021834b0d520b9c5f18bdf17d6303436982f714b101e62a6879880b71cac2fe84710086016c10c805b00f209d460984710e560a2c2fe827705ea14ac2e78be68a57010c0778bf717be301c5fd8bb30b6201945b142f584ea1af435c8d9884ef1af435c8d990516010c13b80e105ea2cbc60d8c65006a16c47af87bd1d7a06e435486a285eb09dc17a86050f7a168c75e80e10696148c84c8b331df62c8402085e3166e06247c542f5808632fc61685b11ebe1ef475e90a701c22d1213bcc070c0a2fdc3dd8f091f362d5202dc1f108e209dc03c8c130e560a2c354852b05ea016a295cbb315ea05745c4405b8086016c6408c23198633145cc87710b75016e30480431ebe1ef43dd8ebd1e12016c57c8aff1df62bba13bcc1308e2010c1a5835904ee0d7635482e684ef304c238872b04ea09dc354828b00862fdc5ef8bf10da62d7213bc35306b2013c26c83f90b1a3b4400b81051d6a1a7c1874079982611c4395828b04ee07c403c4277982611c4395828b06ba15ec13b435d869611c41a983c318261ae4371427797ee104c5fd4275982611c414585350a560d7413b8274891f12cc888435d982611c41ae848f182611c414590ea891f0d2c1a986b90f3d0d7623881d918260a2c85b8471182614d41a5852b06a61ae43cf848e85170d2c1a986b906b217e43fe916109ee0c3c756828b04ee142c39b42a1808a0fd2145c3590ffa13dc1a985f922c20c3c756835d06a61ae428582a101a60a2a150c2a10dc5178e08280410bc51dc67608efa8edb0c647e846d38da62faa398c9fb0c4629d2395cbff0d5e304a381c31d1f451b4e1668c088d47010c62e8c1b059a31d2329cb430ee200aa31ac05922dd18be81b87628c13010c2d885ad186117de84787628b9f010c5ef8c0717fe426459345a380862f7a238c6b31825035e009853f0aae035c2388353069606743b68e69030d11c600984a5088614fc0b785570a7211c405a80dd020e39f4268c343030d11c629f816f08e211b42688f708b3f0c7c114417b822e05ea2ccc47109a23bf2024c013074a087c15a8e77187605d41ad8049004e33ac79d459186aa0d1c17244e5845a2222055c013014202aa26dc013014e3e1a262cd851a1605746b444978026172c508448d801e3da2239cdf7098a3892235c7910f05064681887a680fb0d9418f83b680c31a2c0c84021867218d41328ee28027004c0108061125e01f437185f687b71584085427b80f60862010c02100c224ba087c5590da5008647b802107b6043c2548f42821f11ac13d810e88d701f42b4810f1662167c2c8863300261b8c2cc43ff9d4a071a13dc4ad04f50f661b485c4806f02ec1ec40138b4624bc009807d1269004e01b885f0736168c497854f07fe004c155802107b615bc77287a51cc21fec0ca8193161e02ec09b86711dd222941328e53124e13946eb43ff802600841ed84991e862cc40874037806e20b41d0801306f60ffc1e186b320250ffe1538012804b0e7401243f386423b4a1efc39f053a3a4a1eecdcf1c5609bc6ab43d9a126338a140c0ad0499004e009810e804b0c84840401b854213c2009c2ad0b460f641be828100420f6c012801b00260f741ef902107e61dfc0a983ff092e03948c281310a2e0cbc7e9850087ff157428b43f389520a021ecc37d02de11cc2a18e7b20162cb41408ea101ca03c40098591039a04342d1892f0a920a0424c802500361dfc2ae8e890ade1e943d48e610e1e136c810846b07fe0fcc6c982cd1b010a06246859f0b220f741ec828100420f6c7a1448d80420f6c1ee848d0aca217c1ed80210922)) (q (ReplayFast.packedGroup 6 0xb960d881ab01730b9c1f382e4803f0ec420188290b3606b400c80230b4a06c44108693064a235c1a1837f0616055405c888d003e025c3e6890c81730ec4201882903561e2a00fc8d706fe004400f87cd017234e23c5c38f06d21e2a410c3b108060cc401180190762100c410815910520da40d5887111aa24a41c4878b91663e243c548858ab60672438c871110a237a438c38f06d20edc3b087fb11962362410c1ad064a23d4188480f8ec239843fd88ac8f9b004401181ab11121acc28886a921cd1dbe19884028d4f1f3431e469d9a5638ca34bc4030dc50fa630d906e847b0a44029c23d035a004401181ab003e1a5c095869d1b8637446f08d77101e204c01c822d045e130c6a38e2901721194234844b1c2e37fc2de826300a60fa468c8def0ede08340708e6b1c423f046ac469d847a1a5c35789f506562024000833310420edc3b18829202a22fa34bc23d035a0cc446b89f506861a5c6e98de10d3a3b4c18e88d88d2f235c1a18001035a06bc19ed10b065908c646982311a8508f60008011003206ac00f833d06620e044fa872b0dfa1a9c34b823d1bc20cb44938def1b8638a41178870867b0cf445f4231846223ba404c389071622443278892867b0c7c2d08593035618b419e89f50656221c469880916ce0e242808890901306ac40480af11df34d41178d36867b1ad43578dee85a723e419e82d291cb0ac416948dd835a06c41d4905a91673adc1db48b186d237746e248ad966a3e0489248a9826e13a2448c38d071220ea436c26f04ca38d2327c1ad035e0eac327482186ca0d9c43646c98a9a1b22409c813104222ca199c8dd066521c6439831d10e10cce454831f11890cb64518887052623aa000c1b1035600041a18333065e0b9c738832c866700041ce88d911220ccc000839f070e228c0b68887117e0ac41b8821d0eba1fe48ae489180020e8442d433380020e8442d8887117e00041d1866312622464000839d11b205b4000839f11460ac41ba838706a60d4410e90370eae1ffc3f688cb124214cc4914001866600041a583c2865b0cb44fa487f9012221a000c333110e00041e148098c46241a000c00106f20df40088023035622fc414812b022a359c1178d648c9f033c142400180023a1c43f8379066616840d681af035627d41e588090d4e193c0708ddb1bd636fc6e58e25050a354c166825f112121fe0d681ab0666083a404c5a10c9e06ac6a18deb079636fc46986a710da0b3471247e1835e06c41bd90d1218a0d823b8c53d0ee111ce42f84038806144445685930022008c2d2866f0262202447244038b42164c00880230b4a06ac3f0853f08e614443378131030e0e0c3e98633080622c44778623023621fa477c11b11f522c66df82d11c49100e6b88d730cc6100c311887e88e71f84878851110da16842c9801100461694337813111661f4c45883fb0c66188c2398d708fc3164c00880230b4a04ac288866f117e1f8408d8821822a20823f0c019004635cc331890b0db61e7c4778153119e1f8442748f5835a006401181b102aa3c8c0ac480982362022477c0190046156c47a42cb859623ba49ac319123d24be2d085930dee0e0c31590d0924f06b40d88fd69243221c7788906923f3a7c7f7491d87120e2c449490b9042205c48f48bb8db622ea430c67706050c561c6838f10c1053e0d681b1074e053c345831491fb0e3c47cc79711ef39cc03e48ef859a036a409c1170236204a3f5c553027a1faa258c4b10991237618d831d1159235e0088023036206ac17382e50cda04b2407c86d022a203a469c2311b7e08b46ed4231846608c46db48cd97ba08cc60044039162198c47d430385620c0a037c06f00ee3b320b4c55d080605a2464cf4514d5230e57481929113156c3ba46f387160a4c83e451f8e3e1c4c6e24501871e0e2c55083c7145d076e2808a870a3e2a74379888914b2230c4e0854f0ada1ebc37c87a71cca076c517906f1d9e186c14985b71409230e28f8a9d0a022a1c0ed8a2f071641e40688aa10dc63b8c85c88b584ca3562444c501150e076c517838b0a3e2a7403e87690ebe15b4434854f11122a82452c4a71fb5076e2808a870a3e2a740cf89c1071a1bcc06c88d903b6003c00b88a514b242840c548a58a022a1c0cf89c1071a0a8c45288b51542167c8988a98916b147c54e8501150e01f4455c7690ebe21a2452c6f30a022a1c1b38365140a3a7452c41db85461bcc06c80d311b22294550864b0512076c45548a585461bcc06c80d311b22294455c027010603d2452c2a30a022a1c28f8a9d033e27041c680d30de602040ed80f90512126431b8ee4901b04f416c476781a23fda379c6f3138220342808a870ece0a4c0568a048ecf02bc5488501150e0e2c04880ad140a188c3b348958c6e1242424c62310611bce28f8a9d0a9e21242a28a91015a28143798ef090932cc40578a91140a212428f8a9d111f153c2b6427d8ab209f2444d079138121f614987ee8a3f147c3e986fd021a0e0452c850b0a222a642478a928a3f2a4428a8a8d0a3e1444549451fa1e2281477887f30f22188c29f83e30a162a6436184b314b213240868b768a0344643bf89c110fa147c28e853f0a8a150c54e8a911526153c2b687a50f4e39847328ef10f2e281452c86dd065e2a84745839b0ef63b8c59a8a2f05b2) (ReplayFast.packedGroup 6 0x37f4131841b1c2a11fc0148d5684c710ec70f82f71bfa16f402c80671c1200a46ab847f1c2a17a41318bb51c56112c227822b1f52389a21dc2f71bfa16f4017841d03a1109614c8e2a85ef01640338e0905ee387c2ed84251ef63f04715848b1aad109601787331cd63af439b90a703fe102c6a284671c4d0bde0338e09084a17ac8b08d9502c21ad46f6402984be0bdc0148e1e85ef176c20e82f70c0d00a603d82910366073c014429988fa3852106c47d1c55019e0d9843b00ce1ad414881cf041d019e244843b0bce019c14c8dfd007a103470a820d1bda1e7c3998ebd0c821aaa3cfcf7b168238ac2408d56853310ec2f380671eea10dc7178d7508661c943948e6b0e962d047e28d5701c23514116820d1bda0c7414c44898f3e122468b479f805e3e3a21dce1f1602387c20b84131a2e10ec70a47378b621eec30046d79f82355a244c4891602387a368d02d16ad12267f28d5709121b3e0708d448913418c24486aa8877179c07780e91a8a355c1168035168245c48c48733089637f475e843b0f42387a355c6ab1c5d17a631a8f290bd1177e2ea841f0bbe423470480571b2a13e423a45e39aea178c3de44b7896e3b1a2cac19b033214742ca46cd87ee0fe422f845b099a14e2349c53909e615cc28b400f801e002c0ac464982e614d41ad4609a2ea1d3a2fac68d10d516ae31b826e86bb0c941ae423f808608fa05ac5450169167e1b2859e89f705c466344e18dba222a24ec41909c111ce02c802a88cb0c6c3f342ff874a0bfa00ec00f00390fce1ce83f2880f0c943d641bd882606f20cbc555032d0efe0ed896e86971b6c3cf424f8696093a1b1cce518290d861b78ff286bb0e94324432d87021cda17fc2a318fd0bee192860885bf2cb486042d580860b52146c393197909e62538533207a05d40b984070156009c1f88f0684df110c2538b7284db0e8c36e828c816f236c2b6400584f200141bd829121a206bc0d5824d0b42164c05b8291025706bc0d5837b049a0244868861b05be20a2002c00504f223ac14881ab035e0a04136882906c60dfc45f812b07164062095c29104da0dfc0d581af050220a417f812b112502f618b8b92800b09bc475825904f216842c981ad035e06ac14883df0fc20dec2fa85ab00b60934205862b089611a424581ad03560bec05e8c17000a30f217dcc23000a325a137c26f04f102de05b862a84df06bc0d58291050220a414881ab06d20cb417d8369035606bc327891f04de20ea196c291062e06ac0d782810c9e0ec40d68019004606c41968333124e3d5c27d8154865b0c5c1bf88d685ff0da449a42fb999e3a7c3b1428187060a02163c80f199d09e61488001104109be1d28c7e84cf2cd41329124849306b46e881ab1b86166c2c980110032099c0a9826104de37846ac80e701c603ac68c8d471c2e0164479824910ce38846ff8e0b084a0fe4283840884cf1eac0d68dd107160ec412c81ab10b6099c148832d04be24bc00f882912561a4c845426790b60d742b186d7035e304c60881b106c206b46e881ab1b86303c1c5836b1bc23b3c3b087631cc2399417f8d5904ce1d5c1df89070eea326c49582c71caa22fc17d8279064623621dfc59b0b2616940d8844b1242326c36982c7117d0bfe24082ff01c6385c6588d4686bb06b46e882590b42166c32689311c5a09841378ffb1d9d0bfe0d68dd10176120424581951c2e382c073854f093a105468c427983560e04172882882a709e4716834302a60efc136800082a709e40d68dcd06860064011835d075e0ea43668e2b11b20bfc0a98d9086bb1b8c2398331035606c41ae4279868606c40d5846504f21b3c37184730d3b1acc1ae44658b42166c1d18f3c84db16842c981af035609b213cc5a10b3606b42328e21109e09e432683a90da2082434e484f83560d0c2d08593035e213c136c24d04da4342427c1ab1b8637842d085930c5a0004714822f1043014c43944658356370c1a185a10b2620846f084650c5a38a4117888688cb06ac6e185a10b2606bc115824d21a218ac234844b08ca37fc70b8419000920860d68dd10b42166c13c864d07521b44719884f10423462427c1ad040e1a7634e88d8904306ac6e185b100b200bc410889d00fd208620b841f1c1611f470b4749806a1d24782481d9c2237e42278e22806f00dc6718d5504c23522409c0631ef638ac7b38e1a8fc30e7c14e87e08f9b0da4615478b871e448a3b7c38f0716229a34cc4cd1e4d100e4628391112d0cf61dc87630e2605fa095c829117e0044011831f022a04ac1958d6886170454464423d8d0e23720a7c829047a22fc7f888131cae2044389838d07121e9c42788cf100e053c489423d803e20a445b8ff11229007e414801f067a0ec420188d706860dfc11e83b108061b6c185423d8762100c0d5828d047a24c219ec3b10edd0b961b483b905ca31ea185c33d03560c2c498469386d21c7c7308e9f0ec20a441dc401f803e0ec420186db0ab21a4c81c86988d27004401181ab0a2204b4349469991ae004401181b1035614443568c928d271a9434c82ea87cf0c8c5c5423d847a0c2a19ec1ad035e0a4419e430ba1763bfc172c65b0ec62074175401f926220a400f83170762100c0d582e506fe0c2c32d82eb021a29ac3898763047a3bfa185c3b108060b941bf823d2175))))) (q (q (q (q (ReplayFast.packedGroup 6 0x429201ac423005b001c02787b91c5e00b401a8d170072370401786411d7a1ef403390f91c4e13fc7158605082e107c14c8e0880cf136400340398bca001a01ac035000e1ee4717802d0b5a013c26c81f10dd6424487c8ddf08963704713822f059a06d43948ebd0f8e1ef431285850bfd00d600387b91c5e00b42d68dcf09b242446e08035212e0d646ca80391a2d00d600384d9212237046e7802d0f7238bc01a8d17082e00bc704864104ee1c946ca8e6b1f3d00d66e7800709b200b401c8d951f3e1ccc75e80348073013c1fc8593020a01ac0338026806b001c6e784d9212237040148ddf005a1ee471781fd01da37046a280350c8100b6003802d0bca3702016cded000e1ee471785ad009e00b401c8dcf03de07d46ef8d17005e136437590f90896389c0ff822f0e523af43e387bd0c4a16143004067809e1bac006c00d1df100e66f680291bbe081c01c802d800e302c60680671b9e00a46ef82071a2e105c20f8e091c2a136401686eb020e116c22f869280cf001c6058c0d03ea345c20b841f1c12385426c8c890ffa13b423f847d0c321baa01ccd1700b2176c01780070f7238bc2d6908c805b013c26c82750dd604b416d846308be0622003c02d1bda35d40038e2f1eea058c68b4007805a37b40998e1f1aea03946e08efb1d7a1ef40338e090072001c6ef81632036345c20980e981e63852072c02d1bda001c6ef8d7502c607f468b4067807200b46f680071bbe04cc70f8d751816303421180671b82079c8488dcf09ae134c2668e2f0b5a057c6ca91610be212141ee8d5700be4032033c039005a37b40998e1f20b235d2028c1f11b9d00e60038ddf0266387c6ba85d90bb638246e78b2903e236540ae8d16805b001c6ef81331c3e01440038ddf005a35d40338dc101ca03a468b80590072012c6a286ad03aa38ba01cc0671b8203940748d171aea00e40e28d45042638bc2e684d707f2108c21881b6842701646ba81d588661cb4380802a838b019c6e081331c3e03940748d170b6235d40e28e2f1d8a10ca0e2cd750072173426b83fb07f2118c21181b79c2a098c70440e9800e081c6ef40e580ce37040038ddf01ca081c68b40e58266387c0e78059082e107c7048e1501d2012c23e8d45036e1c9473580e503a906de6ba8433036e38bc2148e2681d3001c6ef84211c4e03a411980f11a8903a60998e1f1aea00e40e787a10e4a39ac0ea847d01cb11fc1ee409b8b1a0fda033c00703f6377a028c5db005b07bc6e7400780ce382401680071aae04cc70f80e91c2a104c0998e1f005a3dd471785ad00ce38242ec86010f7600b40288dc100ce38240f5902b1b9d019e01680511b82001c6ab8c0d0ba2302c78784271d7e1504033402d80a237040038d57026635d46058c0d1a2e00b404d80e51c120714205909109a6133424241c59a2e373c02c8e1f00fe1bec73581c5085d039668b809b1b9e04cc70f8d75005a105c7c7409b80a237046ba816303d237b2028c0071aae04cc70f8d75007200a42d88dcf00a2345c14a8e270b92026c3de8ebd214e1e8477d8d45045637b423480e51f2638542ef8e2a8137345c70f821301363822109cd171c3e084c245843a852b345c0148dcf1c3e00e40d9829103fe3af43de809b1c12084c826815d0baa36547158c27216d084e20f847f1c29026e20b821280a3387c0288ebd0f7a0a5404d83051c11026e7138e1f0916026a14ac0291b9e16c46058c0d0b921b9c70a8b571c1217e417a4051a14e1b3a003c1331c3e01446e085b1000e0a5468b8427086a382470a81bd1efa2d5a21dcfbd1c55001e0288dc10052373c6ba8039000e389c0ff8ebd0f7a10ec14a8d16887735d40998e1f03ea37b41828e091652057c6ca43058b6216e214ac1331c3e01446e08d750052373c0ae8c6f1b2a2ca4704400780a237040148dcf0266387c6ba8039000e099471585f304b216c414885c908ce3514043822d0e92112c1fb800b008a3ad468b821902ba0c146ca400789ca35142338e2703fe08bc003409b89fe38aa028c1331c3e35d42e88051006600b46a28d1703d6373c12f8fc10e6a1ce473587cf0efa1eec14a8e09037a385421a878480a3014468b81eb00a2345c2e881331c3e373c12f8fc10e661cd439c8e6b0e0a1f3c3be87bb052a38240de8e15086a1b9c75f87851c4e112c6a2808701350a560998e1f0ba2302c60682f50be2160471540518ba201440998e1f1aea302c60681631bda07a46e78fc10e721c0412586e51c2a102c20b86cd08f63822131c4151e3104ce3578e3280cf3c942424029981630340338e090052345c0998dfd0b82387c1318d57091638ac13080e109ca3512131c0291a2e30340338e09181604cc6fe85c11c3e109c12f8fc109ca1cd46a2874b08ce0a541178e26826704cc1318e14826704cc6ab80671c1210bc0998d570052345c21d82030d9d10ee0998d5700ce38240148d170816106470f85eb22c2365403186f1045a1b3a217c48b1c55098e0998d5700ce11fc704413384be098c70a8b4f1c3e10bc21d8007026510ee115822f15ca389a217c0671c1200a468b842f00da3ff42ae85eb00be02ec715912f1f3a111c378822b045e389c2df863284c700a468b826305ef03bc6a2426380be16f40338e09045a42fc04387250e9239ac2288f7b084900a60338e0905ee) (ReplayFast.packedGroup 6 0x6ac0028e9f1b6e2f943b186d307760b2c45f402387021bf200fc2f91a75004600882ad054623ac12488a2803302bc2a2856501a21f6a008c2a9055a23ac15680230b261684316802b10520ddc25380190522004400f80910dc641e411e8891067900ae25380af194d00462c980111fb611bc2a0854507f2053c306833115ed008e15682a9006200d4015802311d500d60d881ab0d2e0e0434e4023804600f443f82911061008e2d0859b01a2067c83c86e30c9a008a018c03101a20aa401a801f1db21b8a018c2a900aa00d400f86e3005600c201ac29100720a8c01a4055852215a4371802b120e23ac01e882920fa221a015c0d30055008e2558022803316842c980190c56006407680e70b42164c0d5844b00aa2f745a98b250416021c5fe85b10bde1d2202ac019055a03b407380f30b42166c2c9805700aa091c77e8f7f0c5a3ccc12240578c62158c2ab86e280ab166c2c982f5084e016a00cc0ed01ce03cc2cd859300323f6c23785230a4a0bd4766401981da039c07981af035600641a4903d0bc209545d18b25119a21ea00cc2a9055a03b40738291035621fc02a83430f5600641c28d430072007c41486e30056081c01e82e480330d0c07380f30b3600641c086970ac6021402b84910db21a142044057840e06b40d886cb061a0ccc6f5405581da039c0d68c031d0e350c0a98dcb0282354a028c28305f2114a01ec38b071a20d201cc8731032025c4704035912e21cc470821d06ea3d8a018c5a10b36164c2d288e9110223fc44f86f31049008e3b380190046124427c8e88805b0dd477886231ec100ae0d681af075a0a3a014c37f2065004e73087fb1f5a43dc587400da0363b04320400980ba021c00440078266387c0038dfd0026106470a840f1c1200b42d787c30266387c0038dfd0026107468b84191c2a103c70480291b8207f46ef847d005613e46ca8813001900ae0998e1f000e37f400984191c2a103c704840b0ffa373c23f86d68053004c0038dfd0266387c20c8e15083a345c0778d45005203cc6ef40298266387c0038dfd0026106470a840f1c1211f471585af20ea08b4394874b0f9200e2009c0071bfa00ac68b80310266387c01a87bb0f823c2438090951aae004c240847f1c5638242ea8b4a802700ac68b80071bfa00c401a87c10e0242546ab87bd1d4e00f46e781ad005204cc70f85af1c2a10fc7f3848b00fe351471580570bbe36540098dec807b001c6fe802b1a2e00c40998e1f0b5e0742015c1331c3e00a401585d9085a3822015c029000e37f40998e1f0b5e18043dd8f09005638542da8d45085a38240de80e11aad00ae21e80298266387c30280511c1200ac0038dfd0052345c01881331c3e16bc3e08701007a38541258d57091638ac0e885df1b9d00f63e0870100a23824003803d1bf901460038dfd0052345c09990c91c3d00ae0148d170266387c0038dfd00a200ac8648e0880a304cc80f8e1e805700ac70a8ded000e37f40148d17006204cc70f85af049605846ab8d95091638ac2ea82cf1a8a00a468b91610b36004e00981631ae900ae6f680071bfa00a468b81331c3e01443dd80c11cd638240b08d9508fa11fc6ab8055005613e43fe4051800e37f40998e1f0b5e3d7c301802d1c1100f60148d170062425401cc47f1aad00b60998e1f0baa0832014c1331c3e00b470485d90052373c0038dfd03d607d46e08ded007221dc82e85e28073365403281331c3e001c0528dfc805b00b46ef80291b9e1ff40998e1f181630340f581f51b8237b401c8d4500a2385402c8e2b090613cc81180071bfa00f40998e1f0b5e3a9c75e85371df606e42618d750586060409740598266387c0038dfd1f7e03843dd87bf1aae1f2c3a5878904ca18fc14b8653094101460168ddf0052373c0f58dc105ee00e60998e1f000e37f484c8203084900d609986051c3d00b60288029805237040fe8ddf005a382401a8fe51aad00d60998e1f000e37f42d780291b8207f46ef802d1c12307471580350902385201ac1331c3e001c6fe85af0da100b60148dc103fa377c01a802d1aad00d60038dfd0266387c2d78b4f00be38543f1820c805b00a46e081fd1bbe04cc70f85db000e37f42d7848b1c561f8c7df826100c61eec6ca8e6b03a60bc47b940298266387c01487bd005900a60038dfd007a04cc70f8ea71d7a279c3d0844b045600a42c78e26805304cc70f80071bfa00f475380291bbe4014074402d800e411c6fe402b9b9e38ac1ee907e800f001c68b802b1c3e00b40fc8dce805b00ac70f80071a2e082c1028ddf00523702015c02d000e10e468b400d83d6373a003c007001a10dc70f400d8056373c01a8dc1001a07a403a80391bd900d601a8c6f1c1100ae0168431005a0164225802b0dfe1e24205849f1c29016601587010f8200b4205800709be1e8c717402b805a102c01586351b8100ae015802d0816001c2e882dd08e6351402c83eb16dd016600384d9214900ae2ed802d0816001c6f6806706b2377c6e080590056351412081131c5e406c3dd8f0908163cd42118e0880b3176c016840b000e1bec3808e6b0f823e7c80d8d9503be38ba015c059081600aa033c067052217f403d821680cf37b4033800d00ea00e2033c2910bfa09ea006c1ad03d237b4006803982c23652006c007009e041401384d9001a)) (q (ReplayFast.packedGroup 6 0x2fcc0c184232151000e1eb83d10a9a15b43d3878f098e1ebc37c83d520860cfc3bd819d021a130c001858700e21ddc3f287d317da42945ed4127837a049c47341bd8a8604bc492854d07ae0f54821833b00f2049c4218561037a238c05781d50fb506f6311908510e9049e1eb83d50a9a410c19d856d0f4e399435f87af0df20cfc3bd85890b0e160c09387771f2e19920cec3d107ae11542b641238ac20f441e985fb07424614044819d0246012c27c8df081af24cc06b892d025e06f2109cef1052641ca0bac4bd028e048438641358a66054c0ba817317de033409a412f8a9e04ba106c07f0b2901ee1d5807b033108161be904a83bf03241d385430332399c0a28529025a01440fa40c9819244fa097c3d707aa05b48214011842604f4008880b027e20541d38cb880e30dac038401189c6047c2a5821303be04f409f8011040a0f441eb83d506d6410c038812f17da057c26c8b84840b04dc421822d118d04ae1028ec6824f0d9418f807187ae0f5405b833f208500461be813d026e00440c38543041a2142008c13d10ba04dc09e801106fa04fc1d09009033a01c428e812b1d422344071902080230df4093804710a206241d0801080e304dc00b807300e208f4098877311a108f61e883d309b237c2109c11f07a60f5c2a584e90dea1ea42b64205897201fa0fac0531f41075606481d483bf035c0ef82050426209c42b81f501ae08f448082430a3a148c12082031171090626190a507a20f5c1c090b11e8209043c684c9021a0bb40c1834d06aa027467286b08483138c09782408487035c1e883d707aa2cc444186230d8622e41c08b770312043404884c908d6116211ec0d70dfa0e0429688b883eb07d427184c301ae0f441e98df11a1a10b428b41f5840a130c271812f0aa20f441eb824103ea1e3411e4213840a084c26184e3025d08f60ae84c8845f01b488b8f0e845b1594287412f81ae0f441e98bf3025e2fb2109c2410f4a201a106c3a10022402a102c1df037a24ca0fcc325210106f683c885c825f108c28b411f925a035e097811f03f2035c106822f037a20bc29f8d1b20160244086823d07a20f5c1ea8212837b07e410686d5074606f43528742837b20ac097c1ef045d047e106822f07a20f5c1228551025e05ac120878d037a08b410284c9098e04dc33b810d023e196c8b9883d0f0e20da0dec12f073609142a8816b037a1c7c3db412f83f21dc4122820d0486207c09781df1095090e1228551041a08bc1e883d7048e05b412187810f061e4c3c882490a7e402c08684c8849308341eb83d3101622a48b9424381ae08341e883d50485091e12280d7041a0f441ea82410f02090e22b80911a3620aa0fcc6e10419035e10686e109323d94121824501ae14fc0fc820d048e1dfc0ef8862848f083436a83a30ce21eac42e85530409091628589248487035c29f81f9041a142c12185510aaa1dfc4294243841a08bc28583d107ae0f5428d87910992090c09b9173048a208c09e880a848b08bc1eb83d107aa146c3c881170991090e117850b045a045c411424187ae0f542a88758847b1dc4487420587ae0f4c10242338ae614fc805816f0d723b9c23c84ce845f144448d422d8aa207d2109c45708d61322106c0d711d907e60b5816d10361dfc40541f587ae0f4c0fa41d58186014c3e9413587e2009a06bc1f9121204d442e851101ae0752103c3431a0904d628581351249080e1e883d70f2e198c78a41f9840607e44994205837a139a101c2030a220752101c6db0a7e156435c850b124a3cb409a885d12220ebc0f4847906c507560ea882a83f314441c7844b0a2a0f441eb83d50a16249448d81d50aa223e441588c10a7e2ddc16f810d17da41ac26441d583f2246a09ac55303aa04d48a641ff863a22c20fcc3d107ae045c2bf8dc483eb06f43ca84e883df0f441eb81170afe2bca0f4c55b0a7e15f20f1c75b08ad077e2a9816d07ae0f543a6879503ab0f5c1e9813d09d1074e1d281d9050e0b1c1aa831718d5071673087fb04cd06f61ea83d70e9906e62528edc836f0e9489541b58f2e44443fb851922f106c603987f080a304b4817808e803f014400f41af8ab603940ce410f8db6043a0d6c557094a3f320d5c6110c2500060008838831700043244181800217d20a9c00104f1053e00087988283000432141338002078a06bc00101ad04be000883280930004024412d8002136a055c001015504ae00082428247000439e411380020cb2077c001031503a600086a281cb000434640dd80021a0206ac00106b903060008644814b000433e407f8002037203dc00101a9019e00082fa80cb00042e74063800216ea02cc0010b4d015e0008b0480ab00042d140538002048a01ec0010a6900e6000852a8063000423840278002009a008c51d033900163428b9e8003000400880048003001400088ea802300444978052800300444978000800b0044002812b0001001641488eb00620da400881ab000a0ee43b18e9f0022014a002c011000a08ac02940358a7643a2018c031002200d44048011000200e44628393072a21041e388f08073247420140358022000411e8011006a0c54327876e806b0044478839b073221043278896806300d401888ea806b00441c38f3e80630e1c008822b000a2f9c00888290456166c2c985a50362) (ReplayFast.packedGroup 6 0x39843898e650df2064c03e845912b2255422990e319360c9415a8c47128d0b364d289ad12720e3c2a690e3067e20442b789950522268c3d387af0df211ea04ac3f9146d024e7f186510d062c7c04a80930c3a188416643f987f20e2c0e684670a9a15bc3d287af0df2098c23981c5067d11ce2a6856f0f5e1be403e87a71cca11ca23dc37f07b20c5c16a4473936e267c8378c9b03760cc4154872688cf0fe41ae81cd08cd11c64a9897112d2326c0dd8331056a0dfc6a54467871627942a7856f0f4a1e9c3d78e610e26399437c819304c611644c98a1d00fa2a04056906f0c3616da22cc3691cae057c66743f988b207341ae8e510ade1e9423381c50ad22abc37190e307f2282a22cc35d15790fe61548de086bb0d74238854f071a0fe42b787a50f4e1ebc7308e650df2064c09b884700fa245c1b5906f0d7e0a4430d865b08b228ac2038a2088b301f48718459080e289222cc4590e7627a2231ca130e7629d21fcc35d08e2153c2b787af0df20e3403e87a51cc2211c0c981370d0a421c0b683f90752245c1b590a304ba1d7418b8455855e0c3a1fcc56f0f5e1be43d3846307f211541df4471839a27540e689ab06ba0734238445b8716116a238c38b08e2116c4cf447188e215c47758ece88e30e2c148836b0ae21e9c3d78e650df241bc35f807d0c36196c39d89b686bb0d7451b4469826e101a1aec1cd08d2272c1cb854f0ade1e947308193026e141c203854f0ade1e9c732835d14cd11a6234846688d73bc44ff44698a9e15bc3d28e611de62a1a233c1cd13950ef649f874f136107360e680d10fa20ef483c8a51145e15343a3877688c7098c3bb8a04877b073483c80d10fa215a437183bd1f6622d419f43bd877a2a821fcc3bd14b1073683c81cd0ad21b8c5058aaf0b1e188c71441cd81a21f441fc9085013a073453343f98a0e0fe222fc3671945116e149884888b301f43bb8a1e88af1ddc1df445586fe0e2c1b483b71dde0c5c14882d488a71ddc4ab445186d23f42223c11714c1084e1b3887c82eb0dac10940118a86158400880a70fb502762b08175088e029c04e807f00aa066a223c56102ea0494106805500fe0d62092c381024a060a1acce67069e0d643ed443d8cfe19ac018414f9ea6053a21dcaa3036a297221cc36b016d0b5673282d485f718dc63842d5a1de0bea126c2d5049910de2af8c948853171c214443582c233f2219c37112cd10c658f8942885f163481d4429a18e0942212c1bb183239fa129d0f91df906ae2018253035618aa210c6150c99102e09b81268807094c2e5824c82a307840a88fa68147088405143fb8e1e39d21fcc5710f4e1c4c4bc8af315610fde2b68ea515e50fce1c7838913850fbe43489e487d715342b5411f89ee047a1eec1731ea10f5e2a78bb687ab05440a4802687a721a43d38e65193642e483782910c36196c39d43d18c52189c01843ad871e01f21d1c6950d420ba216bc04305ad0e46697849d120639321c2c31d063e296a0dac11b03690d763cb8ab086b31484047435386ca1db21a4caa90f2e297a19dc36506750cfe1b5878a867b0d941c7854d06770c7c05b41cd83b62ac4098c31b11c9005e00b800b0261013602681cc86670b3c3dd432d833e278218ac1091e350c16192906885cb183c2d982e486070dbc0bf40a58d72159c76384b9096e0ebc05242cd859a0b7217dc7131cb90be60838ed085cb18f43e782e485ef0e3c1c48a9a85a319943ec82d084eb0e3c1c689e080130e3413a400380060022176c0030d110b96001879a85bb000c2c542db80061eca168c0030f390b3e00187b0859b000c37742cb80061ba2163c22101c90af61c6838b134d0ae618e8a98854f133476342838e1243e475c401f803e0a0a14cc61b0886445429c83e109610a5e08b9166852b0a9c133428fa1521bac7b840478702011a143c3910605028e22480a282b330ec73b815884f70e2c40842798e2629ec3a7898c84831e9c3898e650d0629ac7f18241163d09de18e8bc084eb0e244de424987461b7488d423f856a2c22119c321049106be742824d092e0af411f4187a1a614fc0b786b90ab23b9c36a8fab08f208cc32b8538811300948a583f2808f14fc6828187008e0e9c0d780891f09099e1ce832709e1096e38f87210dda1d5412d40b986fe06ec15a80b884c70a4c76742558dbe3aba125c32718c509261bc82b5161207ba122c3171885090e15a832318d5080e38887ed0e0e2c7a0f7c71f0ffe2c3c7d68671026e009208fc245173d000e08f891b03de000a08fc507023e090c10142478e221e943f68683196215ba122c48b0d35090e2a5892481af035c01842038006080c08f42418122043432d861b16f908f6299850500b5080e1eb83d502d6410a0eac66d0f0d06f6048861b1149067611280e4825f1594068812b894e3e72093c68b0049048e81f814081af12ec15c40a587de0fc40a0812b014a20b45cf40b58a8a12b40b784430aba05a405a8539018e033425e8026811723dc837407189462eaa008c561096a150c0b7819b1cce1f6c02a83530115000e008882b01ae047c492854d07a20f5c1e983d5025e000c821856d06761e9c73286bf1d462fb45f9842305be3afc5ed908902462e1416888368007049c10184c30a9a0f5c1ea9043033a043400188af07020f441e986fd17da))) (q (q (ReplayFast.packedGroup 6 0x6c02e856d0d16153c3d28e6118a63eb409b85070a1a0c1421d849b21c6282a0d5c01b00ba0d6c0d583eb0779116677889368357153c258856d071a153c3d287a70f5e398438986f91caa01f409b84590356120c345847320d112c62a7856d12f21e9c3898b3f141511ce18b8325199e0d9c4a443ef9de2252a1adc05d08e60d6c1ded13107dd0d6e02e913108e6017414f83bd06b61ebc37c83e700fa279425187771279128e3d786f90f4e11ec1ec831d135d0d6e1de847300ba0a7c00d87af0df21e9c2b486e313ca0d6c60983ad009224ea1dec7a708e6017414f801b07790126192804888e7006c02e91310a9e15b414f84530d1607e21adc7131b8a1d3c86c809106b6019c28389b4877b1c4c49f8c4b0779114e2a7821f0f4a1e9c3d78e610e26399437c8ef309460f9c72a807d08b2258c239834d06d61afc22990a28947087c544896b20520d0c74741f9874a0a7c3d287a70f5e398462987130df2128c1c68e5500fa04dc22c81f912d1128e389897b0e9e3a3c1bf8a6883570e3403e89668037017400d81aa89071e943d38e610e263bcc244421b8f4a1e9c73087131de6120a0d5c05d054a06ac4a1826d0a9e086c2518e611de60efc1948ff91325128e3f68ef112a1086e136839f043e264c2a79029108906ae152871b0436267c152821b04da06ac1bd82a51d1e3c2a10dc3770e3609b41cf854f09462874123902904360d541258a04848f0ddc12344a38a9e0fdc1368ff5093f141c56e44918f4a1e9c73087131de612063a78a5a88e739848148ef312e10936048824c886704ec52c43d7967e025c38b413989361c7204ac26d15a9017602e8a41012a09b409c805d15a904e604a877f00ba275404a805d059a1c4c1cc877b22d23f1c3388a91026e009453a8507055a099c0da874f1301017602e809502721dfc77887f70ebe09b444789e4827320fc02ec05d0936126404a83d7147a1dfc4d5813904da294209cc39b02710f5e02e849b012a09b41eb850d15950f5e02e80950efe126c1eb84258a1a27421ebc39909361264166853107ae143450782ab015a3c4c42643d7827225fa17ecf4703050b6e77889a08567163c00f41ab8a9a2792081cef1133d03be77889f080bb143402e40a3944a024e3a7895e80bb024c04a805d0efe26aa049c09500ba09b4528805d0566153c2b787a5012a0e741948c63068a0ab4810405d812a024c197805d0ae21e9c732826d0146027416f8b2d13a2276477883e3133e37fc15580ad0d521092051c7a70e26028c155877f05b5028e72c8379069a0e8458489428127017404a877f0945017624f85710f4e399404a826d072e0f5c05d805d065e024c0818ef101460aac8b48a0681470de47e3813709e20d3c8b48a070aba02b405980a301ea06ac03680ee820715c43d28e610205024e1bc85710f4e1c4c0498451167e11cc1558a1c81270de40c6809305561242049c18d0ae21e9c8b4849105aa0efa02ec05d02ee024a081ccb503b5024e8b483be80bb01742289169090101761cb83d71f8e01740b685710f4e39943898f6f1dc610cc31d81a905fa040c04983be895b2c244a2449f812a450424f84a3055a430a251c9b7036a128628389d8893f02541568095073a1a2c1948fc7026e0c3c1a29020886715c43d28ee304d61d5c1bb843288e7114438982d522d2120a228d16912e10b6e228847284c30b6c4368d5d04c2356a214c1bb007a16dc2148424892f0ab472d44918ae21e9c389845122d212261df8b3f1409120e4b88b3f140d12061838a5a88e7268459f894488a315342b783eb8f4e1c4c19fc99f167e250a170ca3122d226b216dce3f1c72097c6b042b3a2d228ba04ac2b3012a0b8419f8ad509c621a4771877b0f4e1ebc2ee8e650df242e464d906f0eee16cc328860f0cf61f7c3e282db1db60a4c44d42e18566025483c83eb13aa1144170831f05b204dc2038a7488a30b8418e8a9085c327541f5854f087106460af819085a70c7c1694095889602520a7c59d029d047e27c811e85af0b8416b40a582e20292213c6bb096d0fce1ca845087cf0e341f9422f884e08ba124c37904910a761d283e682670e94099424d9d16087c1cf829d06b60dec12642ed8b660bb21d9c319076511a61c688c288a304fc430404986fe01220e8c41f03a10fae1c5838d1349025604a82b30a1a11441f5446786d600821f5c49b07d6274451e836b08ce008456544678936119c2838ac288cf153c1b58277151a23e416c846914dd1146286809509360acc06887d1151a0c7483c8acb06d6460a1fcc38b071e0e344d643eb87160e344d5435d8712140219fc38b071e290a17dc31d08a10b362a78f0a85672abc04a850d09362a9a0e6c11522cd04e62f68ee301760bea04ac1cd06ba0fe404a82cd067e119c1f58fb30bba153c2b787a51cc23bcc3d38e6509c6141c09c889b147e41bc64d860f0cc219441768cd482730fac7d985dd071a153c2b787a51cc2064c09c87af0df201f477987a71cca05b4271836b20de326c30e86210ca219ec3ef82b305b6069c3ab4467871a153c2b787af0df201f43d28e611de61e9c7328a431462289c15a90e31936428c4f884538cb60c5c5a3433f934a26b41c7854d0ade438c3d387af132a399437c80ad20de01f430d85b713450b36166854f071a15bc3d287a70f5e) (ReplayFast.packedGroup 6 0x286453e82b920f609d215cc5f700f9093e22d8a4a835f08ac570854b0ada1e94730914d049e06bc06789e4849f2b842a5856d0f4a39848a687af0df2093c03e838b210a0b4c523424fa0f626e2115c0ad05520c8c0dd8e7f0b220884074808103ba43f20f6d07b22a104ce00d817f035607b4099854b0ada1e9c732822b1de2254a115c1ab02fe006c0f681330a9615b43d3871303562cfc50e41338266263a0f6c22b03da2b842a5856d0f4a1ebc73087510df2453415c824f128a25844b8821f0756033c14f831d071204fc1428fd1039e0cda127c3690ada1e9c1bf824f0436457a127c24f0ad90ae62a582b906d2264a15cc56d0716093e3d38eed048b0a4412241ed870a07b42a5856d0f4e1c4c1278389090225c2127c56d0f5e1be403e80b706d225a20f6c2f703d908ae15c8ae10a9615b43d28e61229a08ac3d38e65056a0b3c4a28961053e13ec1b586c10c36093a167c54b0ada0f643d3422b856a0bc42b6838b0f4e3994161822b08e215b43d3871306fe0da472b80b7021a0c5c88142b995c2152c2b687a70e262a043a7899283db29f4408898e835705fc15c83d3059e06ac0f686530cee076a0f6c8690f4e399477883d3057209dc83d899e8357194c33b81ab10d21e9c3898488835721a43d786f90f4e1c4c32986710356098c59f829d12bd06ae15a88690f4e1c4c329867104ee0ec42b48951067e0c8c0d58e57074e2854086905b0cda0bac0f6840085730f4c0bf801b084a22ac50b836705721712212c2cf02fe006c2a6917b084a21a43d38e650ca619c414e8ef113d91096131907b133a0e3c233440384c6285a1f4c45b129d0bee54c82fb13190f4e16783d302fd0b1e16384d4848b39941b58c9b0d82091405b42cf82fe0ec400d856907d2194c33986750dc621a43d786f9075a1e9c73286530ce20e3c2a6856906d601e435f88bd016e1874310865b062e0b3c35b87d70c1a197c33243e9871e0fa453d808b11fa188c56b9085142d0fa64c6881714f50f661bf823f864a08fa04cc09909910b8633b84ea85a3070c02c41ab8f1e1c4c259811702f6451422684c882ff05fc0d58abd0efe006c1688aa122d22792168c37d15c20fa416841ab82fe006c2a681ab05c2076c55a88cb0cee119409f880114ce1bd45968e7915610b860d5801b20f6272c13b8ab4835705fc3bf801b03560b82165c2cb0e150b860ed839505c20cd633b877a85c345a44ef42679de2285a125c2ad04cd06ae14a837d07d2006c2a6824b04ee06ac2b6424b873a277c50b8a4902da0e6c10e8ef106ea1fb43ab82af04950b464f2809514a1086e14f8e8e82ff05fc10d824d8efe2af20accf5b02b1086e10d817f0efe152c2b687a50ff6232c83d8a868437006c55a877f02ff006c1688ae1157a45441ec89e50ada1e9c389880d012a114410d8491066a0b84126817e87b345444f2856d0f4e1c4c04a8a5113260a943a790c315010b4600d915105a209dc4e582770ada1e943fd88cb138215b43d3871304ee0f621f4c2a520410f664a1833f0e9e0aac86189b685a32ad48a882d113be091e54c8ef31cc2091c4c642d1a2a2277c16882ab06b7263438d8a1685a30e744c6824720420d14125419b8336118407a4041874e399c0cc851d008106163bf8940808303240ef8145025a1fa407a8041030909de1cd880c840719d416841cb947202544e6418b953645a44f041338e36286204ac3971019019e19082d480bb1d841018f4c80370174898801b00ce0fa402e83db012a04cc1b5818b063a076a0c5c3b70ec239841ad89d482a3153c13b4149863e062a099c38f071a275a018c68b074a05bc1c0832502660ad433f830502a2089c018814901aa3cac0e5802705ce089416b435b8a9e0d6a1e7c389071a26ea0fcc38d04ed06868b48a8280cf006c4c2805d0036019c8988ad480cf0fa41b4806700ba0eac06781a1029a051c3e8801b0a9a0e3c40881f90a9a0da41ec856c83f30a7c0fc406787d2017400d8067079e44c44c343cf832244c44eb419186d2153c1c6856d016e064416c40678036019c4c240958d160f3a033c3e906d2025402e801b00ce100c1ec88688807017400d809507d2019c1c788110d8a0a7c43484530945019e2b486c50dc60e3c408868b00ce163c714829d0e61019e362829f00ce21a21f4c09500362aba1ecc38f0f4e1ebc38986f907b20ee418e8a010e0e01e20fcc21f1d6600f431b8e7f0cb2062e18e8a5480cf019c1c788110f4e1ebc0fc86f908f626ca033c3a5043e25cc4e2902919961c440f0874f0316019c52f435586ce09da04ac05d033e006c04a801b13aa153402e82a5003621141cf8e6120523bcc1aa824b1521006e02e819f003507ae0f580f4877b188c4cf41ab8f4e39940814061874a3cba00dc05d00c20ef400d840300c206ac02e913107d2126c21243e98f4e39941f487af0df21e9c73282db0a9a10ea1f4c383015a0a7c1f48e848503087c140443b8eee438c4cb440380c201741de87a71cca01840d5805d1de20a6c4cf401b80c2006c4e540618a9e15b4030854f03561e94730835b9de6076a030c54f0ada0d6c02e87a51cc2395409b8060835f0e940b78383043e02b414f81af1d650fae19582a303b20214803435b803601741ad913115790a6e1c1821f015a0a7c74284030c56184414d435b8a9e)) (q (ReplayFast.packedGroup 6 0x1f654789d314e20dc409d831b0a9e11a455580538dba365a020c0010226030c0208f8301923b640a2812d024a01fa020c0990186044c0008029003605fc02988070f4e1ebc73286f90692159c085836b0d7e1b04020865b0c360e2c767826300fa0a44231417f94e2014c0da8acc8187006c014800102262b4410288070f4a39840614133955606444e941138052261400d802900020264568880702261e9c1ec8aaf0f5e1be450982631482048e343829c8227006c0148ad1100e1e9c389874f14e9030e4ea914d155d02667ff80018052000456a407b872a0cd2032c39b0131010651f852d14410006089802900362b4440387a50ff6232c020800103b600a440387a71cca1ebc37c854d155e0e3c1b58653016e326c1d68671062e196c0328a748003010400d802915a2201c3d287fb1196076c02081130052006c56883a106fa201c3d38e6502e224140008a75165a0c8415a8acf052a284c1ba915d00f2196c330865d0c3e1e1c78f82e7003a043416b80ef1482067403d400187420df42968001159d010600d802902262b4440387a50ff6232c3d3812315223994557898506d6205c0618c9b14ea284c32d80408247006c0148ad1100e1e943fd88cb152200a400d8ad1100e1e9c389854d130a0fdc3a78a6b159e29d408681d4822700a4089827713a9044e014801b15a1040e465813f05c1019615a84d502960192077c4b3100e1e9c3c784c90f521c3c3d287931ede19c433a908105ba04dc3be877916960592061c38f0a9a3bb443480790f4e1c4c38340a786f2437a051c37507ad01961c08faf003a1cac096807f031214741ac40538192077c061806503ea014c1a280a7025a039487940998cee0f32024c66320cd01061bf8171074e0c9415a90fb1f5e0b9c11181c905ae016416340298036026401487630ed239943af880704cd00a602090790036010402480290132028c40387a50f4e3984732914d0205028e0bb840301de292204cc04120f200a402480410036028c04c40ef972e115a051c54b0ada1e94730914d0f5e1be488280a31355026688280990ed21d7c44789de81330af403e87770131028e2a5856d0f4a39848a68177071601f422b822b136d02660bb83bf045629ea01cc383015a00e2014c0290092010400d836b014603bc2a5856d0f4a1e9c3d78e611cca1be48a6845919460fbc3438b9f0c960264131895081df0dac1f4895d129e3bc43fc86f919462e5c4b640a3805201241b5804100360d6c40387a70f5e1c4c73286f9167e395c6e2810d0266328c2448a150d0e19b481f8c0501b9026677889468053010402480ef0a9615b43d287a70f5e398473286f9229a326c3bb865b01320dfc0518113179a00a4517411382fe26aa051c56d0f4e1ebc37c838b048a3b3a04cc54b0ada1e9c7328c9b0cb61ebc37c87770f4a39848a6878f0e26044c5e680a307163b3c03e829112ce296474f80990d0e06fc53b8123173d03be00d8041009244140778a4901a21a6c882818b03561d8c3898e6520de186c4c690d9012216da0d5c38b06fe0dac76783b705f60a4418b814b028a10a2077d10503160dfc2b180ef07520ad420384bf064a1a1c03a81c90db23d540a0866921f5062e13c876314920e2c03e8a7a82ff086c4a1402982e200a419281bb183105ee09f82868093010483c818b0a9615b43d38e65009205ec020817f172e11ac77891691331062e0bd801b156905ee02081598dba446208cc1191e3104ce3a78731163d00e67c18ed9001e00e40c14049809204cc0bd80410036062c7c182a9075e05c435c81ab043e033c0ac41ab86fe07940dd8331056e083a0c5c041003644140bf8ab482f7092402040ef81de277a099c0490082006c0bd8133156a062c882817e831702b41c18f83210a003c17e4133956a152c2b687a70e2604ca0bdd045008103be2a78246809301040bd80ef0d720a7c024417b81de0a6c0c540ef8082006c0bd80ef20f20102077c17f01dd066e15584f08317062c2a5856d0f4e1c4c0bd81328317010400d80ee82ff272c04a8a3682f73ffc020413394ce1d3c4bc409982d612cc0bd81170131044e4a1874f136d03be55a837b05561b741e240b387f201f2020c133035605fc00d8041016603bc2a5856d0f4a1ebc73086f9229a044c0cf89a108be270a089c54b0ada1ebc37c915f0316281c1318a3081df2a6c50c831d06ce093c17b8a9b076e1d847308847065902ce07781130165062e2a58139863a10e2059c383015a04e42a5880d0ada1ebc37c818b01662cc40c1851d024201fc154819a83171ddc4e14139815a0e0c54d818b063a02cc0c18777021a04843b283fb041903be089838501dd044e1c3915f07ce087c14f80cf015a0a140f5828081df03bc2a5843881df29f4842805185a62b62020c133035605fc00d81af05720104077854b0ada1e943d38e611cca453402882da81df0ad450c81ed00a245ec0774051819e042c064886b0a3a14a40a28051022503be1b3827513c20edc18b89eb07d604dc09c8ac6808306bc19b854b0ada1e943d387af1cc2399437c914d059e032415a80ef19363b3c19181c10cb60a4439580c300810cde1278a188573006c0bf81ab026606bc15c854b0ada1e943d387af1cc2399437c914d066e0b6c06782a300810cde83d82cf9342098c4d642b9835e) (ReplayFast.packedGroup 6 0x9244d591690a9e15b43d28e6114a20e6c3bd8fad0ce204dc0128a2e81df00cc07789ab01f228da080c23f0f4d03e60c8895e81df002401989ab0a9e15b43d38e65146e41bc072c61b0055017e0bf85ec806700cc02f877f146d001631b800480bf41e402f40a587fe15b2043c3991dc618e47b786730cb6198487d810d01dd01be55885071569017e0008033049a0e6408c4033806601bc5124033a0f20004019806f071600640688565094e3e740808968806700040378033071603442b284a71f3a18dc02f8ee314f245dc53e405f8aca034425386311f3a17c41b48171011a017a019c56106d201bc0c6817101a2129c31881691f3a101402d86370a6600cc04380b103023d4c23782f5055203e2043c9f713fa15341fb406f8012021c037802312bd01be043811f00de02942b383af01a2129c318905307fa04dc52488070f4a1e4c3bc8a4480df052c09c83a701a2159425381810c6206848298f9d0be201bc0a291370c9a02ac30b846f21fe0fb4072413981a215942538f9d0c6e457c09c414b8a8205c406885650886129c0c086311f3a3aa42f884cd0841047e043814b0ac20344253811f0c61052e8a0856102e203442538f9d02d218dc8af805b0a6604e67718a3103fe291a043d079010d04961498950814b0ebc35c8541014a061a08cc0d10aca129c7ce81018c6e3b8a043c009010e02c406884a7055203ea043c08707021bf40044087810e00240688565094e3e7431b89510716098c3b087fb0d92264a043c36b0012017e2b280d10716063422184a7092618dc0198ee3143900ce1c58293043a098c3e687610ec61d1408087131eba4364043803304e209cc0d2805e820305ac080875682270e2c85a40f78a960e2409c40dd82da04ec12d818f04be09743a940c3871a0c22006c2ad00190236841842707a100360068ab880fb110c2a08ed51e9e3bf2006ca7f05520c7c03e800d05460a4400c83bb0ec63994389876106ca286c5268991071608740b58fe3011a29aa03ec00d05220aa4151807d06ca26a41dc87630056186c54b407d86ca26a41dc87631cca1e5c39f871306ca286c5268adb132208742a08361031500be2a281a6805b151405a400d855a29fc151800d0dc60a44154814b1f3233cc017831f14122ab451a8abb005a0db4778821d07320492017cf9906e21b043fc86f903122ae2016ca09005a2ab2006d079001a1b7488c800d8552052c7cc800d0412182c0f980dd023100361548f9902960a8c03e80ed01e200340fd81e702320ea434380f7018614340de400d85523e640a582a300fa03b4078811302321a1c713815102ea03dc3548d151b7e3864712802f0bae00320bad139023105467cc8dea82270aa415181a880fb01f40a582a90412182c0f9811301bb0ea43438fdd01b9044e7cc811880fb0aa403e8f990522044a03ec1a91f32052c03e80f302a2158c6f5827f029211f40d541518952030a08cc27f1bd501f60d48f99029601f407b808103e2020c6f5827f07521a1c7ef830d057643fc01340f79f3203dc55c831f13f229cc22d8a2281ef392c724841f1a4501f6061808500f9030e5068a3b157e116c552407d8a1a052c7cc81a902a201f43438e2707520bc436286a90a2606f40ee80f7037e12347a38155057e158c06181490b52122c08c81750bae21e43dd87dd0cf2194471241bf9bd634540b08d8e82eb34c40b18d7e8233392c6bc8d231c8a05d42eb8118837b0854188830d163a0aec21f81af80ee055203ec07d0a1a26fc0ab8d8e82a344e40a841ab9c32345420b8e0483530cac0a8cab902a2278a016ca35043a00b20bac9f914e6288c0ba8a6480fb273c0b68a0d14da2a2c51d807d1549052e154858e815302a45d340c181c63b6205fc0d301820a2202fc05f059602fa064c3a7019206640d480fa814b0ebc0688199014a052c0d4c1450155069e05a904e830303442b284a71f3a053c31840d9819e1f442b2886b0886129c249814b028a18c40558feb01b23bf41f6818083430e9c06885650332110c25384930296051431880ab029e22920cec3f108d9062e11b81bd046906261da87ef071e293a0c3c56502e2110c0688199094e14e418a8526814b129c0528efc82ff02ec2d5412b8ac6034c09540b58aba02bc0b78443094e02d42cc412b8c9604aa0a8c16d02a103d61c7876a807b00f407a4151949a286c53f807d153905261d490568267088487f412d834e06a43ab4125858a1fb200ac34b0029044e8988edf05de1a1c2c789bf05463672061c68701b902661c787110e26071462f408d85921d5a03fc38116ee0484096818880fb0e2c18c82b10c5e084a029c0bb11290106639910c80731b542ac8ee70d7205bc29f81871f5611e427740158db63bdc45d853f0ace0ebc35c8ed9090e0d8a007c31b061500260298041000200a400d807d013200241c086b9075e159c01c8f8319ca3b6400a800f0d7a1ac4074808d1dee0e8c5cf40098012152c03f83cf027220344dd4009951e2aac4e9800906d6054204cc09900fa030c40387af0df200a43bb8aae818700a40208a90813301f400080290036260c83c813280fb014c124800080a7014c83c800080a7010400d8157000200a403e80c30226014c03f83cf02920262089c13f027a26ea061ca5522d226ca04cc54b06ca02da03fc1a11389)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c055815280df183c199402d94a20086004812b004200cc00d89b700360084012802d071605b42a7819106d602540fc8a7b077e1a141d4856d0872456419c82d90ebe0c5c12e813708aa0d02016c021004a00cc0ac86b90012006c4d8854f012a298c2b1868501b629841fb8965005a1a3c0994063803a299a010c06f20f2018c0108811071606444d5406380421824004815900c6036c55a406380420b0c0ac8062804341e4010406f82560022010c0090256008403780b50012021c06d898c816b152c2cf80e91271021e0da898880df05644bc8021a0f200240578021016a01bc161859f010d01be0048545015e02d40b782c30256158c01580f9226a186c3478f4f20de04cc0a487f90d0a1be403740b5818a141c06286850abe002416180b502671514057816f005603e489a904f1e9e427205ac0c50012151435c80b4818b41e400480af004205640628009058615b43d38e650a8a02bc0b7802b01f2186c8ab904e825b06d455840f9a26a0be407c412581ca022a091c09514f5044e7518008820710cc7d641018e260c0a035c06b02a903de1d090b281df111c02cc115023625d2010c02100b103a618f838b0871033e83c80330c12264c232907b077d032606782a5019102ce2a5856d0f5e1be405981ca81631824058854b0ada1ebc37c860904ee0eb449f40b192f6167c4a2408d84d64492031cab11fe2299a029c39b1cc21fec0098195224a1ff402940218ac602c425385412106008443286270156018c7ce8647028202341ab8666805f129c01740a18aa2040a010c5410041027e1c680a080370b0c00d407d813e04ca02cc56308861504253802100b201f206ac54f024a15b2062c54b0a9e272205bc54d016d021e4ec8087136d02f63388637062e0a440db40b7871e02da055c4a700b102861cd839714710226892863703a5000e1cd812d0005021e38c880680df0d4c5168263140501862478ab6804305cc25c80f880073eb40018b34803b0b0c00d801d0012087c14f80ee803b002403790510242007461f838102de05dc161801b22d20efc1d282b5064a089c06a806105ce089401381e105a20a2a00ec06f070205bc04382c3003600745969051021a272c4ec836b011204d44ef856d01ee1e9c0ed878f074a0ad4192913b0cb6018411280e903c2443c14581370ce20082044c0870586006c01889c1063a460c89889e4803b01bc61f80870586006c4cf808913be201c3d28793003a02ac05e408986ea021c42c82c3003609641368507006227944ec89c10a9a15b403c83950f4e187c771877b1cca17748ae82ed0d4d00762a5839f065e0e040b782b50252089c4ec80d50f0e018400e8089044a009c3388cc1221d01be08082c3003601bc05080c5131a25e41c6880c818b064455a827722d22af40918a8681430b0c00d8087020201bc2b489431396267c4ef80f7100e27043d387131cca10c40ec82a30e0e12fc761406f82020b0c00d811300de25e406280a080df153c271819107ee01ba089c0870586006c8988112826b04ac8a84101810e09241bc8135020204e44c98ae1100e45a43d3823f154104e613b898d046645a454c41019286277c4038101017904d604382490226153c09a899307ee127a09ac0870492044c1cd813522d20b6420583be826b021c12481130466141c2a783f722d22a4a062c68b053902862a78191071a0efc1aa8950811f089406284450142023a038c44300e1018615a806100860b9a093c38f1dc504967e787a681571b7405540cd9f720baa063c15f086902ae1bc911c810f0b0c0cf801a80b3150422180cd018e02ac0ce80268043152c3d287931cf2276200dc01b004a02540108033004a006c0928fff056a0cbc1bc84e300b2075409480890ce2201c7b784ad0f4d01667ff82b5073a0024197837909c6201c3d38b09010e250c15a832f03920e741bc816f0d1e088c02c8088810f27644f288070f4e399442c899f010e4572092c0210066006c12480bc81f31ae42b18494817b270403d89e480cf365c6c283c11b05008600d8025006600840338029012a0e2c40387af0df23b3c4a182910179019e0148095100e090449f40298dee0022010c01b004a00cc04a80f9100e1ebc37c8ecf1395006e01980210036049401489df15a23a8c4c682ab0a9e0de42b691690f4e019c54c4029889600a2092c0330042006c4ef8009024a285c2a7856d0f4e1c4c732915b01220fdc58f8443094e2b5c30d8ed480fb01f424941259d46263208fce650599017e02f8ee28037008408f8025003609b42838ea3072e213416c80bb026e09bc31b872f0a9e45a4093897107ee2a5208fc021006609b400d8ea3022727942a6894307ee128206dc55f0d72129c2218541026a054c11e83dd07c203340558f06817b0dfc1b587a70f5e02f416a402f8a8a00ac057825280430094019802f156a277c1b5838b22d20b640108a99026e101c570402f803600cc012811f01b600bc253811301620494767829101f602ec19c41258a9e45ea089c11303220492089c54f0225036e08f802f1286141c4ec838b1162045c18b831d0f9a036c4e080f90cb62dea08fc01b1396153c01789790a0e0fdc558402f805e143402d402f870200ba08cc0b104a103e64e58293133d03be0588e7e804b009451240b5816a1a3a012c03301de) (ReplayFast.packedGroup 6 0x46c012805e80cb154c09e84b3009e25440328a0b229a1c8437a84e90e1e1c7c3c7816508221322032c07b0dc20df401c90df143a0194502404f80f6013c1c6839b072e282c50e825513dd011e03d8511142a285c05e89510efe282c02380151439011e25988fd0142003402381da817b01ec2888a1509661454507811714d61c543c884c907c6284c03d853d0a22285408b8a6b0e2a1e442ad81710a2a12bc27a805b053102ee1cd9164816f04ec1d940b5863e046c3f540b3821a444a058c6dd004102ae1b981790475029622184a50aae06e40a7849281471634619409f898a33fc0b18d62812b188c56a4093877a2752047c9510c462612028c13d027e270201acdeb1a2a058c6b8401d8386035a006c01d0a22014453d8a77006a2a04259800d136e028483d8a58806b003483c89b6801b017c4b3800d14ce0e340288a7b006a29dc027c553027a0a5a01ac01d006a003436d8a8100be014453d855314ce0e344b388bd098604f43db8c670e3e1c8c7328803163e3f8c886860f0ca216cc1014035801a299c1c6805f12ce00740288a7b0f6e1c7c3898dc5006a29da006c05f12ce00344fd804f011e0f2c14882a5144a08744fd801d0ee229d439880a2811f024c0478a808127007435286d4811f007428586a5065229ec003867714b10036027805f12ce007415584ab001a02ec07d80910d061c4473082c115020dec1e4839d0205003600e82c115022cd438f8e650e260aac255805f12ce1a0c04880ff163e3a7c30d820120c10006000800c811700047cc408980022a7a043c00115bd01ee0008a1a80f30004569407180022642031c001153901860008ac880bf000453f805f14ce1b84000911f14fd017e0008a7f0a7e2cc44fd805f15020d9c030870314b101860008a7f00c2142c53d4061800201845128a7f0a7e2cc44fd836700be2a041cd87b70e46200c151808880c3000453f853f166227ec1b3805f15020e6c2aa8293223e12ac38183b914b21d8428585150d66014a02fc001220e29fa028c0010a1629fa027c0010dc229fa019c6eb009e0a0a016c34320bd00a60368408804b14fc5bb402180022b8a00ec00114fd006e00089e280330004526400980022b6a001cab900030074010877f0002006c2a68377014a00840048003003204bc31b812714c2150404380d914c601ec5294021800626dc00d854d00020024001827707ee29ec0438a768003000c0008966803702d4001c0210a9a022c01080030036000400c8025005201ec01683db128500b60008184805300043bf893c804b006c01080250a9a0e5418d807b005200042b68507013d00a6000843912ed00962a68001015625aa010c0030012006401080250e9e1c4c3d3856d0a92042c8a880870065000e00d8029000600048b4827700be25b2001c54f02da006412c836f01aa15b408e81110f4a1e9c00181008053006c00080c50042114200dc02d0a9a022c00d40039cc2000a00dc01b00a21dfc01440518032006c152802d0a9a0ca47fc8844803701840288063005a000400d897680c70024030854100320364000802101610186016854d00f215b202fc39b00be0022028c087001100b60048019004a00b42a08060805b00941b78009003200843048115060e035424c803301920f94028802c80c31d3c38987a70ada021c004802101b24542014c00112850096000802480370e3c1b2854d00360062000c113003a0004014815b00c60064030854d071e194c77180b71dda19c431b8317063a0a440db8a5880c7044c000806280c3000400e80b4806700840304001803200840008033015e023c37e80cb03e901860da89da806703e40da8094805b0084559806114d1006e05b86531dda02f47714019805a153400c8071003600cc2b687a70e26024a055c38f067500b6038802c813f1e9c3d787130df21d3c1d681b512e901e63d786f9075a04b2038c01b0efe01c42a6801b006601e4045d13d0e9d01e600c801b004200040388399006604bc31b86c9100a1be41d6897880e301c43bf801a80e3006400d8033036a01e40108001003600cc2b280d1025e060425380870c6201c42f8913703320e1c045898f10222ada045c0cf003501e60108ab304f6262a00cc0210002006400d40258042264a00dc0251356009400d89b7004a022c03c8009010e250c30489de8117009400d89b701f2022a03cc08b0a9a009400d8079013e26d41fb893a813f06d44ec40798012044c04f89b106d601e204fc113073200240da8125138d022e012801b004226e400481b513b6021c4f0860901663a8c4a240258116027c01280db018a02aa06dc009004a06d41b882cd0e2639943a786c101ca256a055c009010e0e6c012880d12ba044c19e8a32813f022c012802106e2027c0558960813f008404580250a9e044c04f833b1471022e00d808b0012036c04380c50245036e2a783f7059a1c4c3a78a768117022c00d80e912ce044c06d836b14cd03a613b800901d203e4043898c81f30dc400480798056186c03c40e9836a0dc44c480db801200ac30d811f0d81022e00d808b00422a04062c3770157045406a409580422b72045c397003602540048021011625a44c781b5010e262a045c009004205bc089802b0c3602d404580ab047a2ada05ac021150102ae01081b501162aca043c23d02e6)) (q (ReplayFast.packedGroup 6 0x4c000834b151a006c8788015141e27441b3831d0185006e0098ac300020d2c546897f06d20042004c01b000228f4149836b141e14448788ac312fe00040048acb06962a3400880218a162b1200ec4ab0001006e63b8013959600261b58001002627443818a8d00322b142cf8229001a090c0048a3c8033142c0004013871e00042888ac311fa00340098ac52282027454681ff12fd004e25980a120f62a32008c13f063a45fa004c31706d60264004897f0a7e08ac03f81dd00261d841318a0e8013155418b838d06d602e40be815f0326398402e8a0e800b1314063809e8007140c1fa400180064464004801100f60db40008063000a006c09d839302da000c18d82b10032037481b80670e3e055c65a826d00410066004801100f60db40008063000a006c09d839302da000c18d82b100320ab41cf86dd0042319c7d686370e3e1c843aa830121961bb2008c011000602c40008063000a006c09d839302da000c004831b0562319c7d686370e3e1c843aa837106021bb40e7826907be0062008d119000500163bf80038012000403180050032000c008802108ca0f6c0434011800a00641e3800380360044004800306ca000403187030041004600280190012000c1b2800100c60c6c8988229010d001600280030002018c1c480090636204400e400580060004031800900f60a4c05b801b00220ebc2b383890636084c3b087450ea20014043817b0ce22e7c31b802c800b1d843a280030002018c004807b052602dc00d8011075e159c1c48005005b2e347ae4011800600040318009052602dc00d802108ca00440434009801a002401683790002018c0188317055a43840108497069a0e8400d8fad02861c7c0178086806300b43ea801b065e0de400082491b0a00840ab8fad0e3e125c1a6802f961201c47518038805b00040318137027604fc00d80f7010d0026006800306d600bc0048087005a0004031831d045241e400d40098006000403187770062000c1b5800100c60c743b087630eca1c4c732870f0022006c09d913100323a34157850700123714038838102ce04345e982e88063000c1b5800100c600843818011003500be198800c805b00040318003063a008433b855100810076038800100c602b48428383030602cc0044001803a0034000800320f6022400d4001a0f6006c01680210aaa015400c839706560e7400e800109e201c40068059026e0732016c32b073a007400084f100e2015400c907b003600341368855010d007600e907b00350076045800306d60ad4195838d003a01c404680a7229a008437180871f5a37bc345813702be0c145358099003100760458003071a04a4004801d010e45341e68e610ce21d84115829d00f6098c00c401d8116000c1b5832b003a0084345803100322c4c01786c100f6186c05682a9015201f401683d5210100be0458003025200c400c845b0a1a00bc032401d870205bc15a90330d2210dc7ef85f30c2e10f400e82e6814f022c001838d056a0cac046914d010e10dc33f81410c96072400c8c0500f6043414987cc811b1c7c7308b0900ba0dfc03d408b81161b74053408b8042022c3bf801a8117430c154807b046607bc0388e651d463bc40074059865600340008371045a006c0b6808b073a13c402a807100321d3c1cb84e10e22008402c8e610ff615543458195061e0abc0468756811708b400d800d0006022618f836b04520b4c04385070011016603880210036003405d808680ab0c9c1cf82a507860d1c17f404f8a7a110c0d1403f81de01644b2403d801a045402740118efe000c068803d0fa20034031835d02622044004801100e100f683c803d01a21f443bf8003007e0c74031403f81a21f443bf80030112027401f817100e208f44588008807f03443e8877f0006022404e80710116075a01ec07d01a20aa43d58767069e051c0a68055007e00f2017cc3f005d017e02f8391093a151a03ccd8f1a2a05746b8405f8722017c20d840d1a59017e69484151c9d00e6038832f0072066c15580ad21c900e613680210aaa0e6c1bc832f22420064007807102da022c03d858f06ea3bc410e80df0fda1fe43ae8e610ff61b1c12583bf02760bcc0cb8265055a38ea007c07900ca2abc0078ad500be0de40628ad1007227541cd86e121be2a4433b8511079a2b3a02fc079016a0194557813722e6275409e805e816b019455780790dc2003c56a803913aa15541cd800d00ca2abc03c81cd130a0df47d687210eaa017c0078ad500ca2abc1f990df152100e6032877f155d003e05a800d00ca2abc03c80bd22e604dc01c89850192003c54840c980ca2abc77080bd80f201945578039130a1b5433889d5016a00343a787110ea20a341a58a90816b01941248aae80cb01e405e80b500ca2b546e287111cc20314568914d20f22752062c50b00f102d64c2806515aa441c03c406580f201944ea816d0aaa03144c2853f0a1614445688acf027a453405a84b30e3e1c8400686f500fe13a41fe91290e99031603c850b0a222b44567851f2299019603c8065130a0da483d8a91063a1d9c09b917f017b1444567406580ca41ec5484065863a01e48678a4121e2284c149836701ea017e2858ad0809f003408d898880830e3c0204047942e01ec28a8511141e2854023899f009e254403d8065021a) (ReplayFast.packedGroup 6 0x4c03480390462117488482eb001a00f4832805480d701ac44c801900e501d6005821080e705c40ab8bb1170e057c5f4406b82e605c4053802f21220064039848d00d605542e18075042901ce1a88357061e1a7c608401380264332008c047129a01ca004c07b0022002402e8da080830074005804080e7012c03b8073008b01fc23b80888003019c0328d7b1afa01b402280008113011c29c40858512098486b8e3c8003026c0004081810237ea041cde71bd2019c6f140819c26019c70e407b9a0e340c0338d0880e7042423f84fd1d11008e00e800b085e008c00c840900da01cc07e402380f61abc011407b80663f82001c00b1ffa06c407e400180060002011c023000100b60168000809f013c0004079851e0002038c10f000101a62ba800080c715cc00040578afa0002029c57b000101362bc8000809715dc00040498a7a000201dc03b00da012201dc00100b600ec75c804901c23fac4374017802e0002024c0010a7a44d407081b880770004257853d0016155c01d81b901c201a41538088807700042ab806d045e015c1534035800237dc01d810d1c1e38642d780670a12012403c80351a2a006c0e88dcb08ea03f2024c067085a381412b80e11aa500862378020808f0234000403f9eca0002019c00b008a012c07f40238af6018200bc0af0132002e0008511001600641568ab5002e0064005807b13bd005e0008033007e3ddc07680f1004600641548291071a14fc28a833104fa0b7c00b831d008e0d9c7a687610ec63994024855500a6076a024c0950d8100fe00682d30032002c56b4033854600fc03d801900160af4148803315ad00fe0058019055a2ad2019c36b07721d8c38981c7131900ae68680671a250096015802500e2019c690402b9c82347c0048e46802f342c00b8de6804b347402e8e42802f01c46f140119b4e01c46d1400b89c60aa414880110016005c050914d008e39841b3803e802f00ac00085150a220aa400b800b0b1e004409e84e300f600946c7848d19563be401a402580f6000401282df0242363c0d780628057000428a85110552005c005858f01da03cc1508f770056383c6fb806704163862015c00b0022138c15480a1011e4534023871f0e262cfc007400b805e005c271802b0016000401184af0a7a0aa43b891150a2a3ae435786b30d523c0c0768049003500ae00080170046138c01580330ee2145435986a9212201260668fea8067138c005c001095e14f4154886f01c6034c005402b806600ac008813d055a18dc0248c67157901260088291229a0dac730803f8ec2427a019c1ad000100ae00085590db61dd4271807b00020d2c0ab8011027a0aa42c7802b0142363a015c2a9002e163c01984e300f600041a58157005e004409e802b1b1d00ce000853f1eee03c413e402ba29a1c7c389808f1b8a45aa00bc017055a0a4400880010092144401f8978802f0a8c14880110092138c019801700560282019c0010a7e0aa42c784af015e002e13e85150a22002a00bc02f00020044154813d09c6145401984ab223e00ac35986af051e00d400d80170ffa102410a858d009900ce000807b01da03cc1058f71167236a46d9806700663692024c36b01860c7c006403f855a00fc09e85530002459c535839b07261c54040879100922acc1a58a8481030ab4154800112ca27cc5348373069600bc5298a611de63c840e340118022000403d800d0a5a14444ec401180f60ab44e5801100f60cc404082b5128601ec15480010522008c596802507023ddc04989d9021a0244259906f0fe61fd43c887410996132432d82e7036608e44cd85150029020603d82a900020a444a1853f00463ddc04980f104fa0f9c418401181020ddc03d8001052214444ec81c700221c4c3b182a31dfe27041a59152810301ec15689ca801714f404087090506028c00584090359018e68a8df700c6381203dc001095641ec045800f010600041488511014a025c03d835d21b213740428713063a03043b18eff154101ee041808b001e025c0cf82ad052228dc55880a1043a01ea042c0850f6902961548038810b0004288808b001e0aa404282a10565022e045800081070aa4041803980720002041c0010106022e83c808a8107029c04182ad12f2067c4af845b001d020e000855b0a7e020c0f480a50a22142c357828f0152006c07380ed0fb502a603b87ab01a214bc26840a78a2a0002052c00120062214071820681430ab41548a0b0c46003a001c4230006102202fcdff1c2e017c705409fa1520a8407f406180c2027c6fa805f1c05027e03380651be1027632a86b680c338046f980611c190266257853d0a220222045c08b011b145402d408b8aae05c40cf80d11fee12942218f9d009e0294813859d0d31022689a88651e2203fa020c21704321ff40204087894a0002041c0010a7e156c07880eb0fb5020674a8fda80ff155c000407d8be244da03dc1170155002620e800880e3106c004406788320022032c4130011018e208800880c3103c004405f881a002202ec41f00110166154811880ab2ac40068ff112f10106848801a8073142c02340318ee20002017c511000100b628885770ae6426a013c0830102009a010c01f001d006e21f805f001100561f180098012217c03040138dc20002004caa70002144400080210012))) (q (q (ReplayFast.packedGroup 4 0x6053800700b60002003c0a7002610ac00c9161005e002c0fb80070081002e00980a722c216347b6802f1f6a10ac02686b70cde00643fe81bb085e0854003c0a70032004c03e80111efe003407080208003029c009807f005e3db4793894d090a14e422084490002029c00980111f6a006403e80711eda45843fe800d005e16342e9800b017e09845228a511492003c25980150aa202146af8c991c6e41dc0f14001802e029c009842b003245843fe800d0016009c108842f000e003c082801f000235fa00fc44f1ad5001e0538013002210ac8b085d3003201f47da87fd001a07f4217800f00461aa4144801f010200dc40e8007006a194445082e48047004c008803e802f029c009842b003200bc0204005800a005c001c0a70032004c0258002802f0014357807f003a015a002c013001a029c00b8009000a2ec4023804b00c6014c00c802f08ee011401681070982027200bc01d014e004c00c80290ba601b47f58313002e1ff40538039014e008c0198dae807336c40338db48047029c35480230066369c6d68d9b1b5636a42d78651034a01bc27f403380ce363200bc00d1b0d004e00e800d014e0184357805e801b0074053802f001a005c03c400d814e00bc005809f009200fc00580a7005e027c01990f91cde424402c805b00d6) (ReplayFast.packedGroup 2 0x854021804e8007000400680a7003200ea000c00d014e006401780130ffa0004002800700960134001800b062600a435b85970b1a19bc008808302be003c6b5401185c601d2007ce2100ce385a005c02502c200ac6884007803a001c34f803e800f029c00c80130ffa000418880050ece014454c813b13bd)) (q (ReplayFast.packedGroup 1 0x7400086b30d6a029c70b8e2100ca382a000c001010e000400186af0061000e000800d014e0064017800300361ff4002800b001100164a68f6d1e4e) (ReplayFast.packedGroup 0 0x7400086b30d6a029c00c802f0006385c710806700ba37fc1178d188007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27469 : (runProg 6 (evenMask 217) (s27469,get4 s27469 0) p27469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h16 h46 h56 h62 h64 h72 h76 h80 h84 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),Z5445,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1789,(R (R Z6330 u16 16) u80 80),Z1789,Z1789⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7453 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4350,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1193,(R (R Z5649 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z6500,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u1 Z414 1),Z4603,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z5990,Z1381,Z1381⟩,⟨Z2241,Z6766,Z2241,Z2241⟩,Z3357⟩,⟨⟨Z715,Z5158,Z715,Z715⟩,⟨(R u93 Z1532 93),Z6170,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4162,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5512,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z6366,Z1845,Z1845⟩,⟨(R u62 Z2751 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4405 u56 56) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u84 Z1232 84),(R (R Z5704 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6548,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u124 Z3085 124)⟩,⟨⟨Z491,Z4676,Z491,Z491⟩,⟨Z1440,Z6036,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩,⟨⟨Z776,Z5221,Z776,Z776⟩,⟨(R u93 Z1582 93),Z6212,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),Z7354,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,(R (R Z5555 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R (R Z2812 u39 39) u56 56),Z7689,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4455 u56 56) u120 120),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1304,(R (R Z5757 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2133,Z6590,Z2133,Z2133⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z524,Z5067,Z524,Z524⟩,⟨(R (R u29 Z1483 29) u61 61),Z6082,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2360 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3531⟩,⟨⟨(R u84 Z923 84),(R (R Z5254 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1650,Z6254,Z1650,Z1650⟩,⟨(R u113 Z2550 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4250,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,Z5601,Z1155,Z1155⟩,⟨Z1962,Z6456,Z1962,Z1962⟩,(R u62 Z2963 62)⟩,⟨⟨(R u72 Z380 72),Z4518,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1350,(R (R Z5859 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2187,Z6660,Z2187,Z2187⟩,(R u124 Z3309 124)⟩,⟨⟨(R u12 Z573 12),Z5114,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),Z6128,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z7148,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3614⟩,⟨⟨Z979,Z5302,Z979,Z979⟩,⟨Z1712,(R (R Z6298 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3954,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1033 84),Z5459,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1815,(R (R Z6340 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4355 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1197,Z5662,Z1197,Z1197⟩,⟨(R u103 Z2021 103),Z6518,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z4607 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5998,Z1406,Z1406⟩,⟨(R u108 Z2273 108),Z6773,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3382⟩,⟨⟨(R Z721 u80 80),(R (R Z5174 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R (R Z4174 u56 56) u120 120),Z35,Z35⟩,⟨Z1091,Z5522,Z1091,Z1091⟩,⟨(R u108 Z1849 108),Z6384,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2779,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z285 72),Z4422,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5718,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6556,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z504,Z4690,Z504,Z504⟩,⟨(R u124 Z1446 124),Z6046,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z6842,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5230,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z6220,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z7372,Z2522,Z2522⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R (R Z5573 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6428,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),Z7707,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z331 72),Z4472,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1317,(R (R Z5779 u56 56) u120 120),Z1317,Z1317⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6600 u64 64),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z554,Z5089,Z554,Z554⟩,⟨(R u93 Z1487 93),Z6092,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R (R Z7069 u16 16) u80 80),Z2382,Z2382⟩,Z3546⟩,⟨⟨Z927,Z5262,Z927,Z927⟩,⟨(R Z1656 u80 80),Z6262,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2554 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4315,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,Z5607,Z1161,Z1161⟩,⟨Z1969,Z6464,Z1969,Z1969⟩,(R u124 Z2976 124)⟩,⟨⟨(R u72 Z386 72),Z4534,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1356,Z5958,Z1356,Z1356⟩,⟨(R Z2211 u44 44),(R Z6672 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3319⟩,⟨⟨Z618,Z5126,Z618,Z618⟩,⟨(R u29 Z1503 29),Z6136,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R (R Z7191 u16 16) u80 80),Z2435,Z2435⟩,Z3618⟩,⟨⟨(R u84 Z1017 84),Z5419,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1737,(R (R Z6306 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1037 84),Z5474,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1822,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4370,Z247,Z247⟩,⟨Z1201,(R (R Z5676 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 Z2026 103),Z6528,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3044⟩,⟨⟨Z465,Z4620,Z465,Z465⟩,⟨Z1410,Z6012,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3451⟩,⟨⟨(R Z746 u16 16),(R (R Z5183 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z6192,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4188,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,Z5531,Z1111,Z1111⟩,⟨(R u108 Z1855 108),Z6392,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z289 72),Z4434,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1255 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6570,Z2083,Z2083⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z509 u76 76),(R (R Z4718 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6058,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2323 109),Z6869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z6234 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z7376 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4227,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1144,(R (R Z5583 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1937,Z6436,Z1937,Z1937⟩,⟨(R u49 Z2895 49),Z7742,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4487,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1327,(R (R Z5803 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2171,Z6614,Z2171,Z2171⟩,Z3255⟩,⟨⟨Z558,(R (R Z5098 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1491 93),Z6108,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3572⟩,⟨⟨(R Z957 u20 20),(R (R Z5273 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6276,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,Z5619,Z1170,Z1170⟩,⟨Z1974,Z6478,Z1974,Z1974⟩,Z2999⟩,⟨⟨(R u72 Z395 72),Z4550,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1360,Z5968,Z1360,Z1360⟩,⟨(R u108 Z2219 108),Z6680,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5137,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6148,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z7197 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u84 Z1021 84),Z5430,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,(R (R Z6312 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1041 84),Z5498,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,Z6354,Z1830,Z1830⟩,⟨Z2731,(R (R Z7474 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z268 u8 8),Z4384,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z5694 u56 56) u120 120),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2030,Z6537,Z2030,Z2030⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u12 Z473 12),(R (R Z4658 u56 56) u120 120),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1414,Z6024,Z1414,Z1414⟩,⟨(R u45 Z2302 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3456⟩,⟨⟨(R Z771 u80 80),Z5211,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),Z6200,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z7323,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4204,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,Z5541,Z1118,Z1118⟩,⟨(R u108 Z1859 108),Z6408,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2802,Z7608,Z2802,Z2802⟩⟩,⟨⟨Z298,Z4451,Z298,Z298⟩,⟨(R u93 Z1287 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6582,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z513 12),Z5059,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1470 29),Z6066,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3505⟩,⟨⟨(R Z907 u20 20),Z5246,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6244,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4237 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5594 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z1949 u46 46),Z6444,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2942⟩,⟨⟨(R u103 Z342 103),(R (R Z4498 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1344,Z5842,Z1344,Z1344⟩,⟨(R u108 Z2177 108),Z6624,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3263⟩,⟨⟨(R Z562 u76 76),Z5106,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z6118,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3591⟩,⟨⟨(R u84 Z967 84),(R (R Z5294 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4332,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,Z5637,Z1183,Z1183⟩,⟨(R u103 Z2006 103),Z6488,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u72 Z402 72),Z4588,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1370,Z5976,Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z6696,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3339⟩,⟨⟨(R Z692 u16 16),(R (R Z5144 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),Z6156,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2473 108),Z7243,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3642⟩,⟨⟨(R u84 Z1025 84),Z5438,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1762,(R (R Z6318 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1030 84),Z5448,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1796 103),(R (R Z6332 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7455 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4351,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1194,Z5654,Z1194,Z1194⟩,⟨(R u103 Z2015 103),Z6504,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u1 Z420 1),Z4604,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1383,Z5992,Z1383,Z1383⟩,⟨(R u108 Z2269 108),Z6769,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3359⟩,⟨⟨(R Z718 u80 80),Z5159,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z6172,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5516,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1846 108),Z6368,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2754 62),(R (R Z7479 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z281,(R (R Z4406 u56 56) u120 120),Z281,Z281⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5710,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u103 Z2057 103),Z6550,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z492,(R (R Z4678 u56 56) u120 120),Z492,Z492⟩,⟨(R u84 Z1441 84),Z6038,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2316 109),Z6834,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5222,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z6214,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),Z7356,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,Z5558,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6418,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2827 103),Z7691,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4456 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1307,(R (R Z5770 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2136,Z6592,Z2136,Z2136⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z531,(R (R Z5069 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1484 93),Z6086,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3533⟩,⟨⟨(R u84 Z924 84),Z5257,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1653 u80 80),Z6256,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2551 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4251,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1157,Z5602,Z1157,Z1157⟩,⟨Z1963,Z6458,Z1963,Z1963⟩,(R u62 Z2965 62)⟩,⟨⟨(R u72 Z382 72),Z4519,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1353,(R (R Z5865 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2189,Z6662,Z2189,Z2189⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u12 Z579 12),Z5115,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1500,Z6130,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3615⟩,⟨⟨Z980,(R (R Z5303 u56 56) u120 120),Z980,Z980⟩,⟨Z1723,(R (R Z6300 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1034 84),(R (R Z5460 u56 56) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1818,(R (R Z6342 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4356 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,Z5667,Z1198,Z1198⟩,⟨(R u103 Z2022 103),Z6520,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3035 124)⟩,⟨⟨Z455,(R (R Z4608 u56 56) u120 120),Z455,Z455⟩,⟨Z1407,Z6000,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3384⟩,⟨⟨Z722,Z5177,Z722,Z722⟩,⟨(R u29 Z1555 29),Z6178,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4175 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5523,Z1095,Z1095⟩,⟨(R u108 Z1852 108),Z6386,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z286 72),Z4424,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u72 Z1241 72),Z5719,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6558,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R Z506 u76 76),(R (R Z4694 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6050,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2320 109),Z6848,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5231 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z6222,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z7373,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4219,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5576,Z1140,Z1140⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,⟨(R u103 Z2833 103),Z7718,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z332 72),Z4474,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1321,(R (R Z5785 u56 56) u120 120),Z1321,Z1321⟩,⟨(R (R Z2159 u44 44) u46 46),Z6606,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3242⟩,⟨⟨Z555,Z5090,Z555,Z555⟩,⟨(R u93 Z1488 93),Z6094,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R (R Z7070 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨Z929,(R (R Z5264 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1657 u80 80),Z6264,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4316,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1164,Z5608,Z1164,Z1164⟩,⟨Z1971,Z6470,Z1971,Z1971⟩,(R u124 Z2987 124)⟩,⟨⟨(R u72 Z389 72),(R (R Z4538 u56 56) u120 120),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1357,Z5960,Z1357,Z1357⟩,⟨(R Z2212 u44 44),Z6674,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5127,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6138,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z7192 u16 16) u80 80),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3619⟩,⟨⟨(R u84 Z1018 84),Z5422,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1749,(R (R Z6308 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1038 84),(R (R Z5477 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1824,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z256,Z4374,Z256,Z256⟩,⟨Z1203,(R (R Z5689 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u103 Z2027 103),(R Z6530 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3051⟩,⟨⟨Z466,Z4650,Z466,Z466⟩,⟨Z1411,Z6014,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3452⟩,⟨⟨(R Z747 u16 16),(R (R Z5189 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z6194,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5536,Z1114,Z1114⟩,⟨Z1856,(R Z6398 u64 64),Z1856,Z1856⟩,⟨(R Z2785 u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z290,Z4442,Z290,Z290⟩,⟨Z1278,Z5737,Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z6572,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z510,(R (R Z4719 u56 56) u120 120),Z510,Z510⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6060,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2324 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩,⟨⟨Z883,Z5238,Z883,Z883⟩,⟨(R Z1627 u16 16),(R (R Z6236 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),Z7383,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3767⟩⟩,⟨⟨⟨Z88,Z4231,Z88,Z88⟩,⟨Z1145,Z5587,Z1145,Z1145⟩,⟨Z1940,Z6438,Z1940,Z1940⟩,⟨(R u113 Z2921 113),Z7770,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4488,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1330,(R (R Z5807 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u108 Z2173 108),Z6616,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3258⟩,⟨⟨(R Z559 u76 76),Z5101,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3574⟩,⟨⟨(R Z958 u20 20),Z5279,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z7423 u16 16) u80 80),Z2575,Z2575⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4326,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z5620,Z1172,Z1172⟩,⟨Z1975,Z6482,Z1975,Z1975⟩,Z3011⟩,⟨⟨(R u72 Z398 72),Z4556,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1364,(R (R Z5970 u16 16) u80 80),Z1364,Z1364⟩,⟨(R u108 Z2220 108),(R Z6685 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3331⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5139,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z6150,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2466 108),(R (R Z7199 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3635⟩,⟨⟨(R u84 Z1022 84),Z5432,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1759,(R (R Z6313 u16 16) u80 80),Z1759,Z1759⟩,⟨(R u113 Z2614 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4147,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R (R Z5499 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1831,Z6356,Z1831,Z1831⟩,⟨Z2734,(R (R Z7475 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z270 u8 8),Z4385,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1228 84),Z5697,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2041,Z6538,Z2041,Z2041⟩,(R u124 Z3082 124)⟩,⟨⟨(R u12 Z475 12),(R (R Z4659 u56 56) u120 120),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),(R Z6028 u64 64),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6809,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3458⟩,⟨⟨(R Z772 u80 80),Z5213,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),Z6202,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z7324,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4206,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,Z5546,Z1119,Z1119⟩,⟨Z1860,Z6410,Z1860,Z1860⟩,⟨Z2805,Z7638,Z2805,Z2805⟩⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨(R u93 Z1292 93),Z5746,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6584,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z518 12),Z5060,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1471 29),Z6068,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩,⟨⟨(R u84 Z920 84),Z5249,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6246,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4238 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1149,Z5597,Z1149,Z1149⟩,⟨Z1951,(R Z6448 u64 64),Z1951,Z1951⟩,Z2946⟩,⟨⟨Z343,(R (R Z4499 u56 56) u120 120),Z343,Z343⟩,⟨Z1345,(R (R Z5843 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u108 Z2178 108),Z6654,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z563 u76 76),Z5108,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z6120,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z7099,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3595⟩,⟨⟨(R u84 Z968 84),Z5297,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6293 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3849⟩⟩,⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨Z1184,(R (R Z5639 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u103 Z2008 103),Z6494,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4594,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1374,Z5980,Z1374,Z1374⟩,⟨(R u108 Z2225 108),Z6704,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3351⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5147,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1528 93),Z6158,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2478 108),Z7252,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3645⟩,⟨⟨(R u84 Z1026 84),(R (R Z5439 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1763,(R (R Z6320 u16 16) u80 80),Z1763,Z1763⟩,⟨Z2626,(R (R Z7450 u16 16) u80 80),Z2626,Z2626⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),(R (R Z5450 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1808 103),(R (R Z6334 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7456 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4352,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1195,Z5656,Z1195,Z1195⟩,⟨(R u103 Z2016 103),Z6512,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4605 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨(R u108 Z2270 108),Z6770,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3373⟩,⟨⟨(R Z719 u80 80),(R (R Z5161 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6173 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2495 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4170,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z6378,Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R (R Z7480 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z282,(R (R Z4408 u56 56) u120 120),Z282,Z282⟩,⟨(R u72 Z1235 72),Z5712,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 Z2058 103),Z6552,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z502,(R (R Z4679 u56 56) u120 120),Z502,Z502⟩,⟨(R u124 Z1443 124),(R (R Z6042 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6839,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5226,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z6216,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z7357,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1136,(R (R Z5568 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u109 Z1906 109),Z6420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2829 103),Z7700,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z329 72),Z4470,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1309,(R (R Z5775 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2156,Z6596,Z2156,Z2156⟩,Z3211⟩,⟨⟨Z550,Z5072,Z550,Z550⟩,⟨(R u93 Z1485 93),Z6088,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3536⟩,⟨⟨(R u84 Z925 84),Z5259,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1654,Z6258,Z1654,Z1654⟩,⟨(R u113 Z2552 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4313,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1158,Z5603,Z1158,Z1158⟩,⟨Z1966,Z6460,Z1966,Z1966⟩,(R Z2970 u60 60)⟩,⟨⟨(R u72 Z383 72),Z4526,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1354,Z5954,Z1354,Z1354⟩,⟨Z2209,Z6666,Z2209,Z2209⟩,Z3317⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5116,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),Z6132,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7188 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3616⟩,⟨⟨Z988,(R (R Z5309 u56 56) u120 120),Z988,Z988⟩,⟨Z1735,(R (R Z6302 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),Z5468,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1819,(R (R Z6344 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4366,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,(R (R Z5668 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u103 Z2024 103),Z6522,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3038⟩,⟨⟨Z459,Z4618,Z459,Z459⟩,⟨Z1408,Z6008,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3385⟩,⟨⟨Z724,(R (R Z5179 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1556 29),Z6182,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4176 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,Z5526,Z1107,Z1107⟩,⟨(R u108 Z1853 108),Z6388,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z287 72),Z4426,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5720,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u72 Z2069 72),Z6560,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R Z507 u76 76),(R (R Z4695 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u84 Z1450 84),Z6054,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z6850,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z6224,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z7374,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,(R (R Z5577 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1931,Z6432,Z1931,Z1931⟩,⟨(R Z2835 u120 120),Z7733,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4476,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1322,Z5796,Z1322,Z1322⟩,⟨(R u108 Z2164 108),Z6608,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3244⟩,⟨⟨Z556,Z5093,Z556,Z556⟩,⟨(R u93 Z1489 93),Z6102,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3555⟩,⟨⟨Z934,Z5267,Z934,Z934⟩,⟨(R Z1658 u80 80),Z6270,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1165,Z5612,Z1165,Z1165⟩,⟨Z1972,Z6472,Z1972,Z1972⟩,(R u124 Z2988 124)⟩,⟨⟨(R u72 Z391 72),(R (R Z4539 u56 56) u120 120),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨(R u108 Z2217 108),Z6676,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3321⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5132,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6140,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z7193 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u84 Z1019 84),Z5425,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1751,(R (R Z6309 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2605 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),(R (R Z5490 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1825,Z6350,Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z265,Z4376,Z265,Z265⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5692,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2028 103),Z6534,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u12 Z471 12),Z4654,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1412,Z6016,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3454⟩,⟨⟨(R Z748 u16 16),Z5208,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),Z6196,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4198,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,Z5537,Z1116,Z1116⟩,⟨Z1857,Z6402,Z1857,Z1857⟩,⟨(R (R Z2786 u120 120) u126 126),Z7570,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z291,Z4448,Z291,Z291⟩,⟨(R u93 Z1281 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6578,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R Z511 u76 76),(R (R Z4720 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1468 29),Z6062,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩,⟨⟨(R Z905 u20 20),Z5240,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1628 u64 64),Z6238,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2528 49),(R Z7387 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4232,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5589,Z1146,Z1146⟩,⟨Z1943,Z6440,Z1943,Z1943⟩,(R u113 Z2927 113)⟩,⟨⟨Z340,Z4490,Z340,Z340⟩,⟨Z1335,(R (R Z5813 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u108 Z2175 108),Z6618,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3260⟩,⟨⟨(R Z560 u76 76),Z5102,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3575⟩,⟨⟨(R Z959 u20 20),(R (R Z5281 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4327,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1180,(R (R Z5621 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1976,Z6484,Z1976,Z1976⟩,Z3016⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4568,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1368,(R (R Z5972 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u108 Z2222 108),(R Z6688 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5141,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6152,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u108 Z2467 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3639⟩,⟨⟨(R u84 Z1023 84),Z5434,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1760,(R (R Z6314 u16 16) u80 80),Z1760,Z1760⟩,⟨(R u113 Z2615 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z6358,Z1834,Z1834⟩,⟨(R u62 Z2742 62),(R (R Z7476 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z275 72),Z4388,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1229,(R (R Z5698 u56 56) u120 120),Z1229,Z1229⟩,⟨(R (R Z2052 u8 8) u39 39),Z6540,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u124 Z3083 124)⟩,⟨⟨Z476,(R (R Z4660 u56 56) u120 120),Z476,Z476⟩,⟨(R u12 Z1419 12),Z6030,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2313 109),Z6829,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R Z773 u80 80),Z5216,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z6204,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z7338,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4207,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5547 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u108 Z1862 108),Z6412,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7644,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4453 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6586,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u12 Z519 12),Z5061,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),Z6070,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3527⟩,⟨⟨(R u84 Z921 84),Z5252,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6248,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4239 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1151,Z5598,Z1151,Z1151⟩,⟨Z1957,Z6452,Z1957,Z1957⟩,(R u62 Z2952 62)⟩,⟨⟨(R u103 Z344 103),(R (R Z4500 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1347,(R (R Z5849 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2180,Z6656,Z2180,Z2180⟩,(R u124 Z3297 124)⟩,⟨⟨(R u12 Z567 12),Z5109,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z6122,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7110,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3596⟩,⟨⟨(R u84 Z970 84),Z5298,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6294 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4336,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1187,Z5642,Z1187,Z1187⟩,⟨(R u103 Z2009 103),Z6496,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4596,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1376,Z5982,Z1376,Z1376⟩,⟨Z2230,(R (R Z6749 u16 16) u80 80),Z2230,Z2230⟩,Z3352⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5148,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1529 93),Z6162,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),Z7260,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3649⟩,⟨⟨(R u84 Z1027 84),Z5442,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1765,(R (R Z6326 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2628,(R (R Z7451 u16 16) u80 80),Z2628,Z2628⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3922,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1032 84),Z5453,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1809 103),(R (R Z6336 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7458 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4354 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1196,(R (R Z5659 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u103 Z2019 103),Z6516,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z4606 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5996,Z1400,Z1400⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6771,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3375⟩,⟨⟨(R Z720 u80 80),Z5164,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,(R (R Z6174 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2497 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4171,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z5520,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6382,Z1848,Z1848⟩,⟨Z2770,(R (R Z7481 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z284 72),Z4418,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u84 Z1238 84),(R (R Z5713 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6554,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,(R u124 Z3089 124)⟩,⟨⟨Z503,(R (R Z4680 u56 56) u120 120),Z503,Z503⟩,⟨(R u84 Z1444 84),(R (R Z6044 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),Z6840,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5229,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z6218,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z7371,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4214,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,Z5571,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6426,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2830 103),Z7706,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4471,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1316,Z5778,Z1316,Z1316⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6598 u64 64),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z551,Z5088,Z551,Z551⟩,⟨(R u93 Z1486 93),Z6090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3545⟩,⟨⟨Z926,Z5261,Z926,Z926⟩,⟨(R Z1655 u80 80),Z6260,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4314,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1160,(R (R Z5604 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1968,Z6462,Z1968,Z1968⟩,(R u124 Z2975 124)⟩,⟨⟨(R u72 Z385 72),Z4527,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,⟨(R Z2210 u44 44),Z6668,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3318⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5123 u56 56) u120 120),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1502 29),Z6134,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3617⟩,⟨⟨(R u84 Z1016 84),Z5418,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1736,(R (R Z6304 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1036 84),(R (R Z5469 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1821,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z4368,Z244,Z244⟩,⟨Z1200,Z5674,Z1200,Z1200⟩,⟨(R u103 Z2025 103),Z6524,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3043⟩,⟨⟨(R u12 Z460 12),Z4619,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1409,Z6010,Z1409,Z1409⟩,⟨(R u108 Z2279 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3434⟩,⟨⟨(R Z745 u16 16),Z5182,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),Z6184,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4187,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5528 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1854,Z6390,Z1854,Z1854⟩,⟨(R Z2783 u120 120),(R (R Z7486 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z288 72),Z4427,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1254,(R (R Z5721 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u72 Z2071 72),Z6564,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R Z508 u76 76),(R (R Z4696 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u124 Z1452 124),Z6056,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6857,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5235,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z6228,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z7375,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4226,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,Z5580,Z1143,Z1143⟩,⟨Z1936,Z6434,Z1936,Z1936⟩,⟨Z2893,Z7735,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z334 72),Z4486,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1323,(R (R Z5798 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u108 Z2166 108),Z6610,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3246⟩,⟨⟨Z557,Z5096,Z557,Z557⟩,⟨(R u93 Z1490 93),Z6106,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3566⟩,⟨⟨Z936,Z5272,Z936,Z936⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4319,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5613 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1973,Z6474,Z1973,Z1973⟩,(R Z2997 u126 126)⟩,⟨⟨(R u72 Z392 72),(R (R Z4540 u56 56) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1359,Z5964,Z1359,Z1359⟩,⟨(R u108 Z2218 108),Z6678,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5134 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z6146,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7194 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3632⟩,⟨⟨(R u84 Z1020 84),(R (R Z5427 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,(R (R Z6310 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1040 84),(R (R Z5495 u56 56) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1828,Z6352,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,Z4378,Z267,Z267⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5693,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2029 103),Z6536,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u12 Z472 12),Z4656,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1413,Z6020,Z1413,Z1413⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R Z6791 u16 16) u80 80),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3455⟩,⟨⟨Z750,Z5210,Z750,Z750⟩,⟨(R u29 Z1567 29),Z6198,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4203,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1117,(R (R Z5538 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u108 Z1858 108),Z6404,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2787,Z7589,Z2787,Z2787⟩⟩,⟨⟨Z293,Z4450,Z293,Z293⟩,⟨(R u93 Z1286 93),Z5742,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6580,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3100 124)⟩,⟨⟨Z512,Z5058,Z512,Z512⟩,⟨(R u29 Z1469 29),Z6064,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3503⟩,⟨⟨(R Z906 u20 20),(R (R Z5243 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6242,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4235,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,Z5592,Z1147,Z1147⟩,⟨(R Z1946 u46 46),Z6442,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z341 103),Z4492,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,(R (R Z5839 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2176 108),Z6620,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3261⟩,⟨⟨(R Z561 u76 76),Z5103,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z6114,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3589⟩,⟨⟨(R Z960 u20 20),Z5284,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6284,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4330,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5634 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u103 Z2004 103),Z6486,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3018⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4576 u56 56) u120 120),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1369,Z5974,Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z6692,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3337⟩,⟨⟨Z671,Z5142,Z671,Z671⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6154,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u108 Z2472 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3641⟩,⟨⟨(R u84 Z1024 84),Z5436,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1761,(R (R Z6316 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5509,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6362,Z1837,Z1837⟩,⟨(R u62 Z2743 62),(R (R Z7477 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u72 Z276 72),Z4402,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u72 Z1230 72),Z5701,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6546,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z478,Z4670,Z478,Z478⟩,⟨(R u12 Z1425 12),Z6034,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),Z6831,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨(R Z774 u80 80),(R (R Z5218 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z6210,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R Z7352 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4208,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,Z5552,Z1128,Z1128⟩,⟨Z1867,Z6414,Z1867,Z1867⟩,⟨(R (R Z2811 u39 39) u56 56),Z7663,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4454 u56 56) u120 120),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),Z5756,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6588,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u12 Z522 12),Z5062,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1475 29),Z6078,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩,⟨⟨(R u84 Z922 84),Z5253,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1641,Z6252,Z1641,Z1641⟩,⟨(R u113 Z2549 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4240 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,Z5599,Z1154,Z1154⟩,⟨Z1961,Z6454,Z1961,Z1961⟩,(R u62 Z2953 62)⟩,⟨⟨(R u103 Z346 103),Z4510,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1348,(R (R Z5853 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2182,Z6658,Z2182,Z2182⟩,Z3300⟩,⟨⟨(R u12 Z568 12),(R (R Z5111 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1498 93),Z6124,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z7129,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3613⟩,⟨⟨(R u84 Z972 84),(R (R Z5299 u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6296 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4342,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1190,(R (R Z5643 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u103 Z2010 103),Z6498,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4602,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1380,Z5988,Z1380,Z1380⟩,⟨Z2235,(R (R Z6764 u16 16) u80 80),Z2235,Z2235⟩,Z3353⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5153 u56 56) u120 120),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),Z6164,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z7278,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3651⟩,⟨⟨(R u84 Z1028 84),Z5443,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1788 u39 39),(R (R Z6328 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27469 ok27469)
