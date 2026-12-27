import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s26534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039055815114819) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 136351522422836) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 6125057704176870785044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436585126035516)) (node (node (lf 13356032135) (lf 1080981565829988368) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161190) (lf 1135024762163822678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925315) (lf 8560172045895129923620) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 5704687637) (lf 136347495694366) (lf 5704687637) (lf 5704687637)) (node (lf 1613893) (lf 16845930564) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 140751447654456) (lf 136904835899561) (lf 136904835899561)) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 9297978762848117375020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027415751) (lf 17180983304) (lf 14027415751) (lf 14027415751)) (lf 141303419314385) (lf 11543085091))) (node (node (node (lf 1597575) (lf 900812289282998288) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 136351656640566) (lf 105015105872015) (lf 105015105872015)) (node (lf 1827037) (lf 7231862349700968775702) (lf 1827037) (lf 1827037)) (lf 141304157634800)) (node (node (lf 13490004101) (lf 92365419511838) (lf 13490004101) (lf 13490004101)) (node (lf 1548459) (lf 137997837041672) (lf 1548459) (lf 1548459)) (node (lf 15638241477) (lf 140748628885542) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 10256777044238822162438) (lf 9297942731852075089960) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736542807803314182) (lf 2097403) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 8707800060372300988486) (lf 15906726059) (lf 15906726059)) (lf 3359103)) (node (node (lf 8486322024707362447522) (lf 963864884700430380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071971074081079438) (lf 6051207673089068548108) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 68727329169461) (lf 963869282075697204))) (node (node (node (lf 4630814725) (lf 900815587817930768) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (node (lf 6510321749) (lf 1153029266813255702) (lf 6510321749) (lf 6510321749)) (lf 3260681)) (node (node (lf 9463480452) (lf 1116988373152940062) (lf 9463480452) (lf 9463480452)) (node (lf 499765) (lf 137998641856532) (lf 499765) (lf 499765)) (node (lf 6912794663) (lf 950328) (lf 6912794663) (lf 6912794663)) (lf 3293511)) (node (node (lf 156134677839884) (lf 7822320299542938452008) (lf 156134677839884) (lf 156134677839884)) (node (lf 5436416071) (lf 1130538759554515012) (lf 5436416071) (lf 5436416071)) (lf 139104127590573) (lf 116553869975568)) (node (node (lf 10920940896786378440712) (lf 9297978763947629002798) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430134419) (lf 17181016076) (lf 14430134419) (lf 14430134419)) (lf 136905775440055) (lf 1135017065582231619))) (node (node (node (lf 4764803079) (lf 13422362640) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348688) (lf 108862657576996) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 44531361898509) (lf 1117002666804314142) (lf 44531361898509) (lf 44531361898509)) (node (lf 516143) (lf 137999715598372) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 17181573200) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3514795)) (node (node (lf 1400995) (lf 1080956277062631464) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 6124994647185017716744) (lf 128107132035271) (lf 128107132035271)) (lf 62129856946281) (lf 6442737694)) (node (node (lf 11745452171) (lf 9150548926545760272430) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 8560027918612425900046) (lf 1761367) (lf 1761367)) (lf 8121131113) (lf 1080980466318344259)))) (node (node (node (node (lf 548871) (lf 92361661333520) (lf 548871) (lf 548871)) (node (lf 1062952877763674276) (lf 1080962874132398132) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510272585) (lf 8560027921910960783380) (lf 6510272585) (lf 6510272585)) (lf 1153060609606910140)) (node (node (lf 40133315338247) (lf 136347495694352) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339772813353) (lf 1135039055815114848) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 8707755005684329529380) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 117110136283283) (lf 1135043453861691422) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 16846028880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789159081) (lf 7674737355146901635140) (lf 132506789159081) (lf 132506789159081)) (lf 3252619)) (node (node (lf 30239724216359) (lf 9298059827641410191404) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040730823) (lf 7305793433487435923464) (lf 16040730823) (lf 16040730823)) (lf 1153054011731804368) (lf 1116987276527599660))) (node (node (node (lf 1597587) (lf 1116985074618007568) (lf 1597587) (lf 1597587)) (node (lf 1071952929991475342) (lf 9150539923744552026166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810587) (lf 9076536757075279380502) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 9597722763) (lf 783720896249823262) (lf 9597722763) (lf 9597722763)) (node (lf 1564843) (lf 16845471756) (lf 1564843) (lf 1564843)) (node (lf 15369543845) (lf 7674737338654227218470) (lf 15369543845) (lf 15369543845)) (lf 3522875)) (node (node (lf 12282159239) (lf 7822230227550390878248) (lf 12282159239) (lf 12282159239)) (node (lf 15503794375) (lf 138001997414456) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 1044949470544724048) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 1384489) (lf 1135001672419639340) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 738667308461096972) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 900827140072210486))) (node (node (node (lf 13221568645) (lf 1135002771930857488) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 8855392028460266979400) (lf 31339638464533) (lf 31339638464533)) (node (lf 761941) (lf 9076689879462610255894) (lf 761941) (lf 761941)) (lf 3244303)) (node (node (lf 11543879812) (lf 98962489376798) (lf 11543879812) (lf 11543879812)) (node (lf 1024061) (lf 1130494776001740822) (lf 1024061) (lf 1024061)) (node (lf 15638257831) (lf 114362363281476) (lf 15638257831) (lf 15638257831)) (lf 3211601)) (node (node (lf 1279072875734794252) (lf 9298059825442386935848) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 5436416069) (lf 1130531063107223622) (lf 5436416069) (lf 5436416069)) (lf 1135037413930598572) (lf 131954482479120)) (node (node (lf 128104447385737) (lf 900815589428756526) (lf 128104447385737) (lf 128104447385737)) (node (lf 7852433477) (lf 1153035863212032012) (lf 7852433477) (lf 7852433477)) (lf 1117028513516142806) (lf 14362894422))) (node (node (node (lf 2617434119) (lf 1117002666804314128) (lf 2617434119) (lf 2617434119)) (node (lf 65424767508503) (lf 16912449632) (lf 65424767508503) (lf 65424767508503)) (node (lf 942183) (lf 130852890460196) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 1225023080250851340) (lf 786462) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819292335) (lf 91269867438118) (lf 12819292335) (lf 12819292335)) (node (lf 108807751488355205487591464) (lf 135255768875116) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3228003)) (node (node (lf 88255274378863047984037892) (lf 6715398563727063498796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 91268592222216) (lf 114912455598217) (lf 114912455598217)) (lf 1657386792662171728) (lf 136347495456798)) (node (node (lf 24741897609229) (lf 1135002771931267118) (lf 24741897609229) (lf 24741897609229)) (node (lf 7986667543) (lf 9529917454) (lf 7986667543) (lf 7986667543)) (lf 141303956300009) (lf 1135023662652096579)))) (node (node (node (node (lf 1106053) (lf 109955994861584) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (node (lf 8120868937) (lf 108861583835156) (lf 8120868937) (lf 8120868937)) (lf 210014640652350)) (node (node (lf 9740205138888510980100) (lf 1135043453861691408) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11511308765289750364200) (lf 1130494775062216712) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149)) (lf 3506477)) (node (node (lf 117110136283269) (lf 774711501327269928) (lf 117110136283269) (lf 117110136283269)) (node (lf 1026937276696404162) (lf 16846258284) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8855486620552901755048) (lf 1153030369411907652) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3219847)) (node (node (lf 96218610196615) (lf 131952938975276) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040681671) (lf 7674737322161552801800) (lf 16040681671) (lf 16040681671)) (lf 16577880275) (lf 13087653934))) (node (node (node (lf 1409359877) (lf 900814488306286608) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1080963973644025910) (lf 1466419) (lf 1466419)) (node (lf 1826971) (lf 10066788374) (lf 1826971) (lf 1826971)) (lf 3293443)) (node (node (lf 7453250302387237781643) (lf 94564442800158) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466523) (lf 16845488142) (lf 1466523) (lf 1466523)) (node (lf 7986815079) (lf 9076734924254977064998) (lf 7986815079) (lf 7986815079)) (lf 3195205)) (node (node (lf 963870385950048390) (lf 9150395800859894513704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15503909063) (lf 138005219033144) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 1153051260938453072) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 94568939094032)) (node (node (lf 31338833174537) (lf 9150395804158429397038) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192721) (lf 91268860657676) (lf 62128917192721) (lf 62128917192721)) (lf 7986896983) (lf 107214598307894))) (node (node (node (lf 11074183301) (lf 1135006070465789968) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 9150666034429723279432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 747687701855387684) (lf 1826911) (lf 1826911)) (lf 3522833)) (node (node (lf 25839664226311) (lf 100062001020958) (lf 25839664226311) (lf 25839664226311)) (node (lf 12685058221) (lf 137998776074262) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 130855172161606) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 1288081174635470870) (lf 131952670539816) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259970569) (lf 1130533264412213352) (lf 57729259970569) (lf 57729259970569)) (lf 13503521126143666995246) (lf 107214061027358)) (node (node (lf 127554691580040) (lf 131953073193006) (lf 127554691580040) (lf 127554691580040)) (node (lf 117112149942421) (lf 7674512145478718750734) (lf 117112149942421) (lf 117112149942421)) (lf 1112522164304265398) (lf 16107044899))) (node (node (node (lf 10134560903) (lf 786448) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855654) (lf 8855401042256591503444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990885) (lf 882795691481956388) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 10134659219) (lf 963886874261880862) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 891803996086911014) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 2097268) (lf 132506789404841) (lf 132506789404841)) (lf 3260777)) (node (node (lf 95119098552453) (lf 8855220876281263800364) (lf 95119098552453) (lf 95119098552453)) (node (lf 936859236700815496) (lf 9127264264) (lf 936859236700815496) (lf 936859236700815496)) (lf 141303419363565) (lf 900812295390167080)) (node (node (lf 11068316684945203691532) (lf 109963242962996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 118211661586583) (lf 127552879132686) (lf 118211661586583) (lf 118211661586583)) (lf 17181909224) (lf 1117010368419266646)))) (node (node (node (node (lf 1597573) (lf 136347495153680) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 116560447045686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248285167688) (lf 1153035863748902932) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 141304224751857)) (node (node (lf 9740205152083120300036) (lf 819747494782369822) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 516139) (lf 1130511267736879112) (lf 516139) (lf 516139)) (node (lf 7852564549) (lf 11141021734) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 47830836371475) (lf 7379481348182792060968) (lf 47830836371475) (lf 47830836371475)) (node (lf 1026937276495052932) (lf 2056308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1153035866970128452) (lf 1925227) (lf 1925227)) (lf 3441021)) (node (node (lf 100617059360903) (lf 954857685445673004) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040648847) (lf 1153035862943596552) (lf 16040648847) (lf 16040648847)) (lf 68727597867093) (lf 95663954444323))) (node (node (node (lf 2483134469) (lf 1116987273641295888) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 9298239977124063477814) (lf 16308936883) (lf 16308936883)) (node (lf 2056395) (lf 130851950936086) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 3020038157) (lf 11677319198) (lf 3020038157) (lf 3020038157)) (node (lf 2056347) (lf 747682760227078164) (lf 2056347) (lf 2056347)) (node (lf 7449927751) (lf 13288128568) (lf 7449927751) (lf 7449927751)) (lf 3342661)) (node (node (lf 1220745) (lf 819747497601056808) (lf 1220745) (lf 1220745)) (node (lf 44535120453701) (lf 1044942876092203076) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639725) (lf 1153056760107286632) (lf 139104127639725) (lf 139104127639725)) (lf 109955995164688)) (node (node (lf 57728185999397) (lf 7896026214343152943150) (lf 57728185999397) (lf 57728185999397)) (node (lf 16107839688) (lf 127552744914956) (lf 16107839688) (lf 16107839688)) (lf 113038991888536552793096246) (lf 954873077803057219))) (node (node (node (lf 1105927) (lf 963870381587218448) (lf 1105927) (lf 1105927)) (node (lf 103366241173652) (lf 136353669906516) (lf 103366241173652) (lf 103366241173652)) (node (lf 778327) (lf 9076545771971115532324) (lf 778327) (lf 778327)) (lf 3211543)) (node (node (lf 11745222795) (lf 954873077803057182) (lf 11745222795) (lf 11745222795)) (node (lf 4228309039) (lf 137998776565782) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642313) (lf 129756331606096) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 352291) (lf 954855486422417448) (lf 352291) (lf 352291)) (node (lf 7047028745) (lf 17181925492) (lf 7047028745) (lf 7047028745)) (lf 16040943791) (lf 548894)) (node (node (lf 90068884478223274941366282) (lf 954858784957300782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960574963860) (lf 6125057700878335901710) (lf 120960574963860) (lf 120960574963860)) (lf 66528440393785) (lf 963886879429279828))) (node (node (node (lf 11208351879) (lf 963886874261880848) (lf 11208351879) (lf 11208351879)) (node (lf 105015642742935) (lf 1117009263874277460) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 90167738564644) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 117654187327518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 1130538757541249062) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 936857579513495608) (lf 136905372803301) (lf 136905372803301)) (lf 3162479)) (node (node (lf 99517413499013) (lf 9150395803058917769260) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249731208) (lf 127552476479496) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 141303419363537) (lf 107213658783784)) (node (node (lf 11068532865973856010252) (lf 116560312827956) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 999917328870719638) (lf 1044913185855307790) (lf 999917328870719638) (lf 999917328870719638)) (lf 2072701) (lf 138546787385379))))) (node (node (node (node (node (lf 155653) (lf 1135039060579942512) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 954862083492184116) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272597) (lf 90169885884436) (lf 6510272597) (lf 6510272597)) (lf 14020088509751603462204)) (node (node (lf 7305658333200028598407) (lf 1117010363385823248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989974220161174) (lf 9150666042126304673878) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925283) (lf 882795694703280164) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 10182981059645083369476) (lf 138546787385374) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11953940565910847266882) (lf 13288824902) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 128108474212521) (lf 140753058463800) (lf 128108474212521) (lf 128108474212521)) (lf 3195253)) (node (node (lf 8412526037914533249156) (lf 109962706092076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040730827) (lf 891787497708126216) (lf 16040730827) (lf 16040730827)) (lf 1153054011731837160) (lf 11544059948))) (node (node (node (lf 1204363) (lf 11274616848) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 138550679928886) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 7305649325995941199894) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 13490266249) (lf 1080956277062172702) (lf 13490266249) (lf 13490266249)) (node (lf 1548443) (lf 1130538755527983112) (lf 1548443) (lf 1548443)) (node (lf 15638241445) (lf 7305793449980110340134) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 84023517546408279781031942) (lf 6715425583125804515368) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217821732469624815622) (lf 107762541953080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 8781587036667273412678) (lf 16040943819) (lf 16040943819)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 9150548925446248644652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978771065159822) (lf 1153003977374351372) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 112434676557187077582389332) (lf 1080962877555081268))) (node (node (node (lf 9463472261) (lf 11677319184) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579237) (lf 136352864600136) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389402717) (lf 7674737329858134196246) (lf 8389402717) (lf 8389402717)) (lf 3293449)) (node (node (lf 94567463469188) (lf 900818886352863262) (lf 94567463469188) (lf 94567463469188)) (node (lf 8389107765) (lf 1130511268542185492) (lf 8389107765) (lf 8389107765)) (node (lf 16040927463) (lf 16509747256) (lf 16040927463) (lf 16040927463)) (lf 3342663)) (node (node (lf 156136825323532) (lf 7896107275837910876200) (lf 156136825323532) (lf 156136825323532)) (node (lf 7047028807) (lf 140754334285892) (lf 7047028807) (lf 7047028807)) (lf 1135039063399416036) (lf 116561319460880)) (node (node (lf 92919941079177) (lf 109962840309806) (lf 92919941079177) (lf 92919941079177)) (node (lf 16309182611) (lf 882782497342423052) (lf 16309182611) (lf 16309182611)) (lf 136905775308983) (lf 1135017070347386952))) (node (node (node (lf 1543626759) (lf 954873077803057168) (lf 1543626759) (lf 1543626759)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 114360215797796) (lf 843877) (lf 843877)) (lf 3473693)) (node (node (lf 44531361898505) (lf 1135017065582231582) (lf 44531361898505) (lf 44531361898505)) (node (lf 516127) (lf 137999716089892) (lf 516127) (lf 516127)) (node (lf 108807751488355205487820840) (lf 130857453863016) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3539297)) (node (node (lf 1466531) (lf 1116985074618466344) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 7305586267904576503816) (lf 114912455614601) (lf 114912455614601)) (lf 62129856946257) (lf 6442999838)) (node (node (lf 15772016811) (lf 9298122879135705120814) (lf 15772016811) (lf 15772016811)) (node (lf 7986667603) (lf 9076536752677232869390) (lf 7986667603) (lf 7986667603)) (lf 66528306077753) (lf 1080980471888609364)))) (node (node (node (node (lf 548875) (lf 95660598870032) (lf 548875) (lf 548875)) (node (lf 1062944631225090188) (lf 1116991671688233012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120967255) (lf 91269397528596) (lf 8120967255) (lf 8120967255)) (lf 1153060609606779068)) (node (node (lf 22541129293829) (lf 138546787385360) (lf 22541129293829) (lf 22541129293829)) (node (lf 66524279136309) (lf 1135043453861691488) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 9076843009546522525732) (lf 7315726437) (lf 7315726437)) (lf 3375405)) (node (node (lf 12147925125) (lf 6641602578033813061672) (lf 12147925125) (lf 12147925125)) (node (lf 11953940565910645915652) (lf 15570526312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835670185) (lf 8560181070686570725444) (lf 136904835670185) (lf 136904835670185)) (lf 3342711)) (node (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382927) (lf 7674728314962298044424) (lf 14027382927) (lf 14027382927)) (lf 1153054011597586640) (lf 1135001675037114412))) (node (node (node (lf 7158066364012550996100) (lf 1134999473395925008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 9298113876334496874550) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827027) (lf 91269531746326) (lf 1827027) (lf 1827027)) (lf 3227907)) (node (node (lf 13624254603) (lf 900814488306286622) (lf 13624254603) (lf 13624254603)) (node (lf 1564827) (lf 85221546852364) (lf 1564827) (lf 1564827)) (node (lf 1062977070777794724) (lf 1153030367398641702) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3350935)) (node (node (lf 14429642887) (lf 7896017203845363302440) (lf 14429642887) (lf 14429642887)) (node (lf 13490512007) (lf 114359611818040) (lf 13490512007) (lf 13490512007)) (node (lf 68727060930667) (lf 9076843033735778336848) (lf 68727060930667) (lf 68727060930667)) (lf 3506559)) (node (node (lf 31338833174565) (lf 9298239971626505338924) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192777) (lf 7231862344203410636812) (lf 62128917192777) (lf 62128917192777)) (lf 8121147479) (lf 963870386754863158))) (node (node (node (lf 10000375941) (lf 900818886352863248) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 8855401035659521736776) (lf 64325255864357) (lf 64325255864357)) (node (lf 1024093) (lf 936831193650429974) (lf 1024093) (lf 1024093)) (lf 3375377)) (node (node (lf 1171471) (lf 1135006070465789982) (lf 1171471) (lf 1171471)) (node (lf 1548469) (lf 10403102742) (lf 1548469) (lf 1548469)) (node (lf 16577847527) (lf 17181474884) (lf 16577847527) (lf 16577847527)) (lf 3178841)) (node (node (lf 34636696838159) (lf 116559507521576) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729796874309) (lf 138001997791302) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 138546787147792)) (node (node (lf 92919873962120) (lf 116559910174766) (lf 92919873962120) (lf 92919873962120)) (node (lf 5704818709) (lf 140746884546572) (lf 5704818709) (lf 5704818709)) (lf 1117028513516142774) (lf 1335392))) (node (node (node (lf 4764917767) (lf 1135017065582231568) (lf 4764917767) (lf 4764917767)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 11006804004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 1225023080250851336) (lf 16107044894) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2105535) (lf 137999849816102) (lf 2105535) (lf 2105535)) (node (lf 108807751488355205353373736) (lf 17181802604) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309923)) (node (node (lf 88255274414891845003001860) (lf 95669054717996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 7305658325498614562824) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792662138960) (lf 136352529055774)) (node (node (lf 59926403964965) (lf 9298276001523035996206) (lf 59926403964965) (lf 59926403964965)) (node (lf 65427317907479) (lf 107761669537806) (lf 65427317907479) (lf 65427317907479)) (lf 17181909238) (lf 117660831187030)))) (node (node (node (node (lf 1138821) (lf 245776) (lf 1138821) (lf 1138821)) (node (lf 61026049810447) (lf 7896107283534492270646) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120967241) (lf 114359142055956) (lf 8120967241) (lf 8120967241)) (lf 210014640521278)) (node (node (lf 79791760605864921497911300) (lf 774711497837576222) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11511308765289750364200) (lf 10402988040) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852630117) (lf 108862791794726) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 954862087049461892) (lf 9150359772062875484200) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 954873085387358340) (lf 15973179502) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9150634525732254580904) (lf 8560226106682844512324) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375485)) (node (node (lf 127005338443943) (lf 136350985551916) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729743) (lf 8560181037701221892104) (lf 13624729743) (lf 13624729743)) (lf 16577880243) (lf 954858784151683107))) (node (node (node (lf 2483101701) (lf 11543085072) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1116992771199860790) (lf 3691421747) (lf 3691421747)) (node (lf 1728715) (lf 108861718052886) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 1155085) (lf 1116987273641295902) (lf 1155085) (lf 1155085)) (node (lf 2056371) (lf 85221681070094) (lf 2056371) (lf 2056371)) (node (lf 7047274567) (lf 1153035864956862502) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 1237141) (lf 9297969753449839362088) (lf 1237141) (lf 1237141)) (node (lf 14430036103) (lf 891820488761327684) (lf 14430036103) (lf 14430036103)) (node (lf 13429734148749317144620) (lf 1107999865462227024) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 95668450738192)) (node (node (lf 57728185999399) (lf 7379517380278345973806) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513262256791027728) (lf 9395699724) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 7986798679) (lf 1116999922186387510))) (node (node (node (lf 13221666949) (lf 900819985864507408) (lf 13221666949) (lf 13221666949)) (node (lf 99517816152213) (lf 117661971955796) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 7231871364596804927524) (lf 6510338135) (lf 6510338135)) (lf 3195157)) (node (node (lf 25840603766799) (lf 1080963973643681822) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 1130511268676403222) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 13288505414) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 1288081174635470862) (lf 136350717116456) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 7047094345) (lf 138004279492712) (lf 7047094345) (lf 7047094345)) (lf 16175194347) (lf 100060054863902)) (node (node (lf 127554691563656) (lf 136351119769646) (lf 127554691563656) (lf 127554691563656)) (node (lf 121510330671253) (lf 6051207674188580175886) (lf 121510330671253) (lf 121510330671253)) (lf 2039929) (lf 16107724912))) (node (node (node (lf 11208302727) (lf 16107044880) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 9150548947436481200212) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 891802890870915108) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 12013707411) (lf 116554675683358) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 1130512369261789222) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 17181884534) (lf 136904835915977) (lf 136904835915977)) (lf 3309929)) (node (node (lf 125905692598437) (lf 9297942734051098345516) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560226109437932765320) (lf 107761266884616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192107217) (lf 900827139132686376)) (node (node (lf 11068532865973856059428) (lf 7822320306140008218676) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 135804653068487) (lf 130851414065166) (lf 135804653068487) (lf 135804653068487)) (lf 2072827) (lf 1135024762163740739)))) (node (node (node (node (lf 1138823) (lf 138546786844688) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 117659958689846) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956272712) (lf 6125057705276382412822) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 17249050873)) (node (node (lf 11342520455) (lf 900812289282998302) (lf 11342520455) (lf 11342520455)) (node (lf 1414164371881738282) (lf 1130512367248523272) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7852564517) (lf 135251071254566) (lf 7852564517) (lf 7852564517)) (lf 3178809)) (node (node (lf 47830836371463) (lf 95668786282536) (lf 47830836371463) (lf 47830836371463)) (node (lf 1630279) (lf 16510050422) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1153049061109858372) (lf 7449976939) (lf 7449976939)) (lf 3473789)) (node (node (lf 127005875364007) (lf 8855392013067104190508) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845455) (lf 1153049057083326472) (lf 16040845455) (lf 16040845455)) (lf 68727597867061) (lf 1080971124630487086))) (node (node (node (lf 4630618117) (lf 1135001672419213328) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 116561655005256) (lf 16308953267) (lf 16308953267)) (node (lf 1663131) (lf 17181098006) (lf 1663131) (lf 1663131)) (lf 3383707)) (node (node (lf 3020005381) (lf 954858784151683102) (lf 3020005381) (lf 3020005381)) (node (lf 9224227824150015983770) (lf 10403086356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927719) (lf 13959299128) (lf 7449927719) (lf 7449927719)) (lf 3162439)) (node (node (lf 10067542152) (lf 8855256902879259574312) (lf 10067542152) (lf 10067542152)) (node (lf 4899528773) (lf 1130531062973005892) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091621) (lf 140753998102644) (lf 139104396091621) (lf 139104396091621)) (lf 109964249595920)) (node (node (lf 57727112224777) (lf 819750796135940142) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 130851279847436) (lf 14430150867) (lf 14430150867)) (lf 136905775538391) (lf 954873085252239432))) (node (node (node (lf 1006706695) (lf 1080963973643681808) (lf 1006706695) (lf 1006706695)) (node (lf 99517749035156) (lf 138552693194836) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376054815) (lf 1153012775078117412) (lf 6376054815) (lf 6376054815)) (lf 3227927)) (node (node (lf 11745222791) (lf 963880277192015902) (lf 11745222791) (lf 11745222791)) (node (lf 4228309023) (lf 1130538756467507222) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642281) (lf 130855843250256) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 417827) (lf 963862685677174824) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 76974940848136) (lf 114912455614661) (lf 114912455614661)) (lf 16040911023) (lf 1597470)) (node (node (lf 11745468587) (lf 8855392014166615818286) (lf 11745468587) (lf 11745468587)) (node (lf 117112082825364) (lf 90169483231246) (lf 117112082825364) (lf 117112082825364)) (lf 8121147497) (lf 963886874261880899))) (node (node (node (lf 13355835527) (lf 1080980466318344208) (lf 13355835527) (lf 13355835527)) (node (lf 135802505322663) (lf 1135023662652194900) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892547) (lf 1107975676205924388) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 1220629) (lf 1080981565829988382) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 1269816) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 1044949469739221048) (lf 132506789388489) (lf 132506789388489)) (lf 3211631)) (node (node (lf 125906229502117) (lf 7822239236948668891180) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486246156182241290) (lf 130851011411976) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 141303419347177) (lf 783720896249823267)) (node (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951382) (lf 7674728318260832927758) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1711436585663037532) (lf 138549404860512))))) (node (node (node (node (node (lf 155655) (lf 1135043453861691459) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 8855392017465150701620) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167561) (lf 738671706507608084) (lf 5839167561) (lf 5839167561)) (lf 141304224653533)) (node (node (lf 1122313) (lf 1135024762163740688) (lf 1122313) (lf 1122313)) (node (lf 1107986125593821334) (lf 9298276023513268551766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990851) (lf 1153029267752779812) (lf 1990851) (lf 1990851)) (lf 3408169)) (node (node (lf 12147925139) (lf 1117024657037197342) (lf 12147925139) (lf 12147925139)) (node (lf 11953868501719538221060) (lf 16845946950) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136905372803273) (lf 17180819512) (lf 136905372803273) (lf 136905372803273)) (lf 3277173)) (node (node (lf 8412526040113556504708) (lf 7822320301741961707564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415695) (lf 936823494652919816) (lf 14027415695) (lf 14027415695)) (lf 1085498367919587536) (lf 13087637548))) (node (node (node (lf 1335435) (lf 954855485616750608) (lf 1335435) (lf 1335435)) (node (lf 855780147877691534) (lf 954863183003811894) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810635) (lf 8560027923010472411158) (lf 1810635) (lf 1810635)) (lf 3187075)) (node (node (lf 900812293645844612) (lf 1116985074618007582) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056381) (lf 738675560435449868) (lf 2056381) (lf 2056381)) (node (lf 15906676933) (lf 7674728331454972461094) (lf 15906676933) (lf 15906676933)) (lf 3473723)) (node (node (lf 12282159251) (lf 7379508369780556333096) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504384708614) (lf 138001863180344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1153035867104346182) (lf 16040943787) (lf 16040943787)) (lf 3408255)) (node (node (lf 8486322021408760414342) (lf 1080958476085887020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978771065127054) (lf 6125057699778824273932) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 112434528969722038816768052) (lf 1135006073083625524))) (node (node (node (lf 10000343173) (lf 954858784151683088) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (node (lf 794717) (lf 8560181045397803286550) (lf 794717) (lf 794717)) (lf 3326217)) (node (node (lf 11543879818) (lf 12080021534) (lf 11543879818) (lf 11543879818)) (node (lf 499757) (lf 1130531059751780372) (lf 499757) (lf 499757)) (node (lf 16577798375) (lf 2097208) (lf 16577798375) (lf 16577798375)) (lf 3293515)) (node (node (lf 156136825651220) (lf 8855337967672552390696) (lf 156136825651220) (lf 156136825651220)) (node (lf 4899528713) (lf 936857584546742342) (lf 4899528713) (lf 4899528713)) (lf 9298240007368016167084) (lf 117660831105040)) (node (node (lf 128104447402149) (lf 7822320302841473335342) (lf 128104447402149) (lf 128104447402149)) (node (lf 8929188018558074372242) (lf 76973599031308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 135805995245751) (lf 14227767331))) (node (node (node (lf 2617368583) (lf 963880277192015888) (lf 2617368583) (lf 2617368583)) (node (lf 31339772698647) (lf 16107044960) (lf 31339772698647) (lf 31339772698647)) (node (lf 827427) (lf 127554355527716) (lf 827427) (lf 827427)) (lf 3490077)) (node (node (lf 44531361882121) (lf 14227767326) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564855) (lf 11141341222) (lf 1564855) (lf 1564855)) (node (lf 108807456308923179341512744) (lf 135255500439656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162467)) (node (node (lf 1351717) (lf 1134999473396383784) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 90169080578056) (lf 128106595147913) (lf 128106595147913)) (lf 62129856913489) (lf 13087014942)) (node (node (lf 8633859947400709554314) (lf 1080959575597514798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7986667591) (lf 91268994875406) (lf 7986667591) (lf 7986667591)) (lf 8121131065) (lf 1117009263874179139)))) (node (node (node (node (lf 548883) (lf 98959536406544) (lf 548883) (lf 548883)) (node (lf 1062952877763674252) (lf 1135006070466150452) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510256201) (lf 7674593213570546450452) (lf 6510256201) (lf 6510256201)) (lf 1139548160517701820)) (node (node (lf 40134926016521) (lf 1117024657037197328) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279136297) (lf 1130485978969063432) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 1153049058962374692) (lf 7852597349) (lf 7852597349)) (lf 3391789)) (node (node (lf 14295408773) (lf 7379472340983537303592) (lf 14295408773) (lf 14295408773)) (node (lf 125908377215173) (lf 16846225512) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150666052579048063176) (lf 891820486144081988) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 117659287601196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966988943) (lf 8560172030501967134728) (lf 14966988943) (lf 14966988943)) (lf 1990771) (lf 1135001672419401772))) (node (node (node (lf 1089541) (lf 783720896249823248) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 8855401025763917086774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827019) (lf 7305658333195195957270) (lf 1827019) (lf 1827019)) (lf 3260675)) (node (node (lf 11476787339) (lf 11543085086) (lf 11476787339) (lf 11476787339)) (node (lf 2056383) (lf 137998105477132) (lf 2056383) (lf 2056383)) (node (lf 1892455) (lf 8560226090190170095654) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 14429905047) (lf 810740298346299432) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 138004279394360) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478765) (lf 1153049061915164752) (lf 68726792478765) (lf 68726792478765)) (lf 3539327)) (node (node (lf 22542605918217) (lf 98967723868206) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 9076536751577721241612) (lf 53331750363153) (lf 53331750363153)) (lf 8121147447) (lf 963870381587324982))) (node (node (node (lf 11074117765) (lf 12080021520) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 9150548940839411433544) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353237) (lf 1153035863883120662) (lf 16980353237) (lf 16980353237)) (lf 3408145)) (node (node (lf 17043571204107) (lf 12214255646) (lf 17043571204107) (lf 17043571204107)) (node (lf 1548461) (lf 16845553686) (lf 1548461) (lf 1548461)) (node (lf 16040911047) (lf 114362497499206) (lf 16040911047) (lf 16040911047)) (lf 3211609)) (node (node (lf 1288063580368977934) (lf 117659019165736) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 7047028805) (lf 1130538759688732742) (lf 7047028805) (lf 7047028805)) (lf 7584210991) (lf 138551552344080)) (node (node (lf 127554691580068) (lf 117659421818926) (lf 127554691580068) (lf 127554691580068)) (node (lf 7852433429) (lf 6051198666989325418510) (lf 7852433429) (lf 7852433429)) (lf 1117028513516011702) (lf 786499))) (node (node (node (lf 4765048839) (lf 14227767312) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258007) (lf 138554572243056) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 135250937036836) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 1225023080250834952) (lf 16643981342) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 2105533) (lf 882796796832153638) (lf 2105533) (lf 2105533)) (node (lf 136905372803303) (lf 135255903092846) (lf 136905372803303) (lf 136905372803303)) (lf 3178857)) (node (node (lf 88255274414894044026257412) (lf 7822203208151649861676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035209) (lf 7674593206973476683784) (lf 128107132035209) (lf 128107132035209)) (lf 1657386792527921232) (lf 138546787147806)) (node (node (lf 59926403964941) (lf 7896026217641687826484) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426780905495) (lf 108861181181966) (lf 65426780905495) (lf 65426780905495)) (lf 16712122600) (lf 1080981571400237142)))) (node (node (node (node (lf 1204357) (lf 116553869934608) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 900819987475267638) (lf 61026049777679) (lf 61026049777679)) (node (lf 12691900407449786155080) (lf 7674728321559367811092) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 210014103650366)) (node (node (lf 9740205152082650513412) (lf 783718697226534942) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516157) (lf 16845438984) (lf 516157) (lf 516157)) (node (lf 7315693637) (lf 114360350015526) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 1237015) (lf 6641611585233067819048) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 16846274670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579047833768) (lf 8707800059272789360708) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391869)) (node (node (lf 100616656707719) (lf 138550008840236) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040681615) (lf 1153030365385375752) (lf 16040681615) (lf 16040681615)) (lf 16309182643) (lf 954870335063883822))) (node (node (node (lf 4630585349) (lf 954857684640038928) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 1135007169977778230) (lf 12282405043) (lf 12282405043)) (node (lf 2056403) (lf 114359276273686) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 1140957195) (lf 819750793317302302) (lf 1140957195) (lf 1140957195)) (node (lf 1400987) (lf 1130512367651176462) (lf 1400987) (lf 1400987)) (node (lf 7047274535) (lf 1153049059096592422) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 10134659209) (lf 7379517376979811090472) (lf 10134659209) (lf 10134659209)) (node (lf 8486466154191170060422) (lf 1130512371275055172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 140751447949392) (lf 139104396091627) (lf 139104396091627)) (lf 98966985670672)) (node (node (lf 57727112241161) (lf 100067235512366) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271052884049936) (lf 107761535320076) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 7986798647) (lf 1135007169977540662))) (node (node (node (lf 13221798021) (lf 12214255632) (lf 13221798021) (lf 13221798021)) (node (lf 846776247694688404) (lf 14227865684) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794719) (lf 7305658340891777351716) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 25840603750411) (lf 1116992771199516702) (lf 25840603750411) (lf 25840603750411)) (node (lf 16980091053) (lf 1130512368188047382) (lf 16980091053) (lf 16980091053)) (node (lf 15503777959) (lf 17181491270) (lf 15503777959) (lf 15503777959)) (lf 3539291)) (node (node (lf 303139) (lf 138549740404776) (lf 303139) (lf 303139)) (node (lf 5436416009) (lf 138004547928172) (lf 5436416009) (lf 5436416009)) (lf 16175194343) (lf 109964249595934)) (node (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 120960574963908) (lf 6124994650483552600078) (lf 120960574963908) (lf 120960574963908)) (lf 66528440393833) (lf 16644595832))) (node (node (node (lf 13355786375) (lf 16643981328) (lf 13355786375) (lf 13355786375)) (node (lf 135801968418983) (lf 9298122900026426048596) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 1044925280483213348) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 14161191059) (lf 1080980466318344222) (lf 14161191059) (lf 14161191059)) (node (lf 614467) (lf 1130534359494672422) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 891820483057057848) (lf 136904835915945) (lf 136904835915945)) (lf 3342697)) (node (node (lf 99517145063557) (lf 98967589650476) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044945627757707400) (lf 108860778528776) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 141303419363561) (lf 13087604776)) (node (node (lf 11068532857727317475340) (lf 8855337974269622157364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804116066455) (lf 135249460641806) (lf 135804116066455) (lf 135804116066455)) (lf 2056435) (lf 1135024766928781398)))) (node (node (node (node (lf 1204359) (lf 783718697226534928) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 12214599734) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956256328) (lf 90170020102166) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 17249050865)) (node (node (lf 13490004103) (lf 11274616862) (lf 13490004103) (lf 13490004103)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 17181229094) (lf 6778560549) (lf 6778560549)) (lf 3211577)) (node (node (lf 47832447049751) (lf 783718700582027304) (lf 47832447049751) (lf 47832447049751)) (node (lf 12027736550504451858498) (lf 16846340214) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 140750642643012) (lf 16040960235) (lf 16040960235)) (lf 3506557)) (node (node (lf 127005338427527) (lf 9150539918246993887276) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071978771065159878) (lf 78074720927756) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 66528305913909) (lf 1116999921649516590))) (node (node (node (lf 2483200005) (lf 810743593928343568) (lf 2483200005) (lf 2483200005)) (node (lf 16308920467) (lf 117661166649416) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956932425629850) (lf 891795194289520662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178761)) (node (node (lf 9887652990688889487364) (lf 95663954444318) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1548349) (lf 16845537300) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 15570108472) (lf 7986798663) (lf 7986798663)) (lf 3211591)) (node (node (lf 1269907) (lf 9150404808059149271080) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 1130534361507938372) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823917) (lf 286736)) (node (node (lf 57728185999369) (lf 8855256906177794457646) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309199059) (lf 9396191244) (lf 16309199059) (lf 16309199059)) (lf 136905775538359) (lf 963880284506996808))) (node (node (node (lf 1543577607) (lf 1116992771199516688) (lf 1543577607) (lf 1543577607)) (node (lf 846776247694688404) (lf 14362083414) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778271) (lf 11006312484) (lf 778271) (lf 778271)) (lf 3277079)) (node (node (lf 95667109314694) (lf 109957605818398) (lf 95667109314694) (lf 95667109314694)) (node (lf 516151) (lf 11007123492) (lf 516151) (lf 516151)) (node (lf 62129453998121) (lf 13959594064) (lf 62129453998121) (lf 62129453998121)) (lf 3473761)) (node (node (lf 1351843) (lf 8855401018067335692328) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1152998479547695112) (lf 128106595147973) (lf 128106595147973)) (lf 1080995317913796782) (lf 116553870237726)) (node (node (lf 11611234443) (lf 9298113871936450363438) (lf 11611234443) (lf 11611234443)) (node (lf 990909030104334484) (lf 738668407972724750) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528440295481) (lf 963886881576763476))) (node (node (node (lf 11208417415) (lf 1117009263874179088) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 9298276022413756923988) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 140748494667812) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 3556941843) (lf 1117010363385823262) (lf 3556941843) (lf 3556941843)) (node (lf 1663171) (lf 2056248) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 114356994572344) (lf 132506789388457) (lf 132506789388457)) (lf 3285391)) (node (node (lf 6641602578041397330052) (lf 819749696624312364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925323) (lf 9127755784) (lf 1925323) (lf 1925323)) (lf 132507057856721) (lf 783720904101576748)) (node (node (lf 130303739125925) (lf 12080382004) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108003719927611542) (lf 8560226076996030562318) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436585663037500) (lf 138551552344160))))) (node (node (node (node (node (lf 286727) (lf 1135043458626453624) (lf 286727) (lf 286727)) (node (lf 846771849111306380) (lf 963869282746941492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120885333) (lf 7305649324896429572116) (lf 8120885333) (lf 8120885333)) (lf 1153060609606910172)) (node (node (lf 22541129293831) (lf 131948912312336) (lf 22541129293831) (lf 22541129293831)) (node (lf 1107989974220062870) (lf 1117024657037197408) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929278100447367282850) (lf 8560181053094384680996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457321)) (node (node (lf 14295408787) (lf 1135039055815114782) (lf 14295408787) (lf 14295408787)) (node (lf 11953940559313576148996) (lf 13959913552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803241) (lf 140753998102584) (lf 136905372803241) (lf 136905372803241)) (lf 3309941)) (node (node (lf 1368103) (lf 9150485875051465343020) (lf 1368103) (lf 1368103)) (node (lf 14966988999) (lf 140746615619592) (lf 14966988999) (lf 14966988999)) (lf 1153054011731837136) (lf 954857684640038947))) (node (node (node (lf 1597579) (lf 1080956277062172688) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260774) (lf 8855392018564662329398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056413) (lf 8707601875600417259542) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 1006739467) (lf 1134999473395925022) (lf 1006739467) (lf 1006739467)) (node (lf 1564851) (lf 10403020812) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 1153029267886997542) (lf 15906676901) (lf 15906676901)) (lf 3506491)) (node (node (lf 14429642899) (lf 98967321215016) (lf 14429642899) (lf 14429642899)) (node (lf 14430052551) (lf 108862053597240) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 1153049061244076102) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023)) (node (node (lf 8486322024707295297670) (lf 1116987273641721900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770662473870) (lf 90169349013516) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 112434676557187076642734132) (lf 1135006070465912884))) (node (node (node (lf 11074084997) (lf 1116988373152940048) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412501) (lf 7896161336625625464904) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369941) (lf 8781541974282720559126) (lf 8389369941) (lf 8389369941)) (lf 3178765)) (node (node (lf 94567463469188) (lf 954862082686615582) (lf 94567463469188) (lf 94567463469188)) (node (lf 8389107757) (lf 137998642348052) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 108864805060676) (lf 15638257863) (lf 15638257863)) (lf 3178833)) (node (node (lf 156136825651212) (lf 9150485872852442087464) (lf 156136825651212) (lf 156136825651212)) (node (lf 57729259986953) (lf 1044943975603830854) (lf 57729259986953) (lf 57729259986953)) (lf 1080994218402152620) (lf 131948912074768)) (node (node (lf 128104447402121) (lf 7896107279136445759534) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 7674728317161321299980) (lf 1744981) (lf 1744981)) (lf 135805189939383) (lf 14228676692))) (node (node (node (lf 4764852231) (lf 1080973869248479248) (lf 4764852231) (lf 4764852231)) (node (lf 65424767508519) (lf 16643981408) (lf 65424767508519) (lf 65424767508519)) (node (lf 876647) (lf 129753378816036) (lf 876647) (lf 876647)) (lf 3522845)) (node (node (lf 1224988445433233416) (lf 14362001438) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564847) (lf 16845684774) (lf 1564847) (lf 1564847)) (node (lf 108807751456828358694338600) (lf 17181769832) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195235)) (node (node (lf 29140078370853) (lf 9298275998224501112872) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 1153011673687425032) (lf 128107132035269) (lf 128107132035269)) (lf 62129722695761) (lf 131954482479134)) (node (node (lf 1417261) (lf 1116988373153349678) (lf 1417261) (lf 1417261)) (node (lf 5839052823) (lf 7674593210272011567118) (lf 5839052823) (lf 5839052823)) (lf 8121032761) (lf 1117009268907638868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182252048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 9150666023434607001652) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967253) (lf 9932570644) (lf 8120967253) (lf 8120967253)) (lf 210014640652382)) (node (node (lf 9740061023700435124228) (lf 1135039055815114768) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279119913) (lf 1130493675550572552) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258181) (lf 11140530214) (lf 7047258181) (lf 7047258181)) (lf 3457325)) (node (node (lf 14295670933) (lf 7822194198753371848744) (lf 14295670933) (lf 14295670933)) (node (lf 125907571875973) (lf 15838961772) (lf 125907571875973) (lf 125907571875973)) (node (lf 9150666052579048063144) (lf 9076689904751377694788) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3187075)) (node (node (lf 100617059377319) (lf 11543511084) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040730767) (lf 1153029265873731592) (lf 16040730767) (lf 16040730767)) (lf 7986913395) (lf 878300895061114926))) (node (node (node (lf 872488965) (lf 819749693805658128) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 9150548930943806783542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056415) (lf 7674593214670058078230) (lf 2056415) (lf 2056415)) (lf 3285391)) (node (node (lf 13624270987) (lf 954857684640038942) (lf 13624270987) (lf 13624270987)) (node (lf 1466539) (lf 10403037198) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 936839989743452198) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 118209782145171) (lf 8855247895680004816936) (lf 118209782145171) (lf 118209782145171)) (node (lf 118210990497927) (lf 16845275192) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 1062963869054238800) (lf 68727060930605) (lf 68727060930605)) (lf 13086474256)) (node (node (lf 57727112241189) (lf 810743596881182766) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843385361) (lf 1153011673955860492) (lf 62127843385361) (lf 62127843385361)) (lf 66528440148023) (lf 963877534855512118))) (node (node (node (lf 13221601413) (lf 1080962874132037648) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 9298122893429356281928) (lf 64324987297813) (lf 64324987297813)) (node (lf 16913244372) (lf 91270471270436) (lf 16913244372) (lf 16913244372)) (lf 3457297)) (node (node (lf 17043571204103) (lf 963870381587218462) (lf 17043571204103) (lf 17043571204103)) (node (lf 2072765) (lf 85222217941014) (lf 2072765) (lf 2072765)) (node (lf 16040911015) (lf 127556637229126) (lf 16040911015) (lf 16040911015)) (lf 3277145)) (node (node (lf 1288081172555022350) (lf 11275075624) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4899512329) (lf 140754334302278) (lf 4899512329) (lf 4899512329)) (lf 7449960495) (lf 107213658325022)) (node (node (lf 1044928033423917192) (lf 11677728814) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135043605) (lf 81373390077966) (lf 64327135043605) (lf 64327135043605)) (lf 1117028512710705334) (lf 1597536))) (node (node (node (lf 9597689991) (lf 14362001424) (lf 9597689991) (lf 9597689991)) (node (lf 65424633159703) (lf 138555109113976) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925349) (lf 17181212708) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 1543675923) (lf 16912449566) (lf 1543675923) (lf 1543675923)) (node (lf 17181425852) (lf 1130511269750145062) (lf 17181425852) (lf 17181425852)) (node (lf 132506789404873) (lf 17181818990) (lf 132506789404873) (lf 132506789404873)) (lf 3211625)) (node (node (lf 99517413531813) (lf 783720899605282860) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747652) (lf 1153012773199069192) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507192107241) (lf 138551552344094)) (node (node (lf 59926403915789) (lf 819754094670823476) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 114358739402766) (lf 135804116164807) (lf 135804116164807)) (lf 140754200477928) (lf 1117010363385823299)))) (node (node (node (node (lf 1335429) (lf 131948911771664) (lf 1335429) (lf 1335429)) (node (lf 11142112669538808283150) (lf 9150485880549023481910) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1549304248956272724) (lf 936830094138802196) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1720439936224313406)) (node (node (lf 9740205152083120300038) (lf 810740295393411102) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 499755) (lf 137997836550152) (lf 499755) (lf 499755)) (node (lf 7315693605) (lf 127554489745446) (lf 7315693605) (lf 7315693605)) (lf 3424565)) (node (node (lf 30238650327059) (lf 6715398561528040243240) (lf 30238650327059) (lf 30238650327059)) (node (lf 8412670170696942895236) (lf 1269876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052578913616040) (lf 936856482417868868) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3416479)) (node (node (lf 127005875314855) (lf 7896161321232462676012) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966907023) (lf 8560226073697495678984) (lf 14966907023) (lf 14966907023)) (lf 1126035163082014898) (lf 963877534318641198))) (node (node (node (lf 1409392645) (lf 1080958476085461008) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 9150666024534118629430) (lf 12148170899) (lf 12148170899)) (node (lf 1728667) (lf 127553416003606) (lf 1728667) (lf 1728667)) (lf 3482023)) (node (node (lf 1140957189) (lf 900815587817930782) (lf 1140957189) (lf 1140957189)) (node (lf 2056363) (lf 1130493676355878932) (lf 2056363) (lf 2056363)) (node (lf 7986864231) (lf 13153894456) (lf 7986864231) (lf 7986864231)) (lf 3293509)) (node (node (lf 1237129) (lf 7822239234749645635624) (lf 1237129) (lf 1237129)) (node (lf 1646665) (lf 1130517868833275972) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 140753058562152) (lf 132507057873069) (lf 132507057873069)) (lf 100066497314832)) (node (node (lf 31338833158153) (lf 7822239238048180518958) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948553) (lf 114358605185036) (lf 16174948553) (lf 16174948553)) (lf 7986667575) (lf 13423370312))) (node (node (node (lf 7231862348606289805445) (lf 954863182198259728) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103366241173668) (lf 131955623329876) (lf 103366241173668) (lf 103366241173668)) (node (lf 6510338079) (lf 8560036937906308562980) (lf 6510338079) (lf 6510338079)) (lf 3162391)) (node (node (lf 9961448974183116652550) (lf 13422362654) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564735) (lf 1130531059885998102) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 127557308317776) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 319523) (lf 7896161319033439420456) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 138005219033204) (lf 57729796874249) (lf 57729796874249)) (lf 16175194287) (lf 1335326)) (node (node (lf 3154485291) (lf 7896161322331974303790) (lf 3154485291) (lf 3154485291)) (node (lf 990909030104334484) (lf 82472901722126) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121147509) (lf 16913031292))) (node (node (node (lf 10134610055) (lf 16912449552) (lf 10134610055) (lf 10134610055)) (node (lf 135801968418967) (lf 1080980466318442580) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925351) (lf 1062939679261130788) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 12013723795) (lf 1117009263874179102) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 137999850307622) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 140750642249784) (lf 128108608430249) (lf 128108608430249)) (lf 3244397)) (node (node (lf 125906229469349) (lf 810742497369554988) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747592) (lf 114358336749576) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507192074449) (lf 954870334661230632)) (node (node (lf 11068532865973856059404) (lf 9298059832039456702516) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108007568553951430) (lf 17181032462) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056427) (lf 136352529055840)))) (node (node (node (node (lf 1335431) (lf 819747494782369808) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 131953610063926) (lf 131403384971407) (lf 131403384971407)) (node (lf 1558297154291384394) (lf 738672806019235862) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 17249018097)) (node (node (lf 11342520453) (lf 954855485616750622) (lf 11342520453) (lf 11342520453)) (node (lf 1548467) (lf 1130534357481406472) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 936839987327336486) (lf 15906709733) (lf 15906709733)) (lf 3277113)) (node (node (lf 10256777031044682629126) (lf 9150368779262130241576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12027664485213765386246) (lf 2097307) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726091) (lf 8560226107782356140102) (lf 15906726091) (lf 15906726091)) (lf 3539325)) (node (node (lf 6715398561535624495238) (lf 9298113870836938735660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999913480043151502) (lf 81373255860236) (lf 999913480043151502) (lf 999913480043151502)) (lf 68727329300533) (lf 1135014320159031342))) (node (node (node (lf 4630683653) (lf 819750793317302288) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 13422559304) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 7674728322658879438870) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 94567463469188) (lf 1080959575597105182) (lf 94567463469188) (lf 94567463469188)) (node (lf 4094074925) (lf 85222083723284) (lf 4094074925) (lf 4094074925)) (node (lf 7986798631) (lf 15972810808) (lf 7986798631) (lf 7986798631)) (lf 3260743)) (node (node (lf 1269899) (lf 109962437656616) (lf 1269899) (lf 1269899)) (node (lf 40136939708425) (lf 138001863573572) (lf 40136939708425) (lf 40136939708425)) (lf 139104396091565) (lf 1597456)) (node (node (lf 10920724715757726105608) (lf 9150404811357684154414) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16309215443) (lf 135249326424076) (lf 16309215443) (lf 16309215443)) (lf 136905775440087) (lf 1080973874818842696))) (node (node (node (lf 2617319431) (lf 1135007169977434128) (lf 2617319431) (lf 2617319431)) (node (lf 103366241058964) (lf 131955757547606) (lf 103366241058964) (lf 103366241058964)) (node (lf 1827031) (lf 107763145932836) (lf 1827031) (lf 1827031)) (lf 3375389)) (node (node (lf 9346855575561) (lf 1080973869248479262) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228243487) (lf 16845668388) (lf 4228243487) (lf 4228243487)) (node (lf 66527500509225) (lf 135253889826896) (lf 66527500509225) (lf 66527500509225)) (lf 3490145)) (node (node (lf 1368227) (lf 9150548923247225389096) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 78074452492296) (lf 110514274869385) (lf 110514274869385)) (lf 1974385) (lf 117653516083230)) (node (node (lf 15772000427) (lf 963865984212058158) (lf 15772000427) (lf 15772000427)) (node (lf 120960574849172) (lf 7305649321597894688782) (lf 120960574849172) (lf 120960574849172)) (lf 8121147449) (lf 116561319559252))) (node (node (node (lf 13355901063) (lf 1135023662652096528) (lf 13355901063) (lf 13355901063)) (node (lf 855784546461073558) (lf 1080981565830070358) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 7305793448880598712356) (lf 1990891) (lf 1990891)) (lf 3260711)) (node (node (lf 3556941829) (lf 131948912312350) (lf 3556941829) (lf 3556941829)) (node (lf 1728707) (lf 13154607172) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 1107999865461932088) (lf 136904835899593) (lf 136904835899593)) (lf 3457393)) (node (node (lf 8412526040113757855906) (lf 8855256905078282829868) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663115) (lf 135249057988616) (lf 1663115) (lf 1663115)) (lf 141303419347153) (lf 810742501865848876)) (node (node (lf 130303739125901) (lf 131953475846196) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568553853078) (lf 6051207677487115059220) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1711436585662906428) (lf 1117024662070427760))))))
set_option maxRecDepth 524288 in
private def p26534 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x318c62380ad05760bb4670467b97e603940028cc900b62fbc26a815f05f6021c044808500b2362c0d28223043a08840998c131976312465d8cdb04222c1c58482fb0df2335a317c62f0d9e1062002c0e517e613540af867b010e02240428059000a362c0d1827d19be32ec18084d505f60164099812d18260cd42ef83791866366a002c0e500b62fcc5f78b07161213540af867b010e0224042821d044232bc13e818f04e632ec66f82bb06020bec02c8133025a304c19a83cb0bbe0de46198c630946001412082cd02fd00160028001181a0a4a657cbf301ca021c04481331b0d30ce24e800900020f2c12483091b120a4a5fcc5df0bb62fe25f9c4d505f619ec043808900b6021402c838b17e62fac1ad833507ea2fd41dc8c2f025a2fa449a85df03a6141c50b4bf380b6022404384d505f60164619833502662fca619c327026636a234fc6fd0d3d19ee072867b00ba30d4383c05d00c2016c619467b81ca01843838ccd0e0e017c030867b19250c6617c8318988f0be40ae8055005519ee383867b04c2018402d8c4717da32960af8059034e134c06e838d0026008c09883f70776331c23d846d0631311e383806100b6311c5f640078492001a623c0610e0e2c14581867b198e088c110821d04c2021c044805901b22f9c09880f718870aec1768cd4981b040c329869c97cf32e40998c1105f233440af8059024e00ac02a8c610492001c66783670772160466a4007800e000425785e70922310a383c67b04c20394043808900be016c042805905f61c1c6c58caf194a2f9c06e81330026008c6068c9f02620f841fa83271962177c6238317094212a42f681cf128d32be1308db28e0f1c1c61ec0e500be30f464a431189420c42654c4a50631311e1e38c47049a32ba61ec05f00b636c2383c67b01ca021c044805b010a04cc61e8bef04c201640af84d5034a0bec6648c1319761c1c66b8c4986ba12840e2833518c60f841fa824919be177c62383c70621311e00280011b6d31166b981028ca71c4432947078446336c5838b091976088410e826100b2057c26a81a504220bec26b86f98bce12bc0e9805501b200ac07b82bb0e0e336424585610a36139c2a886ed0e1e1be2383c0550952080c16581848c6718cc3834c3d8cf630f21f8c3f10879310e273816b1b6a1bba61ec26100b2057c26a81a505f6016c042838b17d60d6c1dc8c2f03a616045fb4c2f8952015418a4bd58dae1ada33dcd9904c2039402e805f00c201645ea867b1886362c617467b81ca021c044805f00c201640998c3d195233e40af81a7099e1324691867b1a3d30f6072808900be016c02c8d8b17ce303464f80dd004604c41f083f51af2177c6584bd59b320984043808900ba017c03080591b562f54616815f034e134c26784c91892311c6228d7118792f561308d991b56017402f805b00b2362c1c58bd49b57021c04481331b5535e61e58d789b6f040c6b984189b6b1c4433a4d718bba35c26d5c05f00c2016c02c8db317da324c6088cb9071e057c0d383cb19a213246d58cce9b67362c6d8c38b17c936be07982ba8cf7179c6b846358c6a19ea058c13f0161361e02f806100b60164004800500022fbc6668c95182632ec1cc815f09aa0f2c66d81a51b56335c0e28c63093a09246c383089b570024000848f095e179c6d54da98112017c02d805905f60e2c5f28be9179e13541e5833507c20fd46d48bf497e70024000838b07120d845f48bcf17e22fcc2f383cb091e12bc6d54dad891e36ae2738d6f061136a62ef8d789b4f10646ba83089b4b0eec0984da18de2367637e86ce9b330b7407280b30172016c030805d05ce0c04130805f010a01646ce82cd03b6081c0ae8da503b60b34103815d05ce36646ca83b919260dd40e28da09b3b22b46ce898e9b4b2c245838bef199a30d464a82bb01b20bec26a80f7034a368e0b8802a9b2b0e2c6ca4da1834a132426a83748cd3112c22289a8821b04343344d9f8a9608aa6cec14d088a115c31d4d9b838a318a6ccc2e7059a358c2bf82ee8c7719a431d8d978db21182619cc3307162f5a6cac3890455364e26981a49b23057c0d3410d8e461b62083c107021a00aa6c7cb0707162c0a6c6c1db045535fe6bf84609b17057c26a81a69b131ac4388869c9ae312bc6b84d8782061ad432ac6fd0ca91bde38486f69ae735cc3294d858e221ac26c1c4d50349360633086da8d1b1c5c3464d7f8e2a1b6a6bec6b70dae19e26bdc2cd1ac535e60048001060a35de20c8d758d6235ce38886cc9ae30024000848f060e139c6b7c6b10e221bba38cc59b058617fa34bc6970e1a1c6228bc1db044d145628a846d0a2d35b631c871c9ad702cc2948d628dff132c2e545699aae14bc38d85690c6f18dc37f4d57858a355a6b4c7210e25359e38a8d5f8582357a6b2c16102c60aea6b1c1db0419358615082269abf112c2cd85fe8cc31c5c3304d5d82de0b441034d5b85fa0bfc21e4d598a5e07da6abc44b0a5e18026aac2351aa7076c16882ba9aa3112c0a24d4f889617fa372c70f0cf9189631286e508d51ca630a87290d2b1c0434a46938e461a4a6a6c3bb07b11c5638b87149a971c8c3344d498e5619be370866e8e431c8c3904d4785a2082231cc6390cc9351605c81471a8703a46a0c6610e2e193269fc993017221d269ec37d0739) (q (ReplayFast.packedGroup 6 0xd146f3418582ba06121dec5f5077905a624b81689b0f01b46c3403d837200f2314c2f90c5132a617c8ca886230be4188470789921c1a10ec079043903e609e80f88b2f17d42cb41e582c207920d1c15f034506860af81a0830705740c1417f82ba05fa0c0c15d0301067e0af819e86270be418945278bee149a304c5f30c11181e2f98606866b0bec19a423f82c608fa1e2c2ff078905f60ae817c8c1b17cc3064d4f8592353a18ac2f90629364e03e8d928dcf13443734d8b8102362a617c2f9185d38ae62a8c7f096a194a710c2af05520a024aec3bb07ed17be4af85ef0c3e2572329c34d1c41083e32981028417082c150820e9c5310941d14e278aae16126e0c56109c119fe03481571be619fc6e04dcb869a372a712c03f1b95388e2528df49aab0ba46aa46658cca0a6c37086a69bf306cc6fc4e21807e31246b78dca9a3f06cc2ee80971a3e139a6c9c15f04fa364a70fc6270d79387621984009b970bc42478dca9bff0bcc6ff4e1b8046044a1e9cdd50b910f461e983d086130bc4184418d82ae06326fcc157096a37e270cc0df0125069e03e815f04fa069a694c48d0bc234a270bc0310129385606c802a9c2702ac21e4e118966373a388c51f08791bee1cb843c8dcf0bec03f83f5066915462a8846b0df61c4437346fd80d21bf2707c12d050916e60298314897f06c402f84bf0bb216e261ac45518691c8e1728282874b0be4250804906290e861d0842d07490f3e24c83cf0b491a8639186a10535383628084869c1703bc1e5803f02051ade1f386b69c13127c702c51d0ade151a6c1c46306411ade17981b1098238141328ddc8d07057c6c145b9812e163c2dc86b70d050f7e2e1828487b70f6c21183de8d6301b43584e078b860ff218bc2f9062d38166ed83229c0710cc21683f69c030abc1124dff87ce0c8a6fec03f079603bc18481210d5e195e38786569bf7012c089446588ca118c6fcc265031937de21983f69beb0be402783148d6312f46ed809782ae025a299c6b107961c44366841c8a37146c2994df381de04826f8c47b08fa00aa6edcddb0d8137be17d849f009e0d7418a4ded88be10f26f5c04b018137a638886b10d85379e03084bc84f709d413d82ba8e170d7428846b78d561c2a0d2c15f0349168e01a83c90d86168c319c6330d6d3796263835d0942144a6ccc003024102660ab805f012f12fc6cc4001812e000404c4de38cc219aa6f0c1e30575348e69186b09bbf00d43614ddd82ae13040c644bd85e612f41f283228deb1bd43414709896a09942f387091a3e374a6edc6d70d01376635d86ae9baf132c37f8dd588fe15726e9c48b09cd37462738dcf864232c437646c385e212641e4830887ff191435586c306410c7e179831e87fb0ff421583fe9b9b0eec1fd4dcb87960c226e4c0350129371e0258da68deb1aac37a84e2823f0bcc191811f1b8b197435f4dc39a52018437980950c871b5c321428789a201d419a4285850a0a9c143403d82aa00f2384c1571b81192638486489b8312d4034818c8dfb055c0778265031a048433fc67f0cbb1bf432e425f82ea044412dc25f053e096a6dfc45505c636f63098dbb9a9205426dcc45f064e0fda6c1c0811b0536de0ae804d02f91a3e380868e9b670e941ce80af01b934a625984e6830b12a40c243d187a210f267ec2e904fd1ca667e87291a5136c6236846f88de1572694ccfd19f51ca62f28d2884331ca410c46bb8e1e1aec190416982aa00e40f7816899fb179c2f08cfc8b9f02a406e40c38152030a2e6c5cd08f2173a6d6c15f034f134c0d34dab85ce3632396c72d0d530a6c35686a88e1b1c9c34cc70d0d3136a6104820f03ba03026d3c0a90181304609f80c0877b0ef42cb47038e221c0a5f3cbe71821366e0b081dd005533e60308cf89b33099c0c64d89803e121a6c3c4c106430bcc19046778cee1c1637e87049af308d415d4d7382be133c2434d718dca18f2695c06f019119d633a8d238e2218fa68fc6e50dd933fe65886c699f30bcc190809319bf1aec387863c99b7076c1124cd3965e09245634cd1890e17d42c8843c999f130c287416d82aa35f40b645fb888617ea183c2f1060d0c76179831c99631c3c35d4caf82aa05a2652c2f1091e0d2c183403d8492124401e816a9893123c1a684e68cfb055c034826503160a4c33e870f0d3503260ed80ad01b9031606280130191310e2f9844d0c1930f61e681448c1717cc305462980a60c4a313c00f0c52189a61ac4610c2a30ce39086d8982700240008da6982332f42ef8ce497cf179c2ed8cc28e0f128c0e28510811312440b44005800a039402e80891869088614183fb046a0eec08940898e0e00160728061000a3334002805f00c20224649414f8c76053a044c00500c2016c5f68061000a2c14581808900b20874110827904e6310a110cb051606016410e8131004603dc06e822118850226044800500c232e42f28cd2843b02b410e80dc81130f84002808701120184099812d182235e46638ca5044603645f34c0d801200046d64bf384760aea37cc2fb06c2131c19a46cf846a0a02002c005187919ee33d8cfb0bb633fa33dc5e70bbe34aa003cdb50d3900165f984d501ca021c044805b17de0014664867b04f209cc65d8b0716120bec02c8133025a0494609833507320d7466d8cd7000e) (ReplayFast.packedGroup 6 0x10841fd4c2985a2358a613c10f1a99309609380f89847128c0c04c21877637b231ac041093a308412486b90c6a05aa610c3cb0611284e2618a12983f13242518c1b834a068c0c18d55030130262548182980f0aa41064c0589520602600c28707ce18be31786be974303bc053803705e70bcc70f82869113011c0be488388be0fda38bc07506ca0292369c05f036a385a364c8831112100c43e46c78446133c6c846ad84461c5a1e1c3c30b2603e2143c06b1bfd01965ed80650d5a071c03984c9034a09841438337027204dc36980671c6e30721dac2e505dd00ee01d83b50d921b1c6c28cb11b051ab6356806718c60c6c143833706de01246328ba109660c8435f8cb11b3a1bb45d68c67094a0c641e3813708320f9c60e4bff8aca31a25f1c4d303452f8611d83bc8d5b3184143835f0d5a31925efc1e3090d1ab609c81370d592f76215843307451ab662f8c5d183a300c35686b50caa382c1268c6a97b310c421d839e974b12cc2478dd0876735bc270406580ca2f6a08fc5e918dd01966278287066e04dc5d28c1d027201941b583651b0e317c35e86bf1b3a0f9c601811f07662f625d2c287026e0194369c36518c1019619b862b00ca30743698c4e80cb313c315806517423192032c065066e31841af8ba518c9189e261849f0ade143a1d9cc630766102c20788790dd235141eb411f89820bcc032815701de00fc31380cd023d2e862f38ba097b30f2c20c43b39b0e33fc1d94bd39b0a00fc1e58304979b367435f4bab897a0f945d54bad8916159c2704bab8d7e367420d4ba980d237e2299c5330d592e9625a8ba90dda1b9409c84b5174a37e4610865317fd046608c86269753139c246848f19052e9663a84b518e230143298ba18bc231e2526c48d0bc6139a380c03b19491b56177829f04fd1b4e5268c5c89d713ac06b42878e021b541438043026e1b4c5d08bd317be0f9c0358139179a28f45ee8bd904ca13046f98dc506452e8636987010daa0a1c0218137027228f46308c1d00ce0f9c18f86bf0cba31746278c0304ca37ca387c03f0d851b4e38086d5050e010c09b8c630da601cc3878bd317c22f7c25983e700d60c8c35f8cb11b3a1bb45d080a510ca2f740d483b10bce13a25d0c41b0bce2f72387c6d300e61c0436a8287008604dc63180a50352318460e806707ce219418f86bf1962319462e8d9d0dda179c27483b108351b4e38086d5050e04dc09c86d317a62f345ee8be117b238d45ef46d398c60e843698c1f18e6301463a8c511b0e13041f380ef0d7a219408f8d8501a61ab44e38c710aae388c525856718ed1b4e5d080630da6315462b8c0107ce12cc07785e7063e219435f865d1b3a37cc20d82610762292c08f80d30aae1c3a369c06304ca1b4c0d98c871812361c1f386bf0cba37ca369c2651b86321c60385e70da632247154ba198462ffc6128c1b0bce06cc25a8d870ca632c461086ed1c46374c6134a4d84ca370a380c0750e121c041438043039a02924d9c0ab01811c3e4d9811d138d1b5663186d50e1d284e2ba850c8dab1b545094a3d838e01cc0524a139c4a318a36ac287008601d4526462b987a3172275c6490c550a1e275813718c61c3c1438bd3142628f45ef428782720a1c7178c6309d61c3c09b86e91a8a0f5c09c8e2f17421b5451ec3e714791b5663f86d5180d2e866108bff0dab0f2c51d428798c604dc27582870daa03845d346d58e1e1b54630885387ce219236acba1184a308c61084b300ce00ec6ec8ca4850f318c275870f026e01d4143870902720a1436a80631852214c0708bab17522eb45f18ba49853322c62b826f1c71214e4298c71180a31ec62882f1091e09bc614485390a6314c6008c5905e2123c1348c2987d237f2429c26510a51b566128c1f184230a460d848f00ca1b525f1c48f0da91c3e38780750e023202509cbd300ea0a1c3848be317b209bc1f48285142538e61f48a129c63071c28844eb9c62012409c86e91a8a0f6418944e989d6118c2744e3787ce0c7c35f865d1be6300a71ac1b304ca0f9c33f4e33814e189a718c0750092293619a846d0629285e526811d142d38be03a87009c5b04e41ec4e25868231826c1cd83060d32061a98349190132267118c889bcf123c2724dc39b0e376c6ee4d59894a0c526a2c42b08660e7a694c37f0055347e13085d0987b31940d98c4e8e2f133c0d1470f86920d0463f46e988421ba2007c655001d1c2626a83348e03131c19a46eb8bce194a374c425073d1b862228c3c8b730be42dc411f80d6047a2d1c34f0b451b7e1a38dc28daf0b146a246d5896a347a1e9c4cb07a51ade03686b68da706cc38446d1858e3562362c3431a5112fe13384be88cb01a4232408982aa02220b5c15502d50c0e1788302860b0bc4182430b85e20c2a191c2f30645062e0ab818a864b0bcc19246ad869a3892338c6ad0ce1199e35686668ca31ab432846a58dc21a92355c6e10dbd1916355864486f71b5c1bd46318dae18c2360c6d70d811a1e38086868c9f1c0432746a38e2e1a8a316c7170c59188e387862288d71bac23546a78dd211aa20fc6d5083d1a96369841e8d471b4420f437b8d8a0dea14dc6a705351a26352829a8c5b1a8c14d41d98d120762007c62d001d18ae315800e8c47188c00746318c62003a6eec06d1bb90a1e17d8286892f))) (q (q (ReplayFast.packedGroup 6 0x120c24f83010a8d01b60af8ae500da13040ae8add027a1b94658828706462b2c1f0813104c22bec0d58ddc85e304f409f8df0812305a455382b50556006400b802d0c8e2bfc32281a90cf22a4c1a782f10642130c26484c7098a2b941138b031636017c6458091092d0c865498aff069e15f424f85110a1e0d8428c8b030a3a018458984b906422f4c35e42f18c8e2bfc33c8a93069e19140d4802d002e00640b4849f1c0a0bc42b7851d0c4e146624385430ba616342fc8b170932168a178caff05e2127c21482b1086e2c4c180850f163e17a458b83d50b2e2c6c24c83c90d86163c24384b70f8a1abc28c86249c0b10ec21884c3098e0e7233cc6470cf11ae623b85488cf32bfc023804515760a8c15a8207154e10a421b83cb07ae19e4754464582d2127c15a82a30d7215bc28e86451526011c10385468c8b1ae40b4849f0a3a15bc323864498f30d3c31f8bd39b0a377c58b4645810a2bfc5538429086e19142a38abb00ae0f5c0b883cb12951ae63238aff005a2a9c7028a93069e2f4c322c34f005a014456e8c790d7219140024bd3957600145e9863e9c0b191c57f8169093e2a9c15a82a3085210dc0238045040e2aec1eb83cb1c0a15f41b68e9b099238c274dcb13056a0aac57282271d462abc10a896d01722112702c64715fe011455d83cb086e10a41eb8047154e2c1c4a58add15760ad415182ab056204fc0e3822715f6095406e8249155e0384426464782d22a9c15a82a300aa081c3234c8b827e037c06e8aae97ab099c491464797aa0124549849f066e0d9c1ae8b071606191c7028b1297ab014c214843707b20c42180c57b163d05a674d8b0f154e0c0457f80491526015456e802d056a0aac0b4834506aa0d645818b0716160e2c2638d95155e016c06f8c8b035206b40d18ae482d30124549805515ba00b424a8ea502d112560db8afa86032a9c5878e9b085210dc180849503de2b740288abb07ae0f2c33cc0b910d9125674d82a3056a083424a805115760c0421484371d4d12565538b0f1d3600b415182b5041a3aa45498add092a2bec0db81690cf22f541a783069d532b740228abb1d52092457d4ea985460ac412a89749d4f0f5c1e5898a991705a464586789d4b19e43218004968b0d141aa8b449d4704fc06e4ea18992068a74fc2fb074d3a6e15182b5041a2c3c5538e9f15ba07bc74d4e9f954e0a8c15a820d027a04fc0ae802b0f0a02e439f4e9d827a04fc0c0815d08e600aa74dc13d027e1e0c3c2802a9d331134317c2d30c1512f61f2862f09793a5e0c781d09d2b043c09d4869881a103c4344e9385fe0bec1fc4e91894a0f52291c5f70a4610f2747c16102be0892088c11107b53a3622a84450d453a2e1dd83d68a77078411545358a7614d42434e89831e33f40e882af0aea089a6f9c4451d01360616e8df28dc711147408d8108c1194632886e283f310cc21683fa83eb07e414b81f49d0f1c846a582e31cd6054c2a580cb074d387622f8e1d074d3a161dd845f064e36e41fc8e838b5204546df4e81858a02e40a3422d831e08a611682a9045139fe22f8e7d824e0fea73dc557045539e671082269cef134c0d04e7588861c62739c3c101f139c603c819e9cdf1b9c38482809cdb1534735c2e308ba1852734c37f0161399e25381809ccb03ec12c4dd588f23752731c5ad04661cb43094d9f8196367a730c4a702fd397e0c48216829335b40a44df388aa37ca128c5a104a139760c8802a8333066467e4e5b8a7a14dc2434e4588b2391272cc71f1c310f4e13f8281025a0f4a72bc2c30b4217fa72ac54d0c29394e0b781ca9ca308d412c4e4f8b5204541424df988ba37e2726c10f07b1392e0c3827084a30b0c12885fe9c93133c0d04e47835a325a722c5ab0c25390e1068e41840e38fe25381829c7b0b2422585290c0138ee0b782569c730eec1fc470d8b5a08cc0c486130e1a09c271bc331090d38d61468cbc9c5f01e401545fb9bf2166439287150bf51a5e17186131a92054a128c69704a138ae39287150e31389615782089c3f0aa41044e198b32353a6b4cd690bfd385e352872a9bff0b9c1154dfd8b6e184a6fcc2dd1be716b43094dd9899206826e8c20703be150a6e5c0531ab1371623f85429b8701440be4d77822a16a41414c2d831e08925b5c4a302fd2d8e0bf817d08da00440d14b61985a2d8c036806b16c12d8e6168b6b00d22d8a616c05d00be01846164cdf80be0d14260809519be0c8a01fc3cb007e35dc1844d83894635f602381809ae30d94717470b89421c2a003c16b0496001a6b7c04102d635f436140f581ea00aa079c0f3047d1b1e03c86c6800b001404a4d238aee144267fc0311c2e348c6e546ad80f21ab22dcc4a10b7133e600881829917190c0474c89809e0c4a643c4a900aa0c62292c02f19f1079629281e4990704cc1414c81805e016c70c4005800a000263dc35b185d1aee1ad8df48ce71aec3394c1f838a307a62ac4a118a91bee1c986fa82d7092c0b54c57897600bc06f8c5682d7126c0b54c79893a0c1a63bc4b9005e039467c4c75821e0962639c4c70a2131c611a8282800f001c1494c598976017c0718c57842a024c6b8818a98ab0d7418a4c5389aa068a323c4b900c200bc07286238642024666f8090817b188c32380bc831b01a4132818c98a308d41748282987b) (ReplayFast.packedGroup 6 0x2c1a044c3ff007201d4587808900ea062a1ffce9b18210c0609b83fa831710ec218806f074d055e03d8646823301e406e409380423622044c49f056a0aac28e856f098614442ae8089071e06441124089887610c40c5855c8003024c5838b0f060200045818119011212540ab8039154e31dc58984c3163e10ec21883570317036c1cf415786023042049cb0f060200045818119011212540ab8aff182200d458180610eee31e4049415786ce356208cc337067e1632000c301161e00041aa834f160e291c57f4001897601ec55782fb0602314c03f8acb15ca017c0ab849503161ddc5538001005e029c31f83330656219440887390231062e25d82ab05f60c0462982b500f60894572805f0112131c587849507fe025431e86e503162c4c28e85258ade157225dc2fb0602314c572805f01121254587813d027e00e401583ff1bde057457f8add093a0d3c04a863f1b6a14946574301802200e40278aff069e004401c804b1576013456e804f15fe125431a8afa81132c3c1808089066e388c25d408981122c2a339c15d009a00aa044c3010ce602245558b0f15fe2c1c25286ba95572aac180849515ca017c608804b19fe2aea555c673060202245558389160d2aae17d8c53009a021415a82ab155608ac0e9810295570c6c6c74089860219cc5558ab9009e012c24a8aff15760224557805b19fd022624a8399162612bc2b28de70dde36d404480c4957330441804aab86020ffc58746738ce60c023eccdcf149919ce3398b028113125458781e7040a022456e43ff827e0ffa339c061027e19cc01680c08ce704fc06084b3092a013456e80c503ce19cc044452583ce031a1ffc02d00662b7410280c686030c04581803900b21ddc24a8b0b068e12cc29284b3068e0ffc5e98aaa86af14742b8855c86030d5c01c80810fb201ec0088495161e0e24523830115c9291e1ad8d5886032c4c180803900b21ddc0c586810c86024c25dcb0b06a22bfa0c5c4bb0316085455747d9807201ec0408059092a0d5c1c48c7b16262bfc5728aaf16162a9c1a88c5686af0aac01c807b056a02041128495161e2b945578b0b154e2c1c25a802f06ae31646408b130c86147426686f3162e1234272855f0ab91eae6bf8600892b2c3c24a87ab1525125624a8623961606f457d449583520a8c214849f148e125428e856f0c4e17a43ec449596261eac0d484950f8a2a4c01c8ab301022c0c31183370e0e15f45a2462389721eac0d484950f8a2a4c553802f007201643bb8622948f291c3d581a9092a1f14549803900fa2aca523ca470f562a4c2648ab2948f06a424f84950f8a00e401087ab1526057415a82ab056210dc1418ab300f20684115851d148d2ace57281b115f5291e2cb84868f8b01343e244958f562a4c24a8adc90b311dc2a347d98c16150a1b0c361074518ce21d84310df20e8a1e7c633079d1f16253820503011eae09b81391c623a6c0d48431086e291c3e2836b06ca0fe43d58b03159610dc21483d7027e04f4039815f00560f9c3ee8abb07962bfa3d5c431086e0fe415582b104fe2b2c3ec826516060f9c04e813d027e1eac3d7802a8fb310dc21483d7027a04fc55c8af10fb22bb23e2c1a91d36291c51e80a500de01d45728acb086210dc1fc82b1055609fc15a8265044a2c0c55783e70f8a2162523cab3147a291c5744ab3957e2b3c09e8431085210dc09f836b06ca0f5c59183f9164e1f661e583e70fba1f6404e802a948f2b3c0348157157e10c421b80a500de01d455983f9164e0f9c2608a470e8a388c5958aab06822e82523cabf085210dc1eb8b2307960cec5234e319c623a6e0088043007138c65858e3115ca06cc57d4e3180e6381660880389be30dbc0524cdf856a0a8c09f80c1018a01341044c8b80860292629c13d027e057c040802a988f08240624bd3837a000233cc13d027e19e25a3c45d02a52ce60288e9c9667112c164860082070204629400f801e040a552c49f0a211ade1a286b6919f0f9c66f477780720ad421882ab086e2a9c3bb8aaf01be2a4c038807300ea2b2c1128b0307f20f9c3e2cae515960aac1588afb04fe099446780d313711dde037807b00f201dc5498b0315ca2b2c1a286b715f51dc63bb834d0ee11dde599834316711dc619d8b468e8b1294024836906291abe17d839c8d2f170c141467982ba011c0154647856a0aac09f80dd0732089a322c45d0d2d168e373813a892304b409d4301806600bc55241698e8a100c3a1409187921dda002c02f000901b60308322807b14746b94039954e02445858afb0bce00e4549802f037a0d64002863f0c8636146da86f3007a0be417d8aff160612cc624403d8bce00f457f86c3162d00f609e813f188e00f456e802b0922057c27384b515c900e60488b0b15f6179c55381690602168c0ae815f15ba2b940e68039092206e425a877109ce1bbc3768d8500da0c1c581835f15fd168e0488b0b15f605a418085a30bce04f409f802b05f20bec57f8b03091e04e409b8abb15960f9c01f45a38092011c0228aff15ba2aec0dc863486030d3418085a28c4b0be417d83748b470cdc1a6858d9ab22bfa180c04915fd00f602a805315ba00f455d4091827a04fc048830100560be457f8429086e2c5c1ea83c90f8d14660db8094864306c404a430182d2057415182b5040e)) (q (ReplayFast.packedGroup 6 0x152c26786c71cd606945f4872700b201f403980cd0d3230c45b88271022e022c04685b505e53d0e0ed82250a2e032c2a58f43168d3d56168886512063c2417382ef03b628d454586210b5a19147a9c0cb1cf53d4671184c9044d3c2651a82db12ca27a478480d31e723b0c1468f4b9516187c544cf4515113ce664e8e7117ed320e03981a490cb1ff43fd82d112063d2c17282ef05c6320c54488650c41320e0b782d11e9608d412a82e512063ce44f480d30c8a16a46414f4d827209527a5c9030ffa1fec51a82db1e963d3430f8a8910cb3d144f482e703b635740b788651e9f05bc76e4f4d951618842d686450196034c4f48d8d85ce155c6c64f4b920605bc16882ef054e0aa417382551aba27a407d80b31bbe19ac087866114f611240a14f47866e139a432c1d31646096c11c823700963d1c4324f4983a607340398dac9e8f05bc28084f5090e14744294f458a9a377c7a1cd491cd53d0622c8b2a974314f45d04f3f82ca06fa79ecd4507f13cee73b8d8b033e01f41fe4c53846a3b946aa85f518a53ce617481db05a205bc0c782090a2e15bc0e646778cee1692078c23701e20952784cf0914690976157825c9e6f22c46ef896e9e6b279c6ef89009e673a044c74f3181962d1a797c5a915fd3cb64588add11e53cae29f8619162d3ca65e080df17ed3c9e6f18dde98a708d46aa82e90bee314a792c45f01013c8e087825a9e4305bc1054f1f9c1217c278ec0fb021e05142248a7a9e370ca41b84f1984aa0aec0b281d503e1078e0f185269e2f38bc1fc4f1581a62fda789c32706e13c46069826a9d9f3b3c48e4f0f82ea0952786c17504b53c2e07d810f028a050422480b9133128964be8add144927664ec818914493c264b2818913d13c1e61783da9e0b247406988a09e0716a42f54f0191623bfe62c88fe9dfb142c2f84efb98b228c274bc1371d2d3be619383a09dc73b8c4be4ef78d060ff2197c12b065e0ff2565c2a7055e2b2a6bbcaff1aee054277ac1f11de7059412d4ef182c63952777c939159e22826cfce6b1b3e2d1a776c0b30dbd3bae38a866108961ce430080b30a5230a2774c2a704a93aae75589e49dcf17dc0ef82ba9dcb0b440bd825684d7352c349826b0d413b8e4d38df91161377e22e8dde9dc301bc0524edf82de096a0f9c52f03ae07ca10dc69504353ab675689e49dbb04e412d4edb89f217c276cc17b04b53b5e63b88b09dab31dc4b74ed398ee25f2768c16f03993b3e4508d6112b53b3616f81529c2b036c70a4ecb827a08dc6a94ec988960b2476081449d8f05e4085825a9d8b32cc62682651a013b0e5f48e71191d358606982df1ac13b066b68d4e9d7f1a3c3314ebd82f2369a75dc5cf0022030a75ccaf10cd53ade12d8b0b07b53ad600087771d6714a466f4eb18a3a0822757c2d1055e094c1034ead81a623fa755cc5912dd35fe6bf82af15e135fe6bf820c9d5308d45784ea783aa0aea752ca8718b2269a751c2af0542095a74fc0a303a53a7623a8473055e0a840f0825904ae0144082802a9d370bf474f4e7f82660962732ce23055e0a8472b470f8472165a1e7c3cf0e1d395e12b825900a20602293c37d0a4d395611b802a9c9b0b446a98d650472121a135c21704d6053235dc2c708961aec63b4e318cc21ce2717c4330739388e1138e0504552f7e6b28bdf0575381603c81a49bfb31dc4c74def84720aea6f3c2f905f60dba6efc0d302a5373e4f380d312011abe17e86ae8b2316442434dc1831232726dac0b301d9363e039819e9b1303845e04d838a1216126bfc0b30e71358622d815299ff05bc5238254995f047422d8150990303ec1ed4c7b821e0f6a63cc17703a531de2258e8098b3355c2258d6d1d01315e225860098a7121c2de819b050117060b281f48b7b16f42e08486985b0ea404280ec980b154c2aa848697a705bc0e94ba588be0e8a5d0c2d102f62afe0ed820886730c9c1fe403b867200ea31ac2e7157d0c2619e830886430d6431a405f80be0c822fdc4550bf514ce1a68532968b0cf45d24b2b85c2395225dc4af09752c9e1e08e7e96470b4471d46d386b21b4a58fc04b136507660ac81d886f70bd41bd4aff88ba2bfa572c2dd15c92c5e16986088e730b2439c458d80ea16321abc4cb06ad111e2238e568e17131c3854b13869e377a587c2fb18a52c2e02a8c048e1307246c143a586d60e92040c0810e11061602a8184960f0b8c6a5872108ba2bfc0a885a9022a0fea581cc2f1c46081a57fc2e30c252bc6164844b0cc239940a24aed85a631d2574c18f19f92b9622c8dfc95bb11247404acf88ba352c390815104d2184a565c23710c9003e0538037001d2afe6b082ee9577115c2308c350db2152c6a58dab0196054a55ccc330c252aae1748c2c954f10842158e4c948f0abc14f816f04112196113822b015238ba429c2d11c4a095a3b8c2d102de389471d47398896051a36fc1470d77199c38f86008ce701e46d64647888a118231ec63b02a5098e1318216861300d424784b3012a1b7c31f863d1b0a32c4184840700d918d62478ddf0bc20eca2c6c363191512ee2458dc0892b0984132826917ca2fd426981a487ff0d941d2418b827a04fc339408980ee04c2000c00115263a6c702809d161e10c421b83ff00721ddc03a807107f202245858b031596214c3b8874506a6) (ReplayFast.packedGroup 6 0xa9c08b82d1155e01641758c9d00b20b5c153811705a2062445e845d0ff62bc41378bd6955f24744508eb91bbd256e0b78f4d0395137e09b83fc84e30b8c22e8dbb1cd5016608b84df00b1021e12d849f0272074a02cc08700b2256c0cd815f022e09c45d085571b56032c6058aaf0ec9302e43285f50bee121a138c27105a22fc631082ee96ff23fc468890109b638d24adc08700b209c416882ef03b6045c31085571b56388c06584d312b62abe1718b4717e219aa4adc8a111a2240414687618b5a330a138c059010e057c08b82710ec217dc4324761846a0b443b08e7f05051d8611a82d10b522abc7b4876484e3016404381db04e208ac26781a503b62acc00880210ab2024c2fa8e4d18221dda138c08700b20b44177861f03b638141388e050992134c23d80cb02be385411b81051d962c9c21a80f9026e16bc450893912b616dc322427188ee11b41688270810f1d8402c8087022d2ace008801b05a205ec59140d185c63d0a043c087186e145c2a58c0b01a21c84735876511a20b7430884dd0b522dfc2ac855b18562acc0998ed91c9930de09b8bcf1857145c2a581db044a03443908e6b11a20b74572861111f216a41cc83fc9817228449c82db1e852fc61648eea979f08d413f4b7f96e22da41338b7e973b032415d46df8592112c36f4b5f9e522e02591c0c1040d049611a8b2280b3045c26f8059024a045a4e4cb5f173a03945f74623884210941d343eb9a520e9a1e7cab11d4e085a092c9cf05a20bbc5e783eb046a0494141862309a6068c03c80210206057c1e789c91dca143c5f6c58117cb15d41d049c993922a4e06988e893932d7c4e48be88c4716a4782864511410f3e11a82d1155e170c2f48ee7079e0bc63118a92824b08d45e782d100fa04cc0968125034609541e7847b099205e46cd82f10b5e0aea5ebc66b02a116be54a8afd037a2c321f5c103030e06847248e77033e39c4264807d07d63cec7ad43eb87d62f5c4ec80d31b9e234470e828d11f216bc6614bd792723c145eb8ec304d22fd21f5c61f041e3d5c16c89d901a63ab470e80d10a9a23e43908c3919da0fac30a4bcf9b1e01cc11a8f4a948f2d7c5ad80e116ed285621c83a693b32d7c76189c9837a2fc202cc0590ec305bc7a781ca89bf2c8c22582c9055e291c6ae85291dd90166043805889bb137457e4087846a021c13f44dd95ce06c454a43cf9d723b3a043c2d11cfd016608b8059010e273a068c44b05920b4432f87131aa21ce430080fb0166096429482af0419021e16882ef01a2021c49c88d101a6137416882ef041e28cc468893900ee0f3c64789d902750f3e51982df01a6377c322866b0bb20f3a043c241010e1d844a78189191e2f941468077120230ac1348644879f1c546a740d185a2034449c88d101a60f3c24a84dd97ca2d7c0d88be8892b03242e7820c879f112c16482df01a614a430087130e3a352c31c814d1aa20454629420f8c3e3d62068c2d105de0904043894f0312323c1468a66810f174c30f8f571eba2da46478087011a06f464b85e9193632641348bab0b1e30ac64981330e16302c1e78c9080b3045c04282d105de090409b8139092a01640378075013a03444e489bb123a083c4f3828d09be32e465e83410a2a160465d420f9376187c4f28f5b09ba0ff42f48cbd192e099461b40d181a21d845f48bd717ca2f3c5f6826501de0f9c5198a15024235042088659006e083a24ac495139d31161ab83fc892b04e409b811705a20bbc62284948ec716b432244958482034424a87619e0a034c6e788d103120a34647449597d22f5c3b084950bbe28ca3b0cbe917ae125432288d081a3187c7ab8f591eba0b646478be51856302c06880d31d5a09a407787630ec215343088725193219847af8738988b037400980a5066e0b4469585cf041a04e409b82ef048231147ba857b0c413dd606e80af0c420edc2b88f730b9a2f9c5334f73864e3dc622f839c988b174c30f8f571eba30ac6058bb101de00dc64c83cd188a10727b7c45f1e2d2abe11a8aae9edb134c03c81a29ed7152c1d04f6985c611743fd4f6781f609527b2c4c50b95276607d810f13b239661648d510cce39627b1c06f014a004c06e4f619eb226ea1e2c3c50879350639c8d4101cd3d7e1e6800e9ebb06247ac4f5b9376277c45e845b88b60b8c572811d1b753d6651888d11e8b0b7c7a24f57923a258449c88a105b23d127aac4710a1d3d2e0d184d3026e0a0a629c0fb027530c66508b6f036e316a557cee50b791fee3098af10e491fe602182068b6b16a430b421b81a6377c2a6821b0cd9045e3fe87fb05a2045c11a82e505de16d43fc819b10ca0ae42fa85f718a6121c5d0862090cb3ad46aa47f985ca0bbc48189e905be3d2c48189e901a619142d485ab050604b45404119827e046455745b5822e0b9411a890305021fe42da89e88ff316a40ed8225019619122dac117046a0b9414085a91206034c32242f380ee032208bc90310ca1ff43fd82d1146a0b6c78482e703b60bbc7aa861f1e86045c7118dab08da11dc269819d019619142db8a8101b22c9c015827182f2150c1044117946a219448182db1e120b9c7a1868308ba152c2678e6b034a1cac00d807d00e619bc0a8811d1502117c1fc813b086a10dc6a98deb1d5d022e3418cb9030e28d416d89650ff2)))) (q (q (ReplayFast.packedGroup 6 0xb2c02c8ea50ffa166412c810f18b229da3fece491cbd066629d82351cbe09ac17382cb00b21ff40d4825904ae395c0998139094606642d78b391d3a0aea4b0c53b046a397c13582e705960bbc02c861f04b2095c0858133027206645748cfd050619a472b8b3918463a7413d85af162214bc4b04bbf8ab2156c2434aaf9dd63a3a29dc0590a7636ec72f8bbf14d11fde3908aaf05b6352c3908b4704da032c3fb86a0977f016470f8e35177e152c63b865f0e4239aa5dfc26b1d9601645df8e8f85ce0b2c0618ee5045538d613582e700b2387c7448bbf85b602e463b8bb3159e197a3fbc1d5045514ee72f826b05ce0b2c17780590c3e14ec51a8a8b19c6391c48185ad058a032c57f87250aae1984346822b1e3a0abc15a82b71e3114ee1358e5f1c6a155c165826b05ce0bbc30f8e491d9606a402c853b0196030c3bb82c704d602e463b844b0d762ecc55486390dae14a475383a904620abc11c8585044e13c40e285cb174e2efc0f585d90fee0a6a71ac2cb04d60b9c72f855718ee1aec33185290c9e38d2744ceeb1dc538d605c826b1c6a0abc113822b1c46032c26480e90752161271ac26b00b238d472b81d508da388a4acc6d104511ff6165826b05ce0bbc30f823504d60b9c1658e4904b204cc09c810f1d122562136c2dd08ba2bfc13681508fef0b74519453b85960b9c747822b045214ec157825901f6042c082810f0fee1ff472e89648fef25640c8802b0fee39643ef495992b216644b14def8bea37ba775c04b009a096a772c2af03c202fc0258f0e9db33b641154ee3818602fc00d81e10a763b6611284cf0349291e05c89a683cb02e44c740ad815a07924e4ca471392037c0718bb69dab03145e046938cc23a020a6cd4b0d26053410b8115030e09fa71dc15d02c6095a71bc3a307420df471b47cb8f961f3c0154a8985c22a226bbc45d05c6352c3908d76934b16a4200466984ae129c72b45c1839a074c0398d9084d709ac16989cf0b820b1405c81d70cd238ec11882e10d4117062e089cf00b2269275fcbb30bca2ef2753cea71c75170613582d30c3a3a6430485290b82397c16280b903ae295475f81f68b8309ac30e8e9900b225bc05c8a550cc61a3c13582d30c3a1824294805912de3b542e082569dab0a9c1774ecf830e0a02765c10b1e193b1e051850903a119a6162865f0d16050433481f09c770b1412b825902ca03ec71d410982120962760c0b903ae07c271dce3b028119a607d8ef284d701643348eab059636ec16f8e5f058a075c71a8ec1046a3c4451a826b1dfd3aae75589e89a9314142f846698596273c3348d489d8302e416280590cbe1a2c7858ef49a930b846a481d71c6a08c47634e3581720b1402c825704b2059471d8f0a9a93016471a82351a9119a630f89cf0596016476082e1046219a40eb8ec7858a1a8432f8c7714d119a617086691d733ae479b4ec184ae096408585f10a0e308a56ec4d10b95295656e8a548e4708d43914eb98cd619847994e5f80b2263a368c4d30b9509ae16382df01a6075c05c8c770cbe198c135868f0da228c2726c9a505c234a46dd4a899512240a4d2c8b11e8a2692724cec118ed391e48187631515352679b8d491dc5098e1318dde9c773afc0f842638cd619b4316869504c538d602c89a91d723cda70fcefb12f938760c4828d1d8536f60dc8c969b773c044814d299e4e31da671c0b91351330e05c88b0997f27a44b78ed5197302e4331868f03e9324e51a8ed311a2197c1708d4b1bbd30e606989031dae22c416486630172075c34781f0986f173c0088da698571a0c1d34a87950e31947238b78950f2a1c0da81bb189d2dfe198826e92b705947b3412980de01cc11241258252066208cc0df16e1016602c82d1023205bc09282e703b638ec6ae82090472150412d8dc71bd608ac11280270079049608c8125023205bc751825b1aba256c09c81ca96f7387c1774ab3970232740d68c6e950f2d940d78b6890cb0c64643804f040d04664a78059023217cc43280590232076c16882e705de3b1c30e861b0be63b2c5438b7b02c608e45bf84cf034a006c0108ab3007a03046144b7f83b60b9c6d58e2308f638525bdc1db0a2e2dec0688b7e98170b440bc87f896f70b44667862702f60822543c1db05a23ad415d43cf899e157214bcee70ab9046608c88e8843706847248d8f09922dec65f81bd19c5046610d8a8705a20a5c1758f61046a01642f982d105c6302c0c389cf01a6377c08c866d05761a5410e83ce98171174171823505022f3c5ebc5a9022a36f2543c05905a2187414bc2ef05ca287210dc05904c2086c5eb8f568437098402c8bd7052e086c14685ad1986191475684db197a0d862628f550b95086e16d8a8713ce062410d429780b22f5c168861b0c1618241778421084a10fc2a08539054e096407d85eb0be21314288855d06c2032c16d8b470cd619b43308695028a0a5c72f89ce86c30d841d34bd785a2187408bc53f0c11016602c82e7022d2abe2a58e6a952716ac32249d9859235423fdc3290741045e02c82e5022e0aa415382d10ff605bc6ae825512b737ac00d8d91027213240e947fb80b20b9408b8187034239c46c784c905ca273c54989d9129d045e02c82a705a2256c02c82e5022e2872387c3bf0b761c3a137ce5b0a4e121a08bc05905ae) (q (ReplayFast.packedGroup 6 0x1d862258f330cbe352c7a987058b4e330c6a0468980b225dc4648c7705c6197c6a58a348c23197c3338d4b0e3e1c6479a44518b8604b41ef810307f9098e0268182829b098c04582e500b211443088a0d13d226a448182c10ec2075c06982df0d161a3c0a682310d111846726896f14ee14bc4f2445184c6114454489e888a3022c16682630e0a273c16482e108a2354439c80b308920b24225866b0cde1c543008d4f0a52091c10681d505351146170865f1a96377c47f854d0cbe199c390871f16563d04308844708a223e42d488f3025a3732504c4a304151de62b1860084c7022c172805904c6282450689e913521de4160816703ae1d84147868b1516187c177890318720a7c16f814c9413098c3d889cf05c20b242258f330cbe198c6a5868f1e6e1d860b38ec084c7022c17282cd05de187c1318761151627a4170890301a6377c322866b0b5216ac3308a81020204b422f8dcd14f5281e096845f1b991d86131808b05ca0b34177861f139e0b845338d5f0e26352c224cddf11d1098e166808b05ca0bbc30f8059141a282c02c89af05c223240698b470c8a19ac2d485ab0e2a281c70c812d08be3734501408b929e022c02c82cd0ec22874045829d0542098c16682ed089201644bb80b918ee197c6a58a09176636dc7718c5d0022010c76c8b71037606b465e8c8f09923812504c05913de282446482db146b155c798822a944b13242f64761941a28d4144877888930a24662426381160b3417682631989022e045894e82030b04224810102890946225810104a1083e164844b0cc21c543b0408b841e289402c82e71786283451a82890ef2076c6048afb15fa0aec31081db146a016450682331206034422d808b1502388c23c85bf164e08fa604c61f18111de650689a919c6059c3bc4c09946a076c1738f531c8d2f0e5e18a1c978b0b8c6cf4bc3944a083c3828c0905ce2f0c6dd844b05861fdc74e4bc385860b9c5e28bc298570b6c6574c0985ce187c6158c090cbe1c4c63b8d5f134d310e2cd8e4898572f0c604c2c3178b1fdc4744bc38592112c32f87130ec31ce46b586008e0b01644fe421b80360044060420f841e3c24481420f943a289410780590e0a273c0c48ec3191e3ab42a6821a8e0b187c3828bc303123b0c6478dcf1cee1d825e1c8bd13ce2bb62258e2b1bf11c164d788c91416034c70e420f80b21c144f789bb041e0a3c519470580b20a2414689af1192282c30f8704944b253c14c8a24946313142e84a09941201644f78a3112fa3b4c29781671971282602c828912ee31645044a7780b229dc4d74aaf80aa302253bc96f02ce32fa512ca251439295633087151aa209346a74a25998a016414489af1192062402c89af01a63ce24b0c1d7058e31dc16c86648f63016450689af119225dc1708d2884c701643b2826305120b644d7477998ba36dc5d94765992626ea131c059051226bc4648977058a034c0eb82628e0b01647a28a088a3f0a24650426b85fe0be41ea4119976604645f441e5874e0c9c1dc41998a3e0e9a0c8c5070be1039e05c8bc0810f0b4c334860c81070964028825680b309ac0cc82d301ce016411a8e7f15d1016602c826b03320b4c07382e705de079476580870e0a17cc29480011aca181404182af046e064453b408384d6066416980e705ce3bec177861b03ca3b2c04385f30a5200046b2860504b20aec0998139020a078404181918eca1ec422d8c2a810700ac70a8191010608a40e884cd06561432382c52900020b9c5578ee50ef2030c6f7803d0449021e0bb808683cb01640f287048ef3009c00c80be8e0b01644c78059018a06643258705176519363fb865e845f1174171815081cf01640f28059018a2ecc02c80c503320b4c07382350d222bb4117826b05ce17cc3bb8b5b0576075432682c514aa197c3318de10d1e06dc0f8464d80b23afc4d3429985ce0bba073c22f00b23bec13582e70ef2079402c826b1d122ecc0cc82d30cd20abc29480e7021e096c253854708ee147473240e780b2193414c80e68ef308bc0cc864b00b203140f28bb30c9a1c1652a865f11d21c1450e464b85a6310a073c05904d6192c07380ed01960ea44b0464d92fa244414689a685330b1452a865f0cc61a3c0fb81f5053206dc777464b8c9619343308f2d144a1c161718ace8d2304e412c40e781ce192c3268d4b0cc23cb42d3c2e3168d08be0cc861b1dfe01640cc861b05a6182c0f280c5087e2c5c2948e990ba617e41208e5f045e2f1434881650066126c12d810b19522f0c1a786c307921ad438285a68d2307d434886391d0108be13582e70332186c72f805903320b4c30581e51de608dc11a82af02c610fc2128421162e14a41358f010d1e07d40b281b704b61de40858e151e3e08ba77fc05903320b4c30581e51cbe10fc2128421162e3bfc780c6631d013bfe32780ed01ce0ea40658f1f07453bee13582e70332187416982ee98571fac22f8d5a845f30ac1174ef598b226825b7c1b316dd3bce72b8257094617c2776c4a304b53a9e2d483389d4b0c9c7474e9d8cbe3cca747c45f1e7939762a580cb045138d60f08e689c3f05840af82269bc335dc4504b3983762dc253bce15044a39a472e4961844a3b6403989c88ffb28c43fb88fe8c2f16dc30b453b8bee37820ccca6912c2066429d82351cbe) (ReplayFast.packedGroup 6 0x13ec7654b0f961e055a765c2cb089e38ec1e282591c96125472b4083864e01ec1cb839305961874775803901050f1611b83c4810700542278083078b0acc11c83c49d87069c1fb4ec182ba057c0e74e898af613c427e81e31c3d2a160ae8e88829f115c0a74a4f949e104c5424a178812102c50b4ebf88ea120c2a44d7d894e35f2612c23718491ae623686b89d7330bc1ea4ead888621da755c379061a1522009c0130022037274ec60112a93a5e08783d69d13057c0e5405788ea129c02b802b020a096a02bc10b00ad39fe66f80389cf70b44790816f157e30da73cc6d7082139de03a80470149043608681509ccb272443c4e63808e3b8272fc3ad1045395605183729c9b05ec4294c979c9a323c64b81bd16d139367268b7903662dc2726c1b5036232f270fc4871c3e32ba725c1050216385212ec209009609725e7c07700f22f3a489c91303a5391e22188ee9c530eb45224e1d9aca395415d4e1b90f238661938dfd90d221f4209886290f31b24205840f10f137e66b1845708c1378643a840f10d9373e212839c9b7701dc037813a9b3f22e446688ed1c3a2272489cc8706f1243e6548378921b0eb44e14411921a243c20889129adb110c2208a5a9ad7242420988e29acf115c22988db11e2104447e4d6391ca354620788ec9a8310cc1d34d29875a290a00ec01d0022044a671c44d0c0d1c36144870c98af059c637446f999e130c23749a18592198438a873918ae02cc4d0459d811621c20f4c1e90b3a28320f4c59b03d1334610e827a995f28d46578486998701f46c842779a320d3c5cc40899972022207bc27701ed32fe0218da6951302345444cb98046007406e45919ab6164421e4caf8126009c06e4c93847e0aea5d8cbb116b606d45dc40f781ee30e62c9823e985b11341ea408b81160b3414c8a65185a23a2128c2c104a130b67a289ce8c2f0b7430b4c0f9c3637aa501c2e11bbd07a62cc8a0283830afc0f4824b04860702604c2cf05ca1a225ebc2cf0d192f1610a8c9c9787032c0f24b4780a2081a57dc45f160d2ba61df843c959f16ec1df83f695132de41a18b74950313446684a7b83ae0afc316469588da129c2e041e588be07945d2466d85d2063c171845d15d22f5c14042178cd619b4316869504623b3c10b460b85aa182a53bc2d5057529560b981cc948f129c2a14a35804a007c06e49e5859a0bba2cec59d14f52686294820a8b2b16541e0823e91bb0b9c16688dc933308ec1404961884238a247fc18f05d2145a479c4af06411ff6011823f0b2617b23d8c5f5047a0aea3b0cd4b0e422f1230bc4590c2d1c9e19383768e0b17cc22683bb0df60fe2223c1011ada111a34cc171013e074a346c44d0c151a2630d82ee8d0f187c177461180860302224c46d0ab909462d682dd051608cc22e8aff0c8a398c39380cb03aa1a64725822483e309345de408b83e2022c167829883e3263c4e7805913fa075c17081f10cd61122122c4c7090d07c605c82c50cc21a343168141048a07c2045c08b14d107de28581d0830f0ba40c781870cde1cac57f8e6b0b52152c73c418785c611742d38151019604543088aaa811707dc458808b12fa01644bb823305b6117422d89a108be061c6a58721159e054457f8251022a16a46e68998811707dc458805912ee022c17287050d0e1a2430f89a711fe2792343c687030d1c160fb88b112de0b7c2258eb883ef022c0fb870518ee199c38f80590ec21d9454082e70cbe0b243fb8a1c8ecb187c0c847618f621d941198961139d1c167268eab05ce31dc32f82c918b21ff2308c2af15d107de63b865f0d0e199c38f86630d1e193c05c82c900b20b940fb86110e0a357c47f89008e0b23fc4644689831e155c31a461198ee112c3d889cf05c218420fbc08b05ca141c30f81f705de0a7c4e78e9715d11a1e7268dbb1d5617f617488fe843f0b2452a40ad843e02b20fbc1d703e217f40fb46858a9616a430745fd8a5205942c58c2d03a50706354871f0bf9022e045894e837f09cc112408b811629a20a6c20901d30134072c4a30305022e072814d01160b940748dbb11fe061e32f8dfc81d3053407482ed011623a417288dc823304e407c40e994d2039404582e505de0a7c1668cc5011636ec6bb88f281cb29a4045814d01d201642258a770c3e03940c381191e66197c3338d4b0e3e2a2208cc0850196038c08c8cbb1b6e16043b04187811605340748a7701ca187c1728b71027204dc6078187055e1a247a987051a8219ac6b38a46830f016467e8187037e31dc51a8976837f198c33386870e3e06fc0e08d4f0bc2093c50540e58c3e0bb402c820f0cd61a1457d8a890e3a18e439c80b301ca358c2bf8cba95f7032c0718dab0af232ea342c2ed041e1a140ed82e500b22dc45a380cb1a8202cc6b182070a7a2bea5a3c1db1b5608942b881871e7e082257dc04703052a262d38a819192357c4804a77811605340748cc4946b31dc76b89a71aee27963898d5e8ec332f40dd8c5c81d30b9402c80e905da187c3b088dd11e623fe6a587211aee0abc5e248f38592016432f871318ee35446a7824d12ed23760ed820f0e4a19ac5e2476191920a3c48040e985ca0bbc15082cd0d120a3c533844b0ec206dc799808d0cbe198c6a5864f0d1e39ec06585a7198622c446e80e903ea14141d485290b15))) (q (q (ReplayFast.packedGroup 6 0x1429385550aae15d4087813b059604241c683bb025604b46c88c9703a2111436786e907b11b3e2a586e71cbe19ec61a88a505be247a1c6c38d0dd235141ec4109821e04ec1bb83270656042412c82350261149e087896117ba0f62208c6e700fe0204367852680af187c02b438d80fe0cd202bc0570af200141c6401b8036004405f438d818a27246f040578c3e015a0a1cb071b2d015e47e80570752250c002844505961874175838d08be3a6c20880fb02863782208c13b0256031401c844504b6096415782b31cd238740ba8b0f192e10446f0438d888a31c408a813b01f621e40a1c38d11e6050a638c445178f23c46b382e3021b04342304b0f8276096403e82af046a3b640cf405791fa250c0028b0f0c3a03141d082fb1da62f1c5d2833306fa0dfc02b8548978f02045ddcc9703a217ea5d0c4d5090d2c3e4a1858491fb250c1db83790b0a129464388fd06312ae64ee840313c5250e00285810aea250c30e861f088a0e8476980c51c3639641c688f30e723a040a18bc70796267a4a1c575000a16041d08505064e0314732490f85c630d235dcba506691ae66c983f6815b0b441cb885304b205ec0564329821e0ca22fdc5fb1282100c4a145fb881a10244ab4591890e077c137453788aa2ae4230439b854e0a7412b40ad84723012044cdf7074d001600285710aae15542a9808905a202b4429817b195e08e463a40ad800a15c42ba85790aae15542a980890c3a187c1cd8399072a0b4424a8077002611141cb80cb015a113c6d48377056a0adc0bd8bbb0b220ff21cbc15d0bf502b616882091d7a0832044c089000a15e42ba839906ee03c2044c61f000a154c2aa83990aae15e42ba82cb0c3a0bac75d80ad06ee3784044877718f237bc65740898d5a325c72f86ba800b0224002857f161e0224002857f0d710ca67838852800b0014044890f01b60b9c08781db044e2e841688b0f0af614dc5e98329040e09546d38235046e013c3418397027636941eb43298a52000408781790651243e0448005121e15ec29480010a7a14dc1758c70951301e45444c71821e004c194c2d10652309618a83da921f022435cc00505a212540878dba8d5f10bc21c839c8113001404483b701e113be221895481e3043c783825a8113187c00280f101120b2c30e82eb021e036406d858509de04ea293c109026113be35c8259046a08dc5e7813103a6117c0ba890e8113001407882cb0c3a0bac08785850a52000404480131ab20f6a044c10f06ee04ec75583270bee14846bc808881e300142bd82eb0596149c06d84ef018a00e4612810f01b63a54638821d038a063c6f780f102623a2422f86ae98e3089c1578258984b043c77681090a26131c26484c5072e089c36782af04aa3ae46d2813a89df13bc27d8d831cae2f3e15782351c45149e002810f1dda15ec00982cb04b20abc11c8527195e13bc2638315072e36ec1eb842b1b652dfe6c581d0821308dc08443f182ba0584103425d818205e412e432986ee189403d8329019237bc70f4083809e0f6a002c61f0c3a35b400282d10106032c17583f10afe0e2c5878e7b092a01dc5e78bbb07fa16a43228d9e87e3020c00282d10c3a38ec6b680cb07e2036c06c81db1772081c0bc8bbb08be1abc7258ef104b10fc600282d10c3a38ec1758d6d0106032c1f885850a5214f40008bbb08be2dfc03b807b1e2d2eee4788d6710f239645dd43f19ada0b44065857b1c9a39ec24a851300ee01ec6dd84c501f60ff44788d6710f20fc45ddc63b0b4d2dfe22f86af05a203246d98def16fd2ee677580c0961f0b4406c81db1852082402680c092cf172c20045fb82c20822002c61f000906062538548800b187400240c387823092002c181010600141d4858103a605d40618ed30abe37841c685fb11e734fc6f9863f8826260a2fdcbb917762ed45ad88f3177900160c08b0f0352020c6f08ed31cb22ddc5db8cc9005e0d3c002863f1b0a1b0c66e438d9ada259a0c0c08303020e2c2c0838d075218742fd4a899ce22f8c6384a87888221b22fdcd6d059638ec062844f0d76036c01c85fb1bc110462088e8112cf198436d8df88bf7032c2fd80cb1cf2032c2d78a891ab6392c09d81151b26053c5f388e08d7735b40658ecf0bf7325c20886d710d220920c0c61d01060b2c17581810b0a14a435c8669055e08d411c8e051c46172c0098e67150e10442fd8e590cf61aec4b349139c5e10020c0c08305d60b2c48982af046a3d4448982351da6004c7388c23030203ec6b783f11bf935be6318ecb1add060677681809cb30eb451d840f148535be6648cbb16ee33741a78d6e87e30eb45228a3b1cb2290a1c9c25907260acc1f84e5f9cbe24fa769cc2f0c52096a767c079034639c423682351cad3b2e65d8b77036232526e7c4f11b212c3e77580c29227395c25182568bf720a4412881f0bf620aa47ec05304b5020e0418509076e244a47bc2e505ce362a478c8f70816103c47848f791ee100c47e41e380f21252041c3b701060ddc0f183b7010613ec18c8370921f1abc77841e381060edc1bb8017003215ec27784fb0026078c24382390596243c029805504a9243e1db808306e10f16169860c872f10846e74393878a0962041c3b701060e4c2bd890e8303060412d4393961e1874193807b072e0e4c17d83b70b0a) (ReplayFast.packedGroup 6 0x174c0c6813718991a762d185e908ca222c1a0888688cb17a42d1846506aa3382232c3ff149d063613282930d3606343728464831b1a7434d87030dca0632029cc5500a61c5e024813a8b4700b42838337077100b62f48717005a014c02483370b462e041a28cd49117222c1a283551a49222e5cc83411729213e4278d2506923442016c3370bd200b4489899a805b1c5c4658337008e00b42f4888b1337266c66a488b910a17a42e986e719e232746378c3b04ca222a465c5e916e91c5e2f4871711962dd6527834f19952db61a78d1096cf2d9c5c7834917312d9e1aa834f1a31293e2f48b8093ef0cec1a28b8e8e2f17a4465871713370cec665484f86360d0442747178bd21c5c66a48cb80820cdc18a488b8356001a443c3ff19a922162f48cc490a33614181484f9a320cec692439b99ee34746428c41194e09941258292831b1694234818c851333d41a78b8282db33041e48cb682870f2452b40418286010424f85e911fa13e45364143851205b42f484ff094613e424f814300820e6c47e888b0756213a144c16d0bd213fc251849f028601041cd88fd11161034204887f110a3c8c2e188510512217a440c33b16e905b627c85e909fe128c24f814300820e6c1d7816d109f0ee4680416d8bd213fc251849f008213e40a1839b075e05b41dc8c6282db17a427f84a30942140424f804109f2050c1cd808d075e06ac0b6884f07722aea0b6c2cb04ae3b7411a816d18620cec3418b94909f17a427f84a3093e23f402084f902860e6c04583af0b52232c1f7c44506150e6e47e890f0736262462b89f68617115c2308c3315fd01062f484f900820c2c1f7840d110d0fbe27f84f900822902185c0410286140425084f9094613fc2f4899b061505b60b68b8e86170c2c1ed80fb1e46221c22183ef13ea0b0c0a286610db62b2c1f9c45508c10fbe44384431e460f6c07d8409149e02345bd884f1102205c1f983ef05860514583865e949f2e145278b670b860eec1ea842107f20ee4565868316d92e163738d9316f62d9c1dc8acb16db2db40d58b8496f70d3c1a28cf5036e31fa527ca4f16ce06ac5c34a4f98622e3c040833b17290c2e52485a9110e102453885c306152816219842507a9266e02081430a02127c27c84a309fe17a476e8a4f140a243c43d899b0b3a059c05c8bae961f34bc1e48d14959721cc1d68a408617292443d83ad08860c2c51348878116221a527c4a102720f6a2cec01b19150e6e165839b05dd0c2e16e853682db32140db8cf68083128427c84a309fe12242f48a4f0a5e0ee42ce8a1718c6346469a8abb00820f240b6830a9577318c69a824b1a01293e27c84ff077217a427f849f09f216746988a1787620eac430494380e6068a489c0810b861a0a0a1c5010942127c27c84ff0bd2050a487c2cd16f513be15482ee8287243c47e893f12a2253c4a584ef075610244a683bb08aa050c44e490f927e10344a7414387aa10840a148fd859e1822479c61f1a911c4674885430bee1c42449c9d91bc6054243cc23518e9214e11c8bbf159520ae30d8bd68ff7186467147b185c63912396c1d70e5a2caa3d5c2c102891aee03c8ea083431aec1d0419f8342067c2368cf882ff05f40bf801108da0692184c06106111b3e06c8e348c670ad4000852905460832312c2e3157517ee22e8e868a4f110c3d5426b80fe39ba088c13d0f6103d6135811107aa03d41ed442b858e17fa208c2c5028d0fc60968e0687d7043c75b4397881210343ee40c3820a030a1c9cb77035a32521c3c4c512250cae5b98c91036232da194c42f073d09be22f83a68213034c76640ad950a144a02bcbe506ed001602b82d1000a02b41d483b70af215fc30e861f05d61114429826f0c460e3475c81090266094c0ba8bc71ace23c423086d90db635dc5788a17149d04264298623071a3ae40bc844505a20e5c09d8115178e117c061810884df02b41db80570afe0ca405685810af2001402b8dab17a6040c64b8381070e0bec2bf885302f205ec30e82eb05a20e5c1db844f065604142fd8333066200ac6cd83f104dd0cae09d807f1cfe0e4a0bac45f07f102b60ba8057000a187c175832b0a9615c42ab85550aa602b42088d450dd22f4c4298eb907d60bf4010839f0346117c5dd43eb90a605ec22282d1072e2f4c243823907d6068c0d0807d050617146fe88f11cb2243a1f5cbd3192e0faa208c0570aae152c5e98103192e11141f543f1827e37ba1f5ce5f186a0b8c39488a4815b015c195857102ea18941bc8853190e043c056432b82ea015c5e982eb0c3e187400283a10b0a36ac0818529192e0004277832b07d6397c22a84610db21b6c6a587151d3a0a54164882b1ad6377c49043eb87420bec16887fb1cb637bc0fe8ea286570b44012815d02c60fc46f5825482eb015c00285750af60e84263861f02ea39343b8851282eb015c002857512c20e8417d84c705d6187c168857b072e2f74193832b09f60d7431985911bde3a5c0ee8bb91cc904260958e9b07d5015e002805702120ea41db85790afe1604325861f021e04ec16582eb088a0314208845f0776030c095812d1d3605d431183d882eb117c2158ec103a607440ba8d8b1c6a00aa215c683192e115423086d90db62c1c33088091ad631dc44944118822188c1ec838d88563502084c61f00ae)) (q (ReplayFast.packedGroup 6 0x12c404282b9056e0ab42748707044e13744a2854d123113a62c08b2089cb017c25184b11629136602f8a9506da398c217831b00be128c2588a1488c70f242eb83e514e50ae619b82b908c630bc37e44b18986348a231c2b900be011c23180e5155e12c44438b4888c7118c037842f00420ae42fb84390bea057425884d91692128c272848689b3118c03882b915aa01cc579806f156a090402f8439085e0ab4159869d09d206cc132827f103e2264069867d122e0e9c26c8557127512c61a184b089d30ae44cd44b188c601bc21782b9087212c458684e589860e9a258c463004217dc2fa815d0e06121c251833b1675118e02f8047066e029215cc337057230bc58042b9869a2c34133c15d0946091202fc26700be071415c84b109aa1c0c231834d069e2a72231ca9906b22cea15cc681160a118c15c88cf00be07140d4815d060e129c58684e51622122458444e5806a12b657e8b190bc613a46f486ee89131584233c3891629118e580868100be057423142b9919e017c0e281a902ba0ae423384b109aa0c1c3818489161a159c27286ef1b0a12b458044b18d022c12256c0351949118e254846288cf119c2538b1088cf1a0402f815d08c72c14183c5f70bea0bec5d042b9919e1a0402f81c504ce17dc2fa815d095a1c0c18382b916922d4417d84a7090d0ae602f81c5119e12b4381826702ba0c1c25886810bee10e415c842f084e05745828b1d16220bec2538a80860f0c1c2b38b0c860f0ea425681a90bee17d4580830718f2121c17d83730f6d0c1e2318467006a0c1c3598d850dee1bbc2988b0d09d21664360c5e7165d16662cc859b084e10d41ea89f88d03099c54a805f038a2c340d484b3068e1a042548afd1196179c6e984e90abe17dc2f9854316211a0658c8347096601840d486e50fb22c9204cc5f515b9025e2f08b3e80bf099c0e8805f09ea13c415282ad05de17cc310405f82ba128c12288cf15fa025c13385f70bea1c0c24386c1166a00d437e81a90bea017c4dc85e9169d017e5798b4d01321a04321805e8d8310bc15682b3086a1b0419f87bb05022c744fb850b0f5216dc1fb87bc93ef27dc21784350b6e16b41fb87f093ef0acc1568281085e10d41fb87ae8f771b0419f8427086a27dc2f4850b07aa1eec1e48b5893ef17d44dcc5c9025a172a360c1a90bea2bbc26086c1168226e42e485cb07c2098437e8ddd1bb601b24dcc5e916851b0657781a901321a043608496919f099c54a42458bee17d417d824491970d1c0308e108f67131c0e846e583520c2235bc4cd0e06232a358c389153d138e1a88dc887db1bb46588286864b122c2b084e2812f0acc156827f04ce06a4217843502ba074425186e50d6212b427a84f10986131c200809715462cc457c8adb0d6e2d3204bcb61055a0acc13f8afd160a0adc1568227012e2b2457a826907da1ecc2a68a2c812f025c34086c1064a2b323d9c9bf0b5626e2358c15d05660ab413f826703a2128c37285f70bea1c0c35884868f5f1ebc2d587b28d630bec15982ad04fe06a437e89f70a161ac454b8aeb15a22ca44678b248d6310bc21a82fb08021ac45648af315f20f9413487ae8d630bec37e842f086a10045268adb0d622b52526c2fb04ca1ebc3d985ab15462d345a088cf806a233a4fbc42f086a0bec20082b3055a09fc3d487bd0b6e2cc457c826515b51bf637e8a99068a2cd237ec33b069e2a6a372c5f70bea10bc26285d11d26121a133c2670dca1bf44fb84d10e0628be1a68b0093ef0d0c582499b86862ca237ec1370dca099c0e181c90dfa10bc21a840105660ab413f834316522bcc56a8b4d111609941f485ed145d1bf60e181370dca099c02381a902ba1bf41a98b0892270d341a98b368dfb0cdc03a842f086a0fec19a846d095a0bec15b843905660e2c09c80f9005602c46fa834d16822b4c5778b2515860fa437e48cb87122cda445c5db0bce2cc2443c343069a2cd2372c1c91619099e0e482671619194e09b8ad684cf222c0e181a90dca2b9c57e84b517522b344438b1d04ce37745828afd163a17740238653160212a41af83148ca7194c09a8abc910f2bf444386ef1b0a32c42fb8439057210bc213815d1b0e2c1417d84d115021c0c2538b0116221b3458c488b838607240d486ed161a2b9c57e8887896a293458c484f899a2c52381c5f70bea057417c84a9090d1b36249830387920c0a34ec4b3096a2bca34dc48f091a2cfa33ac073008e070c05246578c3e0a62192c06b07da0c922d2c4c30aea14420dfc2af037d168e2a68c3488cb0ec4069846488d30b1c297852688cb115c221863c8833115c293439b8a2a0104262851080d3198438a80538dc2353a016cc0107ce11a420c85a50e061b32003c8850bd2174c19b802d0a0e014c00380690736071c1dc8cb2873717a40298b74831b27dc5b68b94823f19d40b540698bd2014c66585e900a60cdc03486e7133501a62f4802d069e047c03481c91701047e2f48cf080d3174c2f48885005a0f240d4811f0496063461d400783520cdc1d48b67109e07240e38d710dce0f8423283491a3a32141cd8c410d36099403486571b32001a232c349194d014e01685e90b461194670833706821a7437380528d3b222c0e38caa88cb168c01681a9066e221402085e908ca222c02481c9062e1a7455d8d35078e) (ReplayFast.packedGroup 6 0x8d4172827e895b07240c1449b82d61eda24cc2b90f85125e3b380d30f350e5e3e9852f0f090d0615c874c85130b9c66d428785ce145a0b5c16b05f60be417f813702720f6c0ba8396831b07bc3c2416b85f20bec1a08489066e11ec2398345069e063428685110ba60a240038d0f1a1a1f3c2c781a9069e0d1417d82f90812103425f8ca3038a31fc019849b02d6092c33b418d85f20bec1a08287091216040c64489868a0d641a78d0a88cb0cec1a18b8c880b0be417f8c2c86830bec4408340872f0e5c3f584050fbd118e17d82ff1105112609983da86830be45b94321869a2e4a086c45705b6043215cc2f905f60c841a082b908920d24663444985f633321a0c2b905f20d0419d8cc8850f0a1c17d82f9080e2e241a08b8a880f0d2419d8b90850f0d3c14343218766101c3e383a908960c841f9c6db07e50c8617c8320882b05640ad862c880f0ae420683b287db0b7c23243298596195a15cc2b90766112c17c83f306521b6a15cc2b90f6d0ece01480210032009c3e5434b8146143a15cc2b90f9d0ca63308715064227646a783cd0f8d0ae622a83a905f20bec1b782b90a0a0c220b4c32902d21fb2194c4030fc605a61d8816886131f4c1d8873e85730ae43ea830388161f2215cc3a905f20c0c18482b90643198464089d886130ea417c82fb06de0bf424282ff0e860ec43f185051b723dcc0ba812d0dfd0c0e18182c900d10c0e1d482b98e4a0bf417f8db90d0a3dca143c2fb05f20d541a28d0884cf1c041a583b283031474290822a81bf11b442c408f81be023a02ec05d006614620a1c2c70a5e110c300412399ae06e465d40f58a3a11242a1405f8b7e0fda001c003190e017c0018aaf054a0acc63a4097960a0f9458e406d87f21732001c18100be099c001808500da0ea415c80f48077158c28d4003800600ec1338b04807706040918b0d00762c4417d85f70bea0574253884f090d00ee58084af00da159415c848f007613843778d850e02025c15c84af00da1594247803b09c21bbc6c2830280770bec2fa815d0bc2176c5aa8b57050e00ec2688e5a82470ae454a812316762d4c36686b50caa04dc09c8ad7158a2cb41268e0a82472c0458c8123086a109c1ea806d0ace14a41d483090b0a050a184c3c900be040c2ab8a56824701b415c8ae7096a2c6436685e11b0a1bbc5d640f58b5e0de449f406d8302099c5868003024601b459a86b7167901b60918b0900da060407a86b080db0604584806d05720c2218dc5e10d810c2626b80850b5e00d424484ac82472c240368561095e048c5808a9506422c620c0c0031609048e036848b00060ae407a8b351652179c25d86ef1b0a0c0c5a540f580be0d8c73b406d96220a1c2bf8b2080cf0adc1568d95020500ee2fb85f30301000e01d8003161100ee001831b00be17dc21c85f5085e0574091803b0946130c24380191846019c2ae839f0d5a0ab4068875a80cf15d4590403b961a000c01d828706360ae407a806d010a019a036cb1106e6159c520403b961a048c01d8003063610e4217839f00be1ab45548ae7009a01b4001831b00be06d454a806f1be100ee0918b0100da157c01d805f161a2ac4356829388c62b9a033c0030636017c54a836f1cc500ee03380e100750a1e2fb85f3148d048e18d80030d5d03d621c832880db109c21a83d500d9025e02f8b550f8a2ab2036c05f1296017c0018775057224fc18d85f70bea10bc21a815d06de128c24384f3098a254c1fb8407129900b62828de6800710542598003005a0c6c15c805f0bea109c2f9843502ba0f5434d8309012e2cfc27386ed0de232c434f828715a6048c1e68ac3026a0dd454c8091092e01b41208b4107c22c9407a829308da347a091cb3f086a109c1ea82b900be0a94159894106ea04d4561812316490c2620a8003061212cc15c849907920f2c5978aa1158e179c09a8c4907da2b6224cc4150d3610d421383d50966000c016831b0572017c4a08375093204d42588b2f0dd62b1a258c6c510a21bba24cc4b3063610bc21a83f912ae0f9c56885e7181a2d1220ac003005a0c6c15c805f085e109c21a8b3b07aa2d4c1e4894106ea105409a83f915ae0f9c4ab4415965a2d4c15282b3158a048e12c824d1251000e01685af005a0ae40018b3b16a6194c59685e509320f9c01f81391589000e58c800302460ae425985e1082a118e0d98afc882b2bbc1e48c008247000c09b8ac903662b42049c3e5182612f2001c435084e0f54001802d0bda024c58e400389660ae402f8d9300060a1c566400380be134c6418261086a0c6c2178d9307f216a42f083a9057217cc35e86bf1b0a19746ce841500d62c041e486c30006048a20ac05f1b262b32091c3e7082a29d40918443061503d665885f70bea1dcc24384d31b0e2bba048c94912821684492402d896200b40488093886a109c1ea842f063616a41fb8b0108c62c62048c42f063610d42d483f70946017c2fb85f5084e057427984870126009c00c80e501ea2c041f287dd07922c62016c4b109b2128c15c805f0bee17d4213815d09ca13cc2438093004e006407280f5160209042e98085163a00b46c98b1909ba0242016cb19159a12641e4802c89cb2c0421a842709460f5402f85f70bea057458e84c5090e143c2c08b1907921f9c2f28cc489631364272805f0946))))) (q (q (q (ReplayFast.packedGroup 6 0xc26b81cd052610bc21a8099048a0fe403a80a4848b0acc02482ad04fe17d421384350ba211b4122409989ae000c15282b31116095c2f68269126101b604c806c81230ab41598097026e09fc00184d7039a0a4c15284270be610d412b83d504ce24d40488b2f15ee099456c42678006025c26b81cd05260adc15282ad110e244c03a858d0712081c1138267008a0292133c3a900060acc15282570be60e744978933121624542a68568848b38b418b40ad9546000c5478a97055a0acc548828103562f5204bcb0d04ce2c840b48427086a02b404b84a107aa2c641348a9516020f241a789f2812f17d42fb82b9012e11f430f8510812f00642fa85f7057217a40b4842f086a091424383f7099209a404b84dd12550ae600c8a85057102b62f98b21015a0bec27e862085f710d40b48427015a12841ea85150b022c64584826916022a541e4835513e502b600c80030bee17d4056416980060a941598256815b02b41228487099205a40e5851482d313c40b440ad88fa02b2134c00315fa2b7c1258b1884cf2c3459082ad056604dc09c82fb008628f413f8267073a10d421783fb00060acc152825515fa0ab4159827f159a2c7413483e913d90bee00182a5164217dc15b85f3040e0bec1a5439d80060e745708ae3049a2ada1ceccd30496093c56042fb893e0bea1a5c427086a0adc1528003040e0acc12a85f306120e944ca897507ae111c4c5430980062b7c55481ef16210bfe47188c305fb111c46c42fb8af6151215cc4f51c19099e2f480c6831701841a28baa82d314542ba85810d5d031e2fa8f648153006410682090152368a014c2af05420952013c019031600e2010c48f04cd006639f8021004e0ecc00c802905ce076c2a4861b088a10141d880c680530ecc00c8455004205a4240847b08e60bec2428caf05fa1e6c1d8844505721e7c230861b10561b6436d86230f2a1c84330862f020200a217ec3b300420c2401083b305fa1d9c16f8455092e054c6a586d90c8d0bf61d9826f8762111401640198766006401080270ffe1dac1d884450c4a0b8c2d1879c80531e3c22a8b2a8033174c0138169003216a4014826f11fe118c1a5426f88f6008423985d30a1e2f9a014c019076605a4240847b08e60bec17e8485195e111401485ab04de1e5a014c3b3004211ec240848508e632bc0148497042b0ec4016c2e10b4500a62ef8be88033174c00c8215076611141d9845508f612042428473195e00840b482fb05fa0e841d383a908be11842e486d90e422fd45958496803300b42e98021004e0b340b482e71b56076c17f88ff13ca0e7431085f300322c6c15d401980520064242823f1b4e35721cec5d308f612142e542ff82d2009c6d580cb0ba600841ce8d9308f60bec24282ff02ea17221cec47b08e6174c287839d07de19143b343ef89b633921cec6450e9d00b6016847b090212142398169004e0a1c65785d305f60bf413785c886832fdc5e28cee805b009c0b4848108f611cc2428287195e0d040168bf4868305a40138287042b00841d9879b0ea20ec41f7402d993608546764021804217542ec85cd090211ec23982fb090a32bc27384e50682146c069864517da2fe2010c5d90b9a126c1d9802702d211ec23982fb0042006417e82e71b56076c28b80cb005a139c27280c70b4e19141d4866b0b560e74357843108be306c4d087f4805b009c0ed82e70b9a126c1d98341018e0ea41d6802d0931175601382cd05321734240847b08e612142ea45d98b9a120423d8473090a187c2a485d58682146c6578f1509c9173601385af8c3a13622cccc0705dd1526013849d859a0a6224dc44507650e5e30d8b1685f331945bc81b71979009e1d984450e7e0ecc22a80270752118436d86611d021e120c6c62b0b3206ac6de416b85c21cb2063c4e508ae024e3b08d96805b0bec17c85091ca9009e24d82f905f60dbc24084730a92151c016833705f60be41b8870918c605ac2e98027072e16bc6908d150bd21274587809319d1009e016854902d60be417d83710e12318c24084730a8e186c00c80271a62031c0c68bc88b5f12042398547072e34c22a4c5490c3a00b467045498032009c063802d0b5e379c3848c63090211cc2a48cd9031a2eda2d7c2fb05f20dc2016c02d059e0bec1d98169090211ec239848507420c2465783038c3a0a62016c3b302d20bf47b98309005a0c0c273434b86961ebc2db87f087270e4c6314599991e06bc65e416987661cfc22a81690a96155c3c882e10c2a1cac3378a030eb5161622a860e8acf0b7461a456582ce2e9a19ecb8f067a2e5228cc5190aca34e42ec8d028acb17542f18d068a33341469d85dd1a6d0cf619e8b9a880b0ae44014397872e1f5a1a5c5ad0f5d05a60b4854b07660ea42b2416b85f60be41a541698a960ecc0b581690a321d541718445186905a617d82f906e20ecc17d82ff026e05d415c85850ace1cbc222874d05c610140b445858766200c3b38405088a0b8c0b4456787660ec42b2c445186a0b8c3ad416982d230d21a5c34b06e1125e24b8748869711ec23982fb05f20d2c1b7453185960bba28dc2b90f3d146628c8749075a1efa28cc3b107561cea274ca171595139e15c880689cb0ae43b744e19dd20bba26cc2d5022d12fe226861d0a7e181a25ec61d1d3112ee22683d68963) (q (ReplayFast.packedGroup 6 0x115417b82f51d1a1b6c23080e10e950af641587cd088a0bdc17a84551d1a1c9414a82bd05820b2416286130f4e1e342d48f23154e31ec2f6887902de17ac3da861f08b21c2c4ae87f28b9b0b7427245c9819604542d48590883f1f3422282f705ea115420f42618e1e2c5c13085bf0bd516f62df85bb039d168e1dd8afa818f0eec0ba812b025a117c1fb8135020e3c4c1bb813f06fe031c1e845a1875216460fc8ba489cb0c9c30a86130a9616a427245458a8a1d722b4c33302e915263f9840b1009151620787688a6b14d43f7840f0fb514d620584030fc9139e17b82f51c2e0b8c273452f8ebe100c3ae452785ee0bd422586a30e4a146e781861289cf145c273445985ee0bd422c8e1715c9145e1f48afe89d7170c3a944e785ee0bd420f867102a113967018f7281c30bdc17a841f0ce2199c0a980e1028d13860658463864e118a26ec2cb1af10d460b984fd03a50d1e6818b9b036232d219fc3471a360cfc693434786a20d1c68844db9c5229a20f4c1e9141629e42d08a8a899b110c7158d80895b2e040d88c9c87cb0ec437141998a3a06621d9c4c50bd2143200bc0170765023e00b808e8153005c054434b802e0d2a18bc017062d0c1e00b830685f7005c17d42b9802e0ae2159c01705650a4600b829084cf005c1334107802e041a130c01704c1073e00b81ce8057005c015431b87ca335200bc31b002d08661708218894b17a4073449b835632d224ccd03194206bc63e449788ae1b8a243c3b108d10ef66b487b0856f04544d242939a961c841178e4f15fd06fe0b98abe80a32c2c02883da82af1d942ab827308be055c1dd8229037e1a0c0db8e38837f170c1748dcd045606fc15082b5056e0a4a139c3bb08be0cc402f41578eca155c22f81570b8609cc13cc61f0c69055e3b285570776117c6e683f7140e06dc0ab82e704f2388c15782a105270ef414984f90bd909e615682b71c4509ce1dd868300be38120dbc6830d71047e13c82730575029e03180a709d5017602e81b7023d120e02085f088eb17ac00385f0840308040fd827a8247048c631442d8b86281a0b1c42d02c507f600181fc88cb0d1423241bf854e06fa192c4af064910c60018c1e83df0b4c43c40978946025a0e0c1ef03810e7622f870485f7117c17d42d985b21c321a5c2b906950d061538bce8613127c34a41f3858e07ca176c23b0b2d0a761d683b1128909a61dd820284a717cc53b416388660e441fb4161800a01620afc4550dc5039e193839c803f169c72e8e6a802f005c00f829d1c7502fe2ef8c5c804b0b1c29783ab0a4d005e0b0801f05ce005c012815f0efa1ccc05f80e682bf1d5c0b0801f05ce057c0b18e6b146a08962a5834082c71d5c395866f14061cd4395866f1406007c17287370e5619bc5018725003e0b5c1198a7b0e610586175801e82bb197c080401f803e05742f98017004a02fc75f830882bb057400f85f302c2089458c416182ba007c15282ef0c3e120c23a85f30a8a05842f9826904a62c420b0c2690efd057600f82a51c75007e0b0816302ba0b3c00f415d8f06121c1768431092e2f040ae81ef18dd125e00b8025017d121e0b08163003f007c15d41ad98d632640d68b7c890b31740d88c4e886300046b28ebf05da33aa00fc017003e009405f803886370b3400b816102ba009459142b1825a0f7a129c7a50a5e1e8a112c7890efe166c3c5417b853a09fa0bcc09f02e2072a00cc01905960ac4112825882d310c421b83f6803305e417381691aa60b2c6b281db04a6351c0bd804d0031094e1128179040a096a0bcc1691aaa0b9c6a981db05963574103817904a60c6c06c8ed888fb1a0c143447381d60976328846084a70b2c0ed820705ce05a461484a71bde35941838dab00f20a1a112c1db02d20b2c17382251d5e18cc15d422585ce076c1128d47059605a412982bb027e0972112c1690a5200046aa82e703b611cc2368dc7044a11f410d81a4880f1224203848188ca2e2223ec473093e04e45e942f985f211ec0dc8b3888f72d940de8c5c88e70b9c0b485290002354c1658d6500960062233c1c31905118e74783a1085f0454202c54b04e10fbe22b810884070c9c0ba41fd83fa080c15d43b381420274015439d9a8a36e2047c51d099a073a017c05b005e023a007c9d9001e1ce200cc01910a50d2e00c85908637006477843178032392a183c019177d0bee00c8e368573006460242b380323852149c01917bd00f600c803c8523006472d4267803216f2132c0190cf1041e00c810684c3006429a42578032366a122c0191ae5073e00c84868057006401540ad8596138204cc6210115025e02384ac81230124189406780060acc152825700ce09a44f8406d8b8617b2033c097145e025c0368343160a0d4c03384671611019e0af8307094a2c441a98359152a2bf418d8b0900060adc26a84af09ae0ab40338d950352170419286f10d3e04e413081a9073a0a42036c09700da024405681cf01320d6455041cf86b22a5a056c3591521026600182b3054a095c26b81cf05260ab41ac8a8f04960d0c0568a9b0dce09fc54682651245024604b84d7000601b40e78293127d01b604b80910abe2c8430f81370006135c0e68293085e0ab4159843504fe01b444583fb0bde229422d893c80db10bc21a806c8123025c0488049026e) (ReplayFast.packedGroup 6 0x1a64033861b08da3044308802303ba0aec31d85ec88db1d342368173094e170415786968e9b17b42de81df0e751d2e34c8bd303a2272410d80c1004610b63a3813b022610b43a4cd8b1b5a0ff23a3c1a70bd9089617082248e87117c28283b7064e16242c58acf0aaa0a42112c22518691cfe253820d0332150a39dc4a7041a1cde07a854308fe0bea39ac5230ab91cce44a802d11451cc6382827111751cbe2e7807706660ff2253c20d094e081a21ac4350b2a0aea21cc4391ee6019a396c44313a91c361df85951dce073a097c3b113a1047e0978257023d1c2e00989c88e13362c2f484c919860ff2382c45508c21b646a583ef005a23d2381c3b112a113f627e8a548e030d641a68b8a8dfb0b2403487248def113461346f18a9630d2377cedb0e1e17ac2df834a831321540c48e5e8ddb0ddc1ba857f190e082c0278da88dd70b4467f46e5864e3dba370c3bb07ee01fc6e642d585aa17b2366c4a30a191a960e480e399c22fdc0718b808c27280420989f0885f117c33886a5085e184a362c04d1b4d0c3629f87fa82af055c22f8327076e14142f78acf06de0c3415c46c3881a296a305c2030846182a223c8631096111c43546c189d21adc35ec40d0d7321ec01688448d6f210401688668d6b0ee4359c4e919c11ac622a84610db22c1c46b42d585aa13cc29c860c8d5f203440a844710351aa625083188d4f077c10646a58bde37f234fc581192d18f622b863c8bdf0edc19385ee8d3b0ec4535469b8a12028c3934695847e11e40d2468590ba103c42b4681881a218233ec811081a205233cc423187919de43f840f112119c640a840f103119b623684c50cbb0c641ba465b8886110443f465981ca2abc1ba45458a8a0d1a32acd8919c1194e1df86fe8ca315fc106464989e613fc0e74647866216fc1fe433f8b7614e219ec33f067918ee2e18c388b2f0efc2cb4635871a05d2318c72b0a9118ae0968c508beb04ac2fa4625864e0fc2311c45f02ea3a0c1fb461388be0ff40ba85a9086619142fd80cb0db23a3c1d48df88c1f076c1034607888223922fbc80d101e133440c45f5824e00aa2f7cdb302563dba2a4c3b709c9149e17a82f709b20bd4437849d0a4d0bd617b886f0bde297430d861d0a92111422a82f508c21b642fe88e68a93111422a82f508c21b6439088e70a922bfa2f7c2f70c3a21bc293c52705ea111452f802d1399177e0b78ea31ab9176626181d08baf152c1c645d587620eb4525452794fe277c7a288f885eb149c17a8a7e8b93186426c45398a8214e40e7453587621114297452d8bfa197a235c2c1028d0bde17b8a62873717ac1cd85f085ef14b417b846b0b9221bc062853514c226345d985e51c91172630f886f018a14d45e0446b91ba239a17bc86f05ee29fc77a88dd11f10dee1bd846a85ef21bc2e482f50886115423086db0cc20bda2e4c443059a115410786db08c20ec446e88fa8b1f19846bf4563875a1b8a2a8cde31be515160de8b6e8a5b14b42a28a5d10de27344738a6108b30fbc06986450cd61c5422c454994c216b450d454590de151452e89cd11ce0fbc6f182f68a8b187c43782cd05de0a9c52e89cd11ce0fbc3358cc515e2087c4fd453581722632297c4570c760fba296ca5f10de29744e683ed11cd149e1d88a5c815b05bc05644eb8bea2fca053c6f709d5002600480a6801f002400744eb80121a9a235c00908d5139e0048630896f16242768e2288570b34005441f9a861ce217bcc7713190bd61d88a5e857b002416382e30886118461a86d90db61c8438a8aff085618042c784b7092614b42a8426d8762189210bc2e31406034c0eb86450b52085a06acc6f11122e0205ec7211e5d00de06a866100120b2422589d9028e03bc01b80bc84271a841188d7683df0b8c6a5872104da1a82090c2cb01ff08d4578800c80a301440be40e1846a19b206bc2cf0605014e004859b00c6357c764871d01de03fc31c81210e7238cc32c400d8cd61c9457f822f0b520454391400b8c3e0ed2004c7cd088a0034005800905ee0bd422a8e8d083e1c9433586db08c2014c15e84eb0eb239ac27382e30b4e08bc57f81150b52149c3f78d810f5a048417281ef0506196c3d082310c920b0435480e10426035a293c2f705ea1f3474687250eb22bfc2d4866b045e04547358455088a1b6c23085a70196152c2d044eb8eb2014c3e68455088a0bdc17a8e8d0db611841d486a50e3a19ac3928e6b0b4e08bc57f854b019604542d4859109ce15243f784598bae353a15ec0530f9a115422282f705ea3a3436d8461075219ac39285350a8a0a5673585a7045e2bfc2a585c880a7014c14a82bd05ee0bd43e68e8d0e4a11542d48aff0c2614bc16e84ea852b186c2f5405385ea0bdc3e6844508aa1a9438e805316660af474686db08c20ea439284590fd20a54201840d0fe613943e040538a52014c30d88fc80a70af43e6844505ee0bd422a86a50e3a107c33385630a4e187c47984750f72014c3e045638f9a115422282f705ea3a3436d84610d4a1c7420f86670e4a158c30a8e6b052a1db46a786e10eb9149e17a82f70f9a111422a86a50e3a107c33387e11002014e1648052857b1d6417a82f70f9a111422a86a50e3a0af441584590c023a3436d84610e4a39ac17180e10ac6149c30f874688b31db417187cd088a))) (q (q (ReplayFast.packedGroup 6 0x1572110c20b041a05bc0b8817304ae1c3473e413d827a039c7528f13034e321c0e5413d9392117c02f813d07420e8c1988b1f03fe12446c541ff83a21b340e5413d88be017c265813d073e3a3c0d38e02827b017c265806713920bac1668d8b025a13cc09d81ff06ae012c09e822089e70b34096813b009637ac6d4802302de044a265c1d10396128c509449b941e00b44d8448f88be0e7c23ec37f0c210e4e265855c865710dc131c3c104ae10d20ccc44f01823044709405f859a017c14c8198836335ec36282088333017c0cc84d900be0b340cc845f0a8a06c41cd832709e62b3c29c86088363151402f850b0d69066602f82cd0332151427684f905de0a9c1a585bb0b2d05360a6820c8333017c16682ef05520a9c22f849b064e06c41dd8c751c7236e40d381370906123c0fb84990e7e0664131890e8363126c02f82cd076a3bf479d84ff075215141b3836d08fa0e4c0b6c32b079205b45be81b11931151602f85f089ff017c166849b05de0aa404ec45f064e2b3c2f884ff0c9221941be8d3d1e260e7c07a809d0929126e1dc805f0d65126661b80131c850cfe304833f0bd5123e2de85ea88e70d9426f4347868e0f241e58139182d0d1e68b8139079a3052197c4370e1906e624c832f036606e462d41b5868e15145c381b5194106be63181af037206ac65641af99f606bc64f432f89363232111c07900de0742079c1710399017e079805f044502a60ed82cd1c8235ea02fc0a904ba0b9c00c81db059a0c9c06c83f100be369c6f5804d009e082429480010c22123c1ba405f88be2b3c0ed8777094e10d4183805f1c4502a612e850b0152028c00181d284bb186c30f818104360a246d584cf05ce076c22f83270ab22b3c1f881cf0c923b640b98e9e844703cc30d861f059a0974065845f064e088c042806f092a111422a80f51b660ea4239422381e6097406582230c36187c166844508fa115461b84511e76325c26b85e909fe0cbc6dc83390d2e12541dd8115190e14a478983a908c2053c2adc6db0dba1c5431b856d1666241a252cc9705f2040c5448658891f17a427f84f304b61c346dc425d844603cc30d861f059a114423e8f3b04ba1154222832708be2b3c2478c970752135c2f4864908c236e40ef86db0dba0e3439f86610c6e152c059856b0e7229b2187c04f061e1a5a247c327094a0dda12ec0a1013a0214193844508aa09740ba8ea507820ea400b825708c21b743278db51cd1097622f81270bea095c1bf8e69073e02cc1d4825d01d911f6381848e8727111438289ca844703cc28580a302530744091c1d308be0c9c1ba8c87077638e40d38db881e7187c16680f30246076c00c82e7025216941c9847d04460e3c22f8e2300be10dc21a439383b6170c0968b2702760acc0258b46844703cc091861f059a0b9c09485a508fa156c22f84e9159e0e4c1118e051ee210cc02f4393850e0e4c64b84a3060d11f61cc847c8ab7187c03380f302460b3417381290b4a0a7430d844508aa118436d82e70032076c166855b050e388c2df8a248ab7036422f80cb03b60e642ad8559159e073c253860f027638e409e8dfa8c1f111408a85f5029e01344d088a68253076c09480a5008e1fe22d2c3b905120b9c4e485a50b860fc40968b271e4a04ec02582208b4b0a2417381db1db21a0c2d2412381e6187c09180cb00263d8c39884e90772183a034c0690cd5183e2288f3b0c1e325c1c985f5031e128c1bf8c731ee11cc614e8707888a1ccc171863c8c1f325c1c985e9094631cc1fe41238c3e0ee430f80f30246063c2f484e9091e114479d85118742164426381370a22128c1c9412389d2123c2288f3b192e048c0238e77014a16960958e8e8a7722ec08689b6891f111439981f98a5e246a0c7cdb10b4903ce03381f9029602a6173801903b6186c30f82cd01e6086c6d380150d3205e40548501031e14a42a1800108fe08fc29d40f385ce076c1668d7b0eee183c2538543057611fc28e88ff050e08fc079842d8386049c09d414b83b62aac14482e70032019c30d861f059a060421685010e0e052c55f442d8d32304406087fd0575060617381db059a35ec253814b8302150a01fc4450e6210b40a58bd117f62ff41a6848f007d10b6222842d0ace22d20a5c14b18691cc66258c3f07921cc2216c4450e0a00b420688de84ab004c65c8bd303a2044c3a3813a827b04f46d741f98c36187c16682550a0207e40e4842d197e1a5e6e8820a885b09540fc81c90a02187c1dc861b059a027c39b8da883f3095428085e900ce186c16681f9186e004c22f8777062a0bac2ef842d08923732216c0131972113c089813b08be004c096813305e617d476f837f056310d421e41f984aa17a430f83b9139207e41dd82b1027619e41fe804b18aa0f52158c1f90c3e0ee44e482550a0204cc6fa83da83f3187c1dc89c904aa17a4033861b089e0ac409d81f9009637ac011845f0746044c07a877085630bac4e4821b059a04b409987091dbe072c0bc802703f6030421a80ab1bd9095630f861b059a095461b8cb90eee10b46958d5d040e083425381c30a860ac431dc47f047e0bac773442d99721a645e981d100f210b2236c1390bda170c7838f4884ab0bac30f83b90e96026c1668139026e11b40b78ed104aa08d43a4446d8c3e0ee43a582cd026e) (ReplayFast.packedGroup 6 0x3a409c813700be0b34747810300ea39dc05280430416081c01481ff0c3a15ec0c68e5f035907fe28a818d053a11140ff8413047503a6008805f050a18740b080e9075215e40d6869f02060e9a0d6c44508aa07fc23086db0e2a06b473a89210a5e229a0d6c9150a5e225a074c28502c21874033801100be272411e83ad1cbe08045f680e90206136c4f88a430b3606b2100c45f05e2325c17c81031e7635140968201080108f61428011197608f476582b102062fb466b423d93920a140b0861d0022017c11e857517da03a44b08ba517ba379458f83dd068d08f600884451976017c11e8cd6850b0ee4274801100be145466b8cbb050a0ac60de8b76850b32ec008805f0a2a335c132c445047b179c0ff423b923214bc44d41ff923e14bc452408f82e21fe2011c023075a284452189f1099a2912011c4450d62104c22a84610db21b6c58386610e722422008c05f059a0bac008808f00de028c09b8cb91a5612542e780670eee357410381c3004613ac14285c7047614e43104023886a008a07bc5c70509023e00882eb00be0b3404783bb01ee0d440b0823d03fe04b4025423d8a120edc39341ff9972004c1dd8067186e0c543bb81478892008a07bc3bb059a03dc0968a070ad218842e285c70a72125207bc01307760bac1668147040636e403b85f505e612542e783f5027e357407b81fc828f0ee40d0411382760ff408986731ca504a61df85ca811f00440478013197230dc3bb81ff08be30dc00982eb059a04a403b82f307ea12546ae800304ca18142274129864e080c1fe86730cda07441cf81ca811f0044175805f059a30dc3bb823d06a2023c0968129044607440648495032e051a047c2cd00be0bac0088c370eee08f430e8161089e117c0098067011e09962fa82f3015e0ac211ecc371972004c1dc81a103ff04b409d85df0225068622f8221034201e403b822309960e1c0ff41a1844208f46d984cf0995051e2758290825315ec27882830419023e1a88cb902c2008c386843509e2088c064402388be0fec2b48c3917390046008808f004604a4166813707760bac09c814708420f620a3c09f1b9a17142e382910476070c6d441298022023c02f8119877604e4310844d07b1008e008808f004603e6051809f013604dc09c874909fa3092011c05f011e004422f802280e301c403a8e388047028c09b8dcd0772375c011847d03c9008e17582cd027a01d4198832709fe0462008c08f00be00440118351025a0eec025c45f02ea0fec19885c50695008e1dd8023025a080a011c3b91392188422680231822113403389b31841008e1dd804f00960f5a008c08f00be004401185090251008e1dd8327025236e409e83671bae28140f24011804610ec011801100ce272407c821b018215d427880ab03410046008817103a6373c0e5402380be0ee401189c8811f023c175805f059a099409681470146027c1dc857f1b52070c1c94147825a0bac1668147093616041a886ed078619441968282893704b4166832704060ff4211838d06ae18343104283855e077c14185c5039d051e1dc858106a207440cb834b077e051a132c08f05d60b3424d80a3013604dc1dc80670e9218742c0857909fa3b440e6844f04ca18d422f833107021c3421e449b811e017c166849b024e16045bf86ec824f0bac16682c10256049c1fa800302de05c40138257057610d407b8db88937023c1dc843b8b0215e40e88d8b074f117c1d3838d1c06069c1fc43f583a6072c27b8d9087a7188c2eb8270873f140c0b7870c85830c9c1fe82031bae0e32110cd8b044107ee1428283038a38920b4ce31148903e610d81d101f211e46c840238436019c175823d08f20cc407c84c5099205a40bc81cb1ca6188406081fb04a6008c11f40f985d60b3434c81d317a6304406081fb0046324a047c08f0c3a03e416083c30086028c3088067191202ac5d2839f0ae215d40b984aa878713cc2bd820503a50b0607c821b011e18741608043014604dc30880670e9202ac27e839f88be2e940cc83bf05710b0607c808f05d60f0c160839e8787086c3a4813b02f2394c607439f80ce187416681270436117c0b0839f1822095c21a8198873f1a640bc8d8b17d90e4e14285c704750b062848b7f058103e604782eb059a272409b813901f23a3c198823b0386082c2b882910b8a16421a3cd6d1cb237e436d89a10d86291211dc4fd04fe08ec1a540f99392027c04d87770e9213f4747833101f20d2c2b8857b0b223b440e683c3187207f2176c3270dd10b061b88377009e140c18c40f9841608340b78173055e095c38680f8847b36440ff42218f6607fa047c13d064e023a09ec45f07420e7c701837d0725023e09e845f05d6017c1668331011e25845ee83a306fe184408c86210c1a14e40a3c5c505d904665ee83330662362c08c80f388be0e8c1bf843b0612143417d81cd01e607f411e802a82330ccc198845f0442082c10683f502e20abc08c8256811f0ccc19884e900ce04f422f82eb00be0b3427f83d30166010c6448c11088a03040ee84dd09d6051c1048529011e14e424f8729068e1b7c53e4147812e1ca46fc86db0cc2051c160849a87a7017c16684910416083433a82af07a513fe17582cd1bae1244110804319be04dc0608da907f607740b7843484431ddc11044918a3a)) (q (ReplayFast.packedGroup 6 0x156c23040238022279415682a9054e117c16683b5007a008c09b81390136028c04f8e730c6a1d24015833106fe39a40f284fd069637d41df84d907b60662011c01113ca0b341da803d16be086c0448e530045022622f88f71b5a0222011c03d0022038c5af81e306a2117c2f781d109e20d2c1df84d90166004416683b500be008a0fcc5a90a6d078e22f81e5077210cc1bf838104060fdc06081a7834e05e20dfc32708be064e7b98db3086601dc2b441298b12161c1d0849f064e0cc428940eb82520ff2074c7030e0d00f601e801100be0b341c783990026010c0748f6300de34ac2e78495094e189c1b78319026e09a2074c05f002200f4021801307320e3c16680eb01d20ddc789862709f60c6424a812b04d103ae02f8011007a010c07584c30a2630dc0f140eb80be004401e8043059a0ed4363801307320e3c075858b1ab2325c203893e81d7017c008803d00860b341da86c7071e13a40c94043859a0ed4363801307320bbc1548da7041a02c40e88137008502c628e84c30a49013606485cf040d00f601e84c31d6a004402f82cd08be0bbc15482ad016215dc2b7890f041a128c02682b901820efc1bf843d05da1a9428940b180220b3401e84c3076a017c6d88dd50a1a1bfc1938db901ce0ff41dd83a9007f0454075403d859a00441da845f0022017c01e803f0aaa02c40df8389026e0ff432983f8837f0b342c58291077e0bbc09b82a91d1e3a942b48e770ff20292058c011059a07e41d482ef05ae1114378404387fa194c0ba403f807a017c6ea86ff007e010c1c484de808700440678043026e086c75280a4807f017c6ea86ff1b62004416680e307120ee46dc8375077613bc432403d88be004416682ef0d320a9c154803d0aaa17040b982b9077e00fc09c8137013639cc1fc802b07120e4405882050b1500fe2aa81d11b22086c0df8573139100f6008869908be152c02f83e11b62375437f803d03a2028c09c8137077213a418a8dcd0cf600fa01ec4cf007a364410d81be83f3004407141df83be3ac20dfc2cd0b3106be17284ea819f19545fb40cd819e03342734193996634b468081b304c902a61dc84e90a2a06ba008c01105ce076c02f82cd1d6a02a409684eb01ee064c0d88539052218820c9c0110152076c1448dab025a03dc75a82cd05ce13ac02f85570c4217cc0b1c53904f619e430640a980223ad402f8163036202a430e8571022315fc143807903620b9c0ed82cd01b210e415d8015084a113c7b9810716060f6a054c01102c606c475a82e703b6017c31085f304a6181400ac2cd0032076c173843508be1bec21e8395050e02a46d3801518720fda054c0db01b2117c00c82e703b60b3410381f9056602a42fa81110326259a0b1c0111b56155c00882e703b63ad402f862104a636ac14484cf059a006421a845f0ab208f410d8ed902c606fc13a81cf1b2a164c1fb416388be17cc3028539087a164c0b1427580220b9c0ed8eb5059a006421a805f0c42117c11e821b1db236ac2ac82530512133c2a58209037e013421881cf0182164c1bf860d00ae10fc17684e91976335c6fc86d9052e1d8413a42978bba178c69942758ace235211ec5f31b560a2426781db059a35ec103860508ce10f41c189c88403371411f40f7833603da0fcc01502e21a520d8c1db059a06c2075c4451bf20d1c36c840f1a960cb202bc5f300ad039622f83fd07f218d413a84d3086e0a5a02bc44d184100460fc805701ca017c1db862100220eec1348db9026604dc0d3823d06ce325a008c0e500ae0edc19381f905d60ea4008805f059a11146fc86dd0c9e0b040658013186e03ac042823b025a0ff425285c7040108ee02f84451bf21b7432780cb01d6021461b8f3b05e608ec64b42f3986e11141668115026e0bcc1a384a710ca05b2160c3b70c420c9c160812d040618d41fe842305090b061d48df90db2352c1db82c1022a0cb420783478e0a14ea196c2b1045e159c482854d11810c3e1fe86350b52152c2c242f18a5e23b2160c3b705810ac64df852f11a90a7629c820c850b0d5c30641f98022015c1d4844503f2227211ec3bb097508ee0b082018a1e078e24f8a0882c30cb426283fc81d30ddc1b884a1199d015e072805701d2058403781fe82c3015c0b080e481d3039402b832708be0b34074806f03c507fe22f82cd0bde15c424a41e3826e36cc622849482c304dc752405781ca0c9c00881e300ae05840ff857508be17ba0ffc373155e0be202bc1e300ae0394193801103fe0ec400988eb06ee3c4c74286a883ff3b2c35d837683c70394008805f03c618740b08955124e246c4a98e7508aa0b84389872109c9078e02b80e500221c0c065832700be0ddc789844503fe04b40f141ff8942333c37241ad990e0c3c6548da880af0394193805701d30c9c09e40e581ca03a430e83b881d303a407283a900223d8c02f82cd0c4205842bf8495035a01e434f40e581ca1874274801101d2117c0ff80e50c3a3d8c0658ecb0e0d078e399852f0c7a0b7448b40e584020eb400880e91ec6017c3108161059a004c11d80e505f2325c71f81e281cb15ec0728da88477251c48c894908b2226a100c01101d23d8c02f862102c2117c0d68ecb03ff040c35680791b6503a600880e9026e07fc100857f0af218d42c68e77041508061dc81ff8022) (ReplayFast.packedGroup 6 0x440018823064e115422f84450d72118400e86d902da005c1bf85fa80e7117c1938acf00220b343578623086e0f042ca84351dce07743248017192d01be00884450d8101b60dd8c6e80af38f42c740439042209c40e803f875600b2011c3d3022a0c3a001c0230196000c166801313ca111415482ab05ae00fc0368c37008608340fc83bb08be0044388804d084a015a036c03f0006279416b8011088a008c65c801308be032c16683b5009a0ea46fe83270146044c1bb8077092a02c46d9403f8006279416b82a90022111401180cb059a00fc61b820d094e03d42a1837d009a015e1d48f7309d1013631e801c807f17c427a833e807b362c7614023807a008c1668003076a028c4f281a7088a0b5c2a58dd701ce0ea461a403d8046000c77e4023859a000c1da81a907c20ee4011803d013e026c01f813702720bbc15382a91ce600ac7478e6901560cc40f28db10a1a078a01ec023059a000c1da82ef055608841dc845f01121ba46a28db11baa1cd429182450bb1008e1668003076a06a41f082ef054e0aa4011808f013600fc09b81390c8e39cc0158e69015607942ae81df02de025c0f14023802213a400182cd05de008c35b82a907720ed401e827310561cec10d8d91039630bc13b403d80221af4011ca8710563ab200ec817005a202a003c88f1cda206a001c2cd000e0b940118013003a00f403c804d004e000c668811f067100f605181cb03a207dc0b984f70c4230dc01e401d80460b3400382e500ce00740cb8079043a1254026802709d609ec29c81c3038a18845038254803b008c166800705ca00740378d2b026e383c2e784a707be171c01e8620803b001c0e581d102e60072011c0230146015a02fc2cd0412082c0ee861080af008c166800705ca015c0cb81c3038e017c03681e506fe1844039869680db077c1e7405f9b6207941bf861104161504036862080af001c0118011025a0f7c08c8dfc8047001c011805f00ad01ce103820b055e0a0c29c827d0b2d017e16682e5064e04b407240578772001c0118197059a0b9402b805f0766143430d812d03f603d42c8405f8a02127c6d8862112c2183202bc06709d20ee40038023032a065c16682e50022074c5e9817302e2009c08f8283035e09ec17d854b08aa11142308a070db21b6c35c87210cc239ac027c1011019008e00381cb03a205cc011801c807b00f42e281cf0a721a9a01ec9991c420a72011c1f7093500761d98e0e800f0b340038cb9003a01e410e84950b9e01346c880271aba11e411f82eb03f9007600e80a3000e34ac03785cf1aba0b3402680dd015e1254184802708be00441dc80231b6603d430d80571bf9008e06e80af059a0134013849519720cc401e863b0a85007600382cd039607440b9816f004607dc27b801d070a188401e80770ad20bac197403d8006117c24a80270a721814574401d800e0c9c22f803d00ee36ec134801c807b0b3424a84911b65008e0b78173000e117c00982cd07720ecc0d0861b0e5e18cc01183fd07ee0bac03b8262804732e4166807b092a0bac0114007807a001c01fc073026e1d22003c03d01460ee409e82eb08be13a41dc803d00220b341998331026e04e404f844508aa1adc23086d9000e188476f803f06560fea01fcdd712c203cc306400785d604dc04f845f059a186c01f81c9000e36a42488590807f07342368ed102e61abc1978b06807b00f401f81270e12048a01fc03d03ee049a01ec3b908be00f46c58bd90dd235141d08523079d00f617580670772117c16681cb03a205cc0b8816f185e0ecc01e861b09ea04f4197833307f604cc1ed8b270bea095c0cc8e68807b132c0444023840207f2008c011093a00f422f803f0bde004402f804f186e03040c9802281830b3429f85988047013c0088023007a117c01f85ef1ec630dc67080cb059a0ed479d805f088a030406782ef036a0aa42be820c819f104c49f40c185620bc416e863d1181013e01e845f007e17bc1668011076a008c79d805f02520ea426c804f026e18d41778e770b1a0aa4103404f96be02cc0278445082605a41f9404f888a08944e9403f809e00fc0658023059a00441da803d01d206fc1d480c1026e09a411d40c18182004401e8023007e013c0df83a9019603a416683b51e7606d411d836718f503060088023007e013c06580e9064e004c16683b51e761964559404f80221ad201fc2cd00220ed401e805f03ca10cc212837f019e18440608deb01c6013c1d483b904063a2c01f40cf96be033c09b8203077107e61ce8057015e17d20d3c1e508660dfc04483270406380c0d385f481130ee411083a0804700444f282d7055206a401e82cd07c2008c61b82071aba022409b81390146025c0e181e30b1211141d4838b03f20ff20f1c3b909d232cc6268d2d1d8a19fc60c4089859a00444f282a9004630dc253820d040e004c06582d708be0ed401e805f0112074411188f70ce6364406e8db308ee02bc1d481e30bde30bc222833d0c7a146447041e39d6a1ad42a180570cb9022600889e505520b340118c37041a117c01e805f011217bc29f857d19c2064e1d6890d1486136c22c88d68113135c00889e505520b340118c37041a32e400982d708be00f402f86b5064e02241d48192811314a406582cd076a02245eb803f0225022622284550c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x4460948111139904a64ea86f7025104f620789ca8253272c20789d2824f0a9c34341238db60b2c754411f90160ec445f41198e5a114c09784610db21c8457289b4822f11541f241138e4a2b9420189b681cf0b4407341118816274a07cc40b0806296207bc40f131503d64ce840d130d03ce021840b10e903a6205804281cf31d443c85f10bd608e451840e598ea21e42f585f1047213b42e840e39cc22dac2c140af81c61c0405740e386920d4c1aa8b8c81b722c406d88c881bb0a7c0bd40db82ce228205ec1671271007e05e801e81b307a4678402b820a042c01540d582b2056c35040cf8b360b0c1de40c99bc6042204dc09b1855031e16683028183040c0658f6a81630fe41fe83bf0dfe2562057cd13069e2e5a056c4890901003e077800e815704bc42140a98762204a050c4550cbe198433387210db61c7c735877908c1027e4ca8e8110ed02760f0802a813719bc395861680e307840384097855e0a8412c408f93c6275c41589e08113186c317407980f21b8a041c3a9004501ee4398e811321014e6af87131a9608bc02985a680f30ea403bc661004501ce0b380d4803f1c846a5822f003e045477b407185d235e2037c6651d01017e303882b1c8d015e193805680bb18741678b171e5614c4153866880af1c846a5845f0bf608bc57f8433056d013634e887480971864130404785ca1372019c03300b9010e0018526807b000c41940238e4a19ac14a401585c60c9c22f8d4b0e42054c0a880cb022a3be46a2854b0b6a1002008c8730a9a210a001c2cd00060b9c177800300220b9c0ed82cd0046005409684eb01ee006614881b11b19005600880030046187430f85571b5604440d84011802a000c17382cd03b6008c275812d01ee117c00886210a7206c400181db051217cc09680f705ce0b3427581628023000c00a812d0032004430d85c31b9a00f200ac003059a010c3108015008e0eec22683d507b218346e5813304d1011e2228046802b17cc17381db036214a43028001002a094a023c003002236ac2a58dfd0ce21a1423183a90acd010e22f800300320b9c0ed8011059a186c01e83bb04e6010c0d88529008e000415d84270e21011e06d80d9020e06c402380831b4d011e00c82e703b60b3425382070a8611fc2ac823f050e10b471140438c360b9c0ed818104ba086c0a58ed8807b1abc46e8876804700047598632803b3b1c05185091b160dda001c023059a0074001810f05de0a9c12c4003807a0b34001801d076a011c01183bb0086080c1db83270256031c1ec82ed0192126201ec02307760b34001801d076a00f4763804b021e02b2025c023059a000c00e83b50022011c25f884d10aa21d420984cd10d5007622f80230006013402580c3000a01c400e80a504ae00ac1db832703fe123c734404b809a00440018047004611141dd82cd00ae010c172812d140e15a40258175109a2f8c29e827f055e05341068209016639dc2358c970cbe168c40440578776080c1db83270256031c0ff82ed1a99010e008800308aa011c01184bf088a213402185a30bee206a021c6d90e26118402188551cbe0b6443a404d8006008c1dd8057007a0134768810f0af61baa02bc3bb025a012c29e817300be0d42026c0230776000c01e8ec7009900f622f8d8b007a05d2026c0030046019c0bc84fd062a013465c8c370c660bac1dd82cd028d013600184fd0046011c0bc831501f2117c1dd81d1099616045f683a312c20ccc1bf810707ad011e16680030c3e008c17782a9054e31d42158191093201dc0ab8011088a2134421822510aa397c0c4851e808b1c5402b4043908e212473a883c8047000c00884450086011401186ef0005011616680230006045c0088003088a010c001802300221d0c23a84468087386421740238022000c30f8e190022000c30e865b0c3e10ba00ec047008a00a460540038046000c22f801d02063cec0968e38803b0074011844500060134021807304d2022409b81b4809b0074008802300060e6c7428812803b000c16682eb003a013479d401d8086008c222806f003a09a40448137192d0076011806f00860eec00884450006145427480a9192e007473b862280df010c01183bb00de09a46dc81370bd2325a037c02304e6010c22f8003059a01bc27483b90bd2063c55286e1092a1442021c0230022111400180431d0a2022039c51509d20ee46968cb303663402037c0111046063464b8047026e01c413480a48047000c01182cd1e760b94026c12d1e76040c0728f6d07f9008e03980230022000c22280791bfa0c9c04481b5037204dc050820307fa01ec6d88dd70962060a011c01100e61114001882300461b0402681370c1501362568cc4804701cc166806f064e0bbc154802307520272011c01108aa111400e804d08c2032c36c8721004501de2288f3a80e70bac2228003059a01cc0818f3b025a01dc10180e50d5a01ea03bc011000601cc79d84511bf901ce008844500060b34039862100f201dc1938089192e04dc10183fd08460a1403d4089864e117c001846f00f6080c1fb812d06c101ee193801108660e347b980cb0752013203cc829081e209203bc073002237f2026c01d05c60132039c06f064e000c228861b05d600441668823035a01cc061807707520dbc78985e908e501de166861b035a) (ReplayFast.packedGroup 6 0xae03e88ef00fa003440a800d00fa100c2078819102e19f4437845500561bf4234880f010b0ea42e6407d80fa0ca40068677001a1114042824105ce02c443e8741023e061c3424085801a020e207887480fb003443b845700fa21ec17181211aae009423488570e26218c1d4845b0e421394437407d880621bc041887280ab0b8c272400f8806297a006c00d00fa003c02a80a30221003e042800d00fa027417b8187024900360428445001a003c17b8403133e116c090897a801f0ca4120802b001e26ac4cf898107621034086830b13120454753400f88ae0b244c883b108c21b6436d8d4b0cc21c544ec8d4f079a1e1c117800f0b4d00360428329088a3a04330865f1a96115c37183b1013a0bdc6158403001a289a04ec085088a115c37183a900ee3a02042c8ad1ac60ca40428117120d02166b1832918b223aa015c5c30c55001600280b10056043c3258d7d04b500ae002802b1bfa021405686c8810b00ac0028dfd081602b44374009845e00242d3402b800a02c42f982d30056021422b8303013a030c06680a90dc60eb41d8801714a1033600280b10be60b4c015808506060274061840f0152104c22b86e30762005c52440a9802e015204ec4570152027422b8df30dc6197c1d88d4b150630ac51b409d813a268a054c40b081e265c1f28a70810b02c41698005010a23c405480c3017237cc33183030c9e03b41d683b1002e237a058c3eb00fb001403e80b10186005c07240b1824a0bda056c0c3002d015607a840f00a9005e0938016813b100c205899c80fb0b2c03e8004805708d40158258810f03340ec407d846a1a42038c54b0b521682014c683034a13241bb400585960b9c1778029022217cc165802b02660274002807100fa325c28a81610a1e11c424f85cb0cf20f1203ec68300fa06741fe80eb0da2108411c808680e300a408885f3059600ac087812505e900a61658111000a027472882e70276045403886f7025602b464b8eed199e08a401484450196053c05486d70ce102b622f81150d06069426481b7028e133c17c838d07522c2c0658375015a37f42228455029e1b8c455409d8222007e1658302800b04442f982cb000a043c0158145003e0b9c099810b020a0c5c22f80b10666027200fc01f12ae103c4af401f8806116c49b4005888a0444002813b026204f437b814505ce04ac08a801f0752051c20280298752089c014812f16163c6c27441478d06364c0d28e03099e3dc200fcdf9003e1b620a2c89f081e229209ec2cb00e104c61658e50824b23c4201840b08b628a2088c2e7059600145f8407d8d0604440d2407184b20a9c11b807c805708d40928071005501f609882591b7601f4700412f85a60d0412c4071827e01c2002c2cb000a0a62093c0c50d9d027e42f809f0dc6260208fc2c90b5a1fdc6df86450cbe003a08cc3b1075621aa041c457028611a438a808280bf110c164805e82270eac230411189a60ff2056c0ad09121194190406d99ce01b45c0409d813a3b62084c2c5088a051207fc31b19e503ae07583f88143116c515409f94720ec442f401d80860074022886f0097111422a88e7021219ac349898c807b0b140eb82df1aae1c4c38d871d0d421a3c31c823103e6256c0a2401d807a011400e8003009611140508123013e21d42098e8510c1027e22b81090cd6198404f8df308b2264a050c04b088a000c050870f0c3e3b6c07f886d08be0ae42f7868081ff115c084866b0cc2027c6f980691315012e25e804b014311146f082df08ae0424297866f0c62396202ac413130900f600e8045088a000c22b805510e6004401e81d7005a08641d484e109d1015622b810900aa19ac330807a80bf02840a2401d808a007402f8813042a115417088eb0096048c47788e50dfa10342a488d6803b000c07f8813115a115400e8d6281ff204c13788ea81e3241c10a881a81d3103c52940e581ca103c2068a4281cb29642098a3a80d30b2403440a99166103c457408f8152118202ac3b10a5d01164d6802380aa0b2c011808f0c3e3cac21580030086039455c80450225023e074808f00460b2c02180ff0bf2116c08c883e81d3023c011845508860b2c021811f08c21b6436d872115ca3aa445a408f8046111445c8043011e03a409782e308aa116c29b84610b521b646a5822f022a1c8c4e0882b136d023e20180428047008c047855f01e2115c0888123108a25b43c982bd075a23cc4e241238596049c63a41118046023c07884570c3e0b8c37e851a81e322a422a880b0dc60eb447988b6811f008c047896b01560b2422b844308c211a436c86db0246198438a89bd0e722ccc0f681ee811f008c45488bf08aa121c4054023859622e4088861f088a023c4b988491d02197c6a5822f022a008c4ee80e504d203c2011c849078e1114740866108ae1b8c1d480231571023e2e9882b009623cc094808f08122712094c403081a271a088c8b91086115c09786e312d503a6424882b1089018e20189ca80ab274c074806312d622e409e84571086007608782cb0dc60ea443c8f2307b612a402a8b0b003a0c52031c1111172115c165844300c60f1c09489710ef620b416483b108c21b6436d8d4b0cc22bc411a896905b60434007815282532744243884280c7018c207896c80c7103c4ed84871089003e031800f0289)) (q (ReplayFast.packedGroup 6 0x20ac456800d003e3a1403e401f90660eb44c1400d800e003c45684571056111423086d90b4601f2004caed00a5001e007801f000e0024162800d005a37cc32f8d4b07de00944e982e70fee01a2016c00d003e0024003800f10ea00962058e8505ed0036007801f0012001c027800c802b102c437400d88ae00341f286e30d3a102c7428a5e801b3a14437840b009a111422b8461005a29aa004c00711e6007c007882b000e115c0048df30dc6197c1d48047002a0bda004c01f001e001c41580091d0a0bdc43980a10285002643b8df30cbe3a140044007803e0014003802510c237cc333871f006600345218d5f0c2500ce003801f08ae218437184e91be6197c6a583ef059e187414c89c2804b001c00f80251be6197c39080330c3e02c2019c45707ca2902012c00710c1003622b886b001a1b8a004c04705ed001e00f80070826115c2b18874800f001c00f805508ae00942b18872800f007c22b8563000e00cc43b4007800e007c20984570ac61114446803f08ae158c222805f1119001e00f84570ac6003c415801f088a115c447811908c21b643908007001100ce027800e803f00cc222801f00961c6438e86391be6204a025c05111dd007e476801f11e6012a028c00f003e013e167861d0d19012e46b8413009e007c3b2804b009f206402788e080970014007804b003e187c028805518ae226a02ac61f08e9012e461804f1019007e475801f10263164477401f803e003c415804b102e24146f9865f0e42360420588d3012e23ea025c45507ca204a00fc04b00aa0eac00f844500ae11546f980251035015e33083f2803f003c02580551056007a02ac817009f0eb40af404b8176204200fc41308aa0f9440c400f801e007c4c5403d9a960b8c2d380870d41007e007805d001e007c2068403131a040432f80571305007e456800f803e003c472804b08ae37cc371865f0752396407c872100aa294a00fc00f000a01e400f803d08ae01dc37183ad11e628ea01ec445118e013c6f986610db623cc22a8461075a027a00fc815003e21ec30f8475007901c6389871d1a961c8435585a7045e2bfc735846101960454038401f88ae21fc012814310c61c4c023801e80f3003c167804b00f2195c4728df30cbe352c1f789ca80f3003c025804f00ef115c1f28a56809f045c47a404b801e21b200fc05705ed003e007801f0882012c027840311e63a0432f80570111013e207801f001e23cc43a404b803e003c20788f311d9003e025800f009e01dc20784570d3a1b8a03bc40f1209013e02580a9001e3542025c083001f007c025804f0152110424b83a9001e01dc03d404f803e012c22081171d02197c390840311f60c9c1f8845511a60214371404b800a012c426840310de040402b865e8097205c220804f0cc21b6c22a808e803f012c434840d081e238422b801f0dc5012e2068005015a187c02582ff00f2057439080b19e062bfa03cc00513e1012e00280ad081a0b3c18188610096235c22b807913e1012e201804b025102b620680ad0806218405880bb08ae01e603c81008177045c46f40b18baa125c46d40ad93ea212c46180a988ae0f92016c02d001102860238712813f0bf4471409d87d2191204bc12d04d102260748a6080fb264c205898c80df18fc4c940698bfa288202fc11300131b646a5822f0db6198422282c50212104405d80ef1a960b8c06a800880bb00144ba40479a961c8428b822e80670014462401f9a5221d2006c4db10ed001622282cb04820014011804703ae003400f801d08a600cc02e812318ea03c411882c702d60b84037881680bb0904002801d08061024006801f0046205446c821511e623d2023c8ad001b1114006403d90c623cc43d400d801a00cc1208005003a008c01e8403059608d463a805f024221fa01ec00d003e0904002801d0046100c01e812300be116c42b403d8482001400e8403059600340198023007a3c8c63a81650462075c16f8047058e18b4350866b0d1630ac6b081f310b5011e229845b013d00f616580a100be00f443d400d801a08d40198241000a00741658c75080604844cf400d8482001400f801d008e048c00640478482001400e802308b620bc7a2897e80832cac52b40338482007c002801d07c20224214861b072e17cc2f585f1008200cc283805c8067037c2a3847f0a42011c2e8401f803e00cc476401f8482001400e80230816007c43a805f8aa23582019c241000a102c00e402b881623b200bca6f0816298a002c00507d63c8c0bb810f012e097c16582e718ea08e411b8016803f102c4c94017860e0acc115400d8806116c4bd4005801a0014169861b0531001600280f7132500160068017000a11141cb861b018a14a42f584750be2221440980b91d022f2c331868f03ea059412d813302722e8c0198b5c802f358c002c00d003e001452b845707ca21b2002c00d000a100c00b8873088a3a0432f8089084610845838a5e802f0034002840308ae0f9443783970112186c21285eb0be216a47048bc30c8900161628445081e005c1738005111a0384740864d146d005e22b83e50105003601588ad001a00ac00b8835081e0ca441c4017801a00ac03e8835106e01a4201840d045e017c4378831022a03ec0618017027501f6015800d107500ae015807d001a239420783291031) (ReplayFast.packedGroup 6 0x31b405f809e818f31ac061c3c9162635d403d40c180f6179462e40bd87ce30746c98484817712e42608c690d5a313a05cc38918d102de2c08c6e816b01b401b8c650b72317a03ec33700f902ce19b830480f70cdc03d40b1866e0c8a057c337063902ae19b831e806f0d3c01b409d869a00da046c08d006d02561d7803681270d5401b408f868a00da03cc343006d01de19d803680db0d6401b405786a600da02ac4b500d901361db869a808b0d2401b404381160212020c0af06f200da013c0570125008e0138040802b0034011800300ba01dc00a4023802a09040b3828f0492092c00180270c363b2402a4015801a00540018046802b01340f38015000a0a2c020861f0c3600ac62c8042802b01140268243049201e4015861f0c3a008c17181c1002901e6022804d057e11740b5804b01720114296814080ef059c00e4015858a079c0118077004e0a3400282e502ce005203bc44b009a010412481491abd005622582c500c60b8c74086df002a197a038c5f90abe3024028406d975206cc37a4057812a023c00440198c3a024c30f80030032025a019c2cf0769008e02180ab00ad0066006801f188600fa001c00300d201b403b80228007008c0ed82e5010a0b3401280d10336000c75a81af0031000e03680a100460094038808503b60b943b0865f01a2066c16680031d6a06bc29c8d7b0166183421f846b0039008e03680850142008c30e802b00663d140124023804a00cc7a28a03005619ac30f8715010e112c00e8719004501de01180718c36021c46e802480db0214045806d059a0ed403480770cae00ca036c2cd076a01c416683b500d2008c0c8800f059a0ed4108800d1b82067c6c78dd900d901de24e803e80d300940388763010a034c0198085001a00741738250801302740044051810e021401580690b5e0034007801d018a029c028856511122dac0bf8bb0800b001403b4069810e00ac30e8191010a00ac04380690c3a029c76a4069810a00ac04382cf0c3a0bbc15480d70a7e083410d85cf198a003403c8bf701a601a4031828b00bd01e603c803f0516007a056cbff18c902ae147808881530b0c1638978814f02e402840398c521c5c1894027809e059c02c40018072009c15a82a3000214a462340a1801a021204ec44b019d02662f3809c8007000c04c409f8006062a045c003011502760018532812f000c4b74095800622f2049c00313d1023e00187988113000c5454087800629a2042c00310e1020e001841680fb000c20d407b8006107203cc003137501de00189ee80e3000c50e406f800628ca034c00311a1018e00188c880bf000c480405d800625da02cc0031415015e0018a0c80ab000c4d44053800622c2028c003131d013e00189a6809b000c496404b80062472023c0031221011600188a08087000c4b240418006258a01fc00313cd00ee0018902806f000c51f40338006273a015c00314c9009600188e88047000c533401d800627f200bc00301b500560f582128023000c06c400f8006253a006c00300b1001e19b8094800b000c05e897c8007111401f8453001a000c0038005001e004416688dd041e195c36d803308c100460038003001e003400288dd1025003e222800d000a0b3432b887714da09b44774003800e0014006803f0816000c00b88dd11d9001e167800505ce1a2401f840b001a001406381db05ce013401188ec800b001c0028011001e0034021840b000623b4215861f01ce23344628ae50e4a087c6624011801a010c0038005002200940154011800e003e006804308062392003c007000a0034021800f008a116c0088443019e274c21589b48023116c4e0840b085627aa007c00f001a010c0038457000a0b7c1f780d30cd619bc395845b0c8a18543d885b30b62153c00a844307c61a8c38a866105921ce46a78b33082a004200ac00d14de10ac511400f800a003c006804308b610ac42a400f81e60032003c00d000e12fc0024007800e003c0024011816a124c1bd400f80960bdc22d80f9001a100c2158a18800f001400680430b9203e2002c00511d6001c002826f1171001e409800588ae001c007801d002a00441f7866f0e56100c22d800505a2287c43c8040802b001c0078535003a005422d800505a221e442a4015809e0072003c4570096004400380ab002a17e422182f708c2011c36c4015809627344ea840b13a620ac031400780960fbc069866b0cde1c5439580150bf2110c1f682f70a5e27fc3e886451cd60b0c00385b10b66153c2ff86010b3e029c01d401587de19bc39580d308ae3d143228a6d14be16a42db85ab080610240068a1f14d60104520844d17c20b52008c84308ae0054025886f000e21cc008873d165609c4392809d023600da00ac015009621bc43b88751056013a00ac04b0029013e201886c8097000c006403f8086003201ec557019637fa019c3b111d500b66a587210526169c0608e6a804b0c34477402388aa1114049401f808a26ba003c1e7000d0076120801c801f0904011400d800e00342228005132a25d44568457001e264c205871900e20bda007c01f11e6003a00fc007001e260c02a806e801f001c00688ad08ae11140028833132226544ba878105920ec41f6841908c214ac36c86db0cc21c5423587ab1a9e02dc05a80fd048e00f2006c007001e))) (q (q (ReplayFast.packedGroup 5 0x42000c04908be04b401c83bb0ad2019c09d8107000200841bf83d0807300e401040498092187c1dc4049810a02841dc80030c3a0104031805300760116621805e8083007c2fc8085000600341db83a90592029c062841f0e7200bc06580d30cbe198c00e80270c9e155c6ff80ed03aa023402082e300d21a84119806e808308b4007401f8abe014401480868033012c00f8097003201ca01fcb69000e06ac5b840378772021400180c5014e2eda01ac2e9010209ac67e403397de01145f5403181923a02017c61f178100a630e8032804f00fc013801e80430084049804516e500865bb80371991001e018802116ca31740038c65037a074c007400780422d940148c03016a00845b2800718c20d740638c5e80530084629802116ca00a462f8037006a019402b4029805231940108b65094201040248093011e318c6308df5071601fc5d38bdb0df20f8401783110c820f1c6ce8082808300a4632802116ca01040108b65011a0212024c02918ca00845b2804186ba001c630402980422d9403684d70052317c1ba80410092015462486f30c8600845b284e300b60e2c5ed4055804211ea024c4d7004201045b2806d06ea12bc05c402980422d9403684d718d612340248c6106b601fc62e81d3037a0154627802904fa17b44a9405580422d9403684b501a23d1a024c021000e2d92010c04900aa0d7c630836b18ca12cc0108c5d0bce018202ac03100a901961e580ce80ab317c010804900d6318402a806180ca018435f4065804202bc02440558092015462f806b06de31842608c4f038e04dc05d8ea500c901ae024836518ca04e4601809918b901866ce807c80af01ec6ba80b28043317402a83e100ca318c024806118c20d941af839918ca317c63480ad0bce12bc0108cbf174d0156024836d06c60da46328c6118be317404c8c0300aa01241b68c6518ba179c1b48c5f06c631842598099180604d460e807d00d602c202ac3e7026a3072024c04918c201e46328077074a317a024c04918ca015c63180b70771012603a8055066a0f8402b8c63071231a404e8c5f00921d146338c6b0bc2024405283c70352020c6d0832480ab015c631838918d2131c26884d518ca31b4627809d026e176c62f8c1d0e8a319c245856100aa317202bc04500ae317c1ff8c6480c30f9c09b8c1c806302fc62e4007811e027c00381a9017a0332003cc5d18d6001c0188c1d07ce179403e86cb196202aa018c133000f01846018031000e19046ce8c6b079a0302055c061026630741f380aa81a31bcc32186d3019f04cc60140cd80c2317405586bf1b3a01f405fc5e518d502c65e680b0813f) (ReplayFast.packedGroup 4 0x19ac330871518ee180c127805c8017004430f800100060034479801501c6001c00b804100161674009c0a7005d002e30f858700160a7c03882f7002600d413c801b0276372c010401b84fa03fa009c61f0b0e1624005829f05ca006c36a82810dce00841d080131ab1006e08186bb074100560088003001a002c00085570aaa154c00a801d0d5a068c5b1801b000e27240208016803b002c14f82e50c3e0a042418266802b04dc4a180dc800300443b28015005200440268000802b00a400a82f7003a00a400a82e5000600340c3802701a62a4c04480a9042e013a014c0110abe01442fc8003001a01a4164844b00be0164027806f05c63a0422e82330cbe18e4018829b1a96009c0ea803d0b4d007600e800300a6003402280628013000c006800918ee017200ec0110abe014401d80158052004600a8003018a029c00e80111766028c5ad802b0482092c0038185176a1794061401580060314053801d0482022c5d98015000e370c015824d173d00de3128000803b003400e402b810a03140538bbc800302840008139010a000c00e80c5014e2ecc0f88b9e802302140158095006d000600080110b8617aa008c011025a0eec2b4845f1c72000409d810706fe04fc09d8003076a0a8415283d1018a00841c58e688023000402180a10052)) (q (ReplayFast.packedGroup 3 0x3400180050abe01440098007002e010430f8f3b001616240088505000200340018013000e005c22e80410896003c0468019007e034c7b183a50065003e0008003008e00c4025400b8002001479d8011001a000c0098007002e010422f8553001623cc27c82b90b7a2b3c1df8399060200846fa89c8801700040c6800e800b004403882f70002000c006800b002a152c0098007002e026c002401380220004001800d1b6e004a00ac0110c3e0004001800d01c600540208017000d005600880010006003430f80e30b0e14a4008855f0016014403882f70002000c00680070592005c002844b05c6117408e8c2b1126) (ReplayFast.packedGroup 2 0x21400280010022000c006802900160094020800f000e055401180090cbe17f4016400f9cc236dc5b5888902fa389c385400b803e0042002c00b006e0012005c0110c3e0004001800d0026001c00b804100160b9c2ab84b70542195a005c0110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26534 : (runProg 6 (evenMask 217) (s26534,get4 s26534 0) p26534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h63 h64 h76 h80 h88 h92 h96 h102 h103 h108 h122 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,(R (R Z5622 u38 38) u102 102),Z1138,Z1138⟩,⟨Z2241,Z7202,Z2241,Z2241⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z130 65),(R Z4890 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1408 u92 92),(R Z5855 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2516 113),Z7525,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩,⟨⟨(R u14 Z478 14),(R (R Z5304 u79 79) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1712,(R (R Z6456 u24 24) u88 88),Z1712,Z1712⟩,⟨Z2669,(R (R Z7711 u64 64) u92 92),Z2669,Z2669⟩,Z3830⟩,⟨⟨Z932,Z5452,Z932,Z932⟩,⟨(R u103 Z2004 103),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2883,(R (R Z4333 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4789 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,(R (R Z5677 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u109 Z2313 109),Z7310,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3311 u112 112) u127 127)⟩,⟨⟨(R u76 Z182 76),(R (R Z5203 u79 79) u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1486 93),(R Z6020 u122 122),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2551 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨(R Z536 u12 12),Z5338,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1788 u39 39),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),Z7771,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3880⟩,⟨⟨Z984,(R Z5494 u112 112),Z984,Z984⟩,⟨(R u103 Z2026 103),Z6918,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2965,Z4447⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4816 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R (R Z5757 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u45 Z2330 45),(R Z7361 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3355⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z5232 u79 79),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6192 u92 92),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7640 u24 24) u88 88) u92 92) u122 122),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3649⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5375,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u44 Z1823 44),Z6564,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2778,(R Z4021 u72 72)⟩,⟨⟨(R Z1014 u24 24),Z5530,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u109 Z2122 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3034,Z4583⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,(R (R Z5804 u38 38) u102 102),Z1360,Z1360⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7503 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z357,(R Z5274 u79 79),Z357,Z357⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6360 u92 92),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2649,(R (R (R Z7666 u24 24) u64 64) u88 88),Z2649,Z2649⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5408 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z6766,Z1850,Z1850⟩,Z2841,(R (R Z4233 u79 79) u112 112)⟩,⟨⟨(R u93 Z1082 93),Z5574,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2189,Z7089,Z2189,Z2189⟩,(R u44 Z3066 44),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4768 u72 72) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1143 u88 88),(R Z5643 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2247 44),Z7209,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R Z3206 u122 122)⟩,⟨⟨Z148,(R (R Z4895 u72 72) u112 112),Z148,Z148⟩,⟨Z1415,(R Z5864 u112 112),Z1415,Z1415⟩,⟨Z2522,Z7534,Z2522,Z2522⟩,Z3524⟩,⟨⟨Z495,(R Z5310 u79 79),Z495,Z495⟩,⟨Z1736,(R (R Z6464 u24 24) u88 88),Z1736,Z1736⟩,⟨Z2673,Z7733,Z2673,Z2673⟩,Z3854⟩,⟨⟨Z941,Z5471,Z941,Z941⟩,⟨(R u103 Z2009 103),Z6839,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2891 u88 88),Z4358⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4796 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),Z5690,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2317 109),Z7318,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R u65 Z221 65),(R Z5208 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),(R (R Z6056 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2558 113),Z7597,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3596⟩,⟨⟨(R u76 Z546 76),Z5345,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u103 Z1797 103),(R Z6500 u92 92),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,(R Z7805 u122 122),Z2734,Z2734⟩,Z3884⟩,⟨⟨Z989,(R Z5501 u112 112),Z989,Z989⟩,⟨Z2030,(R Z6948 u92 92),Z2030,Z2030⟩,Z2999,Z4476⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4824 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,Z5770,Z1321,Z1321⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7368,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3385⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z5242 u79 79) u112 112),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6244,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2605 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3690⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5380,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u44 Z1829 44),Z6580,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2785 u102 102),(R Z4036 u72 72)⟩,⟨⟨Z1031,(R Z5546 u112 112),Z1031,Z1031⟩,⟨(R u44 Z2150 44),(R Z7015 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3046 u127 127),(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4865 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1370,(R (R (R Z5809 u38 38) u102 102) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2496 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3460⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R (R Z5280 u38 38) u79 79) u102 102) u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),(R Z6406 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2653,(R (R Z7680 u24 24) u88 88),Z2653,Z2653⟩,Z3769⟩,⟨⟨Z906,Z5419,Z906,Z906⟩,⟨Z1857,(R (R Z6806 u24 24) u88 88),Z1857,Z1857⟩,(R (R Z2864 u24 24) u64 64),(R Z4243 u79 79)⟩,⟨⟨Z1101,(R Z5579 u112 112),Z1101,Z1101⟩,⟨(R u44 Z2199 44),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3083,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4774 u72 72) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z5663 u38 38) u102 102),Z1148,Z1148⟩,⟨(R u44 Z2256 44),(R (R Z7229 u24 24) u88 88),(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z163 u12 12),(R Z4901 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1435 u32 32),Z5980,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u49 Z2526 49),(R (R Z7568 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3533⟩,⟨⟨Z505,(R Z5322 u112 112),Z505,Z505⟩,⟨(R Z1759 u102 102),(R (R Z6476 u24 24) u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2677,(R Z7740 u64 64),Z2677,Z2677⟩,Z3868⟩,⟨⟨Z968,(R (R Z5477 u38 38) u102 102),Z968,Z968⟩,⟨(R u103 Z2015 103),Z6848,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2933 113),(R (R Z4388 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4803 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R Z5698 u112 112),Z1254,Z1254⟩,⟨(R u109 Z2321 109),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩,⟨⟨Z244,(R (R Z5217 u79 79) u112 112),Z244,Z244⟩,⟨(R u93 Z1494 93),(R (R Z6124 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2577 49),Z7610,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3633⟩,⟨⟨(R Z564 u79 79),Z5349,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u103 Z1808 103),(R Z6528 u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2755 u38 38),(R Z7811 u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩,(R Z3990 u72 72)⟩,⟨⟨Z997,Z5518,Z997,Z997⟩,⟨Z2050,(R (R Z6959 u24 24) u88 88),Z2050,Z2050⟩,(R u63 Z3011 63),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4836 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,Z5783,Z1330,Z1330⟩,⟨Z2382,(R Z7490 u92 92),Z2382,Z2382⟩,Z3399⟩,⟨⟨Z306,(R (R Z5253 u79 79) u112 112),Z306,Z306⟩,⟨(R u93 Z1531 93),(R Z6252 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3735⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5386 u38 38) u102 102),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1834,Z6656,Z1834,Z1834⟩,(R Z2810 u39 39),(R Z4200 u79 79)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5555 u38 38) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2171,Z7045,Z2171,Z2171⟩,(R Z3051 u127 127),(R (R Z4605 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4871 u38 38) u72 72) u102 102) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1382,Z5839,Z1382,Z1382⟩,⟨(R u113 Z2508 113),(R Z7512 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R u65 Z434 65),(R Z5292 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6414,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2661,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u122 122),Z2661,Z2661⟩,Z3797⟩,⟨⟨Z921,Z5427,Z921,Z921⟩,⟨(R Z1866 u108 108),(R (R (R Z6818 u24 24) u88 88) u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2868,Z4274⟩,⟨⟨(R Z1116 u24 24),(R (R Z5608 u38 38) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2230,(R (R Z7112 u24 24) u88 88),Z2230,Z2230⟩,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4781 u72 72) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),(R (R Z5673 u38 38) u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7271 u64 64),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3301⟩,⟨⟨(R Z167 u12 12),(R Z5196 u79 79),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1474 29),Z5992,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z7575 u24 24) u88 88) u122 122),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨Z525,Z5330,Z525,Z525⟩,⟨(R Z1763 u102 102),(R (R (R Z6484 u24 24) u88 88) u122 122),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2681,(R Z7747 u64 64),Z2681,Z2681⟩,Z3876⟩,⟨⟨Z979,(R Z5489 u112 112),Z979,Z979⟩,⟨(R u103 Z2022 103),(R Z6862 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2958,(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4810 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),Z5703,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2325 109),(R (R Z7339 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨(R u14 Z261 14),(R (R (R Z5226 u38 38) u79 79) u102 102),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1498 93),Z6182,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5358 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1819,Z6546,Z1819,Z1819⟩,⟨Z2769,(R Z7842 u64 64),Z2769,Z2769⟩,(R Z4011 u72 72)⟩,⟨⟨Z1004,Z5526,Z1004,Z1004⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z6976 u24 24) u88 88),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,Z3023,Z4563⟩⟩,⟨⟨⟨Z88,(R Z4843 u72 72),Z88,Z88⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z5799 u38 38) u102 102),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7499,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3424⟩,⟨⟨(R u103 Z342 103),(R Z5270 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1564 29),(R Z6284 u122 122),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2645,(R (R Z7662 u24 24) u88 88),Z2645,Z2645⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5398 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1838 44),(R (R Z6708 u64 64) u122 122),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u103 Z2829 103),(R (R (R Z4219 u38 38) u79 79) u102 102)⟩,⟨⟨Z1065,(R Z5567 u112 112),Z1065,Z1065⟩,⟨(R (R Z2185 u108 108) u122 122),Z7082,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3056,Z4650⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4883 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1403,(R Z5844 u112 112),Z1403,Z1403⟩,⟨(R u113 Z2512 113),(R (R Z7519 u92 92) u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨Z455,(R (R Z5298 u79 79) u112 112),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6444,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R Z7697 u92 92),Z2665,Z2665⟩,Z3818⟩,⟨⟨Z926,Z5440,Z926,Z926⟩,⟨(R Z1870 u108 108),(R (R Z6823 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2874,(R Z4296 u112 112)⟩,⟨⟨(R Z1121 u24 24),(R (R Z5618 u38 38) u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2237 u108 108),(R Z7122 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3158,(R Z4701 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,(R Z5633 u112 112),Z1139,Z1139⟩,⟨(R u44 Z2243 44),(R (R Z7203 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3183 u61 61)⟩,⟨⟨Z139,(R Z4891 u72 72),Z139,Z139⟩,⟨(R Z1409 u92 92),Z5857,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2517 113),(R Z7528 u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩,⟨⟨(R Z483 u12 12),(R (R Z5305 u79 79) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1733 u38 38),(R (R Z6458 u24 24) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2670,(R (R Z7722 u64 64) u92 92),Z2670,Z2670⟩,Z3843⟩,⟨⟨Z933,(R (R Z5464 u38 38) u102 102),Z933,Z933⟩,⟨(R u103 Z2006 103),(R Z6830 u92 92),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R Z2888 u88 88),(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z5678 u38 38) u102 102),Z1193,Z1193⟩,⟨(R u109 Z2314 109),Z7311,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨(R u76 Z187 76),(R Z5204 u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1487 93),Z6024,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2552 113),Z7588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z538,Z5340,Z538,Z538⟩,⟨Z1789,(R Z6494 u92 92),Z1789,Z1789⟩,⟨(R u113 Z2719 113),Z7772,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3881⟩,⟨⟨Z985,Z5496,Z985,Z985⟩,⟨(R u103 Z2027 103),(R Z6931 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2967,Z4454⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4817 u38 38) u72 72) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1309,(R (R Z5758 u38 38) u102 102),Z1309,Z1309⟩,⟨(R u45 Z2332 45),Z7362,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3357⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5237 u79 79),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 Z1507 29),Z6196,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2602 113),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3651⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5376,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u44 Z1826 44),(R Z6568 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2781 u102 102),(R Z4024 u72 72)⟩,⟨⟨Z1018,(R (R Z5542 u38 38) u102 102),Z1018,Z1018⟩,⟨(R u109 Z2128 109),(R Z6982 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3035,Z4584⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4861 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1362,(R (R Z5805 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u49 Z2490 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3455⟩,⟨⟨Z360,(R Z5275 u79 79),Z360,Z360⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6392 u122 122),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2650,(R (R Z7674 u24 24) u88 88),Z2650,Z2650⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5409 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z6770,Z1851,Z1851⟩,Z2843,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨(R u93 Z1083 93),Z5575,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2192 44),Z7093,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3067,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4770 u72 72) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1144 u88 88),(R Z5644 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2248 44),(R (R Z7215 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3207 u122 122)⟩,⟨⟨Z153,(R (R Z4896 u72 72) u112 112),Z153,Z153⟩,⟨Z1417,(R Z5866 u112 112),Z1417,Z1417⟩,⟨(R u49 Z2523 49),Z7555,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3527⟩,⟨⟨(R u76 Z499 76),Z5314,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1737 u38 38),(R (R Z6470 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2674,Z7735,Z2674,Z2674⟩,Z3857⟩,⟨⟨Z959,(R (R Z5474 u38 38) u102 102),Z959,Z959⟩,⟨(R u103 Z2010 103),Z6840,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2892 u88 88),Z4362⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4797 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),Z5691,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2318 109),(R (R Z7320 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3321⟩,⟨⟨(R u65 Z227 65),(R Z5212 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1491 93),(R Z6058 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2574 u122 122),(R Z7604 u64 64),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3613⟩,⟨⟨(R u76 Z547 76),Z5346,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u103 Z1798 103),(R Z6502 u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2736,Z7806,Z2736,Z2736⟩,Z3885⟩,⟨⟨Z991,Z5504,Z991,Z991⟩,⟨Z2047,Z6949,Z2047,Z2047⟩,(R u63 Z3005 63),Z4490⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4828 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z5775,Z1322,Z1322⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7374 u122 122),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3392⟩,⟨⟨Z300,(R Z5245 u79 79),Z300,Z300⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z6246 u24 24) u88 88),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2612 113),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3725⟩,⟨⟨Z741,(R (R Z5383 u38 38) u102 102),Z741,Z741⟩,⟨Z1830,(R Z6592 u122 122),Z1830,Z1830⟩,Z2787,(R Z4043 u72 72)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5552 u38 38) u102 102),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u44 Z2151 44),(R (R Z7035 u64 64) u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3047 u127 127),(R (R (R Z4602 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4866 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1374,(R (R Z5811 u38 38) u102 102),Z1374,Z1374⟩,⟨(R u49 Z2505 49),(R (R (R Z7509 u24 24) u88 88) u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z5281 u38 38) u79 79) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z6408 u92 92),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2654,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2654,Z2654⟩,Z3773⟩,⟨⟨Z907,(R (R Z5422 u38 38) u102 102),Z907,Z907⟩,⟨Z1860,Z6809,Z1860,Z1860⟩,(R (R Z2865 u24 24) u64 64),(R Z4244 u79 79)⟩,⟨⟨Z1102,Z5584,Z1102,Z1102⟩,⟨Z2208,(R (R Z7108 u24 24) u88 88),Z2208,Z2208⟩,(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4775 u38 38) u72 72) u79 79) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1164,Z5666,Z1164,Z1164⟩,⟨(R u44 Z2259 44),(R (R Z7230 u24 24) u88 88),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z164,(R Z5193 u79 79),Z164,Z164⟩,⟨(R Z1437 u12 12),(R (R Z5982 u24 24) u88 88),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2527 49),(R (R Z7569 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3536⟩,⟨⟨(R Z510 u78 78),Z5324,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1760 u102 102),(R (R Z6478 u24 24) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2678,Z7742,Z2678,Z2678⟩,Z3873⟩,⟨⟨Z969,(R (R Z5478 u38 38) u102 102),Z969,Z969⟩,⟨(R u103 Z2016 103),Z6850,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2934 113),Z4393⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R Z5699 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2322 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨Z247,(R Z5219 u79 79),Z247,Z247⟩,⟨(R u93 Z1495 93),(R Z6126 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2578 49),(R Z7611 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5350,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u103 Z1809 103),Z6534,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2757 u38 38),(R Z7815 u122 122),(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R Z3994 u72 72)⟩,⟨⟨Z998,Z5522,Z998,Z998⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R (R Z6971 u24 24) u88 88) u92 92),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R u63 Z3016 63),Z4504⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4839 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R (R Z5796 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u45 Z2383 45),Z7491,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3413⟩,⟨⟨Z308,(R Z5254 u79 79),Z308,Z308⟩,⟨(R u93 Z1533 93),Z6256,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7657 u24 24) u88 88) u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5387 u38 38) u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u44 Z1835 44),(R Z6664 u122 122),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u103 Z2816 103),(R Z4207 u79 79)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5556 u38 38) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2180,Z7054,Z2180,Z2180⟩,Z3052,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1400,Z5840,Z1400,Z1400⟩,⟨(R u113 Z2509 113),(R Z7513 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R u65 Z440 65),(R (R Z5293 u79 79) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2662,Z2662⟩,Z3799⟩,⟨⟨Z922,Z5429,Z922,Z922⟩,⟨Z1867,(R (R Z6819 u24 24) u88 88),Z1867,Z1867⟩,Z2869,Z4276⟩,⟨⟨(R Z1117 u24 24),Z5610,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2232,(R (R Z7114 u24 24) u88 88),Z2232,Z2232⟩,(R u109 (R u93 Z3141 93) 109),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4782 u72 72) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1173 u24 24),(R (R Z5674 u38 38) u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7307,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u76 Z175 76),(R Z5198 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5996,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2531 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3581⟩,⟨⟨Z530,(R (R Z5331 u38 38) u102 102),Z530,Z530⟩,⟨Z1765,(R (R Z6486 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z7758 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3877⟩,⟨⟨Z980,Z5490,Z980,Z980⟩,⟨(R u103 Z2023 103),(R Z6873 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2959,Z4408⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4811 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),(R (R Z5754 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3341⟩,⟨⟨(R u14 Z264 14),(R Z5228 u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1499 93),(R (R Z6186 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5359,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u44 Z1820 44),Z6548,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2771,(R (R Z7852 u64 64) u122 122),Z2771,Z2771⟩,(R Z4012 u72 72)⟩,⟨⟨Z1005,(R Z5527 u112 112),Z1005,Z1005⟩,⟨(R u109 Z2110 109),(R (R Z6978 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3028,Z4564⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4845 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5800 u38 38) u102 102),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u45 Z2395 45),(R Z7500 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3425⟩,⟨⟨(R u103 Z345 103),(R Z5271 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1565 29),Z6288,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2646,(R (R Z7663 u24 24) u88 88),Z2646,Z2646⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5403 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1845,(R (R Z6719 u24 24) u88 88),Z1845,Z1845⟩,(R u103 Z2832 103),(R (R (R Z4220 u38 38) u79 79) u102 102)⟩,⟨⟨(R u93 Z1070 93),Z5568,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7083 u24 24) u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u44 Z3060 44),Z4651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4885 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,(R Z5845 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2513 113),(R Z7520 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨Z459,(R Z5299 u79 79),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R Z7706 u92 92),Z2666,Z2666⟩,Z3820⟩,⟨⟨Z927,Z5447,Z927,Z927⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6825 u24 24) u88 88),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2877,Z4313⟩,⟨⟨Z1127,(R (R Z5619 u38 38) u102 102),Z1127,Z1127⟩,⟨(R Z2238 u108 108),Z7129,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3179 u61 61) u64 64),(R Z4702 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4723,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1140,Z5634,Z1140,Z1140⟩,⟨(R u44 Z2244 44),(R Z7204 u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3198⟩,⟨⟨Z141,(R Z4892 u72 72),Z141,Z141⟩,⟨(R Z1410 u92 92),Z5860,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2518 113),(R Z7530 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3509⟩,⟨⟨(R u76 Z488 76),(R Z5307 u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1734 u38 38),(R (R Z6460 u24 24) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2671,(R (R (R Z7731 u64 64) u92 92) u122 122),Z2671,Z2671⟩,Z3847⟩,⟨⟨Z934,Z5466,Z934,Z934⟩,⟨(R u103 Z2007 103),(R Z6831 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z2889 u88 88),(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4792 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1195 u88 88),(R Z5688 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2315 109),Z7314,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3318⟩,⟨⟨(R Z190 u72 72),(R Z5205 u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1488 93),Z6046,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2554 113),Z7589,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3594⟩,⟨⟨(R u76 Z541 76),Z5342,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1791 u39 39),(R Z6496 u92 92),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2720 113),(R Z7775 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3882⟩,⟨⟨Z986,(R Z5499 u112 112),Z986,Z986⟩,⟨(R u103 Z2028 103),Z6946,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2970,Z4462⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4819 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,(R (R Z5759 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7364,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3359⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z5238 u38 38) u79 79) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6212,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3668⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5378,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u44 Z1827 44),Z6570,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2782,(R Z4028 u72 72)⟩,⟨⟨Z1019,Z5544,Z1019,Z1019⟩,⟨Z2133,(R (R Z6989 u92 92) u122 122),Z2133,Z2133⟩,Z3041,(R (R Z4593 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4862 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1368,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1368,Z1368⟩,⟨(R u49 Z2494 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3456⟩,⟨⟨Z366,(R (R (R Z5278 u38 38) u79 79) u102 102),Z366,Z366⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z6402 u24 24) u88 88),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2651,(R (R Z7676 u24 24) u88 88),Z2651,Z2651⟩,Z3765⟩,⟨⟨Z883,(R Z5410 u112 112),Z883,Z883⟩,⟨Z1854,(R (R Z6794 u24 24) u88 88),Z1854,Z1854⟩,Z2846,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1091,(R Z5577 u112 112),Z1091,Z1091⟩,⟨(R u44 Z2197 44),(R (R Z7095 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u44 Z3068 44),Z4663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4771 u72 72) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1145 u88 88),(R Z5645 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2253 44),Z7219,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R Z3209 u122 122)⟩,⟨⟨Z160,(R Z4898 u72 72),Z160,Z160⟩,⟨Z1422,Z5968,Z1422,Z1422⟩,⟨(R u49 Z2524 49),(R Z7556 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩,⟨⟨(R u76 Z500 76),Z5317,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1752,(R (R Z6472 u24 24) u88 88),Z1752,Z1752⟩,⟨Z2675,(R Z7738 u122 122),Z2675,Z2675⟩,Z3861⟩,⟨⟨Z960,(R (R Z5475 u38 38) u102 102),Z960,Z960⟩,⟨(R u103 Z2012 103),Z6842,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2893,Z4363⟩⟩,⟨⟨⟨Z35,(R Z4799 u72 72),Z35,Z35⟩,⟨(R Z1199 u88 88),Z5694,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2319 109),Z7323,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3323⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5213 u38 38) u79 79) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1492 93),(R Z6092 u122 122),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2575,Z7606,Z2575,Z2575⟩,Z3620⟩,⟨⟨(R u76 Z548 76),(R Z5347 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1799,(R Z6512 u92 92),Z1799,Z1799⟩,⟨Z2743,(R Z7807 u64 64),Z2743,Z2743⟩,Z3886⟩,⟨⟨Z992,(R (R Z5512 u38 38) u102 102),Z992,Z992⟩,⟨Z2048,Z6957,Z2048,Z2048⟩,(R u63 Z3006 63),Z4491⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4829 u38 38) u72 72) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z5776,Z1323,Z1323⟩,⟨(R u109 Z2361 109),(R Z7376 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3393⟩,⟨⟨Z302,(R (R (R Z5249 u38 38) u79 79) u102 102),Z302,Z302⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z6248 u24 24) u88 88),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2613 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3726⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5384 u38 38) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u44 Z1832 44),Z6596,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u63 Z2796 63),(R Z4044 u72 72)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5553 u38 38) u102 102),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u44 Z2152 44),Z7039,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3048 u127 127),(R (R (R Z4603 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4869 u38 38) u72 72) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1376,(R (R Z5812 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2506 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z5282 u38 38) u79 79) u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u96 (R u80 Z1648 80) 96),Z6410,(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨Z2659,(R (R Z7683 u24 24) u88 88),Z2659,Z2659⟩,Z3793⟩,⟨⟨Z908,Z5424,Z908,Z908⟩,⟨Z1863,Z6810,Z1863,Z1863⟩,(R (R Z2866 u24 24) u64 64),(R Z4247 u79 79)⟩,⟨⟨Z1105,Z5592,Z1105,Z1105⟩,⟨Z2209,(R (R Z7109 u24 24) u88 88),Z2209,Z2209⟩,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4777 u72 72) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z5667 u112 112),Z1167,Z1167⟩,⟨(R u44 Z2263 44),Z7249,(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z165 u12 12),(R Z5194 u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5984 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2528 49),(R (R Z7570 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3540⟩,⟨⟨Z512,Z5327,Z512,Z512⟩,⟨(R Z1761 u102 102),(R (R Z6480 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2679,Z7743,Z2679,Z2679⟩,Z3874⟩,⟨⟨Z970,(R (R Z5479 u38 38) u102 102),Z970,Z970⟩,⟨(R u103 Z2019 103),(R Z6855 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2939 113),Z4396⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4806 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),(R Z5700 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2323 109),(R (R Z7335 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨(R u14 Z249 14),(R Z5223 u79 79),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1496 93),Z6136,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2579 49),(R Z7622 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3637⟩,⟨⟨(R u76 Z593 76),Z5353,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1815,Z6536,Z1815,Z1815⟩,⟨Z2762,(R (R Z7816 u64 64) u122 122),Z2762,Z2762⟩,(R Z3998 u72 72)⟩,⟨⟨Z999,(R (R Z5523 u38 38) u102 102),Z999,Z999⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6972 u24 24) u88 88),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u63 Z3017 63),Z4507⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z5797 u38 38) u102 102) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7492,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3417⟩,⟨⟨Z314,(R Z5255 u79 79),Z314,Z314⟩,⟨(R u93 Z1535 93),Z6260,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2617 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5388 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1836 44),(R Z6680 u122 122),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u103 Z2819 103),(R Z4216 u79 79)⟩,⟨⟨Z1042,(R (R Z5557 u38 38) u102 102),Z1042,Z1042⟩,⟨(R (R Z2183 u108 108) u122 122),Z7055,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3054,(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1401,Z5841,Z1401,Z1401⟩,⟨(R u113 Z2510 113),(R Z7516 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R u65 Z441 65),(R Z5294 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2663,(R Z7688 u92 92),Z2663,Z2663⟩,Z3800⟩,⟨⟨Z923,(R (R Z5434 u38 38) u102 102),Z923,Z923⟩,⟨(R Z1868 u108 108),(R (R Z6820 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2871,(R (R Z4280 u38 38) u102 102)⟩,⟨⟨(R Z1118 u24 24),Z5613,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2235,(R (R Z7116 u24 24) u88 88),Z2235,Z2235⟩,(R u109 (R u93 Z3150 93) 109),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4785 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1186,(R (R (R Z5675 u38 38) u102 102) u112 112),Z1186,Z1186⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z7308 u24 24) u88 88),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u76 Z176 76),(R (R (R Z5199 u38 38) u79 79) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3582⟩,⟨⟨Z531,(R Z5335 u112 112),Z531,Z531⟩,⟨(R Z1786 u39 39),(R (R Z6488 u24 24) u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z7767 u64 64) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3878⟩,⟨⟨Z981,Z5491,Z981,Z981⟩,⟨(R u103 Z2024 103),(R (R Z6889 u24 24) u88 88),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2962,Z4412⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4813 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1299 93),(R (R Z5755 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2328 109),(R Z7344 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3351⟩,⟨⟨(R Z270 u38 38),(R (R Z5230 u79 79) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1500,(R (R Z6188 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u49 Z2589 49),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5360,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1821,Z6556,Z1821,Z1821⟩,Z2773,(R (R (R Z4013 u38 38) u72 72) u102 102)⟩,⟨⟨Z1009,Z5528,Z1009,Z1009⟩,⟨(R u109 Z2115 109),(R (R (R Z6979 u24 24) u88 88) u122 122),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3029,Z4568⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4846 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1358 u122 122),(R (R (R Z5802 u38 38) u102 102) u112 112),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3427⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5272 u79 79) u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6354 u24 24) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2647,(R (R (R Z7664 u24 24) u88 88) u122 122),Z2647,Z2647⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5404,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R Z6730 u64 64),Z1847,Z1847⟩,(R Z2835 u127 127),(R Z4227 u79 79)⟩,⟨⟨(R u93 Z1076 93),Z5570,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2187 u122 122),(R Z7084 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3061,Z4652⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4886 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1406,Z5850,Z1406,Z1406⟩,⟨(R u113 Z2514 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩,⟨⟨(R u14 Z465 14),(R Z5300 u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,(R (R Z7709 u92 92) u122 122),Z2667,Z2667⟩,Z3823⟩,⟨⟨Z930,(R Z5449 u112 112),Z930,Z930⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z6826 u24 24) u88 88) u122 122),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2878,Z4314⟩,⟨⟨Z1128,(R (R (R Z5620 u38 38) u102 102) u112 112),Z1128,Z1128⟩,⟨(R Z2239 u108 108),Z7146,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3180 u61 61) u64 64),(R Z4704 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4724,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1142 u88 88),(R Z5638 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2245 44),Z7206,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3205 u122 122)⟩,⟨⟨Z147,(R (R Z4894 u72 72) u112 112),Z147,Z147⟩,⟨(R Z1411 u92 92),(R Z5863 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2521 113),Z7533,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3512⟩,⟨⟨(R u76 Z489 76),(R Z5308 u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1735 u38 38),(R (R Z6462 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2672,(R (R Z7732 u64 64) u92 92),Z2672,Z2672⟩,Z3848⟩,⟨⟨Z936,Z5470,Z936,Z936⟩,⟨(R u103 Z2008 103),(R (R Z6838 u64 64) u92 92),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z2890 u88 88),Z4341⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4795 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1196 u88 88),Z5689,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2316 109),Z7315,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R u1 Z195 1),(R Z5206 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2555 113),(R Z7596 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3595⟩,⟨⟨(R u76 Z542 76),(R (R Z5343 u38 38) u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u103 Z1796 103),(R Z6498 u92 92),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,(R Z7786 u64 64),Z2731,Z2731⟩,Z3883⟩,⟨⟨Z988,(R Z5500 u112 112),Z988,Z988⟩,⟨(R u103 Z2029 103),(R (R Z6947 u24 24) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2972,Z4463⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4823 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1317,Z5768,Z1317,Z1317⟩,⟨(R u45 Z2335 45),Z7366,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3372⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5240 u79 79),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u29 Z1509 29),(R Z6224 u122 122),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2604 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3689⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5379,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1828,Z6578,Z1828,Z1828⟩,(R Z2783 u102 102),(R Z4035 u72 72)⟩,⟨⟨Z1025,Z5545,Z1025,Z1025⟩,⟨Z2136,Z6993,Z2136,Z2136⟩,Z3045,(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4864 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1369,(R (R (R Z5808 u38 38) u102 102) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2495 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3458⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z5279 u38 38) u79 79) u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z6404 u24 24) u88 88),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2652,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2652,Z2652⟩,Z3767⟩,⟨⟨Z894,Z5415,Z894,Z894⟩,⟨Z1856,(R Z6805 u64 64),Z1856,Z1856⟩,Z2852,(R Z4240 u79 79)⟩,⟨⟨Z1095,(R Z5578 u112 112),Z1095,Z1095⟩,⟨(R u44 Z2198 44),Z7099,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3072 44),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4772 u72 72) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),Z5647,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2254 44),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z162 u12 12),(R Z4899 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1428,Z5976,Z1428,Z1428⟩,⟨(R u49 Z2525 49),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3531⟩,⟨⟨(R u76 Z501 76),Z5320,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1754,(R (R Z6474 u24 24) u88 88),Z1754,Z1754⟩,⟨Z2676,Z7739,Z2676,Z2676⟩,Z3866⟩,⟨⟨Z967,(R (R (R Z5476 u38 38) u102 102) u112 112),Z967,Z967⟩,⟨(R u103 Z2013 103),(R Z6847 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u49 Z2895 49),Z4372⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4801 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,Z5695,Z1200,Z1200⟩,⟨(R u109 Z2320 109),Z7324,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3324⟩,⟨⟨(R u65 Z233 65),(R Z5215 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1493 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R Z7609 u122 122),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩,⟨⟨Z554,Z5348,Z554,Z554⟩,⟨Z1800,(R (R Z6524 u92 92) u122 122),Z1800,Z1800⟩,⟨Z2749,(R Z7809 u122 122),Z2749,Z2749⟩,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨Z993,(R Z5516 u112 112),Z993,Z993⟩,⟨Z2049,(R Z6958 u64 64),Z2049,Z2049⟩,Z3009,Z4492⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4834 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z5777,Z1327,Z1327⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R Z7489 u24 24) u88 88),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,Z3395⟩,⟨⟨Z305,(R Z5252 u79 79),Z305,Z305⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z6250 u92 92),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2614 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3729⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z5385 u38 38) u102 102) u112 112),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u44 Z1833 44),(R Z6600 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u63 Z2802 63),(R Z4192 u79 79)⟩,⟨⟨(R Z1039 u92 92),(R (R (R Z5554 u38 38) u102 102) u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2156,(R (R Z7041 u24 24) u88 88),Z2156,Z2156⟩,(R Z3050 u127 127),(R (R (R Z4604 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1380,(R (R Z5814 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u113 Z2507 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5283 u38 38) u79 79) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R (R Z1654 u88 88) u92 92) 96),Z6412,(R u96 (R (R Z1654 u88 88) u92 92) 96),(R u96 (R (R Z1654 u88 88) u92 92) 96)⟩,⟨Z2660,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2660,Z2660⟩,Z3794⟩,⟨⟨Z920,(R Z5426 u112 112),Z920,Z920⟩,⟨(R Z1865 u108 108),(R Z6817 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2867,(R Z4248 u79 79)⟩,⟨⟨Z1114,(R Z5593 u112 112),Z1114,Z1114⟩,⟨Z2229,(R (R Z7110 u24 24) u88 88),Z2229,Z2229⟩,(R (R Z3103 u92 92) u108 108),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4780 u72 72) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1169 u24 24),Z5669,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z7269 u122 122),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z166 u12 12),(R Z5195 u79 79),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1470 29),(R Z5988 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2529 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3566⟩,⟨⟨Z524,Z5328,Z524,Z524⟩,⟨Z1762,(R (R (R Z6482 u24 24) u88 88) u122 122),Z1762,Z1762⟩,⟨Z2680,(R Z7745 u122 122),Z2680,Z2680⟩,Z3875⟩,⟨⟨Z971,Z5488,Z971,Z971⟩,⟨(R u103 Z2021 103),Z6857,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2942 u122 122),Z4400⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4809 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),Z5702,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2324 109),(R (R Z7337 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3335⟩,⟨⟨(R u14 Z258 14),(R Z5225 u79 79),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1497 93),Z6180,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5356,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1818,Z6540,Z1818,Z1818⟩,⟨Z2764,(R (R Z7841 u64 64) u122 122),Z2764,Z2764⟩,(R Z4002 u72 72)⟩,⟨⟨Z1003,Z5525,Z1003,Z1003⟩,⟨(R u103 Z2062 103),(R (R Z6974 u24 24) u88 88),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u63 Z3018 63),(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,(R Z4842 u72 72),Z87,Z87⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5798 u38 38) u102 102),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u45 Z2386 45),Z7495,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3422⟩,⟨⟨(R Z323 u39 39),(R (R (R Z5268 u38 38) u79 79) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1553,Z6272,Z1553,Z1553⟩,⟨Z2628,(R (R Z7661 u24 24) u88 88),Z2628,Z2628⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5397,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R Z6704 u122 122),Z1837,Z1837⟩,(R u103 Z2823 103),(R (R (R Z4218 u38 38) u79 79) u102 102)⟩,⟨⟨(R u29 Z1044 29),Z5566,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2184 u108 108),(R (R Z7056 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u44 Z3055 44),(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1402,(R Z5843 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2511 113),(R Z7517 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩,⟨⟨(R u65 Z446 65),(R Z5295 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6440 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R (R Z7696 u64 64) u92 92),Z2664,Z2664⟩,Z3813⟩,⟨⟨Z924,(R Z5438 u112 112),Z924,Z924⟩,⟨(R Z1869 u108 108),(R (R Z6821 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2872,Z4288⟩,⟨⟨(R Z1119 u24 24),Z5615,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2236 u108 108),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4700 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4787 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,(R (R Z5676 u38 38) u102 102),Z1190,Z1190⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z7309 u92 92),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R u96 Z3308 96)⟩,⟨⟨(R u76 Z181 76),(R Z5201 u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1485 93),Z6016,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),(R Z7580 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3585⟩,⟨⟨(R Z534 u12 12),Z5337,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1787 u39 39),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2713 113),Z7770,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3879⟩,⟨⟨Z983,Z5492,Z983,Z983⟩,⟨(R u103 Z2025 103),(R (R Z6905 u24 24) u88 88),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2964,Z4416⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4814 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,(R (R (R Z5756 u38 38) u102 102) u112 112),Z1304,Z1304⟩,⟨Z2329,Z7354,Z2329,Z2329⟩,Z3352⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5231 u79 79),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),(R Z6190 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2590 49),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3647⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5373 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1822,(R Z6560 u122 122),Z1822,Z1822⟩,Z2775,(R (R (R Z4016 u38 38) u72 72) u102 102)⟩,⟨⟨(R Z1010 u24 24),Z5529,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z6980 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3033,Z4576⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4847 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z5803 u38 38) u102 102),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7502 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3451⟩,⟨⟨Z354,(R Z5273 u79 79),Z354,Z354⟩,⟨(R u29 Z1567 29),(R (R Z6356 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2648,(R (R Z7665 u24 24) u88 88),Z2648,Z2648⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5405,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,(R (R Z6736 u24 24) u88 88),Z1848,Z1848⟩,Z2840,(R Z4231 u79 79)⟩,⟨⟨(R u93 Z1077 93),(R Z5572 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7086,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R u44 Z3062 44),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4887 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1407 u92 92),(R Z5853 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2515 113),Z7522,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3503⟩,⟨⟨(R u14 Z476 14),(R (R Z5303 u79 79) u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6454 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,(R Z7710 u92 92),Z2668,Z2668⟩,Z3829⟩,⟨⟨Z931,Z5450,Z931,Z931⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6827 u24 24) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2880,Z4318⟩,⟨⟨Z1131,(R (R Z5621 u38 38) u102 102),Z1131,Z1131⟩,⟨(R Z2240 u108 108),Z7174,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3181 u61 61) u64 64),Z4712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26534 ok26534)
