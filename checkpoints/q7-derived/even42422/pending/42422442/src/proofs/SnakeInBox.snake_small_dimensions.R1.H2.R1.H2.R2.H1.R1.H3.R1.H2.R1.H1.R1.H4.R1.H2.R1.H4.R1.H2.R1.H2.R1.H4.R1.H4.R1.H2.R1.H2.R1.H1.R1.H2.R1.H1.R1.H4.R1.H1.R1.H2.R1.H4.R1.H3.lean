import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s21650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017065582231619) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 14362001452) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319253) (lf 1153022669206519822) (lf 134704470319253) (lf 134704470319253)) (lf 1711436585662906428)) (node (node (lf 9740205143287027277828) (lf 112155286683664) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3825639449) (lf 9298113888429124780108) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 129755526299716) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 29139004465157) (lf 8265060162915189489688) (lf 29139004465157) (lf 29139004465157)) (node (lf 680003) (lf 16846225512) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 8707908145663846449220) (lf 1876069) (lf 1876069)) (lf 3195235)) (node (node (lf 221195) (lf 900806791724908574) (lf 221195) (lf 221195)) (node (lf 1679437) (lf 108860778528776) (lf 1679437) (lf 1679437)) (lf 909359) (lf 711654507528044572))) (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (node (lf 16308936883) (lf 1135017065582231598) (lf 16308936883) (lf 16308936883)) (node (lf 14430134471) (lf 130851816718356) (lf 14430134471) (lf 14430134471)) (lf 3162371)) (node (node (lf 1155085) (lf 13422362640) (lf 1155085) (lf 1155085)) (node (lf 516139) (lf 1130511267736879112) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 129757942218856) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 7822230220957885309074) (lf 9297870667660967264284) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8412670172896167502018) (lf 1130512369261789222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1153055658313941062) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 10551816850382935736334) (lf 9297978755151535980574) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 112713566560397) (lf 7674728314962298044424) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547) (lf 1134996726765027356))) (node (node (node (lf 11074117765) (lf 10200743952) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025301) (lf 7822320306140008218676) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101239497) (lf 127553416003606) (lf 15101239497) (lf 15101239497)) (lf 3293449)) (node (node (lf 1171471) (lf 702645107706527768) (lf 1171471) (lf 1171471)) (node (lf 9224227824150015983770) (lf 1130537656418992142) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 7674674288259443916838) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511)) (node (node (lf 118208171548823) (lf 7379508363183486566428) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259987013) (lf 1130517868833275972) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1153056760509939822) (lf 16040911015) (lf 16040911015)) (lf 85766403489808)) (node (node (lf 1351717) (lf 8265096195010743402526) (lf 1351717) (lf 1351717)) (node (lf 5436448841) (lf 8707908112678497615880) (lf 5436448841) (lf 5436448841)) (lf 1135041812513980596) (lf 3087368227))) (node (node (node (lf 10134560903) (lf 900806791724777488) (lf 10134560903) (lf 10134560903)) (node (lf 65424633159703) (lf 8265096208204882935862) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 108862791794726) (lf 680011) (lf 680011)) (lf 3391773)) (node (node (lf 1224988445433233416) (lf 819738698689396760) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516151) (lf 1130512368188047382) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 9002947957855609290808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 13745439023113) (lf 116558702215196) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107132035271) (lf 140753058881640) (lf 128107132035271) (lf 128107132035271)) (lf 1941613) (lf 123151745310736)) (node (node (lf 11208532105) (lf 954862082686615596) (lf 11208532105) (lf 11208532105)) (node (lf 5839167571) (lf 17181016076) (lf 5839167571) (lf 5839167571)) (lf 135805122822326) (lf 116553870237742)))) (node (node (node (node (lf 1138821) (lf 954875284275494988) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 1135023662652096556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295802005) (lf 8781587005880947834894) (lf 14295802005) (lf 14295802005)) (lf 141304224719069)) (node (node (lf 13490004101) (lf 138546786975760) (lf 13490004101) (lf 13490004101)) (node (lf 1515703) (lf 123159664394326) (lf 1515703) (lf 1515703)) (node (lf 6241820749) (lf 17181474884) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (node (lf 1728707) (lf 16846274670) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1153055658179723332) (lf 7315693637) (lf 7315693637)) (lf 3375473)) (node (node (lf 1269899) (lf 963857187447619614) (lf 1269899) (lf 1269899)) (node (lf 44535388872717) (lf 130851011411976) (lf 44535388872717) (lf 44535388872717)) (lf 1958122) (lf 89620667023388))) (node (node (node (lf 2483101701) (lf 1008922877850550356) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1135019264605519918) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 9002839851673342902292) (lf 14967038103) (lf 14967038103)) (lf 3227907)) (node (node (lf 42333143965709) (lf 13690830864) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 134156257230956) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1237015) (lf 918820090991181852) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 1130511270958104632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 9076843033735778336848) (lf 7047274567) (lf 7047274567)) (lf 3441021)) (node (node (lf 855771350710796430) (lf 7896107270340352737310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 130306155323533) (lf 9076680864566774104072) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 89620801241118))) (node (node (node (lf 13221798021) (lf 85764859985936) (lf 13221798021) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 9298077846437966217268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159665344712) (lf 7305658333195195957270) (lf 123159665344712) (lf 123159665344712)) (lf 3408145)) (node (node (lf 25840603750411) (lf 7526974227183351070744) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094009373) (lf 1130494775867523092) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818512) (lf 9002947947960004640806) (lf 193520556818512) (lf 193520556818512)) (lf 3457353)) (node (node (lf 118209782145171) (lf 9297969746852769595420) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729259986953) (lf 936857584546742342) (lf 57729259986953) (lf 57729259986953)) (lf 9076870068535266164902) (lf 107212987154448)) (node (node (lf 10773348927598900822020) (lf 98959536537644) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436448785) (lf 8781713103371979554824) (lf 5436448785) (lf 5436448785)) (lf 2023543) (lf 360483))) (node (node (node (lf 13355835527) (lf 1134993975837704208) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418967) (lf 7822338331533634011208) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 107764488110136) (lf 1810635) (lf 1810635)) (lf 3522845)) (node (node (lf 10134659219) (lf 963853888912736280) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 11141341222) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1153052358839484472) (lf 1876163) (lf 1876163)) (lf 3391835)) (node (node (lf 1261038683667218452) (lf 9298113862040845713436) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 14027399365) (lf 140754334679156) (lf 14027399365) (lf 14027399365)) (lf 8389500973) (lf 702645109250031640)) (node (node (lf 1515685) (lf 1008906378532012076) (lf 1515685) (lf 1515685)) (node (lf 8929188018558074372242) (lf 8707908114877520871436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986815033) (lf 123158389325870)))) (node (node (node (node (lf 1138823) (lf 1135019264605519939) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 12214255662) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 9076897040647423164430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9335178535360133824700)) (node (node (lf 1006739467) (lf 954862082686615568) (lf 1006739467) (lf 1006739467)) (node (lf 12416622745) (lf 698136016694919176) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 135253218738246) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 117108525703317) (lf 711654506118758428) (lf 117108525703317) (lf 117108525703317)) (node (lf 55531042086981) (lf 16510050422) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 9002947965552190685254) (lf 6778560549) (lf 6778560549)) (lf 3539315)) (node (node (lf 10478164998020038606868) (lf 7527082316872943042590) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 100344237589254090412032012) (lf 1153011673687425032) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315726417) (lf 918820090991370268))) (node (node (node (lf 4630618117) (lf 702645106632753168) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 16912449582) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 1153049057888632852) (lf 135804116164759) (lf 135804116164759)) (lf 3416479)) (node (node (lf 112710479093899) (lf 14227767312) (lf 112710479093899) (lf 112710479093899)) (node (lf 2056381) (lf 1130538755527983112) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 17181818990) (lf 778327) (lf 778327)) (lf 3547567)) (node (node (lf 47832447000599) (lf 1134992876326191132) (lf 47832447000599) (lf 47832447000599)) (node (lf 127008023044231) (lf 1130533261190987832) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 1153052360450097232) (lf 7986798631) (lf 7986798631)) (lf 3359103)) (node (node (lf 303139) (lf 7822338308443889827870) (lf 303139) (lf 303139)) (node (lf 8707854109071898132676) (lf 8707754990291166740488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564533) (lf 918821190502998046))) (node (node (node (lf 2617319431) (lf 900805692213133328) (lf 2617319431) (lf 2617319431)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159665246360) (lf 8560226081394077073430) (lf 123159665246360) (lf 123159665246360)) (lf 3522833)) (node (node (lf 9597698182) (lf 7379409281792660979736) (lf 9597698182) (lf 9597698182)) (node (lf 1548445) (lf 1130537656821645332) (lf 1548445) (lf 1548445)) (node (lf 141302345490641) (lf 1153049059096592422) (lf 141302345490641) (lf 141302345490641)) (lf 3457357)) (node (node (lf 118209782145159) (lf 8264961085922410414108) (lf 118209782145159) (lf 118209782145159)) (node (lf 57729796874249) (lf 1044949473161969744) (lf 57729796874249) (lf 57729796874249)) (lf 15638257865) (lf 107214463729680)) (node (node (lf 10846928735012479320070) (lf 376876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6510223377) (lf 1153056753664835592) (lf 6510223377) (lf 6510223377)) (lf 974903) (lf 138551552344108))) (node (node (node (lf 1122313) (lf 109955994976272) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 138551887888456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 129754720993336) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 2105535) (lf 13154607172) (lf 2105535) (lf 2105535)) (node (lf 1892547) (lf 8560181070686570725444) (lf 1892547) (lf 1892547)) (lf 3375457)) (node (node (lf 10268893321) (lf 900806791724892190) (lf 10268893321) (lf 10268893321)) (node (lf 128106595131529) (lf 78074452492296) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590605) (lf 918841536568459288)) (node (node (lf 1908921) (lf 963880277192015916) (lf 1908921) (lf 1908921)) (node (lf 12544200348022960848916) (lf 101164599672846) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 206716105719864) (lf 13087719478)))) (node (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1135007169977434158) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 107762072190996) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 210014103650366)) (node (node (lf 13624254603) (lf 954863182198259728) (lf 13624254603) (lf 13624254603)) (node (lf 499763) (lf 16845438984) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 130855843250256) (lf 16980386013) (lf 16980386013)) (lf 3457327)) (node (node (lf 117108525670533) (lf 7526983236581629083676) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115941660810297348) (lf 1130504672546062372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9003056051943247773766) (lf 15638241445) (lf 15638241445)) (lf 3424633)) (node (node (lf 990895282651873428) (lf 7527091324072197799966) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 100344827939109294114897932) (lf 1153012773199069192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 202317388120144) (lf 954848888547205148))) (node (node (node (lf 9463472261) (lf 810731499300257808) (lf 9463472261) (lf 9463472261)) (node (lf 101716973740181) (lf 1135030259721961518) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150809) (lf 91269531746326) (lf 14430150809) (lf 14430150809)) (lf 3547567)) (node (node (lf 112159649513604) (lf 1008922871206674448) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056383) (lf 936833944040112140) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1153029267752779812) (lf 15101321375) (lf 15101321375)) (lf 3293509)) (node (node (lf 87421443301523) (lf 954848888547033116) (lf 87421443301523) (lf 87421443301523)) (node (lf 8486466154191170060422) (lf 140754334187576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1153052362060709992) (lf 15638257863) (lf 15638257863)) (lf 3473791)) (node (node (lf 1351843) (lf 116558836432926) (lf 1351843) (lf 1351843)) (node (lf 8707854107422429315212) (lf 8781587002582412951560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664461525) (lf 963857187447791646))) (node (node (node (lf 2617434119) (lf 86864371630096) (lf 2617434119) (lf 2617434119)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 761883) (lf 1153052356557783062) (lf 761883) (lf 761883)) (lf 3277079)) (node (node (lf 9346855575561) (lf 83565971079192) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091037) (lf 16845553686) (lf 16980091037) (lf 16980091037)) (node (lf 17248821457) (lf 7674737348549831868472) (lf 17248821457) (lf 17248821457)) (lf 3473749)) (node (node (lf 7896026202252887867526) (lf 112160655638556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 114912455614661) (lf 140751448268880) (lf 114912455614661) (lf 114912455614661)) (lf 16040960235) (lf 548880)) (node (node (lf 12282290311) (lf 138546786975788) (lf 12282290311) (lf 12282290311)) (node (lf 15034097868) (lf 114358605185036) (lf 15034097868) (lf 15034097868)) (lf 135805928259798) (lf 376867))) (node (node (node (lf 9739988966106397196292) (lf 123151745122320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515577) (lf 116561923440716) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 17181376568) (lf 2056395) (lf 2056395)) (lf 3195173)) (node (node (lf 46732801122323) (lf 7822320290746845429784) (lf 46732801122323) (lf 46732801122323)) (node (lf 140750240579768) (lf 16845946950) (lf 140750240579768) (lf 140750240579768)) (node (lf 1925283) (lf 8707800059272789360708) (lf 1925283) (lf 1925283)) (lf 3490145)) (node (node (lf 12416393353) (lf 963857187447603230) (lf 12416393353) (lf 12416393353)) (node (lf 15772262603) (lf 7305586267904576503816) (lf 15772262603) (lf 15772262603)) (lf 138554371817676) (lf 963853888912908312)) (node (node (lf 1400875) (lf 963882476215304236) (lf 1400875) (lf 1400875)) (node (lf 14295916741) (lf 130851414065166) (lf 14295916741) (lf 14295916741)) (lf 2056427) (lf 13422362691))))) (node (node (node (node (node (lf 155653) (lf 13690830915) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 15033172012) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482325) (lf 1153029266276384782) (lf 16443482325) (lf 16443482325)) (lf 1711436585126035516)) (node (node (lf 10268778631) (lf 376848) (lf 10268778631) (lf 10268778631)) (node (lf 1405154423445291032) (lf 9298167931624653324364) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321741) (lf 130855037943876) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 46732801187861) (lf 9298077831044803428376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1614019) (lf 15838961772) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9076843027138708570180) (lf 7315726437) (lf 7315726437)) (lf 3309923)) (node (node (lf 1286299) (lf 918821190502826014) (lf 1286299) (lf 1286299)) (node (lf 59928551710789) (lf 114358336749576) (lf 59928551710789) (lf 59928551710789)) (lf 16040935654) (lf 878288799225069596))) (node (node (node (lf 7158066364012550996100) (lf 16913031292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 13690830894) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 134150351650836) (lf 14430134423) (lf 14430134423)) (lf 3187075)) (node (node (lf 24740957888523) (lf 954873077803057168) (lf 24740957888523) (lf 24740957888523)) (node (lf 516123) (lf 1130512367248523272) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 134155988795496) (lf 16980353229) (lf 16980353229)) (lf 3424567)) (node (node (lf 7822230218758660702340) (lf 85764994334748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7822338331541218279556) (lf 1130531060959739942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1153056757825585222) (lf 16443547813) (lf 16443547813)) (lf 3375485)) (node (node (lf 10551960982613777399830) (lf 7527172388865490616350) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 121510062301381) (lf 8560172030501967134728) (lf 121510062301381) (lf 121510062301381)) (lf 16443662515) (lf 1134992876326379548))) (node (node (node (lf 13221601413) (lf 954846689523597328) (lf 13221601413) (lf 13221601413)) (node (lf 103915996881045) (lf 7896107282434980642868) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101239449) (lf 130851950936086) (lf 15101239449) (lf 15101239449)) (lf 3326217)) (node (node (lf 17043571204107) (lf 702645107840745496) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094074925) (lf 10403086356) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 7674728331454972461094) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342663)) (node (node (lf 118207768879239) (lf 7527082315773431414812) (lf 118207768879239) (lf 118207768879239)) (node (lf 40136939708425) (lf 1130531062973005892) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1153056760912593012) (lf 16577781959) (lf 16577781959)) (lf 107212852920336)) (node (node (lf 29140078338053) (lf 9298113863140357341214) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388905489) (lf 9003056017858387312648) (lf 44535388905489) (lf 44535388905489)) (lf 1135041812513849524) (lf 13086605356))) (node (node (node (lf 13355786375) (lf 918821190502694928) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 9298113876334496874550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 114360350015526) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3440925)) (node (node (lf 1225023080250851340) (lf 918817891967942680) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228243487) (lf 1130531059885998102) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 9076734934150581715000) (lf 1892581) (lf 1892581)) (lf 3473751)) (node (node (lf 31337759301653) (lf 117658213859356) (lf 31337759301653) (lf 31337759301653)) (node (lf 114912455614601) (lf 1130534364192292972) (lf 114912455614601) (lf 114912455614601)) (lf 59930564993069) (lf 123158389325840)) (node (node (lf 1515687) (lf 1135006070465789996) (lf 1515687) (lf 1515687)) (node (lf 7718215763) (lf 8707691942095406694412) (lf 7718215763) (lf 7718215763)) (lf 1112522164304265398) (lf 123151745138723)))) (node (node (node (node (lf 1204357) (lf 1008918477656555596) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059404) (lf 1008923970718318636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443416725) (lf 8707908115977032499214) (lf 16443416725) (lf 16443416725)) (lf 9445872513900345131228)) (node (node (lf 13490135177) (lf 900818886352863248) (lf 13490135177) (lf 13490135177)) (node (lf 12416639129) (lf 138552827412566) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 114362497499206) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 117108525670547) (lf 138548666662936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 16375832692) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1153056757691367492) (lf 7315693605) (lf 7315693605)) (lf 3408241)) (node (node (lf 1286173) (lf 1008893184392413214) (lf 1286173) (lf 1286173)) (node (lf 59928820162573) (lf 134149546344456) (lf 59928820162573) (lf 59928820162573)) (lf 1958118) (lf 107212853067804))) (node (node (node (lf 4630585349) (lf 1135023662652096579) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 14227767342) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650887) (lf 1153035863748902932) (lf 16577650887) (lf 16577650887)) (lf 3260675)) (node (node (lf 42334217707533) (lf 954875276826345488) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548467) (lf 1130533257969762312) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 135255768875116) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 17044108140563) (lf 10469343260) (lf 17044108140563) (lf 17044108140563)) (node (lf 12027736542807803314182) (lf 1130512370469748792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 1153049061915164752) (lf 7047274535) (lf 7047274535)) (lf 3473789)) (node (node (lf 999903581552459926) (lf 8265042151815214858270) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130306960629957) (lf 1153029265873731592) (lf 130306960629957) (lf 130306960629957)) (lf 7852679221) (lf 810734798842003486))) (node (node (node (lf 1105927) (lf 85764994203664) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 123157382692916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008923978503880856) (lf 7674674279463350894614) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3440913)) (node (node (lf 9961448974183116652550) (lf 85772107743256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8389107757) (lf 1130504671472320532) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 9076734924254977064998) (lf 193520556802128) (lf 193520556802128)) (lf 3375437)) (node (node (lf 100615985488007) (lf 7527091322972686172188) (lf 100615985488007) (lf 100615985488007)) (node (lf 57729796874309) (lf 1130517868967493702) (lf 57729796874309) (lf 57729796874309)) (lf 1908841) (lf 4496654352)) (node (node (lf 12148056197) (lf 100059182383148) (lf 12148056197) (lf 12148056197)) (node (lf 6510223433) (lf 1153051256106614792) (lf 6510223433) (lf 6510223433)) (lf 974963) (lf 1597484))) (node (node (node (lf 11208417415) (lf 3087368208) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322663) (lf 9298077857433082495048) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 108863999754296) (lf 2056413) (lf 2056413)) (lf 3359007)) (node (node (lf 12013707411) (lf 1008889885857529880) (lf 12013707411) (lf 12013707411)) (node (lf 1564831) (lf 16845684774) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 1153055657374416952) (lf 1876131) (lf 1876131)) (lf 3440987)) (node (node (lf 1261038683667202056) (lf 8265105201110486532124) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 128107132035269) (lf 140754334695542) (lf 128107132035269) (lf 128107132035269)) (lf 7315497005) (lf 711652308504789016)) (node (node (lf 1351817) (lf 918844280247222316) (lf 1351817) (lf 1351817)) (node (lf 1744981) (lf 1153049057351761932) (lf 1744981) (lf 1744981)) (lf 7852597305) (lf 963869282075697204)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (node (lf 11142112669538808283150) (lf 954863182198259758) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 1153055654555844622) (lf 1761367) (lf 1761367)) (lf 210014640652382)) (node (node (lf 80396297311661228071944203) (lf 1008905279020367888) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12416622745) (lf 1130484879457419272) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 17181491270) (lf 8389369885) (lf 8389369885)) (lf 3506477)) (node (node (lf 99516071190661) (lf 6641539521041959993372) (lf 99516071190661) (lf 99516071190661)) (node (lf 46734412128261) (lf 16846340214) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 9076734941847163109446) (lf 15906709733) (lf 15906709733)) (lf 3252619)) (node (node (lf 10478164998020038606860) (lf 98966650126366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 100344827885064449117683724) (lf 7305658325498614562824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 202317522370664) (lf 918841536836894748))) (node (node (node (lf 2483200005) (lf 711652306021711888) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 1008922871206674478) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 9003083046053221351444) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 112710479093893) (lf 14362001424) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564851) (lf 140747891343368) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 135256305746036) (lf 6376054815) (lf 6376054815)) (lf 3178821)) (node (node (lf 47832447049751) (lf 819740897712652316) (lf 47832447049751) (lf 47832447049751)) (node (lf 1035945575462789314) (lf 1130534360702631992) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 1153055658985029712) (lf 6912794663) (lf 6912794663)) (lf 3383707)) (node (node (lf 319523) (lf 7896125284738862252062) (lf 319523) (lf 319523)) (node (lf 8117504253868195217548) (lf 9002902895471056437256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461) (lf 10603749406))) (node (node (node (lf 4764803079) (lf 10469212176) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424645268) (lf 7896107283534492270646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 1153035863883120662) (lf 778333) (lf 778333)) (lf 3277077)) (node (node (lf 10604372106) (lf 7526983234382605828120) (lf 10604372106) (lf 10604372106)) (node (lf 2072765) (lf 1130538756333289492) (lf 2072765) (lf 2072765)) (node (lf 15101305041) (lf 1153052357631524902) (lf 15101305041) (lf 15101305041)) (lf 3375445)) (node (node (lf 6715326495144419672198) (lf 7527172387765978988572) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12101532530700077023300) (lf 1130531063778312272) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15638241481) (lf 109955995164688)) (node (node (lf 10847144907794593103878) (lf 116553870065708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085556937) (lf 78074720927756) (lf 123709085556937) (lf 123709085556937)) (lf 7986667575) (lf 100059182383139))) (node (node (node (lf 13745036271623) (lf 112155286667280) (lf 13745036271623) (lf 13745036271623)) (node (lf 9076653869361651925142) (lf 7896161336625625464904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 130854232637496) (lf 1728715) (lf 1728715)) (lf 3490079)) (node (node (lf 1220629) (lf 7822239225953552613400) (lf 1220629) (lf 1220629)) (node (lf 1548473) (lf 16845930564) (lf 1548473) (lf 1548473)) (node (lf 1892515) (lf 8707755023276515573828) (lf 1892515) (lf 1892515)) (lf 3408225)) (node (node (lf 12416393367) (lf 918821190502809630) (lf 12416393367) (lf 12416393367)) (node (lf 15638077641) (lf 8707502788712033533960) (lf 15638077641) (lf 15638077641)) (lf 1135037413930598604) (lf 10201096216)) (node (node (lf 1908873) (lf 1008916274136809516) (lf 1908873) (lf 1908873)) (node (lf 12544308438262509879316) (lf 108861181181966) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 206715971502136) (lf 954863182198366262)))) (node (node (node (node (lf 1335435) (lf 15033172035) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 918844280247222318) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 114359142055956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1720439936224313406)) (node (node (lf 11476787339) (lf 1008906378532012048) (lf 11476787339) (lf 11476787339)) (node (lf 499755) (lf 1130494775062216712) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 134154378182736) (lf 15101304989) (lf 15101304989)) (lf 3506479)) (node (node (lf 117110136348821) (lf 86871887822876) (lf 117110136348821) (lf 117110136348821)) (node (lf 97926681115943859833552900) (lf 1130537657895387172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1153049061244076102) (lf 16443613413) (lf 16443613413)) (lf 3449251)) (node (node (lf 990895282651873420) (lf 100066161770526) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 114912724082885) (lf 7674674271766769500168) (lf 114912724082885) (lf 114912724082885)) (lf 7986913395) (lf 954870333855924252))) (node (node (node (lf 10000343173) (lf 819738698689216528) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 9297978767246163886132) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255881) (lf 101165136543766) (lf 15101255881) (lf 15101255881)) (lf 3383707)) (node (node (lf 112160656171146) (lf 1135023662652096528) (lf 112160656171146) (lf 112160656171146)) (node (lf 1466539) (lf 10403037198) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1153030367264423972) (lf 14967038111) (lf 14967038111)) (lf 3342661)) (node (node (lf 118207768879251) (lf 963856087935991836) (lf 118207768879251) (lf 118207768879251)) (node (lf 1035945575395639430) (lf 891820488761327684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1153055660595642472) (lf 15638257831) (lf 15638257831)) (lf 3506559)) (node (node (lf 1368227) (lf 117658348077086) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898083468) (lf 9002947931467330224136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664461493) (lf 1008895937332641822))) (node (node (node (lf 4764917767) (lf 86864505847824) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 114360215797796) (lf 778323) (lf 778323)) (lf 3375385)) (node (node (lf 44531361898509) (lf 900803493190008856) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564735) (lf 1130494776001740822) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1153030368606601272) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539285)) (node (node (lf 7896026205551489900678) (lf 7822338307344378200092) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13490512069) (lf 1130533264412213352) (lf 13490512069) (lf 13490512069)) (lf 15906726059) (lf 1597456)) (node (node (lf 15503646887) (lf 900818886352863276) (lf 15503646887) (lf 15503646887)) (node (lf 15034097864) (lf 127552744914956) (lf 15034097864) (lf 15034097864)) (lf 135805928259766) (lf 1335342))) (node (node (node (lf 9740205138888510980100) (lf 138546786959376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772813337) (lf 117661435084876) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 108864805060676) (lf 1663131) (lf 1663131)) (lf 3260709)) (node (node (lf 29139004497941) (lf 7896107267041817853976) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 13959913552) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 9002947964452679057476) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 828746454143238280) (lf 1008893184392396830) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13758980235) (lf 7674521149379438624776) (lf 13758980235) (lf 13758980235)) (lf 138554371768524) (lf 1008913529116033048)) (node (node (lf 3154485291) (lf 1008918473160097836) (lf 3154485291) (lf 3154485291)) (node (lf 16443416787) (lf 135249460641806) (lf 16443416787) (lf 16443416787)) (lf 2072701) (lf 13423370312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13691805772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 16912449580) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14832803989) (lf 1153030365788028942) (lf 14832803989) (lf 14832803989)) (lf 14020088509751603462204)) (node (node (lf 110511187370119) (lf 116553870065680) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416639157) (lf 123159530176596) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 134153572876356) (lf 8389402717) (lf 8389402717)) (lf 3227943)) (node (node (lf 83418980840614172431630340) (lf 116558433779736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630403) (lf 16846258284) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1153049061109858372) (lf 7047258181) (lf 7047258181)) (lf 3342691)) (node (node (lf 1302683) (lf 10603577374) (lf 1302683) (lf 1302683)) (node (lf 42336231399437) (lf 127552476479496) (lf 42336231399437) (lf 42336231399437)) (lf 16040935654) (lf 89620667007004))) (node (node (node (lf 872488965) (lf 963886874261880899) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 963882476215304238) (lf 16308953267) (lf 16308953267)) (node (lf 14967038151) (lf 135249863294996) (lf 14967038151) (lf 14967038151)) (lf 3195139)) (node (node (lf 24740152582149) (lf 1008916274136809488) (lf 24740152582149) (lf 24740152582149)) (node (lf 417835) (lf 936833943771676680) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 135255500439656) (lf 14832738461) (lf 14832738461)) (lf 3522871)) (node (node (lf 7822230220957683957892) (lf 810733698323677212) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8412634141899923931268) (lf 1130537658029604902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8707908152260916215888) (lf 15369543845) (lf 15369543845)) (lf 3391869)) (node (node (lf 10551960982613777399822) (lf 109961766567966) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306155323589) (lf 8707745983091911983112) (lf 130306155323589) (lf 130306155323589)) (lf 16577880275) (lf 1135014318951071772))) (node (node (node (lf 11074183301) (lf 1134990677302771728) (lf 11074183301) (lf 11074183301)) (node (lf 134702859460757) (lf 9298059832039456702516) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295834777) (lf 135249997512726) (lf 14295834777) (lf 14295834777)) (lf 3358987)) (node (node (lf 17043571204103) (lf 6715317487938654404632) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094074909) (lf 16845537300) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818524) (lf 7674737338654227218470) (lf 193520556818524) (lf 193520556818524)) (lf 3408201)) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729796874311) (lf 1130533261996294212) (lf 57729796874311) (lf 57729796874311)) (lf 16577781927) (lf 89620801110032)) (node (node (lf 55528894341157) (lf 8265105202209998159902) (lf 55528894341157) (lf 55528894341157)) (node (lf 6510223437) (lf 9076842994153359736840) (lf 6510223437) (lf 6510223437)) (lf 1103514964915290292) (lf 98966985670700))) (node (node (node (lf 10134610055) (lf 10603446288) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957911) (lf 8265105215404137693238) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 135251071254566) (lf 1827037) (lf 1827037)) (lf 3473693)) (node (node (lf 1225023080250834952) (lf 10200924184) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516143) (lf 1130537656955863062) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1153049060304551992) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 31337759301641) (lf 123155772080156) (lf 31337759301641) (lf 31337759301641)) (node (lf 15638012103) (lf 1130537662861443182) (lf 15638012103) (lf 15638012103)) (lf 7315693613) (lf 138546787147792)) (node (node (lf 1368201) (lf 918834384642424876) (lf 1368201) (lf 1368201)) (node (lf 5704933395) (lf 8707800028486463782924) (lf 5704933395) (lf 5704933395)) (lf 7986913385) (lf 123156241842222)))) (node (node (node (node (lf 1335429) (lf 1008918473160097859) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856010252) (lf 1135030259721961516) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121510330671253) (lf 1153049057485979662) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345000124)) (node (node (lf 900803497552822404) (lf 918833285130780688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416639129) (lf 138553498501216) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 127556637229126) (lf 6241820701) (lf 6241820701)) (lf 3375405)) (node (node (lf 86321931657349) (lf 9298167903037351002136) (lf 86321931657349) (lf 86321931657349)) (node (lf 46734412161093) (lf 16846323828) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 8707800060372300988486) (lf 7852564549) (lf 7852564549)) (lf 3457393)) (node (node (lf 10478020865789331144716) (lf 1134993975837835294) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 59928551661581) (lf 135249057988616) (lf 59928551661581) (lf 59928551661581)) (lf 7449976937) (lf 900805692213452828))) (node (node (node (lf 1409392645) (lf 1135024762163740739) (lf 1409392645) (lf 1409392645)) (node (lf 33538930286629) (lf 14362001454) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430036119) (lf 8707908119275567382548) (lf 14430036119) (lf 14430036119)) (lf 3293443)) (node (node (lf 24740957888517) (lf 1008918473160097808) (lf 24740957888517) (lf 24740957888517)) (node (lf 1548459) (lf 1130534357481406472) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 17181802604) (lf 794719) (lf 794719)) (lf 3522875)) (node (node (lf 30238650343447) (lf 963856087935975452) (lf 30238650343447) (lf 30238650343447)) (node (lf 98531217821732469624815622) (lf 1130517868027969592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 9003074071839315427408) (lf 7986864231) (lf 7986864231)) (lf 3506557)) (node (node (lf 999903581552459918) (lf 9298059819944828796958) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 121509793800333) (lf 7674737322161552801800) (lf 121509793800333) (lf 121509793800333)) (lf 8389566549) (lf 819741998096760862))) (node (node (node (lf 1006706695) (lf 810733698323546128) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159665344664) (lf 7674728322658879438870) (lf 123159665344664) (lf 123159665344664)) (lf 3457297)) (node (node (lf 86871016292486) (lf 7822122132363240767512) (lf 86871016292486) (lf 86871016292486)) (node (lf 8389107741) (lf 1130512368053829652) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 1153035864956862502) (lf 15101321425) (lf 15101321425)) (lf 3391821)) (node (node (lf 118208171532423) (lf 100066027552796) (lf 118208171532423) (lf 118208171532423)) (node (lf 44535120437257) (lf 1130531063107223622) (lf 44535120437257) (lf 44535120437257)) (lf 860263) (lf 13086588944)) (node (node (lf 1026919682161262724) (lf 109955994992684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750363153) (lf 1153052355618258952) (lf 53331750363153) (lf 53331750363153)) (lf 974951) (lf 117653516083244))) (node (node (node (lf 13355901063) (lf 98959536521232) (lf 13355901063) (lf 13355901063)) (node (lf 135801968320663) (lf 117661166649416) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 114361557975096) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 14161191059) (lf 1134990677302951960) (lf 14161191059) (lf 14161191059)) (node (lf 12819292319) (lf 16845832248) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1153056756886061112) (lf 1925351) (lf 1925351)) (lf 3473755)) (node (node (lf 84122774184073) (lf 9298167905236374257692) (lf 84122774184073) (lf 84122774184073)) (node (lf 15638012101) (lf 76974940848136) (lf 15638012101) (lf 15638012101)) (lf 68726792233005) (lf 900803493190197272)) (node (node (lf 1908901) (lf 13422362668) (lf 1908901) (lf 1908901)) (node (lf 64327135043605) (lf 82472901722126) (lf 64327135043605) (lf 64327135043605)) (lf 206716105818216) (lf 1008905279020490804)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852390) (lf 963870381587218478) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426780905495) (lf 1153056754067488782) (lf 65426780905495) (lf 65426780905495)) (lf 210014640652350)) (node (node (lf 9597722763) (lf 1135006070465789968) (lf 9597722763) (lf 9597722763)) (node (lf 1515673) (lf 1130485978969063432) (lf 1515673) (lf 1515673)) (node (lf 15101305045) (lf 127557308317776) (lf 15101305045) (lf 15101305045)) (lf 3359023)) (node (node (lf 117110136316053) (lf 6715326497336932417564) (lf 117110136316053) (lf 117110136316053)) (node (lf 97926090784102505085681668) (lf 2097307) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 1153035867104346182) (lf 16443580645) (lf 16443580645)) (lf 3375481)) (node (node (lf 846763051944411276) (lf 7822230222052832739358) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 100344827939109294114947084) (lf 7674593206973476683784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 202317522370640) (lf 10469531676))) (node (node (node (lf 4630683653) (lf 83565836697616) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 1135023662652096558) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255893) (lf 1153052356423565332) (lf 15101255893) (lf 15101255893)) (lf 3482023)) (node (node (lf 85771370446980) (lf 15033171984) (lf 85771370446980) (lf 85771370446980)) (node (lf 1564843) (lf 698136016963354636) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 17181868148) (lf 778271) (lf 778271)) (lf 3195205)) (node (node (lf 84022336846697872777953286) (lf 900805692213280796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 963880284776317062) (lf 1130537659237564472) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 1153056758496673872) (lf 16040927463) (lf 16040927463)) (lf 3408255)) (node (node (lf 352291) (lf 8265060166213724373022) (lf 352291) (lf 352291)) (node (lf 8707800064226900869260) (lf 1153030365385375752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329169461) (lf 13087522846))) (node (node (node (lf 1543626759) (lf 954848888546885648) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 7896125297933001785398) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 8707908120375079010326) (lf 761939) (lf 761939)) (lf 3162391)) (node (node (lf 10604372102) (lf 86871619387416) (lf 10604372102) (lf 10604372102)) (node (lf 12685058205) (lf 140747891441684) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 7674728341350577111096) (lf 17248821469) (lf 17248821469)) (lf 3391829)) (node (node (lf 7895918115861830975622) (lf 109961632350236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12101424440460528091144) (lf 1130537660848177232) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 128108541542600) (lf 112155286855696)) (node (node (lf 10847144912192639614982) (lf 117653515911212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123159329734856) (lf 8707538819708075819020) (lf 123159329734856) (lf 123159329734856)) (lf 7986667575) (lf 100066497314862))) (node (node (node (lf 40133315338245) (lf 360464) (lf 40133315338245) (lf 40133315338245)) (node (lf 9076626847213796245654) (lf 9298113886230101524552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 134152767569976) (lf 2056403) (lf 2056403)) (lf 3522847)) (node (node (lf 29139004465171) (lf 7896026202248525037592) (lf 29139004465171) (lf 29139004465171)) (node (lf 2105533) (lf 13288128539) (lf 2105533) (lf 2105533)) (node (lf 1990891) (lf 9002902928456405270596) (lf 1990891) (lf 1990891)) (lf 3440993)) (node (node (lf 10268876937) (lf 10603560990) (lf 10268876937) (lf 10268876937)) (node (lf 14027399305) (lf 1152999579059339272) (lf 14027399305) (lf 14027399305)) (lf 138554371817700) (lf 13087473688)) (node (node (lf 15637880969) (lf 1135017065582231596) (lf 15637880969) (lf 15637880969)) (node (lf 12544308434414017740820) (lf 114358739402766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2072827) (lf 963877534855512118)))) (node (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 13422362670) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248573974) (lf 127553281785876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249050849)) (node (node (lf 13624270987) (lf 1135007169977434128) (lf 13624270987) (lf 13624270987)) (node (lf 499739) (lf 1130504670667014152) (lf 499739) (lf 499739)) (node (lf 14832804045) (lf 135253889826896) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 6641530511650192507012) (lf 7822131141761518780444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 117111747322053) (lf 1130504672680280102) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1153052359779008582) (lf 15906676933) (lf 15906676933)) (lf 3539321)) (node (node (lf 8117414155484147122316) (lf 7896026205547059920926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912724082829) (lf 1153022668803866632) (lf 114912724082829) (lf 114912724082829)) (lf 13651122103080490516530) (lf 963856087936163868))) (node (node (node (lf 13221568645) (lf 900803493189845008) (lf 13221568645) (lf 13221568645)) (node (lf 134702322573461) (lf 7527172400960118521908) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255833) (lf 108861718052886) (lf 15101255833) (lf 15101255833)) (lf 3178761)) (node (node (lf 918820095354028164) (lf 1135030259721961488) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2056371) (lf 16845488142) (lf 2056371) (lf 2056371)) (node (lf 123160269340830) (lf 8707908128071660404772) (lf 123160269340830) (lf 123160269340830)) (lf 3162439)) (node (node (lf 87421443301511) (lf 1008892084880785436) (lf 87421443301511) (lf 87421443301511)) (node (lf 1646665) (lf 1130512371275055172) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1153056760107286632) (lf 16577847527) (lf 16577847527)) (lf 3539327)) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 9076734907762302648328) (lf 1712209) (lf 1712209)) (lf 139104664330421) (lf 1008913529518686238))) (node (node (node (lf 4765048839) (lf 810734797835190288) (lf 4765048839) (lf 4765048839)) (node (lf 30239992635415) (lf 123157516910646) (lf 30239992635415) (lf 30239992635415)) (node (lf 778315) (lf 135250937036836) (lf 778315) (lf 778315)) (lf 3424537)) (node (node (lf 44531361898505) (lf 918817891967926296) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309039) (lf 1130504671606538262) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 8707800052675719594040) (lf 843877) (lf 843877)) (lf 3359063)) (node (node (lf 7896026205551422750854) (lf 7896125283639350624284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 128106595147973) (lf 1130537662458789992) (lf 128106595147973) (lf 128106595147973)) (lf 15772246187) (lf 116553870237712)) (node (node (lf 1035927981061849222) (lf 918833285130780716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123159329734856) (lf 129751768203276) (lf 123159329734856) (lf 123159329734856)) (lf 135805928128694) (lf 548910))) (node (node (node (lf 9740205143286557491204) (lf 100059182383120) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3825655861) (lf 123158993305676) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 114362363281476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309861)) (node (node (lf 46731190542357) (lf 9298059816646293913624) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 16846028880) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 9076734940747651481668) (lf 1990819) (lf 1990819)) (lf 3539297)) (node (node (lf 237595) (lf 1134993975837818910) (lf 237595) (lf 237595)) (node (lf 15772246155) (lf 1153003977105915912) (lf 15772246155) (lf 15772246155)) (lf 909419) (lf 1134990677303123992)) (node (node (lf 15771984011) (lf 1135019264605519916) (lf 15771984011) (lf 15771984011)) (node (lf 14295916693) (lf 17181032462) (lf 14295916693) (lf 14295916693)) (lf 1711436585663037532) (lf 954873077803057219))))) (node (node (node (node (node (lf 1106053) (lf 954875276826345539) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059428) (lf 1008922871206674476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16443416773) (lf 8707800029585975410702) (lf 16443416773) (lf 16443416773)) (lf 141304224719085)) (node (node (lf 13490004103) (lf 123151745138704) (lf 13490004103) (lf 13490004103)) (node (lf 101717107974297) (lf 138552693194836) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 135253084520516) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (node (lf 1663171) (lf 15973179502) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 9076897070334237114436) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 1269907) (lf 954849988058660894) (lf 1269907) (lf 1269907)) (node (lf 59928820162629) (lf 129751499767816) (lf 59928820162629) (lf 59928820162629)) (lf 16040935654) (lf 107212853051420))) (node (node (node (lf 1409359877) (lf 1008922871206674499) (lf 1409359877) (lf 1409359877)) (node (lf 8929043885775664726162) (lf 1008918473160097838) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577716439) (lf 17181081620) (lf 16577716439) (lf 16577716439)) (lf 3219847)) (node (node (lf 24740957921293) (lf 1135017065582231568) (lf 24740957921293) (lf 24740957921293)) (node (lf 11584834534455200006170) (lf 1130517864806744072) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353181) (lf 17181769832) (lf 16980353181) (lf 16980353181)) (lf 3277113)) (node (node (lf 7822230220957885309060) (lf 900805692213264412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8412670170696942895236) (lf 1130538757541249062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 9003056057440805912656) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 86441664369572064459407374) (lf 7822320294045380313118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912724033677) (lf 9002893888271801679880) (lf 114912724033677) (lf 114912724033677)) (lf 16577880243) (lf 89620801224734))) (node (node (node (lf 13221666949) (lf 711654505045000208) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 7896125296833490157620) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101141145) (lf 17181098006) (lf 15101141145) (lf 15101141145)) (lf 3244303)) (node (node (lf 25840603766799) (lf 7379400274593406222360) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107765) (lf 1130493676355878932) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 8707800042780114944038) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424585)) (node (node (lf 118208171532435) (lf 7822230220953321111580) (lf 118208171532435) (lf 118208171532435)) (node (lf 44535120453641) (lf 1130538759554515012) (lf 44535120453641) (lf 44535120453641)) (lf 15503777959) (lf 86865915133968)) (node (node (lf 10773348923200854310916) (lf 9298167906335885885470) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750395921) (lf 1153049057083326472) (lf 53331750395921) (lf 53331750395921)) (lf 1135041811574325428) (lf 109955995164716))) (node (node (node (lf 11208351879) (lf 954849988058529808) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 9298167919530025418806) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 17181229094) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 1543675923) (lf 954846689523777560) (lf 1543675923) (lf 1543675923)) (node (lf 516127) (lf 1130538756467507222) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 9003074058645175894072) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 31337759285257) (lf 138548935098396) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490512009) (lf 1130538762775740532) (lf 13490512009) (lf 13490512009)) (lf 8389501005) (lf 138551552344080)) (node (node (lf 1908903) (lf 963870381587218476) (lf 1908903) (lf 1908903)) (node (lf 14430150867) (lf 8781587004781436207116) (lf 14430150867) (lf 14430150867)) (lf 7986913337) (lf 123151745310766)))) (node (node (node (node (lf 1597573) (lf 1008918479804039244) (lf 1597573) (lf 1597573)) (node (lf 34637770711055) (lf 12080021550) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704470204565) (lf 1153052356020912142) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513899808129212)) (node (node (lf 1138699) (lf 12080021520) (lf 1138699) (lf 1138699)) (node (lf 1515701) (lf 698134917183275016) (lf 1515701) (lf 1515701)) (node (lf 8389369933) (lf 134153707094086) (lf 8389369933) (lf 8389369933)) (lf 3391789)) (node (node (lf 99516339658901) (lf 711654505984540700) (lf 99516339658901) (lf 99516339658901)) (node (lf 46734143692805) (lf 16509747227) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 8781587036667273412678) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 7379508364282998194206) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114947140) (lf 17180983304) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449944145) (lf 900827138327379996))) (node (node (node (lf 2483134469) (lf 1135030259721961539) (lf 2483134469) (lf 2483134469)) (node (lf 31339638464533) (lf 15033172014) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650839) (lf 9003056024455457079316) (lf 16577650839) (lf 16577650839)) (lf 3350935)) (node (node (lf 42334217805837) (lf 1135019264605519888) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548443) (lf 1130537656016338952) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 135255903092846) (lf 6510338079) (lf 6510338079)) (lf 3350935)) (node (node (lf 47830836387863) (lf 1008892084880769052) (lf 47830836387863) (lf 47830836387863)) (node (lf 12027736550504384708614) (lf 1130531062167699512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 9076870055333542608976) (lf 7449927719) (lf 7449927719)) (lf 3539325)) (node (node (lf 8191210140077751713934) (lf 112160789856286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130305886822541) (lf 8560181037701221892104) (lf 130305886822541) (lf 130305886822541)) (lf 8389566517) (lf 900806791725080606))) (node (node (node (lf 1543577607) (lf 819740897712504848) (lf 1543577607) (lf 1543577607)) (node (lf 9002839869819446395028) (lf 9298113875234985246772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117661972889752) (lf 7674737329858134196246) (lf 117661972889752) (lf 117661972889752)) (lf 3490065)) (node (node (lf 86871016292486) (lf 711652307095502872) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548469) (lf 1130531059751780372) (lf 1548469) (lf 1548469)) (node (lf 17248821471) (lf 8707908129171172032550) (lf 17248821471) (lf 17248821471)) (lf 3440973)) (node (node (lf 118209782210711) (lf 7822239228152575868956) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729259970569) (lf 1130538759688732742) (lf 57729259970569) (lf 57729259970569)) (lf 860233) (lf 13086605328)) (node (node (lf 1368103) (lf 112155286683692) (lf 1368103) (lf 1368103)) (node (lf 5436416017) (lf 1153055654153191432) (lf 5436416017) (lf 5436416017)) (lf 974935) (lf 138546787147820))) (node (node (node (lf 13356032135) (lf 100059182366736) (lf 13356032135) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 127555697705016) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 12013723795) (lf 7379508360984463310872) (lf 12013723795) (lf 12013723795)) (node (lf 1564857) (lf 13153894427) (lf 1564857) (lf 1564857)) (node (lf 1990887) (lf 7674737355146901635140) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 101715094462613) (lf 86864505962526) (lf 101715094462613) (lf 101715094462613)) (node (lf 13490495625) (lf 8707493781512778776584) (lf 13490495625) (lf 13490495625)) (lf 139104127639757) (lf 918817891968114712)) (node (node (lf 1515657) (lf 954873077803057196) (lf 1515657) (lf 1515657)) (node (lf 12544308438262509879364) (lf 7674521152677973508110) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 206716105818168) (lf 1008913530995081268)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852366) (lf 1008906378532012078) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672326) (lf 101165002326036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 210014640521278)) (node (node (lf 11476770955) (lf 12214255632) (lf 11476770955) (lf 11476770955)) (node (lf 516157) (lf 10402988040) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 129756331606096) (lf 15101305037) (lf 15101305037)) (lf 3408175)) (node (node (lf 99516339626117) (lf 7379409283991684235292) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681079912863791333380) (lf 2097403) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8707908146763358076998) (lf 15638241477) (lf 15638241477)) (lf 3408249)) (node (node (lf 990878240020267148) (lf 9297969747952281223198) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100344827939107644646129676) (lf 8707610875103090622472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 202317522337872) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 83565970915344) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 1008923970718318638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 1153055654958497812) (lf 14430150857) (lf 14430150857)) (lf 3514795)) (node (node (lf 918820095354028164) (lf 16912449552) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564827) (lf 10403020812) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 17181884534) (lf 15101321431) (lf 15101321431)) (lf 3260741)) (node (node (lf 84023517546404981246148614) (lf 10469359644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1035937878814244998) (lf 1130538758749208632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 1153051262549065832) (lf 16577798375) (lf 16577798375)) (lf 3441023)) (node (node (lf 417827) (lf 9298077834343338311710) (lf 417827) (lf 417827)) (node (lf 8707854109071898132620) (lf 8707800026287440527368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 954849988058832926))) (node (node (node (lf 2617368583) (lf 1134992876326060048) (lf 2617368583) (lf 2617368583)) (node (lf 31339772796967) (lf 9298077847537477845046) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 1153049058022850582) (lf 761931) (lf 761931)) (lf 3211543)) (node (node (lf 86871016292486) (lf 8264852997332330070040) (lf 86871016292486) (lf 86871016292486)) (node (lf 16980091061) (lf 10403102742) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474257) (lf 1153029269094957112) (lf 141302345474257) (lf 141302345474257)) (lf 3424597)) (node (node (lf 7896026205551489900690) (lf 7822320292945868685340) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12101532530700077006856) (lf 1130538760359821392) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7449976939) (lf 1335312)) (node (node (lf 88859811120685952352403462) (lf 123151745138732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027423944) (lf 108861046964236) (lf 14027423944) (lf 14027423944)) (lf 135805189939383) (lf 109955994992675))) (node (node (node (lf 40133852274697) (lf 116553870049296) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651826838) (lf 9298122893429356281928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 135252279214136) (lf 1728667) (lf 1728667)) (lf 3178789)) (node (node (lf 46731190509587) (lf 109961363914776) (lf 46731190509587) (lf 46731190509587)) (node (lf 2105529) (lf 13288824902) (lf 2105529) (lf 2105529)) (node (lf 1925315) (lf 1153030369411907652) (lf 1925315) (lf 1925315)) (lf 3473761)) (node (node (lf 12416393365) (lf 954849988058644510) (lf 12416393365) (lf 12416393365)) (node (lf 8560226109437932765320) (lf 6124994647185017716744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307833233612) (lf 954846689523949592)) (node (node (lf 1044936279761125512) (lf 13690830892) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12544308438262509764628) (lf 127552879132686) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2056435) (lf 918844280247222339)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 1008916274136809518) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 129752305074196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249042656)) (node (node (lf 13624500363) (lf 918844280247222288) (lf 13624500363) (lf 13624500363)) (node (lf 516147) (lf 882790748243132424) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 17181573200) (lf 16980353237) (lf 16980353237)) (lf 3424565)) (node (node (lf 7822122132367603810436) (lf 8264852999531353325596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 117111747289221) (lf 1130511269750145062) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 9076897071433748742214) (lf 15906676901) (lf 15906676901)) (lf 3187075)) (node (node (lf 1302559) (lf 8264961087021922041886) (lf 1302559) (lf 1302559)) (node (lf 130305886871749) (lf 7305793433487435923464) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691) (lf 963877533110681628))) (node (node (node (lf 10000375941) (lf 918817891967762448) (lf 10000375941) (lf 10000375941)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430052505) (lf 114359276273686) (lf 14430052505) (lf 14430052505)) (lf 3211529)) (node (node (lf 112160656171140) (lf 5829873772398985314328) (lf 112160656171140) (lf 112160656171140)) (node (lf 2056347) (lf 936833944174329870) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1153049058962374692) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 100615985504407) (lf 1134992876326207516) (lf 100615985504407) (lf 100615985504407)) (node (lf 44535120453701) (lf 936856485035114564) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1153052362329145452) (lf 16040911047) (lf 16040911047)) (lf 83567380201488)) (node (node (lf 1466531) (lf 138549069316126) (lf 1466531) (lf 1466531)) (node (lf 53331750395977) (lf 1153035862943596552) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980628) (lf 1134993975838007326))) (node (node (node (lf 9597689991) (lf 819741997224149008) (lf 9597689991) (lf 9597689991)) (node (lf 65424633258023) (lf 138550679928886) (lf 65424633258023) (lf 65424633258023)) (node (lf 778267) (lf 17181212708) (lf 778267) (lf 778267)) (lf 3375389)) (node (node (lf 44531361882121) (lf 10200907800) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309023) (lf 1130511268676403222) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 8781587028970692018232) (lf 843843) (lf 843843)) (lf 3408215)) (node (node (lf 1253401) (lf 9298077833243826683932) (lf 1253401) (lf 1253401)) (node (lf 14027399367) (lf 1130538761970434152) (lf 14027399367) (lf 14027399367)) (lf 9224444023324234301610) (lf 116561319460880)) (node (node (lf 1368229) (lf 12080021548) (lf 1368229) (lf 1368229)) (node (lf 1728595) (lf 135249326424076) (lf 1728595) (lf 1728595)) (lf 1112522164304265398) (lf 1597486))) (node (node (node (lf 9740205143287027277830) (lf 109955994992656) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3825655833) (lf 138552156323916) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 127556503011396) (lf 1810525) (lf 1810525)) (lf 3326245)) (node (node (lf 46732801155093) (lf 112160387203096) (lf 46732801155093) (lf 46732801155093)) (node (lf 614467) (lf 15570526312) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1153035866970128452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467)) (node (node (lf 253979) (lf 819741997224280094) (lf 253979) (lf 253979)) (node (lf 1053954476615417994) (lf 107761266884616) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 909415) (lf 734173611149213724)) (node (node (lf 128654337392778) (lf 14227767340) (lf 128654337392778) (lf 128654337392778)) (node (lf 117112149942421) (lf 7674674275065304383502) (lf 117112149942421) (lf 117112149942421)) (lf 1711436585663037500) (lf 963880277192015939))))))
set_option maxRecDepth 524288 in
private def p21650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37fa354c7330d520a9a390c5390e413966289807e9caf09647264e5582ea00ec046432786060c9a32ac71f0ca9394e12c81d49c970c0c0218e4a847308fc11c82c0810306cc0404e3381ce04da1b2c539060a0d947194e439c861b02725c3af06490eb61d683a108f91c8628b8e4a84d7026c0ff426784ce09ac16047018e421c042704e0f83660144040c5311c1d01fe2ac8576800301fc00080809c970d742aa4dd785f600ac18c416f82de375a6ffc3031c951ad66ff86b49ca306cc298826103a9393e2cf85d89c97011c7254e4d836614cc0ea4e4985fa39241964e4b86da0c9a724c4130bb9391e00380170a42101c1934e458812047a71dce3b0d15390e37786889c8311bc1d84e3f875e02e271ec6431c771abc361832a885310a4211847c9c7315d427a85be8ceb01bc33a4e378a42101c6fb4d5b8606356a001c04f026e000c03e471384c21c4a71ac07d0c831bbc32042778a86018c19c427584ea0acc13b4e2d807217826f1c1b11bc51c4e0d98e2c8d0b1a14323c7130c8d38ce21683389c63002c00381529c5f001c0aa4e2d8a5601640ea4333860a0cca715c1b301ce058c12c81d50e0f04dc34386598e0e1962129c069066d093e12982ab049d38a6215833282b70dac28b855482af056c00981568b8f03a408e45c38b8e139c2e1457b803202c46b245798af613942bc4e2786ea136a712c72b0d231c3c3484e2383f6085a710c5250399387e1ff847c9c3b025405a4e1181d2055253ec3d1079229f2347ce110d1d071e0d8802f0406071a70dc0e90245386608d824c9c2f02540684e15812a03322f0c095017117762ee84ef0bc1384639387349aef06146bb847c8217042c708473d8e7a1ab615386b10d59384e13187370d471c6c3514e118942132a0cdc18303351af602986bc9c1f096c0ea4e0d802a13fa705c53306570bf41954e0985fa01741964e07843a0b02702c58b0c79380e078842307d1380670088950b5a2242700c5af0b6622ea33cc6791bff1c8431f46bd85fa0cac03d86bd0e3e18f2398c7310e661b4a6fec0130032033a6fdc351068a2a8a568cb35045e2b426fcc3ef0e521b5e38d86d69bef0c0c1b7803d064d37d627f85f70b4a11f238cc36d0aa918ce31987189be712142fe431785f60c5a6f8c71f0d7937be0d881c69bdb01840464deb858e17fa6f4c5350aa916862fb85a09bcf146c30385749bcb0bec282834b062d16862d0847c9bc708bc2838033039137862de860c817f03a408f40bb8176002405f4d5f85da357a309c17f05be04b40d144578b9e184a1ccc2cb0ada180a0d5c18503550e4e1c984570731373e20d8c619b3619ba307c4a30c1d049e2fa860d0c1e167c28d84fe8243048400581268c4f011c1914625800a189c312426d80da09b261ec4c71873186432ecd470de10cee38d865c84db0c1421985430675077628b832081ab013c02880530096035461e8c6103ce32340ee8545192217a40f18c6a83bb079c64681bb03c60774635826d0bd232425f6c507038d03560278051009a012c1828dcf15ae2fb461c854701aa0cec6d984bb05da06aa6e7c0df00a2012c6e78c6303ce36cc0f18c9504da31b42f48c9c9bbf102c2264ddd844a0b026edc21d04e1376602381229baf03a40ac46a78e0e1a9a6e7c04b060a373a6eac3e708f9374e292804906491ae637786b89ba31c8433c4dcf885a0d7c19a4dcd86c2372e29c8dbe8cff10ac2ef462f8c5e19fa6e2c305066936fe18283368ceb0c146e246398cea131c31c86fc8cd736fc3354dc98a3e15da6e3c5590b0537162a383369b8706ec0ee4dc181d2054a6dfc7330de136f608c810b004536ee27a85c0833312840cc4db9860a0cea6dbcd9f098d36d61828547067536660c18d989b6706ec2a381dc9b63125c1e983b29b5f141428485989b2f060c6cb46b7820a1adc329c7070ca536b624c849b12bd36ae2cf85be8d4318e43504da989320b5c6d3c5f50c1d369639086b48dbb1ccc36e4da38c9e1bca6d0c7270d1d367e6a686f29b3b1b7439987228dcb1bec3724d9b8c661b826c9c1831b2536662528d9785a2066a6cac69f0e36198a6c9c4a705b2066a6c8c5af058e1802384c7090b29363e29b85549b1b17446574d8b89c6176a6c4c4ef1b0f13d42c14d8589c613942c147258cce1cb2386c53d0bb518c639285690c621c2c2cc47098e621ccc38446358c6a1c326b5c2c91ad5360e6a387229b031cd46a68d79858a35e26bfc0b3033535f60de81bf058135ee1bd847c9af3124c2d786008cc318d432680e28c9f1c9c33046378c6e193a6bbc0f103551a76393869c9aeb0c1c184847c9ae7086c11b4d7187c20fca6b7c3e10835353e6a785989adb15a41054d6b892615a43014d6982fa124c0c84d6785aa043c265463b8c761b7420d4d658336065c16a81229ac7086c1314d61892618026afc185027e06aa6aec5150aa9356e29083268d0319dc2c5c71f0d0116262c484ed0b15034e069801101a91bfe2c085d10c29188e31186ff09c1356630c82171aaf1ce434cc70f0d3135562c08d53896a186234ac7330d2935460748022835b06140d64d4f8e16353639387249a971ccc3354d498e7619ce37d86729a8f1ccc3984d45855609c2333c6370ccd192607186610e4e19220ccc18302220662265c1830331132626584530991) (ReplayFast.packedGroup 6 0x66214fc29f046d3c7e25b84da9e3b146c03f4f1b88b60fca78cc6d707e53c5e31686e69deb12c477a4f158e5e3b3a789c6e508353b7e384859508ba3b7c3854f11895a3afa787c5d10bdd3c361f087318b9e0fcc39886169e1712cc6a38f0985ce3bd2783c5810c313c1628e83268d431a8436d4f038b9204a413a4f0183b209ba77fc21b0b6a3bca77ec7231a8e3bee25a8ebe9df3122c2f78ebd0c013bce1638ef28d471a8c3374ef78936132a77ac5cf0c2d3bce11b869f1de31ca43004d4f9a9e17f2777c10f04993bb62d4824c94a7173c2e88a529dd704541264ee98b021c22773c5670bf93ade2738eb69dcb16b42d78a409dc709fc2e88ebf0b5a3b2a770c48b1b211c2638486189dbf1b341ca4edd8972357a76dc2e70c2e35240d24ed98a860cca76bc0fb03213b5627685549da71cd46a68d909da3122c2d686009d9f16b46b04ecd8236132a765c5ef1d9318cc39b4ec79b063afa762c6d707dd0fee1fd847c9d87126c73e4ec18baa185a75fc2e10ba2185a355c6ab071d3af631987288dcb1b9439d4ebb8e5218cc2f94eb98e561b441ca4eb789ea15ca75ac40b0b853ace0948eb18b9209ca624c49b1b2d2e4e24d819a96f301b46e24b7785d20a2c17c47118c9a19c202dc71116f2017402d8b7696f31c445c9805916f11c46027805100a63122233c16d1c21100623384010e2135460328d509cbf14cc0e94e3b8b8a16fc10e8e5e877703ac11340d58a0e00a431f863d1ba2162c37681c907760b0c0fd8e3a800301f406a80009c7714ac02883bb03aa086c16e82a70d2e085a26fc0691cd5074612a8e3a826b13d42e240c98c7a19542c5863f03663a4412c80e709be074406481349d4b149475243fd8a220ff2757c4bb0359168e2d182269d5b010c191462986b618a2194c52500920ca2755c02b00f93aa627a84e50b893a9e216835b0e353a9602483269d471094210847c88d311a40e44ea182c201f274fc4090c4d1be628b836b0df1356e0238d5a8df3010c37c46ab8da21aaa74cc2311d313a760368dca9d37144418b43618a720d8274cc50f0391379e2888de69d2f0de42af4e95843a09ca234c46902093a4e29781d29c0b14bc02880dd042201ec70281d286c30d841294035806a08bc0e44e9180b209640ea4e699ba209f40e4467b9ba20722329c38107ad11a6329867a880b043c16a84a509950ff601b831903920fac73443bb8a56074a1dac3b508d20eea0b1c40507f904d6073816302693a3e2ad8e869d1b131431586f29d170874124440f881e0ca2744c4ed0ae53a1e04b81bc9bcb0e1c6f24e858932182a132c26502b1394e02c8e529d07125c1d84e818b3e399273fc131065918a62048326819718a40654e7d85a2132a73cc2eb0351395e51681331421191e29b8e4e8c53191c3144d5b881e356a70fc0631b89379e1c483169bc314a41954d879c8638826bfc5130aa935b603081710119359628e832497db36146f44733899e11f2393c4b903591a16065868503a51c7e32980048e37151c19c47198a720ce2064c0c90c491c466ba8e1e8e1f060c6b247058a7a361a381c5591bcd1bee1658d6c8df30c0c73c46ef80ba395a376c1b117d91bae2fa8de088af12c422b46e98a2e1c620c8c17d032106860bf81a0834b05fc0d246b1894a35fa0e4c1b10391064e0be8192831b05f40c6418f82fa063a18ac2fb06290c6e17d831a834f05fc0d341a382fe068a0ebc1b303ad07460d981d0865b0bf419641d38366074a197c2fd065d1a9635886a48cd31ac433446518d621942357c6fb0df1190e35786428c5b1bbc31646c18dde1b02368c70f0da11b2638786c88c9b1c3c32646c78e361b1a34fc71b0d3d18ae393862a854f1c9c15346cd8e4e1b32322c7330c89024e39980928c431c7c310459d8e221672270c70509c11b9e38184e088c71bac23146ab8dda118a322c6e708c518ae3748462854f1aac15340938c8a024a002c62b000918a631480048c431884002462d8c5a001271cc6070a3638e273dc4f50ae9393629f83329c4301747264253860a094a705c1b91c41071e28581c69c070c247014dad80ba382a307c5f50c1d189e181862683bb0c0c0ee41ff892e36b20dec1bd03fd0dfe183837e832b060c0ca41978306065a0cec183033907360dc81cc86470c0c191432986060ca22afc5f90abd18362fa860c8c1717d43054339860a0ce2113c1bf044d0fa618483e8835f06140d741a9830a06a2308c5f50c2135861668d60864b0c0c192432186060c82219c543086509ae0de826a9b6701bc6d94dd38606374a73cc3a7064939de2e8884e9ceb04e40114e73847a0b0219ac30508260cd2738c11d1cdf006405a4e6d80c639ae29f8dbe84ef0d9c182842b04ed38ee71d8e4c9c9714747254e698452048a345c6af0d15399e1bd83b69ccb14f42ec4c3d895a30f22bdc4a50af538a62a18e289cc71bcc36ac7270da9387e2d0847d01e20fa26dac06f1b69361e6c385d8881b103470f4e61836608440e9431985f60c620eac1b303a9394e0d9852b1ca509ae2ad826a9cbf0b5c1604e3d8a5238f2370c4630dc21c6c37545458a8a176272ec6b500f90d96036836487fb0ff423e4433860a01b421983389c5701647154337860a018c19b4e5b85d209ca383c05302c2039c13084150e0e39326ffc5170812)) (q (ReplayFast.packedGroup 6 0x81c0e0824a9f670b5c4eb80a71f46063451980f30b7a184412785611f6527ce04589f2a00b04a40bd500382260922800c17303553f362a7859893d33f344f44fff9f523ff66a481a29ff73ea475981a29ff307041274ebf8c061c947cc49518b5218046b084531d7e254223fc47f1acd06860bf8d4b0d2a06843544fcd9df625ea73ac4b51f99097e12f8214827b04f473a4ff78df625ea7fac56903f6081a7f9c0f300e205ea330c6610ce13fc64bd8fb9123d3fbe4eb8fb912793f967f289e89fdb124c1668feb03213be62d68ef89fd71c946b04fe98d2219927f3cfe11e893f967dc89509fc7385400385e09fc306b404a8fc89fbf3bb43364fdd8b7e093208bc109022e008a70cc2d51c31051e0a381aa9fb70dec7e44d77839e376a156c2bb055a092a4fdc1ab1aee056212ec56913f50686109825d03413f6616584931f721c943014fd78cda16b42458d4d0c093f56084802286f30de41bd81bc9fa7132c0cd803f01713f460cd84cb007e17827e7c22105813f3606381a48bbf139c27185de9f9728bc06389bc9f9306ac0d68fc780ca03427e2c01902b13f0e2528c9f0752066a7e0c3d9193d3efe08d819c9b7b12846de4fbd85da0b02766c2d51d993eee09984b303453cfe2b38f3e9f73124c7b14fb79ad6124c3928f629f6b15a46564fb3838208227c7c2d50995032602c80c89dd30b947744685807e0732200c473080100be02b8684800300bc0004f7d89020fca2bdc0090af53d962908f649e0f0b94783450f8a1e3e3a1aec51706b90cae029832a9ddf009c7be4edb896a3b6a76bc2d51ddd38fe1628ed69bcf00bc6f3426581de09920c0c0431c7d024e0c080929ef70b247bd4fa9896a3ea2760c2e11d813e661668f989f2b019c70b4e9b806e3a6a72fc05d1cbd119e03084669d9b12847664629808e18a2753c06d1d4d38a61828e289ebf0bac39346b183061ac20ccc2d10331168e28f8f94847b08f42d1440f8a42103a7a0c2d31e81382e2538f5e8e3701bc38d40498092382a7d8c2eb02813ebe24183c5098d3dee2488f7a9f5b121c16284c51b463de27d5c19b029a02e26dec4cb033602546de4fa985ce185a776c2cd0926193c6a681911dda35827d3c48b01fa0b340c84fa585ae04542de824c9d8312c47604f65864212947b24fa3891a3d8a7cbc4911f2d373e25684c488bf373c0d1425f9a8e186430a845f04be1aa27d0c2d503310416048802d02093e7e259812f03453e762628f9b8cba185a7ccc49303253e5e054819284af095c1094f95808207321d5c39f075611f22d1c0eb0b450ff66d28dd107f9103e023840e863300dc28883189f270184074816d02b13e4626c861e956f2adc06c8aba817b2c0c0c1818901793e3e11a81c89f0f14747c34f8d800e36fa7c5ce471b7d38d60f4824c9c1b01940ae4def807e395a5a4c0370a2237ba59fc0171c1900d601a81671c6a19f259dcb3b06860d345a44b3b96760d1c59f40358a2200d241ccf8b107203f44264f8b820603fc41846558cee195409b4f7f8a0a0c5a1acc3591efd0ebe6db8602817b010c1d780bc9caf060c0c480b49c8b011c72245418a82371a6f4c2111cae2612234c50f046a11a233cc6791bc5223643680af11192afe3408dee86570d0c195435d86ba37a255cc41510311a16108852f0d092ad6223843d06652a9625a81a49523124c1668602951f2a4454780d901b62a92547ca8f01ba2ae2548ca91156a037c55f4e45830e060c722471f896a3bec6a48612820b1c7c08245358a6a2bc27c4c89f10a202bc43843158d6a0c526ddcdbb0ae93b562898ed50aed3dd60228f74953f2a7c1a78351167d2a7e552834b153d3e1628e8f849f0f0da41d2840706413e161d2807e9f07014c1964f81830e060c022811e9eff14741d28324800300040e3492790e2249c05489ea9cd70d7c7354f7d809e058403c453595ee0d0457f40018cfa190400043d589b20f520adc53502b50a6e257829a9c67013c0b08e328dd7127c16b86ea9ef702bc0c94f79890e3b5a0a6cd93007e3d4a0a3c147029a008a7bbc4ad02fa121c3154f75848e3d721d8c303060e0ec27b9c4ad1e2219742624f7185da12ec0a781aa9edf13bc27185c49edb121c7b14f6b85da04fc0d44141897605040d54f6985da052c0d44f67890e3d8c6d184c48dfb121c7b186519b46131a071c4c901c6194437e4f658a42356c19380b303390a6e0d2820d8cd61312104c20d053608227b1c2c9014e064a7b0c1d904e93d7e16c860c9e4b129c7924f53894e3d4a7aec52303993d562538f549e8b0b547a24399890636dc1cc4f0989663c227adc5c904e13d662e78d6e9eaf126c6b34f55821e3d4e16c84ca8c1f0b646c983a90c1d3d462d785b314e93d0624c8f409e9f12146c84f4d85a618745bb4ec79d8e180a79bc4b505ce175479b4f4b859e0a4417c4f498b5e17ba7a3c4330e3609c278ccf190e51354e1738d529aab0b8c6aa4f45821e0652776c0f31dd93d0e30e860d1b4e04d628d81350aed3d0630e8da69e7f123c3014f3d8b4a0fa279dc2cf05f13ce62f78ec90c2d3cde099861b1a92069a796c0a11e593cd6050847f03353cce10b8f318ce61a6a797cd831da13cb607981949bd716bc6f54f2b89021302794c5230a3e1842793c1fb04153c9616c8da69e47123c1cc4f2185b2) (q (ReplayFast.packedGroup 6 0x285c10e82e9207e0b047a98d93029a042404b81d9004519be3378695867605a22bdcecd05aa060c25284050d6215ec7ea8f8e8d1b15a42c08b628c2b202c40780228383187c0e04605896a0b9c6a58d471ff51656124852304990b76176827084bf0b2c1058e250c09095e1768f00842f08747de41c1838201cc70585b71e4a146c2538d670dd617d416a9041030628bc12b87bb11ae1ef42c0825f05ba087471d8e8f0ab606f40ce84ff0022085a16ec99f04fe1f8a12fc2e9133e09fc63c4257a02e28ba10bc1db205609c42eb8e10838301cc16a90411e62070451c896b138d070603982d520823cc410b82cb0b2a07ec12b85690b02070412f868d0e463fdc16e860284bf0b946a3869504be185410a901b0b9235da0e0c58103f60b2c15982e90496267c0e0825f0d1a3fd212bc07305aa410410b869b0b2a0b946a48f3104ae0be22cac07305aa410479882cb042e1a6c4c588eb096a15a42ca9033043a3ffc0ef824a8b2b0acc1748e19142e28cc7eb861285bb02842458fbf1381085e03982d520823cc4497898b138e07ec17282cb0ad2160416e87230e561a543488635042e16547fb492f925e01cc16a90411e6216a449e896b818e0b940fd8f331ce9095e82082e505d239d406381fb02fe057c165901b025a095c5f88c3b00ca38546e08194927b28e416584b505ce15a42ff87231a96351c80981a31f52285c09485c91cb524be03982d5208224bc47582e51a9124be03982d52082043c5bb8199080a3d147a58fe30566092429181cb03da07ac05c817b002200640ae843f0b7e0f746c48fcb17ee2fd42c78bf88e230b2c768469b9dae0acc7a542dd8b5217fa0d7c3790581068638880e080e725940be82dd05ae01cc5178a030592029c0fd81a10d3606ba48fc73b0ce63e7a3f3c1cf04e1097e172869504bd044e089900685bb0b744b247e38ba233a43868cec85bb28bc167817d00e61f8c506896d059207ec0d78219034224bc50681fb05ba1aa20d0c2c90cbe1a340c681a1040906be164824b049a070407981ae8fc728bc167817d00e60b3450180a703f63ee432f86650d2208140e0824b0d37086417286a8835f3fa40c641a181e63fe2039c9650d3616f40d085a9035e01ca326c5810c430b946ac45bb870e3a6a0fcc2e50b02085a0d7ca0312122a142c082e5091a03f47d1865f0cc6351c36b8f1b0c3101ce34d891f05d606142dd85b70b7a17d40d085a904521f8c3f388eb13ae28cc24680fd1f46197c3318d4706761b5c82383f30976116c31081af018201cc0fc82a11c763ecc30b46218252053c0b4827f142d024e17581ac80e7029c164848d01fa3e8c33286630c9a1a4436b80e1041608141f9802900e615940e4846107ca19dc0498620925f0874533473181fa3c522cac0db0b291a6e4b28a030b5227a454646978976053c0d746098a86176a0d0c2cf0b5206842de8f5b05d63ec417c86090e6224bc0fd893d05ca1a5c81d896b042e355c22b4697814e0b240fd8581042e1a5c34d86990c9e368433987391d62298249ec0c11ed617742c48a5d0b023632497c93d146628dc16480a71f46173c32f86650cc6351c34886331dea115c2f682a10b1a082a398c92f13ae281c505848d07c2173c80a84b105ca1cc439b80f31b3618cc20d85ed0252153c4f9817a9eb7068448fcf311fbe07ec2de82e51fca08741749017123e403432f85811a8e1a5410a8615039e3d6a7f2d017123e4034824899e9fbf3cc42de8fdf1465396e10e8e5a9fbf24f47d1865f1a96262c17390569e6325ec80b89d692a3174c1f081330835068616781a105d640620d0c2cf0b523fbc1728fcb03420874174895103f63f7c4f48f31138d3f7e172891f1e633ffc73a81cf1e6127a67f58fb892a328344978fdf201d06867f785a905ca3f947e589e920b206847f8891e83430b2c0fd81a11cea1c8c339873b12a1416681289c69fd33fa410242578cda19c4153869904ad27a680786730e7627a27f7c5a9147224f47f58fee9fe33fac7f84f319e62084a4b6ca0d014e25b27f2ca671fca267c32f82e51a9639d282bcfcb154941560948168a0a7116c36a83f2a0a309047a9445f87c212cc22f4edf87920b942c08edea09f152c0fb504b891a412a826c05103a9412e07e81909a93352447550498cbe351c37fc2dd0dfd411e4758a33127a28dc822c0fd1ae1410e27884f70b05410617582f8a07f3ffc4c5503d85660be27ffc4b505ce0874138902b0b9204a47ff503b8b0224f281cc2cd1f2d40de2e78edaa06b0b346b45033942e40c64c5871f11d53ff617384b51ffa354a817cc6704b631e2532c5cf14c940b61a08baca05708741374ebf859a124c75f5029835601940d650279c2e06a2812c5d11db5408e01c808ca04314dc2ed4f15859a35a43348f14a03f017c70b501d8a9e165a80dd01b142d35266a488d6a037405c4cf50198c3e0be211dc23b0581405e1718d498b0239d46a48d529e03052c780501589623c1a0b5c07702d53efe2508fbea02712d4309438b891e0e2c301501182b2087e10f80e904913cce2c08f32a01f25ec73a89d69f67174450b4eb1843a3e947d98e750b02403430a813f05da3ac2806c97b1f462702530c19308a6123430b85d114c1402e2c085891961402608a824e8343031c0d050078396093a103c5610c0e) (ReplayFast.packedGroup 6 0x2b247ba8b24865b07ac02d81ed065a14f45af8ab115ce2d3c1a48e5302ca1a2432086c180fa17ac0138b671eea2b4a196c1eb00b607b415e82b904de15243608259152a2b8c2ee8ae10692138c29385f70bea104c19686bf1b4a17ac57285bf080e0fac56f85051bad1b0629381ed03d6075434386890cb2190436085dd08262a845a68ae1154638ac0b28acd00060cf41a7908516792a860f5832d067a2a4c1a48ae320da38ac7528409159d2a4e19e81eb15522a541a08e2b15422a4c842c4091d4928562e78a14a1072ac45a78343168d420654d8b2106862c7a3fac5cf0fe940862fb9020a0ff102c2df506fa0de2cdc83ec5eb16cd41be2f4906e965b17a4596507b8bd22ca25b5c5250c512ce659c85e916d52de62168b7896832d041a2834b16792d065a58341168141e62ed8b26a0ef138c2ec50758bf217dc0dc83030a4a13fa839c5e716b92c962f58b24a0e314a42958b20a0df179459a506d969a2d0c1a18aa89b1b0b4c6c6506b8ad615a4457419585a206526e7c4811b9d41a62c08c3c875f0b2c2b483aea0cf12e417581aaa0cb04b4309827b0cdd017e02f808ca0c700a403d4e098a663822830c49d07713e6e25784c70cba3ea2775c4ad1f35227e1e583d1113d2a360098a8c85670b3c15982f8828f0bac0a34d8d8c3a18321c1c21b1b190a1e10e82871dd50a762d6848f07c212ac79586f10de61b546a683ef0c0217f414e83830c89417e31a86f6a0bb14e4199505b8cba132282cc48710a53a5e2b78e968b7315c42dc86108e7b07ec39e8f06a0af12ac2624f199dc216d478c5051858a064220ec5cf083941261728f9c92a312cc4a841a785be069a089c2930225143e1689040806700cc2874f79858a3de2823c02918b53d0e24c8f429e1b12c478643af890a0eba7a3c06d1e8d30e62568c39098940fe1258d5b0491006600c811ea0770b240c9500f8a2e403a3cdc79b0b5a1e9281cc40704993f760638fdc80d701ac708503382c60fec126433980da0ce2335c011000e02d22afc66b098d07f60fe855e849f093c2084f9b9f36131a159c2b30552092a818c019001602e280dc0ed023d3efe253861085ab0b547df4217830a085a807c043064d403624184811155401e2538d93012a3eaa801c5150a32092a7ffc517064d3fee6cf86009f3b12b47ce4ff9825208327fbcff710b1093e6e9824e9fef211c7bd88629feb02a44874ff1992a326c2f58c6c88071214243848312bd0fee20183fa9fdf1214243848112d12f4e3278f7a96e314741904b6d96e22db45ec80d917052db606d80dd16d919ae33581a296e32fd45e980df16e10836257820d03453fae05580a712313fa627783e89fcb0194033902a9fc713bc27185be9fbf131c33581a49fbb0b8c14d4fdb8a5e38aa7ebc485090612045404fd5849a167c2cac5951fb93f3e35784c89f9701dc1e683549f8b12ac20b4fbd80223f1277cc2cb1df1069e2598133034d3eee27d84e90b891a3e793868f1e0d1c7638e8d908b27164c39c4f1d9c163c747924b638b662d8a7d9c12f0cde3e7a7adcf071b063cfa7a2cd830c053cee29185c0806b00ac01a4b3f9e2a2cfc27f4e0d8a3e0732077c0ef058137f66fe8e0c81df09a407747e380121f8a59fcb3f003a0332077c0ef0b4e089a131c21b05be098a0cbc4a5021a065a764cec90be13cce1478f3a828f12ec0a3461b85c2186a73ac2e51ce9247e2b4891e832f02cc0cb4df58a8637d2798c46f1fb53c6e0fd82c3054d247e2d785fe8fcf0b9c48f8ef48ce30ba414482f8842719b433882a70d3208643f38212876f162471a8cb084bb0974541856b141909762b3825c863b12741dc831d076d2d8e1628b631a913c5600d801501993c062e985ee9de7006400980d0863b0c741ed4d959b2a38fa674c2cd19d13b5e11282709d6305042ee458389e613e42c14e8f8b6a122c07f8ef28c3712c430d4e71858e3cfa72dcd490e4a3b825b1c10316c538d62c08a2e816f00e405b4d8d8262363270cc22304e52a962498aa49c2b351c77a45b198da326c1188c5a8b5716ac2d884e09c27040c6eac5b3046d370629c84fe8d2f0bb434b46958d2a198a6acc03f1ce10a961668d58840b0a9411582049b770f6c64d4d8d85c217547098ec09b13146c6dd4d779af235a66c18ef4954b2a946bc4d598c9e35346b482331ac1355e1ed8c5a9a930b142468103032133a681c87251e7d30ee16f8fba8d47193c0c84263826612cc13186a303452fc628a85c096c7365411b4aa58e5a199c71f47bd85ae1ef417c4a658ba22992128ce3504a12a36003811e94cf0a5c30b4a61849a01141254a0b8022001c05c4a07803a003c05a41cb8396400a4f9c4b505ce068a4f4c2d70b7a127c30849d785ce2a92239c49d077211cc208499f8af232b238ec4550835097e2b4825e8d4b1a9438e45938c6a164a4b6c2cb0ad21bec71285fe927b147c2ba461b8baa186a497c4ed0ae923ae0a581450045235e2fb8fce901700fc020824e8fd312746ea47e3800e03423ded0511c1501ce14780728d37193c7b141c18dca105a039c69b00e6070425385f505aa060c6b382eb1ea63b346c9814d1afa04243de821d04ae0b0404b81bd09ee008a3dec90914ba09fc2e88c77089a10bc21381aa8d3726f480b80730382129c6b385f505aa060c3f287e92062)))) (q (q (ReplayFast.packedGroup 6 0x62c0bc8af7067e1fba0c5c30515f20d044028b0082f3202440a87ee82eb0c0c4074031870e0cf41828303103220140188c7b18fe0d245bf817509921bcc6a68d61031605e42f58c688317005c007808c82eb1d8c0188303060a31ec1c3880518fe0d245bf818b0bf608a40ba8c1901f60a943bd817918d105d6010800f02ea0472152c22909d213ec18182330b823212018c3871032201419e801707620d0c1a08b850a6a31bc01880a11f3239543278669183a1bcc39784c91ac208cc3b14031870e0ec41a08819100a0cf41a18b850a6a31bc2fd8021002e003c00e8bdb00620e3472a8d6d011a3074620815f01ce0a9437984c90ec618541148e5b093a20a2152c3ed054a1adc6a683ed1ac2143418d438d89ee13a41c0838d0ae6328229ac017001e14d21d8c387100a0cf41828017001e32341a78b81076231ac29ac17901190ec61c38305100a323457c83030a6a17ec274830709f62a542df83fb0bd2324421383b0952b0e1c1828805191a17ac64746818d023a6240cc38710320c141818a9518f60d1463f4a95867e0d2c6464819900a0e1a40ac3050606322419f8c92900b0cf427884e90aa91c961a7902c893b17ec27484fb0b820c1c1818309093a10441dc80f30ac2135e3929034854f06d40db82a6870f135c40e83870fdf2a6c57d8afd1012327a3b8c2cf043a0a1477644d7870e13243b8880509ae0c0c379864f1a9a0fb481a8f991ac22a4407980a10b52158423988148ee3135c3b886f30c9e35347cc838d15211dc61c384c889af0e1c26b8a950bf6187a26bc771152a0c0c26884d715e62bc46ba4771860631f21d8c4f109f617621c3c7fb070e0ec418187710fde20a4407caf319122bc4404c4d5099e35d23f7c3b1088220723b8c5fb09d213ec1f585bf060616b464243b189260ec41c486f3153a10fc21b88150e621dd21d8c49307621bcc3b8880887630ef440743878ff60e1c1de88190fde0ec424988090de6203e6a68a910606193c7cc80a10ac20ed44024809953a10dc40a47ef877a11043f78808876320a4407849d076120661c387fb07da1bcc3b8c7710e62206421f87749033124c40c8a9d871613123b8c3bd088e1fbc39887709033396c3b147ef892e0ec23b1c76300e61fba1c5c4ab10310e26166864f1a9a0e2c7cc438787120e1c75f47258e4a2a421f6c64f1a9a40d41f68d609537136458a84d9099a134c58b8d7487630c1c18183b1076615840508ebe952b0c0c6444a9389c613b42bb471381b201e2386c04d01ba0d4403d46a7809e1a9a360c58b1be239fc0ea46a78052059403e42878b7a0a1a33fc2cb0ad21214301464385a236f2284cedd1d61096e284825a8c1312646c6425b8062096a2cdcdf10a520caa293c053004e059c03e452585062c5a291c5f50c3d140e6fd8aa706922d2a270cb4d16860cfc5a941d78366166c13084e10d16075a12cc04f02ca096219acb0d0bd62bb2196c02b1bc9000e0ef8002857f10bc0f4c5f70a89000e0f4800284a317dc30442478a0a0d3c6eb41d18bee17642ed841304aa0742001c00303da2c020e8cd871c11016e21785d8809317e42fb83051b81000e5768003009207ac2f48ab10bd6016c557842f1d022ab2024c04915da000c2fb85f5037217a42f582510a4616fc79d83eb048e0cb40e882bf069e375c35986bb0b16190c19a842f0bba176412a85270a8641345904335964e2b4c028816704b10afe2fc8479057e11c42358b47167a0c146fa432d8a0a140c33f8b4483a30d24029800300922bb42f485eb04a217dc2fa8f3b048e148c2df83eb03a22b2458f802702ce39746eb41d18692014c2f4832d0a522ce421781d10bb90cb61f585f50c3e10d419682550bba2c4a196ce210d0636946eb8af284a317dc2fa8b6716d210bc7328b650b1e3e445aa4049a0ea149457685f70bea0cb429e893d05620af419a825100910cd62048ea506d20cd42f58b54866b17ac2c78b64865b2bb42f4907d0a4a17dc2fa893c862f009406f807a850717d47c8400385720af413781ed00062cbc18b8b370bee19fc386828316610c5e0f58003153a2c740288add03da2cbc15882bd0e261a243208317067a0d3c1a48b2916562dac02490391d490c5e2f28b351eea2b2c0138ea085071634599425b871a0c5a001c1ed03d6000c19686c116462b8c02885311c1e0594344864115262d0c015807d067a41b412d822905063d748394283800e011456783351c55096e70786870d4e096c1414a9383da17dc2fa85250bce2d7449ec4070b7d1b062f480028cff17e42fa893c865b07b40f585e91551016e2fc85f50b1a24f4555400383da0af415c826f03d617dc001805b0c122ac202dc5f700b61824593405b80a2016c2a18b5f15ce394c0b286890c8209645a386c1067a3a94203907c84b30d3c755405b860a17e42fb81b909fe148c02d867f20f9016e2fb867f16bd000e0f682bd057209bc0f585f7065a41d40019083210241b42f190710826016c1a4834f1679016e0f58a931545000e02d85f70006176c558400384b2000c54a42598bee176c573400384b2059400186ef1ca62d32001c5f70d0e1a2432c8641000601f4209802b0bc62d1a54ac5f720f10cb60f5805b03da0af415c826f0a4e0cb45918a9b15b62c845938349152a18f46f88e48952b05941a4807d004e) (q (ReplayFast.packedGroup 6 0x141c734863e81ab014428380290d061a246e8864103920a0403e408d80a2035404642518c3e0eda119c0dd0d790746204844e80b72c5c3a4805b0466074414182b116f20ac415c82bd04de094419a852109c22d5c1a58b4689c313841a58b2c89c3148483d433585620ae415e826f04a241ba15fc4091bb10ac615e85030a96138471b803d057235b4137906f0bee17d430f85db0bba138c21a8df6849312142568f9d098a0a5c7fd41d18466016c2a58749162e000c0fb852309b22bf45758aed0bd22c4c13b8af90b1e074429e8b08846707943a483350ea22c5c02d85c10466092415f906e8493000c15e82b1049205ec56c88ef1532058456245c180060af415882490bee17d4141875b0b810cd658b874900b6000c2fb82b10bea0af419a824b0506102c2df875b8a362bf42c88b04866b1d2402d85f51d6a0cd23a8cb1700b619d40f282830a051d3e1f0874d89163c6235ac03d06451a6e70e831c846b08d42b4856713b908d6524856b13c5016e580874903ce016c34d9021161a2c4c2f38aec8467000c11a8b19163608cc563423595a208c411a8aca833b379c35a8316811b0144831403b811a00ec0ce45218bee17d4290893c8e930bdc58b44e1968213823a1c5811459016e2fb82b9057a09c4137853700b51a6e00185f7056217d415e851515522fc20b6c03b00c205b404646119ea23b94522418f81fa063a300c5790a3a0eca18ac02b062a01ea2f1c00b1c5d14362cf8ed689f706c428880371e2d13de10e860489e31b5c36744e98b5a122c78644bd88d611c426d4427a0024102010c2e900410fb626486f11a8e0e1a1d8c2851bb50e1e2568f0686130f44181c2e520d100c66328caf04222fea00ec4ad0a19005e24e8f10801f00743cb8017103a003c3ba8031090e0e1c379864f1ef20c0c3a8874d0592064482580f306121d7a181c017103a121c1c386f30c9e3d8c3e54031802e207400e8a0707620ef425680310f0e1e9424282cb098e1bcc6a685e31e4618042b0879306061e6a1c3c3b1077a005c264881c83170b248254021850a3a5200ec2d107da129c3bd82d107da129c0c586110042060c1c384f7003a12f40de8426897b0ec400b84f0884f13a427d82e91c75062e1d8818b07db008400783b1070e005c27484fb0b7e0fb4407861f07b611341b98427060d0fb600b83d9076109961738f9e8043008425082d1003a3f4a113c265058100861d884a11d9a060c1c38d7505a2008427d83ed0ce2089c34d8017097a0f6a34dc2d103060e1c27b801d05d606f416044bd802e10dc25e43ed89420ec46cb83a905a2132c205861107d913c640e83bd09921bc46a38f110fe10e2e34d86f282eb17447cd400f82ea003c1688295002e187c82084f109ee13ec2748b3f0eb62ff2007c19905a20ec4007801d1b26129c7aa80b907523eec308417582ea0b4c00e84f7037a0ec41de8387002e207427884fb0e9206141758fb1058217641c582190e861d9c3a7878a8ecf121c3e1474fa0860b948348581090e32bc2e7879e8e871d343a1874f02fa0b2439ec2e50e791d264b687f50f061d24171874e82eb005c40e83b102ea281c14a83bd0ece3ec454d47678fea1e0c3b34a9b8c3e13c427484fb0bb22a6c1b984450b7e2a8a54dc3dd060611224b6c7f50f0641a43a747d19b6e3642018c487006219443e847678ece1d0a3c1c7830f8712b426386f10de6351c3278f6d1e0e1f0a3fac48720b21e0e3c590170f05178e3278d4d0bc61f443d247df895a3ba23dacdb70cfd0ec600b881d12da410c1d88c988bc7180c54882cb0f0d14d62568f6687db005c30f43878bea005c238846b0c3e14d20bac4f709d215d200bc0170c3a05d200bc3ed002d035e1a28351173d005e3da84b7002e0a2427884fb0bb21fd465b40178f6a12dc0ba82d3070e13c427d82f905d2178c3fa8021002e05742788dc3003a035c8218c45195e2fec6f48c648f6b2a6c26d475b8f6a1f7c063875a955f360c7914aad85da06aa554d07f04912a9e7a28d5295472a8c5538d3d0bce3392553c5e50bd633b2551cceb1a8617a469d4307996e329c2f28cb486070c1c18190609543382c2058f52953b0a8414b820a8feb17443fa4a9585ce30e240ac487102925b61e8875a8ecf00c43b3489f878a227a414c6d10ded1f463b38f6d0fa1208e5e986f2903303fc83248158986368c7bc480f830612946ba4809850a0be2402c0fb02d11fee0fd896c8fdf12343c7c5b31ae11dee00e8faa8ec70b640ce449f859e1972126c2d704990c2618183090b7a127c20846b78b9e36047d4465d843a0a141264615843a0a14174826e8ae7368c264455f85ca30e229acb17162a35d2286c3c7098d127632e84c0870f12642fa8307061206141c343ed893205d60ba8822876316043ef438d85d63aba1c3c4b908f90c6e23284ca860b14bc74842a59cc60fc20c5c3a91b2505e625782df0abd05d6018817509361e5a0bac0310bf605d40bc82a5031613a4010800f09f620242208447057a0ac400185bf161a1e6c2658123051e092a152c1750ff60c146498b1702ea05e427884e90042005c18384fb06121104223843b0b7e32d43cd849b08fa176425c8cb702aa2ae4623418b82ea1fea0bcc1830f1e060c27484fb08821e6c2df8b0a82eb0c140ba4031860a0e1c018817582ea) (ReplayFast.packedGroup 6 0x79c632851103660bec5878bfb006201fc655825b0402158c5ef8a0b1b9a32442998e5f1c12188c10783e10d5a1672018cc65195e00c4749407b8002321c74d838103ce3194028802b033a0a0c5ef8cab007e39642f08caf1c0a2fea006c1e718ca01440008c87006600d46128279005601c4353807d00f631140af80e906ca32440468c9d0a061d7c006801f07fa104c35f8e08811b0004643851106e602340e48e99045232cc6ae840b1edd023633e86b90ca63a6a019c001190e0cf41a68c9d196e009e26c83da8003009c046800100660dbc5c64033804e00cc046cdff194900ce046803318c902363dd8001067a009c63b80d518ba17ac7ba8cb2806700040198caf06d232742c88541195500ce00083690b1e3272000c0271ab632cc2f580270002421462e400198ee00040f18c64800331dc0f78b8d00a214ac0648027008e2c4458981770812189c7828cab011a00cc1d3839b074603b40748bdf08ee31140e3800119221b0433b40c9804e2c4458981ef171a0d241a88c91193a05dc20480330c4e03b41cd83a308ed02362c88c9c8067011c20482bf0c4e047c11f83a70746066a013c7bb18ee009c6528789011a00cc64887bb18ee009c6528c251c6e101c5c68ea50692149c33c8c5c811b00cc64887bb18ee009c6528c25067a0dbc5c680531c7a149a019c7bb18ee009c652835b0066317475284070f1101e65bc8c4480671eec63b8027194a00cc3cd8b8c806701e43dd8c77004e32940468c6500660352046c35b0ce901e63dd8c77004e329461285290a563244632835b03be3a9c38d81e518ba31142098b8d1b66378c027816101ce095432a4033867a009c65281cf00a20d241a88c91193a01e40048007008639ac5ef80330cee162c0e980d1006100ce6128033038e32cc7c38caa80f30d646558027194a2c4458980790b1a32ba03cc53f0b0e0ccc27284250945013633a8c64804f009c014c1f31719009e6128029011a32745fd80dd004e01340f881ed03ce31dc62e8c6501be08bc03c863f0192374462281c906ca137464883470465023637c81f117be31dc01681f3171a037c0f681e718ba08bc6328bfb009a1be45ef87130c7e18f46e8858b0392071c26e8cab03a63e140184029811a00a4234408d811a11a60f68c5c811b02340f38c6486d710b4622408d8a2e2c44589808d193a0dac1ed80d1099a0024251402983e62e340148517000e0194622836d1bfe391c1938c2519660fac0b080e708d102360468ca503e62e340f88c770e420cf41a38c910e32137c6ff842d082632bc6128fdb18891c860468ca503e231dc0f98b8d0052014406f807d0c7a37c439081819b5a324206fc1671bfe3092046c08d17be02540c08591195502360608b0f0f4a2e341a880df0b1e02323ddc2f7196d1e960f78c770f3738dc3c4c5eb19651dfe65b876785ee31da3afc19d006a2f7c3a2c52118491c960038dc48b730a042d78ebb0525148e16c8fbe89470c9419383a307360fe423e447788fa3a8c266844a883b12c420e418f891a063a236c1030fdd10061a58724870709ec1c141cb88da072a0dfc1bf0a450ec617483b0850f0b5c1434363894616e216ec3631cd90b6e81489fa85330b4c7a142938586247a102c2990409072e23b840083770a4c0e5417587a203362648f0b0de1006e658821117f900563ab801500361d7c06683d105a60bc46c984f909d61e947e18576819b0bc41db401b85ba005400d87e5202e1eea00dc2dd002a13e4279801b05b60ba42c28175037603343bf83bd0e8906ee16e801b05d205d478a80c705e22ff20bac7a90f121f5424383d102e9006e16e8f1505a617d427c84f3037606fc6be87670b0a0f4458387c30f361ea42438f9b0b92006c17b82708f872ba455d8211160d1d9e2fa82d31afa0b7478a876705f22adc0f78a968f4b3c943b340cf858a3e5a00dc5d10b021f5200ac0150c3a0b4c338401589fa13cc2ed8583002a006c16e80cf0bea187416981bb162a2ff465b8cb118ce35f410882ef205e1f5216ec1850bea0b723d0cc7d0e4a32523cfc3d120d11d162439068819b005400d80cd03761ea43a287bb07a22fd463182111931198673a80c70cc11e6e2c087888f2f006c7e4479384363a3a309c4af0c251e2e09484188f0f12bc24284c48f0b12b430c4783814e06323b1c4a70ec50b7617582d31af9007e0dd8015003e06fc0aa82dd02b11dd662f8c79045e1dd23bdc7a10ad21e123bac2311fd91d9e006801b01691d7e0c185f505b235f23adc5e718f11d4606c8b8e85530aa413747498796228235ed06b10e6159c43d466f87a22102113c2eb097240a48338f5f030a17d41698f410c3a0be413582268ba704cc13e85d305be358a321c48b0c5511861c8846107e11706097820c8b4f16cc78642b985a2126c5c985a7099506b60d69029057116ee2d983f28b4f419c2908f5e801f12e4393800f035515ee33781a288bf04bc22f453d8052014455f81d48a4714dc2d382b08a43025401f800e8a0f01a46e24503993a2fec06e8b8c89ff12042624105a06a04147cc400f801e3542270c00f0c85051e0078146822f003c08b4335801e23aa09ec00f02790af6007857a8573003c6de4127801e049a158c00f09fd008e007802285070d342dd40d58a56014401480d503aa0a0c13f807c8507))) (q (ReplayFast.packedGroup 6 0xa0c1e1843d05f60bfc36486d106aa0e4405080a918921da2141c3c301ca10f421a817305f60bfc3fb876d0ffa12241ac88010506091c3c686d907ea31221acc48905f60c0417f8f410c1215842d48358878705cc3fc80e50786200a072c4351026039419a80e5083a0d8220fc3cf06a9107636d86690db21b24072843d02e6107c0c587c7083a0d5220fc2fb05fa1db41e7835286c3123421e82fb06020fc41f780fd0b5218243be424785f60c0412340e58f2a125c25b817306c203941de84db0c3a0f3c40040e586c2125c73e80f31892028421e817305f6107c11685a90c122004072877c883f10f40b986d90d92107c30e880106aa1df220fc497096e136c307882086c3125c73e80f3087a0bec180848b07e21b6436b86c90e52107c1b083550ee5107e0b98711083b0f3c3e343d585f60c0417f848f07a90ff6144827487eb1b44050839087ab159c355420186020bf410043af80b611f21d2c3cf0ff10e8e364835486d70ccc6e284e3000e0c921b2c2fb06023b842da8df886c305cc3fc435585f60bf403b835486bf177400040e580ee0bec17e80e506aa1b1c3254359871e13c41f743538a9e0d4a196c17310020f0417d82ff071e15ac3e7432b8e4a0c8a0e0c30105fa173c77a84b10381080610086df08310a0e24982fb06020a0a12cc49305f60c042d683ee82e709640b9832b0f7e051c83387a3025211040be882b091a0c0417e82ff087620b425886e108390cae195833506590a0e2d682831f4d0cd624982fb06023b3c2d68df8865b0cb48338129092605f422082fd0876209420e84b104021b7a196c2590f650cae12c87b30637051c3ca417384b205ca18bc6dd0da505ce3d9861d05a60bac83382f902e610ec11342f386020bf42e7841e846712cc0bf830105fe190c36f8232857b123c40142b98ace2a42158c17f104a08fe25a823e85073b14331424d849a07e20f1c62b03c5096621d844704b2096c3bc423f891608fa12dc4b306020bf42e7824d082d096621d8817096608cc126cd9b0e6e3c22123c5ad09160fba11fc2fb06020bfc2d68ec508c508ce18082fd025e10620f1c6df03c508be1678e06845b0fd422a83f68457098429e420f843a0932067c01d1b46033a100c2ff060218aa0fcc45508a6078e2e78416838f15bc06441b98972047c0d541b3874a2dc20d6c4851da63c420cfc5731f4d0076241801c833b0b64803418183020674463810311f1067607d80ff12ad06064a088ef01fa290200ac0150a41003e00a800e82ef00540d64147802a0ae209ec01509c1049e00a8146809300540244117802a045a08fc0150669037e00a813c81ab005415e40cb802a049a064c0150561008e00a8022811b0164728407d88ca06aa03dc5db000101e616b85c480a707ec0fc404f85ca12143cf404d87a20eba01ac5d1000100ce2428db71dc100ae2e78000802b00ac00a881e8057005401582d1059e0bd417984eb09f215d40dc8cad0ad21dec3ba87c48057005427c84f309d600ac01980351afa16142ba804d0f521a343d3404d88e21e5a01ac01509f213ac01a8575160500d60c280330ad21e9a019c19f00561d5c27c84f309d613f459f87db018e2aec55e8d7c805713f427584f905d613cc59f858305e21d5c00a857500561ea43d385810ad234fa015c7db018e160460740299a96351c4f98f031f51007e5fe875117c1003602a8091019500060068ca50002321c00f834f171a00cc3dd8c77003e0cf40008c87001a32941a08c91009a0d3c5c680630cea319472a8c251bc619dc2c58e9100f1007e0008c87001a329403d8b8d005600d464e87bb18ee007c31f8da51efe0cb41c08cab196e15e43038788803f0034000807b005200d41bb8c9d190e2e340158ca50e1a2fec034801f00a231942a3804e803f0034014800100f600d41bb8b8d0f7631dc6438ca504b23114216802b193a1c345fd807d062e057c0b38bdf003e1d1201accb70ece01ec5c6808d1922014c0008c870056032403e815f001a329429480d50d6637c47c18413005200d41e9844d0a4e17ac612840b196503560068ca500f62e340008c8700563dfc1c08035806a0f62064c00d194a0234648800100f6321c5c6859b0c7902361af802880ff0c6c0d5404f809e0dac6dc407b80f61624657407b801a3294014858f06ea3272026c00d194a14ac0264029801a32940008c8700522e34015807b1b4a3dfc1c082471ba2141403f8c9d0b1e37946578cab196e156438185771966147c2d981c918b901fe0148b8d00f600346528001190e00ac6d28f7f07020f5465b407b996e18fc0068ca50a9a01ec648808d195e163c03f408d8002321c0148b8d0056003465284df17f61c3403fc027193901ee35f8001190e00a41958b8c806b136465b4029805207946324029805200ce0f58c5c805300346528029192200cc34181ef18ee394c03c40338002321c01b800d194a14146d28dd11efe0c6437681c907020fac2b582290b6632ac09a8cb2806313d42bb40298002321c01b800d194a14140f78c7700521afc3618dd10d16072413e8e2080530034652805d1bc10036014877f08d2079c63280510002321c0158511006600d4612800d0c7e18f46d28dd11be22d240e48e99045608b403d8c9d00620d840c04031996614540008c871d360e0418c8df10b16) (q (ReplayFast.packedGroup 6 0x12b402642fd8606275217dc21d1dd908fe142823e84270b9c0bf8e75018e07ec76d85c904250bce2e8899c85ab16b46a7406b804201ac1d842bd8ad21a3a158c2ed0372025439342a587964072151cfcf0e59089e25c82eb05a61874213822684b7353414942479da2367c27f423f859e0874776814283ff18743de41f990463eba0f1c2b50c09050e33687351f5227cc088c5c902520082021c04303fe121c0be830105fe12b4746410d81f60a046b9401585d612ec00a838c81cb050c0724085810a03966c980b3816202cc011407d83f61882021c07d0f2a07fc0fc881700861dcc25680e51f62121426286f308721b540884043902e1214256830105fe04347468485098a1bcc37b86c90daa0bec17e81e300861d1c7e587af086e04420f1c0f303c60bec17e8aef15ea10241ad875d1f961ff20fcc07d102e1e5441081f902321eca0fcc759202e1f720f1c2fb0602120415284fe8383076c064417387ce128421b85bd13d2046c16a8e4b0821010e25d82fb05fa0e341758195012a06ac0938043085a31ea08cc4bb071a0bac6c98f53002b00540d54111848e1eda086c30105fe05fc2578e8c81cb12bc08c407d8f2a01f407281c1021a04443b080e5101a129c07281991cfa365c41380f301420f240b941118382200c03e81c10eb212ac08682fb05fe0f1c241823f1b250436072881b021a0a8c3ac82bd100612ac12d8194821b0a8c087811101ca078c088810d057a0bec18082fd05fe12ac7468aef03f22bd20f1c1e3104d0a8e3b2881101ca20bc24184ab078e0bec17f84c30de61b341c880ab0f9d096e1e382fb05fe08fe05082f283c7078c3f641f986b60c8a08cc4850231070603e81c1104207e424282a283f3039441780e5080a1fb40f18199104d078e2458364838301f40cc84a51ace3d4c07981e30546070424082e50fc1078e07282fb05fa209c3f685b3054607e418b822c80fb01f43b9411986020bfc0bf8e8c80fb1e5412d81ff03c60b44097812900fa132c25082010f6d01f6094812f047e0b4408c803f0f6e066c175807c847f04a409782d1026212ac1588e790f6e1d1c3d684a10216365c050831b0f6202c4011832d047e1322196c30105fa1bc436e8fc50b920a247b0431b85f60bfc24183c705e71314414839085630ac409e8812856304a4009806900ce0ac409186150fe50ac617d82fd081231ea12dc1ff09560bf418084191b361bd412d84c88507173c179425b87a21d6211fc3d10e8d05de16882eb02ed08ce08f8f9283c7078c0ffc0e51035078e0f183eb082607fa0f1c48103c507fe07282fb05fa2bd40ff8aee84030bac03e8e7c83ff0d6c225417385f60c0417f828281cb08043ca8233092e0ac40ff84b101ca0cd411f817305f60c040a38e7d01e6096c3d78747065a0fc43b583a30db1096e11984971cfa03cc15881ff047e0bec180817f04b61b4c1f84233856207fc25880e5066a08fc18d835306aa1e4424d8147065a1ec4119876e86ab0ac40ff84b1047e0bec180835502fe0d6436586cf0dba1b5c1b0849b1cfa03cc1f8436186020bf43c0878b20cd0d6619a82fb05fe159c1c7435583fe12c419a83d486a70bec17f88110f4631240a380a10f7e0e440bf825b0d950c6e0ff83350c1216a47a08561096208fc17d830105fa0bfc1f786d30db21b7412d86d1083205fc1c7812920ce1ec2158c23f09161224072833507d605cc17d882110061e5416986090c1e3d9467f40e5847e039430e82b106360ac430e823f06a60d543d14353847e123415142b1828e0d641a9823f07d6039415887b886b308fc1a9835589160a8a1a9c61d01ca0d4c416433582e60e943ac42a383c60a8c0e0432d847e0bec18082fd1cfa0b440798b7707e21b4c36e825b082e05fc2ea87ac86371e7419a882c84b70c0417f84b10c8908fe0728173065a08fc3ff882503323b343bc87eb04b620b42a785b90f99096e30e8aa0847f0cb418d8201047e0d5412d87b686ab0664766835506020bf42e781c1082e0b9c36e876b0f561c541408f4886ab31240b982fb06a618747a08e4b19110d4e12d87be865b0c6c10080e50f3a096c3c0431b84020c6a179c2810bdd08fe07284b1096a1e740a387b8840308040ff817d047e078a126c54f0bd908fe17e824d0f6508060ff85cf096205f4072817320ce04a410082f309261b8c364823f044e20043be841f0ec908fe17585090001078e18082fd05fe12c40f14201896208020ffc81701cb07fc072843d086a0bec180875d0e7e123407e83f10db619a40c5874a83ff0cb40ff83bd01ca10d425b87550e821d7424b814709b61d1c30e817f047e1d92196c1ff077a10d425b81730f2a126c6248e7d09b60284079861d065a0f043fe432d85f60c0417f848907e21b6436883970ace0cb2141c48904b30e4427883f083ff07fc36c86c901ca05cc17d82fd06a61d4a0ffc0e50e82039421a875d093639f407980e505f60c041f8822d091616a4304876481cb10f421a82fb01ca0f0c1418259100e1dbc1aa86c50daa091c408836103fe18243c88e7d0b5203cc116425985060f0c21e843505f60bfc12c877706aa1b1436683590f32312405083910726123c2b08f4110550d6617d82ff015212441c8425987860bec180835909120fd436c83f101e63b0c20e825906c1107612387a287eb) (ReplayFast.packedGroup 6 0x8ec256848309821bc46a3901511050e4e2ea8f1287130e1c43e43858a9a0e12100c0f3025208021c2c4bf0c3e14f20fcc389095a120c26286f30c9e0e4c1d281f9070a16941c28483095a131449586f31b421bc46a383f188223bd21c2c483095a13143788d471d821bcc1c288528733351c80a43858c9e0b4c2fa84ad102a3dec436886f050a087410b838510ee16f44f4824b0ab637221c2c6d50c9e120c1f080fd031e3ddc1c283f0871312b424184c50de635341cc83c70712212479188568713193c1c48f7b10f50e661d28483095a13143788d471d8202ec2b685a50af2176c1cc892a8bb717cc49845a5890612b431f84c48adb120c26286f30c9e16942b685db10921dc443d420f81e616f4107463f8de2351c379864f0c7d0e960eb83a483f312b424181d7074a170426286f30c9e3fdc1e381f88c7f3e5c31ec2971de90e964598301074918ae760862a8c733b0480a89328c5b177401545c185ce1702315d01512fd189e80a896e8c4b173c82446238f0e18866cf867e8c0719fc6c889dc88eb11d449442fb9a9a27f44948f4f05f62772250c5a9094117ce055856b17b9178613f82c3043603fc6ea45db909238fc436454d897e187c1e3854c87270f1c1c9457b825a09fc2bd44a1895a3dcc1238f4f133226c44c8811b093d11d671f89dc87cf17240a7c14f00410e2e11d88a913ee2564151c38b0991097e0fd825e849f162430f8cb083af075c511855f090229e41c3873b0d5e10dc44f84c883fb160461c41d7878a075c23a824f054602ac518848303f90a8e127847503ae0a8c444424f88ea075c43589d919d2159c49184c90de635347a78df3139216a42d689d3051e0f9c250811b086e093a151c2a31e4515b626486f30c9e15b22d2c86f073222722b6cf7b0732215a298c0ab1fe90c4e189837e89f3159c2b5897c89c30a0440244118ad602ac54e41f9890612b4181896f03f224420ebc3c503ad0e4e4298f7b10e9082605480ab1255075e24184bf0b120f6420881d70b4a138437886f31a96351c6d086cd060632644c2857d0afe27cc4eb8fa90186274402a812b0b9602ac2b58209071e0e4a208c11909921bcc327841108eb120c1814411926e3dec4e843138aba0b020ebc4830606239202cc05903ad090e1e88748821b0b14086423b87a213e209dc2430475039609d80e4845f0ba411741b985da06e20e5c4750395075e29881d686230c4c188841086fb039c00641fd87323c8c2b6845d1d7107362c08882808b0df40fe4041839a011402087628037006c63345b985d2202227ec74909f916ae0908c228a83120c2a0455f8b02157a2d2c303110516766aa8868845714c41154533977e314c0b08c2a865f14cc197459b8bca34ca2c8c2e900850d6606280c306b116362d989c28b0f1194720458589ce362a2c1cf73142115de7d488ce8853031c51841278fc60bac25d81850356049c04e84288aeb138c7444573890a120c4814563818e23522acc4870ca2412a288c511194d153625f8fc08a830f14181453f9c6202fa29ec4bf07b213e464f452b87a21f7a294c48112c1149e6a4864f0de613fa290c2a31d9d14461a08c928a0b00f46b2450390a2228c6a4888a89fb0c0c43f44fb9072215442180fb112113e61e288a889e712bc7ef44f1818e28aa275cea90a45138626484c5078e12bc4d744df9c0232d226ec5ad07e508ee001823a89870f1c47f4395878a120c2d685671be61ca4395872d0dae1b4435784c108ba116c1ca8f2d1ef911de2d98f110ba209f476543f588b61d3213dc27b0f250c0618d861d15120e44459896307a212b418043ed870e0f4482d43bb9fa6025c018c2c1047a0eec29184e700610e4618d83ed07220b4c45986710bba00041fa85dd00020bcc4b583d487db0c6c30e84a71b2e02841c888b308ee0f4423b83ed0cc228b21f6c3ed1311124e00980070245068673a80c7034111de51b901713890e5e30286f087230c6c25382eb1cfa05346cb814705a622cc249847700fe0e5c05880b30722037c1ed83a91cf2021429180671eea0dcc30782f703ed11de4598147092611dc1c8449387a22a2223bc31b072e129c6cb8e7d028e0ea46ef852288d3051c2264397828e22cc1ec839688c716cc2f942059b4208120e2c565038a08220e1c1c3038a1042002c1370cb20012105c0ab0ad6082a078c5a501e20fa219ac4870906257209cc21b04fa2d8a00bc4ad002d01fe09c810700fd064e162819286372a2c19a831b1165112e2738e7a874b02ec1d28be0866b0bf4225833512c5112e0a3896287870b441e144279c4a1bea1e1cd5f07863daa212c2950a1d107e0598d98883b0a540fb44199b063b8220bc3cf1f9910461ac836087eb17444f343ef8596091a1eac5d114290f0e2328fd0874b0e9405580a912590e964fc80a712b90e8e25786391ce90e5e53e83918b121d0c64c40438bee3772006c043001904160218104871f010c27d41d78086075a1b2c0430b550016021800486c3010c373435b80861c021acc0430c590d56021862486a739bc0aa433585fa312405088b3066a26244bc82cb0ad23c9c347869108a61cac301433581a616243a18bf9018e28b2196c4d919110bf617e8a8886170c2c03b854f06ad0c6e7db8a0085fb2a2c459848505fe0bf2180c6fd14010bf61e882fc85ff))))) (q (q (q (ReplayFast.packedGroup 6 0x3bd449986eb13d20a8414b821d050a081a15dc3d10991067e37886f31a8e193c49b8f6d13a6275431e904a829f0b3c0cf85f5002a12ec1758185029e21ac4259059095a0b2415d84c5043a1bcc0d7864f0fd2412c442414f830a0b3c0cf85f509760bac0a78f310fd1053e18584ad090e3d9c262837313a61bc41e8814f0ab2351c2e48a66861706141678015033e17d4175893909023dcc4998285045e1a5c04d8fe501a1067e00a888307760f4426486f30dee193c6a686c907863db40cf8f99206a2a446b089d3014203cc2b085a9086e11cc18589cc87870bfc49143bb93b214d449f40d581aa0f9c1ea43739ee6272a15dcf7310f907f641b88c3022b3d9c46c407f8b0201f2033c115111e07f408a8fb100ce01fc169829520820c041e884ab0b4501fe18d82210575019e08a81fd05d6061425f82d1084a187c2fa8f53094e01040a68d9305ee019c1e183ba80cf0bac0fe8fe105a201fc0cc8fb1097e02c405980df046639e4033844903ee0dcc6ff85870ac214aa2d1c115128a1bf44ef42bb924a0aec4a445738152029c4ee424f9292013449241fd849e0b941f6905903f9093e08a888f049e0b6417e83910a930f4482d9014849f12fc2c0824e8a5316b44a3451f9c36124c813405f8fc6017a119c23308f3407c73c429d8136008a0cdc9611ece27fa08ac19b022a0bac7a58fb1060208862438624822b0a741758f4b1f620c041488479202a1cec35784ab0b1214a414381150b7a27a47d284450bba402428f81eb0442090c0ef81ed02f62de42608549090603242b789588a53405439d86af10a612ac1e88529098111e61758f4b097e187a14ec2eb1ace11947f3419b8c360a740cd8479106212b4295838707a2158439d89e90d5e3cac4664479897e3b3408c844c853b0a741f68852853b066c0778ecd023211e406a830107ce0a72261c27f1e1d0aee2b4852a853b0a740e68897057622c214ec11114b21204184419b859e066c14e81d7002a232a14ec31b11963b342d184c31086211441f83c50539130e2b984ad202a1cec35784c30981168e766831b05ca12947c780f3120a13a448542fd802a075a0cdc2cf01de066c00a831b0b9e0bf21f3c2eb050a3f947b442fda09212142d1419b897e066c17e8967090a3dcc82483e71299066e17285a520ae12144b34015894a39f400a819a88f30bac79941af88f206ba30dc4870abd0b6e24f82da8c070f3437e45f381de23921eac5dd07aa00022edc5d10b9e296a2e9c63912c5170682b85a59c2a1bc22d1c481150e3b344b3456d8b5e17bc38a87170dba353438e445f8ba61a94780415d850208da005c00b000e05721c2c06d02a90aee1c286e50c350ad6003811c851b0ad415d828d04dd0e16258838485af0b9c2e7845e840f0b5c10342a985560aa2124c0fb02d2092417d456385ce1142124c2490cb511b62ee8a65000106de23686a1036d03de07b800480830b642538f290081069e4a88c61034d15362e78ecb2029078e15d81e2836f0b147094135894e359c7908f25026a382a0dac1b5036e1aa229ec56311c9148e25885cf1ade3674768450f85ce13a226ec4990c3a136a250c3e109b911d65578ef488ab3c242e787370c6609321f8c3c907e1114624485a6824f049c11344119ee2089a1d2c5cf11d10cf661d858106790e4e055856b074a1a3a1c5c90907260e2a201c58917f10e4e30e839287e33ba41d2c4531dbd0e4e2c4833519610e2e1c9838b0c3d0e4e1c58901121a159c4cf438b92160e2c46e8569107e3f64464814711a6405c471438b9216123c2bc8567071631240508393106a3b7c46c438b8ace0e2a1c9c2cb1e461cac3488f2711c90e2e05d8bdd071602ac05488c0871720c40578834866b1604472410581ce041217dc3a51c7d092622a863a841b0f444404111895a0b842ea839308aa3e72077c20d02220bac12481d7097e0bec253844d1d9a173c07742fb803a0bec00e838a85f7121c4ac420d83ae00741c88335095a13143788d47070e2892088c1110fce00744d741118222075c1c84111803a044410684508223007425681d7066a0442124c01d0806075c00e8a7b20ae1bc46a38ec10de635341248a570cfe2792124c01d03ae29ec82b86f11a8e09241c38a2884930bec124801d03ae29ec82b86f31a9a12fc30182850c3e143a17dc1d7003a29ec82b86f11a8e3b043798d4d05f6252c52b8d6b13c90bee00e81d714f6415c379864f05f60fc44af42fb803a415c3798d4d0cfe415c3798411059e0a1417d4411a0ae1bcc3278474849300741248403890a29fa124c4030822170400e90570de2351c3798d4d049110460eb83910807100c00e841108a3170482b86f11a8e0e1c4c14411880612b400e81d70223257408889b281df0b642fa81831b2606747e980010352025c07743939d8204c41c94249936e3bd42e78297094209221f8c9fd1ec622ba106c4870fce2462088c2e71ee63eb47ce820d14aa044452343a581f61a521c2c1310baa35ba19ec6730e76186a18cc2851d1507e670d8e19024500760eb84bf03f20e1425383a5078e007437a833b07e239f46c980f307b211442268ddf08120cf41f58ecd0a46326c63e85a318b60c6401b86bb0c5e067474c90551cf10fc61d281d70722120c2e0801d0de2351c3798da107e2189a1d2c1d70722) (q (ReplayFast.packedGroup 6 0xc44ba40438022277a018c2eb00623ec4180831b05a602e2018c0310332010c05d84ab097e0f6411d808b015e1bf45ec80a913ed02be0458043125625642b580ab07e224da045c0430176214c43a8043047622a425f83d9015e15ac5f28a931b8e07345f340438062066417584130062061400884bf044204fc6af8f6b051611bc23880670fc6387418e8e0d01be09ac16985710ade2ddc16080430192181c0ed8275037e07dc04583db048616c206fc28b0c3e112c05c82ab04e6151413740b9852a0be2018c19b0402019c06f8031017212b47eb83970fa22a1a05cc06710ee22ac44288bb05ca06b423a88991ee20e42018c0df0336061400885f51ea605346c9819d05b202e47b5809705d600c206fc0670402066c06f8a2b150e0b940d68f4f14b21c8c7b88d471dea0e4206fc19b032e08046c980b101be12b44ff8a2b03f639e4060864c872f0f1c53c420183360f9c1dd83c300ce08041cc83c7072e288a1ccc4ad0902130401986f1073228c2100c3e100ce22dc163852304021d321f3cfb10776066c03384a509020e441f08e7d01e61d340cf8a308777066c1dd83c39f620e421ddcf5301e6019c1dd83d104350eee7a980f300ce12040cf8882843712b4240821b09810e8e079874c872f0b9453f8d691dc1086e731878e8337086c1cb84ad03350e5e10d88b0850f18b4459421b843612b42938011111e12b40088f6713bd086e00884bf1f62086c09f828b024a3daa10dc4ad090213143788d470ba506de6a4864f0775067e17285a682f30f443da41258fc63bcc09284f6821f086c13e81b681470f4443a404f850e3caa008c10f02f208a403380110146067c29540118022043c7d0804f090e043c4f48561014608a40338011088a245c1e5854f09920a1e82f8598809f08a403380a30022043c143804f09560f9c26241799f420042051c2290022043c0cc80a3009e157c29e9058821f08a4033804f09560e5c08781790a6a1312087c011072e043c23f8fee821f08a4008829101460b8c1cb8531009e12ac20984bf1fba0e8c0878521011611221cbc229009e019c1cb8531014600447aa83c3123914f60639036872f08a40088f55014614f482c80c7072d14f611480a30a6200447aa8fdd10a506be23d81ae8a6b1bc46a39015014514c6243852b8452013c31280a28a433fe40bd44f78892022c0bd400d93e600344eb449d8a623fac4b94245848a39ca239c001187e1054645443987a222da213c2210bba00d447a44258d461bca202cc2702ce2e3a110c4130c5907860f0824a802308a400841918592121c0c8420d8aa2154c06440118022013c082806704420ba4142821d080a1814106433d8a7a2102110c011009e04140338413097e0884766844c84431094110833c884b186c45f44058a9220ca106c6f10cde1322088c2cf0b710046027810500ce1f9c088828505d2083407782cf082612fc80c8285043a0ba416785f513d216f42b7849f049601ac38281df0c2a38440088fe5037a1f0c1174111841a3b34088855f090e2452106c3c304190f9e3788d470c550f0e2408624867b0cf4462404f80ce041402789bb0786121c7ee88b287870e444b143bb8de6373a1d1c85710aa0fbc42443739fba215a027c373009d0e5e17184af034a19cc39d8d5486e7041403384bf01a616241b9843704860f6c64c8bf5018e07321b9c3730902405c45843739fba073454a430b8c6219fa15dc2ff108d083e434897d0a6a2482027c10500ce013c107890f10b2121c184420f841e0a7682c855e841f12b41e886fd123505ce0fd84270cfd013e0b9820f12fa013c42c420f937e0bfc432417382e60834240855e841b0fb44334207879a0e8a0fec0c7116d067e2428487124105e624284811385053e1e88864820b028c50740f7878a0832051c067029e028c4c284af05220b3c242815f020a0fac0cc819f12461f0443582cd07a2131c37886f31a96193c776821d13960b7c0bc80f70349067e24286210989041608289d310d60f440cf85211245067e1678405072a273a082c2cb048e013444240f780aa04140c840a3829e019c4c28a3101463d54257829107aa0ba410e8287033d028e7aa843902be03dc25784c50de6193c3788d4b08260b9c7b98f9d13ae27cc2e48055025200844998a130fa6028c4e540f7890e120449c40a3859240ec0518191005a03da0a7c14f141d06ee1e2849d1e11053e033814e833f067c24383970989067e2578939072e13fa0a7c14f033e12bc0fe871f03760ba410e82850c0a1bc43c384c907a222220fec83711b2013447641bb9432188c4e5419f931a216c17f896e829f26140a784af03fa067c26484c507a241620cfc2e7095e1bc43798d4b1a8e193c309861713e6172409480211266272c7b6887c829f3b340c18985095e17d40a788e709fe1bc46a385770ba2067c470414f930a12bc0a784ff09920f44442414f930a060c2fa86f11a96184c0a784811426067e14281e3045d053e3788985029e0a142c1414f8b060ba427b40d5890228aa033c06701aa283c1758f4b097e187c2fa8fb107aa0b3c10e82171ed60f9c0dd8ef3053903560338a0f00ce17cc4728883029e0b3c06a82bb0de21bcc6a3864f1b42067c10384871eda0dcc4ea821d050a3bd4776829713b2083c0c8420792460f0c49d8f11127e) (ReplayFast.packedGroup 6 0x122c250408389163bfa02ac48d2089013e16882fc806712c47ac401585a2005200ec381003900c60af80ee801b0da42514005801a0014019803113da10dc5004031806600c4027848720ae1bc46a38f0912e9003602780110066121c02a89df079612bc26386f30c9e414407a810103261bdc31a86c90de2352c162817d0a9e0b9c7cd8a9513ae00340da852d0b9615f406c835906ae36bc1b0400d8606003202ac0330115013e0198005033224aa026c4af009900ce002844500aa013c01984af1ece228202ac04f006612bc30180ac809f00cc0028199009e214480b8934809f00cc00283cb09921bc46a384af03323c1c49b40439df617447644033806600c42568f6710c900ce01880050332246a00bc85b1ece2442002c00513fe013c00b84af000a010c02a84af09020f447ee803313b1015643d80a30065013e021804f1b2602847a980f3094e0b4400b84af090200142d982e71e1a0e4402a8fd3011e020c27f8a9505363e74379857f0afa03142e586d501f20fdc4fb87c90621020e43980e7087e21c202ac4810b660b9c7a980f31e1a0e440838d930022010425784bf0166012c43a83d109fe2a5414d8f9d0de615fc2be80c30b961b5421f80f907ee0e3c6ab404f802e12bc240800500861314379864f1a9221247ee892280870014021401781160016002801700aa00c402782d1137212bc1e8804d146a3f7479a866080ab005c1e88005009e005c6c98055014219845154055809e3d4c0838d930022010400b800500622654161898703f60f4425682e51e0e16041c9873913621a6431a80b3042a165c04181cf0a961072027c031000a26e400b84af1ece258200bc8b1000b02bc25783ef000a10fc008801700aa02bc027831b09023f7452685c301be15e451485b30ad632a206fc3d105a2129426580f30435013e002843f0022005c70088950b8602bc2578055000a0c6c0a6889d0516037c2bc86bd115e339c1e28f2b009e34b410d86f10bd20dd407986dd200a35ba06fc31b05a2129426580f30872086a057c03100aa02bc240800501be005c21f831b095605e206fc2d1072a218c6cc80a102e6216a057c01700220154002803110d2265c4c681fb015e10fc18d40af85860f4424084ab0436130407986f31cfa3684252820b136d02962c0898480ab005c02a84af04b202940db801700aa12bc12c80a50586091c00b805509020dcc49f40a580223d9c0dd4055802e00c40088055014a0b0c0df82bb124102964cb8fb712250156434884710ba040c0a7822c802f02bc1e88005002e01547a980f30436029202ac3d100a9029621f839080ab12b479586f11a8e037a00bc011006202bc072848102be0f440cd84af098e1bc43798da10daa03e46a38d4b02fe0f4416182e71f362a5400b89f313ae3c240da85cb0b9a15f402a80c3026e195c1aa835b014a07120cdc0af006212041e882a3123503961e880e5095e3d9c4a240e589020a8c48940af8022001412c80311ea603cc432888f090216cc1738f0d087e22ca002c0310022080400280af0b8612fc07284af049e3d4412140e585fe26b2057c031000a08040d68d931ea603cc24080e5095e3f7427f86f10de6368436a81050f1e16ec07c83e307a2352c7ee80a102be1f5c00b8a951f36275c4f981c50a5a15f406280af026d0396240820e800b08042408011000a170c0728207079a12fc08285b31b75039600880050b8608041e681ad006203942d9819a845b0fd4019419b85a212fc30f8b771a66066c1ee8033094a116c1d184ca81cb0f344cb854f0615001610081ad01ca0f3424084af09821bcc36a86f11a96081c0bf8f5301e6057c08282c30b6635c407c822d061e0b9c00b89d713e606d400240e5835a3d4c0798201079a1204018823b095a130437980e50daa1e3c1c840e589023d4c0798d930142039c12685b30dea18cc072424d8abe260a072cf53020e364c1e680b301ca005c14a855f049a25fc2e48f608477120411d4201890213f410080111c02170c25f82438c3e32d2100c1ad00621204100823b048612bc7a980f30902130437886f30dea351c36a86330f1e22cc2d98f5301e6364c05080e70902153c23185ed04f209f42e4826b0abe2202135cf53020e364c05980e51ec20e2211dc55f02090806240855f10b506b61358011006208040db8011006206b4240823b122d06b6240885110c2222c1648103035909ae12c8481006200441358273072e0f3424084af09821bc46a38d531f5214b46a589d7018a0b0c379817f05ce0a9c4f9841302be15f424084c10de61b5407c80170b96153c09b804f0cae15941ad4397897e1122139c3cd05462512135c481079a0a8c240855f122109660188011090212b412c84c50de6193c1358d490abe212a135c0ad1099096642e81b7108d093e0268a44847712bc7ee8f671269083e184898084032504445898f095e3d9a0dfc4810206396c0d6820e8377093c42641ad895e1094262419b938611dc4d04191895e120c0dd40b981723c22002c0c3018a001207cc5b307ca03e47be414d8b6609f422f40e789060efc18680e70de6130422e845b04b1039e36686d508c1037e1c381048173173c76440af86b6195a056c4af090e13142af86f11a9627cc379864f090e0b240c8903b015a039c006cd4b02fe0b9c0da800c8117))) (q (ReplayFast.packedGroup 6 0x31c45c38167183d02a60a5813d072200c423440a3815212441e480a282d701cc033416985963bf4768402d859a0ae426b8ebf0e4600b46a581b503460df40d2403d86e200f4193415d843a0ba414285d703b609c2002c0051c690556002838a829f0014236414d800a094209bc005076d04ae002825c822b001444d410b800a22b2083c0051171041600289aa820700144494101800a21e207cc005140503de002896481eb001454240ef800a22f2073c005145d0396002890881c7001445240df85921e0a06acfe31ab9033e26c8376818b03141bb40cd880a31e2064ce0109f630da062c4410651030e5c780b782c2309a059c095016d02b62fb85f90191021604e840c8107020c4ca85ad132d020e2d7858c80db0e9c7564069800a29ba029c005112622f444d80831171013600289bc8083225442e850f112100c6020804d1eae283c0268f570082051c0cc8ec301e600c40348ec301e606640a38f5705ca3bd42748739132a1a64063805313c101a642e889105c613a2018c041009a01b40428199028e3d5c0348997147600c4527406980d20132042cf571e9a2932036c04d1eae0104447404d80da0014026406d800a0104036807f800a292a036c06d00e70014039406d9eaa22f2025c00514b901060258147000a012c114841304a21624020846d1b263c8409f8f6b05163e5470b8479033a095c0fb828d1d2e039c2244067800a22d2027c005018e28ba025c04b009e019c03f81991d8601b44c3407f80ce013c0258ec301e60664173874f13a63bd46c1829280cf013c0338ec301e6066402584b11e0e1d3c39a825b12ed019e80b806680db03cc3a740678096019c42d819910ce12c420c8f0680cf013c025806703323b0c44280f30a1d019e027804b18923b0c05080f3033212cc163874f057a21da027c005009601362fd8250809706640278069009628d44c685b308aa111c510404b85ca012c0278069094a39f40798d9901420664258804d1386019c4be404d809e012c0348d99014206640bf804d009e01a478487390d32031c0298a04809b12c4114887b0b3a0b0c39a8e01009901a67a68220809f001402584b1009e22f44e38a39141a031c03f404f800a065c2528e7d020e36640588023033208a4020804f131628cc2e785b3029a3c2422a8a170e6e287c1458633010a076482785ec809f001417284a51cfa03cc6cc80a1033212c402789c112f6019e78385b30b4e0b0c39a854d08b2081439e404f82fe013c00280c705ca3c2439c86991c6a388c501404f800a12c445c88791e0e0b0c2d98735009b1cf4102854c809706640258ec301e601340278a35131a158c514404f8096013476180f303320b9402789b708a2270a027c04f0096013416880c700ce2ddc2c08f3714bd019e02780c70096013476181071892028424d819905a2060c7e98fd10132019c5048a810ad60fc2033c2290b86104c2e785b318222b0479e8732809f012c0268ec301e6066445d88690ac622ba026c61d0269012e00284b100962a0c45e89c7147216041e482e704ba1c22025c00503323d4c079804b009a289c4c58563146501360028f5301e60b9480b89b508a22702025c0051172221c4568489033d00c606381a6803b01a40368e78802f0a0c38a87171a8e1a7414f8616802309a40154005800a12b400b801d0022037c0334017800a0044026803100ce08a40af801705a2042c2528d970166028400e83d51ed2030444183d101c500a6140816a800b007400288e4803b0fb414e80110b1200a40af801d00620b940338229094a00541688e7d1b2e005c0e686b1021602c41f58785016608cc39d804b17120afc3578c8309920f2c18a4029800a00a41c3404d9f62013a014c66f20b5005e17584a505a2366473e86b10a3d00462568029002201341f6801712dd0136056804d00520f440088391014a030c26486f70c6a0a9421b898081870fb401440ad805200441e884c90de2351c0528456809b00a40088005095a0134082898712de233c27f86f30dea1a7419d863301fe0b0c2d985e1050208dc4bf81690bde086417482891d6501361848481137100a600884ad10b63c1c39d86af029e1322008c01105ce03940678029009a1214518404d87a213cc056804d13a100a607280c3090e24dc06a8005019e0f4407280cd05b20d8c2c488e50e3e132450886f105d20a2430281e30052089474b81c08187033c1e880e5095e131c379864f018624dc00280f70209030e06783d1095e131c3788d4b13e60b9c61e857d0afe13cc06180c501ca041477580d501de001425f839100820cf44e887d90256172c0e18c5b086e0f6a06ac0cf01ca03541e882e7095e131c27986f10de61a7407a40f79ef2045207ac005020a12bc19e89d1145603fc40c82c314220a241748605043216cc0ae40ef82ea033a072d017019f220c447800505c612bc0bf8f070b021cd439c873b1ffa1a643398129034a0cf443a901303f63c6c44b821504320ba40e7828904dd0336077901701ee039406780cd1449033e08280e5019e06441c8893a81df039445980ef01ee0332077c0ef0062150441f40ef81de41640cc900c81df0b8c07285c1116502b621480ac81cf089410640e5800a075a06fcfad126d02be29d8274815b07f444440a38c92064a030c06102a9023e2ad84ea8117) (q (ReplayFast.packedGroup 6 0x51e03480ab002a255447e8a7709c204a40979067135904d6334872f00d200544aa81350c3a35e45384135845203d40558015024201a40c08c2681eb10d403440e3815623da05ec6690e5e00546bc8954815703d421e80f501c600544aa80bd058a013c174828b1dba3d3409a89ad13ea02ac10988a6826b08a42d78775196a3cec081c1df0a1902f6071813501ea038c0278f4d148a276c2b48cad0206362405e844b0bb20c1a09ac111009d03d609b80e381c6187403440e38c3e03d4034843d1dba187400a895514e2038c080c8611f6e25c2071c01512aa08fc1738100802b038c0a3801500623d3421e831a802b23dc0a380e300220b4400a8135135a05a630e8670826b00540b480e3026a12dc0828a70802b005445080e3202e02aa0b4c7e7072100560718c49014200444b88169134e3b344c785af0ff600520b4c0e3002225c462480a10b5a122c12f8014828f04d4071801114a2013c25b843d086a04140a3897111a226b44d385d104fe3be20a3ca5105be04d4071804f096e041421a843d1d8603cc25a857b11f2236c0b488fc820b187430784dc81c7004407180e7020904d60348147033e069c0ce8135034639c444541358e4600444d28d47033a04d40a38f09032e15e40d2419d834e00440a3849b1ace05540ce89a3034635340d6419d834e3b340ce849b1ace05540cf8011028e06ac6a68861035b1c7c0a18a5083573c8c2fe85ad13dd069e0cf8135114d06962e186111951067e62480a10022051c0cf41a3834606747668deb1479068e2fe8d910b5a28f47668a68833f067c4d190171435067e1f880aa828f051c09ac61d026a402c00a8a20826b126c5508135089e0f5c78f4147828e159c2b489ea833b122c2478a68833709fc2e884c31e721c5c22990528333099453640e7a02e039a0cbc43514d906060798ec30301065642682091285064e2b9888c82830504493414f9d4a40fa09cc5d114a103d621e804e80ff10d4191404f94a60d7a025c07f000a100a014c04b00ce01cc02780f7029e3ec4072813900ce03d401486ff01cd00a607d8737067600a421b8068809f01340259025009e019a0c8c2cf063101fe027804c80e701cc03f409f813e0b020bfcd95021905f679380e682f3173c1794131825e04c44cd41778b6625a20bac163024105ce2739076828305047c480a712a5052e2978e60828f29ac2b589f4828308247c4413d9146255c5348ce914e904ae2e8894e8193170c09080c8823f15c40e3402d859a047c25a802c824f315c5e38161186104661b38e1e81af04643d0840101ad047e25a8f5a82331e8408c834d067e2eba08ccba3068e33c208bc2811f65045618b8d6e8217092422982fa81df0a040774103817a35fa080ca7112aa29b46bb8a3e805b05f42b3802c81df12c42e7856c817716bc2d689e0815b039c055c0ab015a00e44c240ad802a28c2055c0151462162407789d1015a18741698a23015619c45088be1017604d438f8154815b162405680ef839a187465840ad9e82187416989d1015a24dc62483a90ce2137425b83d4815b3d042b086090b520b9c25a80ad143a0f3c22a84170e121d0c385864f1f4610d451540ad888e10ec47287e7145900e624c85f501dd00564e88015007202b4069810105a219c45fe8589059615a40818cb1014a13c425a8a1109163b1a080c0ad059615a40808103910a073442d848b154d02b62fd818520ce12e47af82eb1f9202747da85790896125c05683d31c060eba022c59308ad005600a8039910615a4022872b0c6a105c01c40459ad60a4c49b8ecd141d00e62208a1c802b0bc41658569002a221424587110e5218cc022803910b501162d690670252148c45981411ee220dc261887c80730734553401585ea0bdc1788015020216242b485fb0af22c0c6248ec309363f4c01c9031007e025c0228a1d088e048c46b8b05041a09146388ca90bd6328200ac2f505ee0bc42b485fb002a13640568039143a10ec08185dd0202312476181070bb2138c276855103b63a1c08581f7010e119c20f80eb04dd042e09d8684820f13d47438590820717ec21d802b80560c6a080cfb7126d02b624b906709723f847e48f310766399c22580bd0a3a380c056847c80730b2c2b484170e1635347688a2a802b06140698015143a0f3c26c8038817b138c497403988f6060c24b80bd0766395c3358039152e2cec54f8dcb16a102f658180bd0a3a040200ac18501a62c0c23d849707a6111c21d80150c020ecc080cdf7151d00560c28e571bde02242f1801511c903be0938f5e815315a42b389ce812713e44b98569136d014e35e8f41021615ac080401595862a5c0b08ad68023004408c80150af2051c09580a91f62055425d817705d640a41c68f7105a2045407781071fa211ac13f85ad04f6014c0818195051e38b409e4053830603cc0298093022e339c04d82448153004400a8119028e04ac2bc83d914fa325a049c183022e026c11c4011828e0e4401880e505d60e44018801101523ef47e484a90252051c049804a8153051c1c8803101ca0044025839102620bac0d584a9028e024e2ea83831d821cdc6cd8d6f01ea3b3403f4011828e03e40088e7905d606ac0a380050952030403e80e680230b441758391030602a4049847108ca365c73e803f023e025c00882c0827b) (ReplayFast.packedGroup 6 0x2dd46008c03182604f42f38c051c523052109c0370339083e02e832e8417082c67c420d998604f4662420b9a1a04f45db4209970604f4645420796fe050c63d401d8aa602f40b488a90aa605a42898517077a019c741837b076a081c28a84e3041206c4105820d20ba3a746df8675003a38a421a8865116212d477183fd112d08361de81f30359082e2d685af1162223c147880b1d9a02d2104c0670bf6138c2738443087a2ad4458831b0bb216b42e78d1f026a341a103c55302d214540338609116d081626c81ba834f073c0d38b7f02962e120d3c11f18fe05740d342019a622f3469c814320ba34720dbc1b7040204d40a18baa84032ed40ae8cf6836f2efc0db8c7c835b06b46888bbb027a33ea0ffcd2502ba2f020fec14b002a2eda0bbc177129107ee5c78c8903ef04f4649409f813e11f20f1c119037501e627784e3152601e20edcc5b208e00dc5d041ad835a33d40a18ba6835b05740d641d9828e2e0a0ebc0d7194d073e0d38b82838f03f407f891281f725a407d81c5949e03f44a441c3850a0b3c10e90031b1e07060f383b0837f185421983b0837706ec0df8c7f026a32320dfc14b028231ea039c0fb00e506ee6458c7d027232520dbc13d1a29062e21d80d70be101f646f80e50316241c83388d50966239419a807d20ce0cf20c5c0e5120e21040c588df0072242c07188cb1ad6038c46580a70072242c391872b1a8e1a4437d82a11de9062e42080e3119604a446a88df0316029c07188cb13e619b43278f99121618745f041b582ae3ef417584b91f9106c60b48840806300c41c8419f99fa344c09e8bbc813302640cf41a7992a005463e41a5834a069a0d6cbb3026a2eea0d5cbf3028e2fda0d3cb7f170a04e45c0419984ee06620d2c1a518fe04f464641a5828e005463d41a397ae051c5ed419f873a0dfa0cec1b10a5e015c2ab86830d160d9433d419b896e1fa2068c0d301a2019483341998e3609d20cbc007064d06566398b8902ca310a0c9cbc31a4e050c68c418f9a7a34d42c78d408317178c3358352830300c421e8390802b0d3c00a407580ea00520b4c3cf002905761a6801482970d2c00a4147869200520a1c347002905061a28014827b0d0c00a41398682005209ac33f0029047e1a8801480a71584029410186da040202bc0570295045e0ff816a81e310c4078403d8a2e00f2086c0130569042e2f185c680f3369c03c860a8203055422181dc81eb0c4c23e407780ee0052071c0e30876005407a83cf108103d607181550876005425b8105086a237c48589050a9e15a424582d481c7038c12a842681c7312405082d111e2038c0b4890a81c7004446a84b511be0b2c2b4868f11c9022e274808b0b5a122c14b86d71de101be2a3806f096e36e206fc1930329035e2a78014817b0f0400a40ab802a144464440a981f603f44f0406986ee035c00a404f861a005200bc2810b9e12c400b403385c2066a00ac069017a10d403480bd092a02a425c82eb006602ac00a895501be013c81a80f301c6016c79882eb030a0fec16d40e3809e038c019801512aa222c7dc89da81c700544aa8033009e40d405580fb107a3edc46d404f80d202a401c831b20ce04a4055801512aa23f40278a450502173c085404f80d202a406f84b9017a0bac0c282cf051e013c798805b043a40ca06fc069015200e4019801512aa037c5358f7b13e9037e019801512aa05047cc4035885e00d205ec069021a02a606f80bd006602a400a85028153037c03480e301521f9c21a88b281bf01a405e8033015600544aa80f50302037c4f78d4913b503d607180bd015200cc00a895501ea0b9c08080fb0fce290a080c01512aa037c4ed811713e102f605e80a9006602ac080811f002a255447c883d1f46236a08fc2e7096a01a430485b71e8200cc00a8955026a03f40c5818f05ae15ec5288139023e05744f84139802a050209ac033002a255409a8a691ef627ba09ac0690c1216dc7a0811f0e3e1f9c528815d14e5040605e80a9002a25545388101047e2942080c01512aa29c416680ab0e3e3bec79788f8817b02a405e8111002a255411f80690c3a02ac47e87e7086a29da05ec0f5009d02a605489ad002a04044aa40a9815623440198069002a255430e80a9131e1bac4d3818b12e102a605588d1006600544aa82c501f606344b880a710c100ce03480bd006602a401c898f00d200cc05480390156234430485a90c3a198c36b865f1a8e00544aa86eb134e03f424683f308b63c1c4c040a9817a28fc32f8d470c9e3ea40a18138806700cc05489a501c602f432f8d4b0c9e01a41328435035a290a054c03301c602f4327801512aa02a439889a7035a2902054c03301c602f43278a45035a26b2019c069006610d409a40338cbe1b74034831b20ce04a401980150152125424b813c815301a432f831b0b9e419c09486dd0962106c1ef8d47202a016c25c82eb030a19a4397847d1e6200544aa8a2101522a4209ac069021b419c055844f1ee210bc01a8a50817b04d433186330d3e0cec03480ab002a255405e81470c1216a40cc822714a2294c0cb827d021a098c47d419980d2198c19d8135017a051c30485a90c66197c6a380ab0822065c0cc8f0911f5066609a80690cc60cec05e8147015618cc30485a90822065c32f8d4b0331065e46882831351)))) (q (q (ReplayFast.packedGroup 6 0x1208bcb93000904266248004820f0a6400241059dba0012081ce27000903e625b800481ef133c00240f5899a0012077c4350009039e221800481cb110400240e1887a0012067c43b0009031e24a8004817b111c00240b189720012057c61d0009029e1e98004814b136c00240a189b2001204bc4d30009023e24d800480eb12640024067892e0012026c04d00ce2ef40a58bc480cf00540ae8d28809b340c5d4811f19f9012e77b8004805305a405e88a8800b019c073804d000a0044014402b811e31240508075015a06840088589014a32c4047802b0b12004405284d902d23262015c18300220b44025808f18923b0c24d80a7015e00ac17486710512041c22084cf012e01ac10e81730bb216fc276824b1d0e04ea015c02b015f10ec04740a78302023a03ac04b029a01d40c080e280eb01dc21d807500571774025802a80eb01dc0af8c491d86126c02582d10022060c174844108760a2417c84cf012e0874084806b02e63cf46d5824b000604ec23e837900e9025e01f812303f2386c07680eb04de07a4133847d0aba3a1a047c14d0097012c09b81811e4a364c04b83a90162029c04780ad00220bbc08284b702ae038c2c08589032a07cc2ee85890bb6063a047cf53094e0b44306823d081617d40c18117011e0b02053c2d10ce1025e02582d10ce2012c09b81811ea6364c81884a705a23f4c04b8f1d1416038c30685f50022060c11e815305820bbc0568581032a00ec21d839102623162025c04b0022034a025c61d0022012a04ac09d012a36c204fc189030e008a040cb7703ca0aa200ec01d00ae02bc2aa40739bfe05ea02bc01d1b1d00b645482cd1e7e1ca431987231a8e015c016886480af019c833812900ae22cc7608897006e04fc44780ef02a9015e0338fb11ee2055444b85d104fe062a016c2e7005900160088067018e02040398057014e0bb40b580050b12027c6108f311ab20c72063c0a70022015c176813f1abe06a423780050b121f8c34d809e814f03e41448561002203dc03382ed0592029c06380e5027e06a406080cf0d2605f2067c6670c6e06347f980e0818f004407b82c90ac2019c05380c70cca1a440be40c781ee01cc3c1403ba04600ea04fc06707b229f464c408f811e06f202bc01105da05ac02b813f1f620a2c09281a881033dc403e40579ee2113201bc2cf00ce0a1410e803700ae10ec040405780ce00dc21d803700ce044430e81c300ae10b42158020806f087414282cf006e020404f4037806e127c14282cf1d16019c088861d043a0ba422081030b29031614282cf03d63a2a04fc067022200dc24f811b00de081202bc05700cd00de03381110c3a087414282cf006e070c037808100af15e435e80568103374c81f405789b2015a037c71b037d00de033811109aa0b3c14282e9043a019c088861d010215e435e8b0300de00dc0f681eb03be40ac1d8826d019e031419483ff09a2027c07a406f843a0b3c17482c102220a14207811b018e13940b9802104e2072c0de81e5013e01bc067411b83ce191c1d840c7843a0ba4088861d050a031c13881e51b6a033a063c4411b55020618d80670bee000c12585790d7a173c6558173088216fa03ac183059e08bc04b8fd2806707340338f5702aa3b0c08d80f30022219445488b1096a0b9c03a88b7022e182417485a90066225a03ac4890b5a186439a8d4d1dcd01ce03980f680bb125c7334059803a155202bc05700b2345c09a8d2480b3052c09c8d0c80af3404679814119f1014670080c7010500de156822e803b079c00e4027841231f200ec519003a009c62d81f10a2e144c28a855309c6014466e8cf91a5a331c01b8e990cee162c02c833704a6301c6c2805680b30074013851300a2145c2a981f3041501466c28519003a009c62d81f10a2e14542a984e30a02014419b82531d3a076c02c805d00ae2ffc604830517dd01766608cc91c52074a02bc0571772337c7078e291a5d01663418dd1039201746708cc119be2ffc6258557042201647148ce280bb08c464d40518a3200740f885170a2a154c02886831ba207cc0ce405183e2007428b855303e60174028807480bb08345ca405180ba2eb468780511c1e14bc0ea819f1d2209540fb8c4e80bb01743778e21010209540cf85df085e2dec09e8c4c83ef10bc2ef41d38bce332a0cecc5b03b606b474c807599aa336409e8b9a804f07cc0f3855307b6136427181f10aa60f6c1eb84970a32145c2898515004e094c0ce81f703a62eac5da8b9d17222e6401b8e990cee162c3778fc716f9009e0f8855307b6146428b8515004e01d20fbc215179d01d603a81d383ee0cb203acb751732361410940278a2a07c42a983db20ba10d401385131d0a146415984de804f01d401381e718cd009e2a9802680eb154c0138074833b027404a83b880eb138c2a9819d04a62fb428a81f10a32145c03a81d303e62e745e68bab17222ed401b8e990cee162c2c08e5e83a707cc5e7407580ea074c10acd09027a34820e9c05103a6335c65c8cf71d3219dc2c580811c42342c12a858483a7014409e8d1d19b632ec2978e990cee162c2c081d2833b154c5f685130a2a07c428c85170a0207cc0ce4213973a2f345e78bab1722015c01b8680833b08540ce8bcd179e2f2c5d582131721067603a8cb5196232b40ce8c5e842b) (q (ReplayFast.packedGroup 6 0x2162a5808d0a86016c5df8ab317a2052c5d5802500e317945e7402589c613bc00584071ede16fc227832100ea066c1cf8ea2800f001c5e38c4700b214ec29c853717322ed40a18261082a0112003cc47004a34ac0428dff1856001c68a80571a6a1ba429d8707199900960128071010b06840db4071801606c46238dff016d00960ae800b02fa00940aa8e9f00e100960ae817d011a002c62380250e36074466880710a0e3b647268c0d1a7a080410883a4804b2d84046805b01f203bc2158421075a3a9469e83ab17d632fc33a802519a2142c101822a80fb002c03e4019807e006405a4081909e00b444e4055822a0152039c1bb014202aa036c13b063501167108e43041d00f62d78d911d7a0a0a018c841112e04b4432401f859e04fc09b80652021006e17b80a48027015c000400b81c202f40058013004e07cc0f140138016044c05e801303e602ac14a8113002605c405e80e10e360b74283819900360f52009c0f5012e002c0898295017a039c0708031034a1c6c283813916f238a4098801304ea13b40cf82870132007a018c00b022602f4006c0590a7207ea005c295017a039c0af800b0a4a025c07a8031001a01645f681011ffe37fc0f384ef015a0e6c0bd87e31c061f0c23e400d81ce02f400581b302360a54089804500e6170c018800d027e0bac5bc8153024e0212006c0e7017a002c0d9811b052a044c02280730b8600c40368ea501020abc006817b16f2034c01e408181ce02f400581b302360a54089804500e6170c018806d1d4a038417c8b77056e00340bd8dfd16f200f2039c2cf029d00f65c780850566068c0d580d91c0100c60738113052a03840b88df7010236140878cb08017039c14a800b007a38dc0188ff08017002c05e81bd052a01ca005c11302be039c05e810500ce029405881bd052a03840b8804900ae3ffc0f381770015044e05e80e701c202bc0508181032e051c0b880491ffe035480781130fc62db40188e011935051e07080e7017a02840c081970602064c6fb8173028d064e07080e7017a0a540508181032e01ce03980488303028405e80e1004e046405e80a1004e05c407083010376015c0a3c03108e5009e01381a1034d041608081b503720122042cca3191e051c5c74031817a05a40184045855640f2018c04501c222cc018810510a5011607080451165003e0238185026e0214007409b813603420bbc2e904e20aac5bb412582ee16bc294410f8bba00042e78742808b02f405788b701ae073443a85690089041620985cf020a223c08885dd0b1207346a04105821e173c2098181020a049443286b7116d060644b85dd04fa33b2087c2910516223c44b810f01ce22c206ec48f091222ea048c1ad1ffe0372024c0910301009e02480268287348c69a814317a1063e01688b6812302440a1811f1919060664581d9192905f65d5811f1a090506722800c82732bfc5788139002a2bdc08c8a96826b071c4dc408f81622ab202ec17d0302017201dc08f029a0b44249803a81f7071411480ff01f500be0178b8281db22ec07e885681bb035c0c940db870a055c1118f46818f02845c74091970a05045c0408d812206a40468143178d02466958d15028e2efa046c14103510126103813502ba2e02017cc1b02ce31b2012c049004a00bc5d88bb702822f02017c02f023e050c68b402f9a4a051c686400d8a4a025c07a8e9f008e10241d3839b001a067c273802f01da03841f4407f90d200b44234049814232b2017c04701da1c3c80d4025804a068401780a1179600540508d36805f068401281fd03fd009603f80d7009200bc64080910cea333c58181bd16f238a462a8cab04c2023434186871ba21964063841301f210840778e33075a3a946168be9197a18a4012850109c607246df82290925031e7148cab0cea333c5bc8c55011a1a243208b03018e34940cb85070812302c61680dd1ddd02466408007a0ba372c00380ef1ffd01fe640836b00fe001c6df84e301de0c82024cb5b168a145c024402f81ae2e945e085170a7200bc7c68324805f14e428b8aab160641746e5867504a6001c5cb8b73064e063c1cd83a1176e2dbc06d835d012200bc5e441979b8a065c19941bd81c2039c0988dc5032f138c0cb41b982aa039c070832a818f025c07a839b018e067c21080139b8a0ccc0098fe8836b0dbc35a413d9a16348c09e8bd08353346c08f8bb4818f031c07a83f9033d032e03a80ca834314e402c416182c2346c67b8015176905860b08139028e2eaa0cfc52508f905865e3813d1a09049e3ad800080e301c4299811f024d018e0318b79014200a40cf8c8b1706051c76a8c9480c700a403180a1187e05840cfc50503e606ea0b0cc8b04122e0c63e81471d3e325460d81610201018e71480a100c60c041b58e1f20ba173c0264063805202840778b71033e018c1988059039d067e5498dbe833b178c6f641898ce20ba46a2409580ce06246bd4005812a001202ec05d0009066e6d48004831f066c002418d836a0012068c0d100090406080800481c7038c002418b9d06001203fc07f000900e601c8004830f13740024183865a00120c0c2b1000905f60dc8004801f003c002416b897a00120a9c509000905367618004827f419c002413b8c12001209bcf5f000904c655a8004824b3d34002411b9e82) (ReplayFast.packedGroup 6 0xc40008041003e04ec01180330106308c0188001003e008c0198013008204d2019c2cf0cba0012011c0010026010400f815f08ce07bc09082cf000a08740f086148043033c002401f802e033c00b80e5004217742cf801f0046151430a40238042007c2ee800108ce031200fcf6f003d0086000815f00660014174802100c2088c14481e504e1008602080010066001400b80210b8601d405780228083039400b4033819e005a00fc5c31d520b4c05780ca802f07cc020400586be00c40bc40018092000400280cf027e057c0c64001802200e400b80e50001005e09b815f00be04fc00f800502be033c7de800d81a204da002c13f026e051400b800d06de001200bc017026d007e0af8033008a0a3c0f5804b01de007a025c13f032203940b640338066012609b815f00bd00ce00882eb006604fc0af8089017e0114167828f03d6087c74580cf02b1011609b8011016600e40088579046a037c5ee404380862e3a00dc0670035010e0508b828083035c65380a1008100c601880ac8083035c01e8c948037029c00d400180a20002007c087001d00fe0438094807b05a4000403b80ee000201bc08702e900d624e80008067021c8144031a02e0002016c0871f9100ae7db80008053021c0b14023810e040a00ec0870b41006e04380a4802f002c02f401380560002001c0c7004d000600080e50035000600980af0036000c0058155115203740008567005a007442a85ad0bfa1ca431984c3010200dc27d808b002d007600188a90002159c00980af01ba006c00581550022053401980f31c0217f43948633019e22cc14180408003004c057801b0006002c0aa88bb0002004443482d7002f033c4594001802602bc42b800300160554076801b019e000445980371c02293416280168027006c0728003000200dc08380030036039400080370016004c08482d12062012a009c01b01ca004a00dc0870006006c1eb81868037006c4598003003a008c01b82868047000c00581551152008c016848f007a2132011c003031e215a00ec0d7003622cc001800b02aa0044019801d149a21a414080b8803b000c00d8011006622cc00581551152123c01e87e710b9006e0778413000600a445480d70036018c0508023003a00c402b805903ba14ec01a804f117600b442a403599fa33bc66185d1008900c6001802900a6349200ec0ef0036028401180d7000600a40058155085a068409f801d18a201fc09680808047035c0018029001605340848033007e170c700803b1a4e0684048401b81de002c0018007085a10bc00d814d05a200cc074804a8037035c001800b02aa006c02c81dd0a760264040827f0ba233b40fa813c8037000c69e80350ba200dc040401380160322001c001010e004c05380670036021c00980a7030e0394011807d1166021c174800b00ce21d401885a91c02127c167821d035e092c0018f8103be11f413780f1076100c62e784b1006222ec16b8869011e0044094805510ad00c62b482cb0bfe1c8c6a390150159004e01188b3096221d400983bd014219c416980ad1dd215a445b4013804622cc2e7805b0026023c03e808d1165004e03880310086004c08c81a10672150c0264013802601ca021c087030a0c7c1fc83ab00b900c614482e90016036c0ce80130091008e06780d70086025c067805b006202bc05080230039010e067805b01ae03bc01880af0142008c00e800b051207342c481950076079430a401d819e0a2400e828901de033c01a82cf043a008430a814f085607940344035801613ec0214023810e028407780cf029205442178423083e025401180af0016026c27d80350085026e14482e9059e0874530814f035e38e40c54043801638042e18121185d00d6057800b17da03540e08e0102420734619403181de033c0058111000e05240a8842f083e048427d8c3100b214ec04c4015885e001a000c015050e002c06780d7006a00c400085d110be010c41d403180ae00c46204035806a225a00ac00b027e00e4008828701de00542178000802b00542e88e77113a1cc441d404381ae225c13f804280f301d403c409985120622035c00b00d5025e00580e280f714940b5404b8096045c01f812280a30144114807b01f6170c00581210b66308a028c22900f603ec2e1800b02422a044b48281092201440bf8c290512298a028c229150225a405180c1015a04dc028407b954a025c11485c312b6049414085670132025c4ad8567045204942e18ca90aea3adc095807a81330a242bc8ce6812f16d407f82290b86002c2d54087812e03e4043831b05a60c04338409781f2021c03e80b113761c7c52d408d8fce2192043c0f900fa1f9c04380f7022203e403e80b113260a041448c78810f03e43164085859e04dc04d821680e3002c22740258016055c623800701ca26e4097813311e500562e88898801b02240438022800f075c0f98c470016001c038800d0282009406b8ca702b6068402b853b066a30d46698d1d1a821c1c5e6400d802a00346534015800e00545c7407180b2075a00ac015030500960618c46800f001c2a5808d004a025c5df814b1756152c046800b010a113c2158bd11b7e391c0384097802a047c67f8e291a6a17947c58d32810b03bc1994025800e152c046805b0a86021400a811f19fe2d6469a80250b35))) (q (ReplayFast.packedGroup 4 0x1cc452640038006001e01d8001007a010a001c0cf01ca001c0018009000a01ac0b9821d050a004c16780af02be2a346d58e110496077c30a4009802600240af80168013057c0048013024100260048047000e000405080e5004d00260af80131ab204340048003000e001417480af023a027c07580e500b60a2417a8029035e007a004c00302be004c0854003800604fc09b801102be03943f180be800704fc008815f000602fc004800c8007000c02d813f01d204dc032815f01de02140ac400385d6016c008815f0242003c01d80010005001e0af80150026001c0c2813705d601ec01b809d0059001e00a815f00260484072801502be004c00c810b000d006600a815f0026005e0778120802b004c00a801701ca005400c828502be2a340b7813f0009006600a801701ca008c1679041002a057c5468e110032006c00f8079000a393c035401b802a006c00b4023859e410400a801702be04ec0728a8d0032384400d801f8062000401a80930af22f545b7816517c5005e16780710812102c147806d2082005c02b806b0009005e167828f208201c41f5807300de009200ac2cf002a090482080cf1ab603bc000815f000e14fc21681c302c1005606780ef059e057c1479041002a015c02c853b076214fc0034015802a2a8a000c017019e) (q (ReplayFast.packedGroup 3 0x18b2000c00100120014067803b007a2e0a002c003000900260018021077a000401d804280070024001800101ca0a2406680030002028401e802e8013002401c800d0b86000c0008289001e0a0452680111716059c611401180060534092802b0175003e2e18003029a31d40928c17015200ac07d40098012003414480311372003c0018c16801f00c4001814d038d003600182cf050a064410e80110019002613c800f00620a044dc8003029a244c00480fd00ea046c09d82d3015e2b54083851b0b8a00741bc8590801f003c008c0af0221003e10e82cf00063a2c006cfd503be0ec2004c031050226e4001814d1226) (ReplayFast.packedGroup 1 0x4005807d02aa033c001813f05d6016c211803f0059000e000803100162352000c0010072001c067831b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21650 : (runProg 6 (evenMask 217) (s21650,get4 s21650 0) p21650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h63 h64 h80 h84 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u84 Z1232 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1238 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1244 84) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,(R (R (R Z5482 u39 39) u86 86) u103 103),Z1102,Z1102⟩,⟨Z2172,(R Z7127 u64 64),Z2172,Z2172⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z167 u20 20),(R (R Z4817 u72 72) u87 87),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u60 Z1429 60),Z5800,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3498⟩,⟨⟨Z476,Z5024,Z476,Z476⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6328 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z7754,Z2522,Z2522⟩,Z3767⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5225 u87 87),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1924,(R (R Z6784 u16 16) u80 80),Z1924,Z1924⟩,(R u63 (R u56 Z2796 56) 63),Z4123⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4643 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1287 93),(R Z5549 u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2217 108),(R (R Z7198 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3317⟩,⟨⟨Z247,(R (R (R Z4860 u39 39) u72 72) u103 103),Z247,Z247⟩,⟨(R u29 Z1474 29),Z5992,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3570⟩,⟨⟨Z508,Z5071,Z508,Z508⟩,⟨Z1759,Z6416,Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z7795 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3868⟩,⟨⟨(R Z745 u16 16),Z5256,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1957,Z6840,Z1957,Z1957⟩,(R u113 Z2927 113),Z4182⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4743 u39 39) u72 72) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1349,Z5610,Z1349,Z1349⟩,⟨(R u108 Z2279 108),(R (R Z7301 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3357⟩,⟨⟨Z300,(R Z4906 u86 86),Z300,Z300⟩,⟨(R u93 Z1499 93),Z6160,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7580,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3649⟩,⟨⟨Z545,Z5117,Z545,Z545⟩,⟨Z1821,Z6540,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z7851 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3979 u72 72)⟩,⟨⟨Z883,Z5293,Z883,Z883⟩,⟨(R u56 Z2042 56),Z6869,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z2994 u124 124),(R (R Z4313 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4774 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1380,Z5688,Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3452⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4967 u87 87),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6260,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2505 49),Z7709,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨Z567,(R (R Z5165 u39 39) u103 103),Z567,Z567⟩,⟨Z1850,(R Z6670 u64 64),Z1850,Z1850⟩,Z2734,(R Z4031 u72 72)⟩,⟨⟨(R u84 Z1018 84),(R Z5436 u86 86),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z2084 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3050 u124 124) u127 127),(R Z4395 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),(R Z5492 u86 86),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z2177 108),Z7148,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3196⟩,⟨⟨(R u84 Z183 84),(R (R Z4824 u72 72) u87 87),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u96 (R u84 Z1444 84) 96),(R (R Z5823 u39 39) u103 103),(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R u45 Z2334 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3505⟩,⟨⟨Z491,(R (R Z5031 u39 39) u103 103),Z491,Z491⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6336 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7767 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3826⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5229 u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1937,(R (R Z6789 u16 16) u80 80),Z1937,Z1937⟩,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R Z4134 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R Z5557 u87 87),Z1307,Z1307⟩,⟨(R u108 Z2222 108),Z7245,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3321⟩,⟨⟨Z262,(R (R (R Z4868 u39 39) u72 72) u103 103),Z262,Z262⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z7480 u16 16) u80 80),Z2382,Z2382⟩,Z3589⟩,⟨⟨Z512,(R Z5093 u86 86),Z512,Z512⟩,⟨Z1763,Z6496,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z7806,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3876⟩,⟨⟨(R Z771 u80 80),Z5271,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1966,Z6846,Z1966,Z1966⟩,Z2946,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4753 u72 72) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1354,Z5623,Z1354,Z1354⟩,⟨(R (R u108 Z2289 108) u124 124),Z7323,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3393⟩,⟨⟨Z314,Z4912,Z314,Z314⟩,⟨(R u29 Z1508 29),Z6184,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7609,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3656⟩,⟨⟨Z554,Z5125,Z554,Z554⟩,⟨Z1828,Z6570,Z1828,Z1828⟩,Z2626,(R Z3984 u72 72)⟩,⟨⟨(R Z907 u20 20),(R (R Z5418 u86 86) u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u56 Z2046 56),Z6874,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2999,(R (R (R Z4337 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4782 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1402,Z5754,Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3458⟩,⟨⟨(R u65 Z434 65),(R Z4973 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z6298 u16 16) u80 80),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2509 113),(R Z7729 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5176,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u108 Z1855 108),(R Z6708 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u56 Z2749 56),Z4051⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5449 u86 86),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2133,Z7022,Z2133,Z2133⟩,(R u60 Z3061 60),(R Z4404 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R (R (R Z5524 u39 39) u87 87) u103 103),Z1167,Z1167⟩,⟨Z2187,Z7170,Z2187,Z2187⟩,Z3209⟩,⟨⟨(R u1 Z195 1),(R Z4831 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1451 96),Z5958,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2338 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3531⟩,⟨⟨Z498,(R Z5059 u87 87),Z498,Z498⟩,⟨Z1729,(R (R Z6342 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u49 Z2532 49),Z7773,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3841⟩,⟨⟨(R Z694 u16 16),Z5238,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1946,(R Z6805 u64 64),Z1946,Z1946⟩,(R u56 Z2852 56),Z4155⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4733 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,(R (R (R Z5564 u39 39) u87 87) u103 103),Z1322,Z1322⟩,⟨Z2231,(R Z7282 u64 64),Z2231,Z2231⟩,Z3331⟩,⟨⟨Z282,(R (R (R Z4876 u39 39) u72 72) u103 103),Z282,Z282⟩,⟨(R u93 Z1488 93),Z6024,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3620⟩,⟨⟨Z522,(R Z5100 u86 86),Z522,Z522⟩,⟨Z1811,Z6516,Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R Z7814 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5278,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1971,Z6851,Z1971,Z1971⟩,(R u60 Z2961 60),Z4219⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4758 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1358,(R (R Z5664 u39 39) u103 103),Z1358,Z1358⟩,⟨(R (R u108 Z2293 108) u124 124),Z7371,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3399⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z4927,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6224,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨Z2469,(R Z7622 u64 64),Z2469,Z2469⟩,Z3675⟩,⟨⟨Z558,Z5133,Z558,Z558⟩,⟨Z1837,Z6606,Z1837,Z1837⟩,(R u84 Z2664 84),(R Z4000 u72 72)⟩,⟨⟨(R Z957 u20 20),(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u56 Z2050 56),(R Z6883 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u63 (R u60 Z3006 60) 63),(R Z4364 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u72 72) u86 86),Z141,Z141⟩,⟨Z1408,(R (R Z5766 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R u65 Z447 65),(R (R Z4994 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z6310 u16 16) u80 80),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u113 Z2513 113),Z7735,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩,⟨⟨(R u108 Z600 108),(R Z5212 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1860,(R (R Z6733 u16 16) u80 80),Z1860,Z1860⟩,Z2777,Z4088⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z5467 u86 86),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z2158 u44 44),(R (R Z7071 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4484 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4628 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R Z5530 u87 87),Z1254,Z1254⟩,⟨(R Z2211 u44 44),(R (R Z7192 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4842 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1469 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3540⟩,⟨⟨Z503,Z5064,Z503,Z503⟩,⟨Z1736,Z6360,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z7784,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3860⟩,⟨⟨(R Z720 u80 80),Z5249,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1950,(R Z6817 u64 64),Z1950,Z1950⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4163⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4738 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1336,(R Z5579 u87 87),Z1336,Z1336⟩,⟨(R u108 Z2272 108),(R (R Z7294 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3339⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4884 u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u93 Z1492 93),Z6070,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z7530 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3639⟩,⟨⟨Z539,(R Z5108 u87 87),Z539,Z539⟩,⟨Z1815,(R Z6532 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R Z7839 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5285 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1975,Z6859,Z1975,Z1975⟩,Z2989,Z4231⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4769 u72 72) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1368,(R (R Z5680 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u45 Z2301 45),(R Z7394 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3427⟩,⟨⟨Z354,(R (R Z4952 u86 86) u87 87),Z354,Z354⟩,⟨(R u93 Z1536 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2478 108),Z7697,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3712⟩,⟨⟨Z562,(R (R Z5157 u39 39) u103 103),Z562,Z562⟩,⟨Z1845,(R Z6626 u64 64),Z1845,Z1845⟩,(R u113 Z2708 113),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨(R u84 Z970 84),(R (R Z5429 u86 86) u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6938 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R Z3046 u124 124) u127 127),(R (R (R Z4389 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4808 u72 72) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1413,(R (R Z5789 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩,⟨⟨Z469,Z5014,Z469,Z469⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z6316 u16 16) u80 80),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2517 113),Z7743,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩,⟨⟨(R u108 Z611 108),(R Z5216 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u109 Z1905 109),Z6770,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2784 u86 86) u120 120),Z4099⟩,⟨⟨Z1042,(R Z5475 u86 86),Z1042,Z1042⟩,⟨(R u108 Z2164 108),(R (R Z7078 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4559 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4591 u39 39) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R (R Z5483 u39 39) u86 86) u103 103),Z1114,Z1114⟩,⟨(R u108 Z2174 108),(R Z7136 u64 64),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u84 Z175 84),(R (R (R (R Z4818 u39 39) u72 72) u87 87) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1434 u20 20) u32 32),Z5809,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u45 Z2331 45),(R (R Z7449 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3500⟩,⟨⟨Z478,Z5027,Z478,Z478⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z7757,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3773⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5226 u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1930,(R (R Z6785 u16 16) u80 80),Z1930,Z1930⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4124⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4644 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5551 u39 39) u87 87) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2219 108),(R (R Z7199 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3318⟩,⟨⟨Z255,(R Z4861 u72 72),Z255,Z255⟩,⟨(R u29 Z1475 29),Z5996,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3575⟩,⟨⟨Z509,(R (R Z5088 u86 86) u87 87),Z509,Z509⟩,⟨Z1760,Z6428,Z1760,Z1760⟩,⟨(R u113 Z2557 113),(R Z7796 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873⟩,⟨⟨(R Z747 u16 16),Z5268,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1961,Z6842,Z1961,Z1961⟩,(R u113 Z2928 113),Z4183⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4744 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1350,Z5611,Z1350,Z1350⟩,⟨(R u108 Z2281 108),(R (R Z7303 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3359⟩,⟨⟨Z302,(R Z4907 u87 87),Z302,Z302⟩,⟨(R u29 Z1505 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7589,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3651⟩,⟨⟨Z547,Z5118,Z547,Z547⟩,⟨Z1822,Z6548,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z7852 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3980 u72 72)⟩,⟨⟨Z900,Z5296,Z900,Z900⟩,⟨Z2043,Z6871,Z2043,Z2043⟩,(R Z2995 u124 124),(R (R Z4316 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4775 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1383,Z5691,Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7415 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3454⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4970 u87 87),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1567 29),Z6272,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z7710,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3721⟩,⟨⟨Z568,(R (R Z5166 u39 39) u103 103),Z568,Z568⟩,⟨Z1851,Z6676,Z1851,Z1851⟩,Z2744,(R Z4032 u72 72)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5441 u86 86),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u45 Z2089 45),Z6987,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z3051 u127 127),(R Z4401 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),(R Z5494 u86 86),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z2178 108),Z7158,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3205⟩,⟨⟨(R u84 Z187 84),(R Z4828 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u96 Z1445 96),(R (R Z5826 u39 39) u103 103),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2335 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3506⟩,⟨⟨Z492,(R (R Z5034 u39 39) u103 103),Z492,Z492⟩,⟨Z1712,(R (R Z6338 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z7768 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3827⟩,⟨⟨Z671,(R Z5230 u87 87),Z671,Z671⟩,⟨Z1940,(R (R Z6790 u16 16) u80 80),Z1940,Z1940⟩,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R Z4136 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4667,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1309,(R (R (R Z5559 u39 39) u87 87) u103 103),Z1309,Z1309⟩,⟨(R u108 Z2223 108),(R Z7271 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3323⟩,⟨⟨Z263,(R Z4869 u72 72),Z263,Z263⟩,⟨(R u93 Z1485 93),Z6012,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨Z513,(R (R (R Z5094 u39 39) u86 86) u103 103),Z513,Z513⟩,⟨(R Z1788 u39 39),Z6500,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R Z7807 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3877⟩,⟨⟨(R Z773 u80 80),Z5272,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1967,(R Z6847 u64 64),Z1967,Z1967⟩,(R u60 Z2950 60),Z4203⟩⟩,⟨⟨⟨Z88,(R (R Z4754 u72 72) u87 87),Z88,Z88⟩,⟨Z1355,(R (R Z5627 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u108 Z2290 108),Z7345,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3394⟩,⟨⟨(R Z323 u39 39),(R (R Z4913 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1509 29),Z6192,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7610,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3671⟩,⟨⟨Z555,Z5129,Z555,Z555⟩,⟨Z1830,Z6572,Z1830,Z1830⟩,Z2628,(R (R Z3991 u72 72) u86 86)⟩,⟨⟨(R u84 Z923 84),(R (R Z5419 u86 86) u87 87),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u56 Z2047 56),(R Z6877 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u63 (R u60 Z3000 60) 63),(R (R (R Z4340 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4799 u72 72) u86 86) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1404,Z5759,Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R Z4974 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z6300 u16 16) u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2510 113),(R Z7731 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5178,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1856,(R Z6712 u64 64),Z1856,Z1856⟩,(R u56 Z2750 56),Z4055⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5464 u86 86),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2136,(R Z7026 u64 64),Z2136,Z2136⟩,(R u60 Z3067 60),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4623 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),(R Z5525 u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,(R Z7171 u64 64),Z2189,Z2189⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z218,(R Z4833 u72 72),Z218,Z218⟩,⟨(R u84 Z1453 84),Z5964,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2339 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3533⟩,⟨⟨Z499,Z5060,Z499,Z499⟩,⟨Z1730,(R (R Z6344 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2549 113),Z7774,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3854⟩,⟨⟨(R Z695 u16 16),(R (R Z5239 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1947,Z6809,Z1947,Z1947⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4156⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4734 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1323,(R Z5567 u87 87),Z1323,Z1323⟩,⟨Z2235,Z7287,Z2235,Z2235⟩,Z3333⟩,⟨⟨Z291,(R (R (R Z4877 u39 39) u72 72) u103 103),Z291,Z291⟩,⟨(R u93 Z1489 93),(R Z6026 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3632⟩,⟨⟨Z531,(R Z5103 u87 87),Z531,Z531⟩,⟨(R Z1812 u103 103),Z6520,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7816 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5279,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1972,Z6853,Z1972,Z1972⟩,(R u60 Z2962 60),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4760 u39 39) u72 72) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1359,Z5666,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R Z7376 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3417⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),Z4928,(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6228,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u108 Z2472 108),(R Z7629 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3707⟩,⟨⟨Z559,Z5148,Z559,Z559⟩,⟨(R Z1839 u44 44),Z6608,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u84 Z2670 84),(R Z4011 u72 72)⟩,⟨⟨(R Z959 u20 20),(R (R Z5424 u86 86) u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2067,(R (R Z6886 u16 16) u80 80),Z2067,Z2067⟩,(R u60 Z3009 60),(R Z4373 u87 87)⟩⟩,⟨⟨⟨Z146,(R (R Z4804 u72 72) u86 86),Z146,Z146⟩,⟨Z1409,Z5768,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩,⟨⟨Z459,Z4995,Z459,Z459⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z6312 u16 16) u80 80),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2514 113),Z7736,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩,⟨⟨(R u108 Z601 108),(R Z5213 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u108 Z1861 108),Z6743,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2781 u120 120),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z5468 u86 86),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z2159 u44 44),(R (R Z7073 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4631 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),(R Z5542 u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),(R (R Z7194 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u65 Z232 65),(R Z4844 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1470 29),Z5980,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3542⟩,⟨⟨Z504,(R (R Z5065 u39 39) u103 103),Z504,Z504⟩,⟨Z1737,Z6392,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R Z7786 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3861⟩,⟨⟨(R Z721 u80 80),(R (R Z5250 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1951,Z6831,Z1951,Z1951⟩,(R u49 Z2895 49),Z4164⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4739 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R u108 Z2273 108),(R (R Z7296 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3341⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4887 u72 72),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u93 Z1493 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R Z7538 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩,⟨⟨Z542,(R Z5109 u87 87),Z542,Z542⟩,⟨(R Z1817 u103 103),Z6534,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R Z7841 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5286 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1976,Z6860,Z1976,Z1976⟩,Z2990,Z4234⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4770 u72 72) u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1369,(R (R Z5681 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2302 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3432⟩,⟨⟨Z357,(R Z4956 u86 86),Z357,Z357⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,⟨(R Z2485 u80 80),(R Z7704 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3715⟩,⟨⟨Z563,Z5158,Z563,Z563⟩,⟨(R u108 Z1846 108),Z6656,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u113 Z2714 113),(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨(R u84 Z971 84),(R Z5433 u86 86),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6940 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R Z3047 u124 124) u127 127),(R (R (R Z4390 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4811 u72 72) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1416,(R (R Z5790 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3493⟩,⟨⟨Z471,Z5015,Z471,Z471⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6318 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z7745,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨(R Z612 u80 80),(R Z5217 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u109 Z1906 109),Z6771,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2786 u86 86) u120 120),Z4104⟩,⟨⟨(R u29 Z1044 29),(R Z5476 u86 86),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z2165 108),(R (R Z7080 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3158,(R (R Z4560 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4592 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z5486 u39 39) u86 86) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z2175 108),(R Z7144 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3183 u61 61)⟩,⟨⟨Z176,(R (R Z4819 u72 72) u87 87),Z176,Z176⟩,⟨(R u96 Z1440 96),(R (R Z5818 u39 39) u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2332 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3501⟩,⟨⟨Z483,(R (R Z5029 u39 39) u103 103),Z483,Z483⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6332 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7758 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3774⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5227 u39 39) u87 87) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1931,(R (R Z6787 u16 16) u80 80),Z1931,Z1931⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),(R Z5553 u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2220 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3319⟩,⟨⟨Z259,(R Z4863 u72 72),Z259,Z259⟩,⟨(R u29 Z1477 29),Z5998,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3579⟩,⟨⟨Z510,(R Z5089 u86 86),Z510,Z510⟩,⟨Z1761,Z6440,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z7803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874⟩,⟨⟨(R Z748 u16 16),(R (R Z5269 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1962,Z6843,Z1962,Z1962⟩,(R u113 Z2933 113),Z4184⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4749 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1352,Z5615,Z1352,Z1352⟩,⟨(R u108 Z2283 108),(R (R Z7305 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3361⟩,⟨⟨Z305,Z4909,Z305,Z305⟩,⟨(R u29 Z1506 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7597,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3653⟩,⟨⟨Z550,(R (R Z5119 u39 39) u103 103),Z550,Z550⟩,⟨Z1824,Z6552,Z1824,Z1824⟩,(R u113 Z2616 113),(R Z3982 u72 72)⟩,⟨⟨Z901,Z5298,Z901,Z901⟩,⟨(R u56 Z2044 56),Z6872,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z2996 u124 124),(R Z4318 u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1389,Z5693,Z1389,Z1389⟩,⟨(R u109 Z2313 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3455⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4971 u39 39) u87 87) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6284,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2507 113),(R Z7722 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩,⟨⟨Z573,(R (R Z5167 u39 39) u103 103),Z573,Z573⟩,⟨(R u108 Z1852 108),Z6692,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u56 Z2747 56),(R Z4043 u72 72)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z5445 u86 86),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u45 Z2090 45),Z7011,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z3054 60),(R Z4402 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4603,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),(R Z5501 u86 86),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2180,(R Z7162 u64 64),Z2180,Z2180⟩,Z3207⟩,⟨⟨(R Z189 u72 72),(R Z4829 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1447 84),(R (R Z5830 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2336 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3527⟩,⟨⟨Z496,Z5049,Z496,Z496⟩,⟨Z1723,(R (R Z6340 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z7771,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3829⟩,⟨⟨(R Z692 u16 16),(R Z5233 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1943,(R (R Z6791 u16 16) u80 80),Z1943,Z1943⟩,(R u56 Z2841 56),Z4151⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1318,(R (R (R Z5560 u39 39) u87 87) u103 103),Z1318,Z1318⟩,⟨(R u108 Z2224 108),Z7278,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3325⟩,⟨⟨Z264,(R Z4871 u72 72),Z264,Z264⟩,⟨(R u93 Z1486 93),Z6016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3596⟩,⟨⟨Z518,(R Z5096 u86 86),Z518,Z518⟩,⟨Z1789,Z6504,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z7809,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3878⟩,⟨⟨(R Z774 u80 80),Z5275,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1968,Z6848,Z1968,Z1968⟩,(R u60 Z2958 60),Z4207⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4755 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,(R (R Z5630 u39 39) u103 103),Z1356,Z1356⟩,⟨(R (R u108 Z2291 108) u124 124),Z7354,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3395⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4914,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u29 Z1510 29),Z6200,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 Z2466 108),(R Z7611 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3672⟩,⟨⟨Z556,(R (R Z5130 u39 39) u103 103),Z556,Z556⟩,⟨Z1831,Z6580,Z1831,Z1831⟩,(R u60 (R u56 Z2633 56) 60),(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R Z934 u86 86),(R (R Z5421 u86 86) u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2048,(R Z6880 u64 64),Z2048,Z2048⟩,(R u63 (R u60 Z3004 60) 63),(R Z4347 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4800 u72 72) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1406,(R (R Z5762 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨(R u65 Z441 65),(R Z4977 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1591 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R Z7732 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3738⟩,⟨⟨Z593,Z5185,Z593,Z593⟩,⟨(R u108 Z1858 108),(R (R Z6716 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2754,Z4083⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5465 u39 39) u86 86) u103 103),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2156,(R (R Z7053 u16 16) u80 80),Z2156,Z2156⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4624 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1170 u24 24),(R Z5526 u87 87),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2209,(R Z7172 u64 64),Z2209,Z2209⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z4836 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u84 Z1456 84) 96),Z5968,(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R u109 Z2356 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3536⟩,⟨⟨Z501,Z5061,Z501,Z501⟩,⟨Z1734,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R Z7775 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3858⟩,⟨⟨(R Z718 u80 80),Z5240,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1948,Z6810,Z1948,Z1948⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4736 u72 72) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,(R Z5570 u87 87),Z1327,Z1327⟩,⟨(R u108 Z2269 108),(R Z7289 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3335⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z4878 u39 39) u72 72) u103 103),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u93 Z1490 93),Z6030,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3633⟩,⟨⟨Z533,(R Z5105 u87 87),Z533,Z533⟩,⟨(R Z1813 u103 103),Z6524,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R Z7817 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5280,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1973,(R Z6855 u64 64),Z1973,Z1973⟩,Z2965,(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4761 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,Z5674,Z1360,Z1360⟩,⟨(R u45 Z2298 45),Z7383,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3422⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R (R Z4929 u39 39) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1532 93),(R Z6230 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2473 108),Z7689,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3708⟩,⟨⟨Z560,(R (R Z5149 u39 39) u103 103),Z560,Z560⟩,⟨(R Z1840 u44 44),Z6620,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R (R Z2675 u120 120) u124 124),(R Z4015 u72 72)⟩,⟨⟨(R Z960 u20 20),(R (R Z5425 u86 86) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6927,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u63 Z3018 63),(R Z4374 u87 87)⟩⟩,⟨⟨⟨Z154,(R (R (R (R Z4805 u39 39) u72 72) u86 86) u103 103),Z154,Z154⟩,⟨Z1410,Z5772,Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩,⟨⟨Z465,Z4996,Z465,Z465⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z6313 u16 16) u80 80),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2515 113),Z7738,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩,⟨⟨(R u108 Z606 108),(R (R (R Z5214 u39 39) u86 86) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u108 Z1862 108),(R Z6747 u64 64),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z2782 u86 86) u120 120),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R u84 Z1035 84),(R Z5471 u86 86),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z2160 u44 44),(R (R Z7074 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u109 (R u93 Z3141 93) 109),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4632 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5543 u39 39) u87 87) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2214 u44 44),(R (R Z7196 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u96 Z3306 96)⟩,⟨⟨(R u65 Z233 65),(R Z4847 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1471 29),Z5988,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2360 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3564⟩,⟨⟨Z506,Z5066,Z506,Z506⟩,⟨Z1749,Z6408,Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z7793 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3864⟩,⟨⟨Z722,Z5252,Z722,Z722⟩,⟨Z1954,(R Z6838 u64 64),Z1954,Z1954⟩,(R Z2916 u61 61),Z4167⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4741 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1343,Z5608,Z1343,Z1343⟩,⟨(R u108 Z2275 108),(R (R Z7298 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3351⟩,⟨⟨(R Z298 u86 86),(R Z4896 u72 72),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u93 Z1495 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7552,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3642⟩,⟨⟨Z543,(R Z5110 u87 87),Z543,Z543⟩,⟨Z1818,Z6536,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z7842 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5287 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2030,Z6861,Z2030,Z2030⟩,Z2991,Z4236⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4771 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1374,(R (R Z5682 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u45 Z2303 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3434⟩,⟨⟨Z360,(R Z4957 u86 86),Z360,Z360⟩,⟨(R u29 Z1564 29),Z6252,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z7707,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3716⟩,⟨⟨Z564,Z5159,Z564,Z564⟩,⟨Z1847,Z6664,Z1847,Z1847⟩,(R u113 Z2726 113),(R Z4023 u72 72)⟩,⟨⟨(R Z988 u87 87),(R Z5434 u86 86),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6941 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R (R Z3048 u124 124) u127 127),(R (R (R Z4391 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4814 u72 72) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u60 Z1417 60),(R (R Z5791 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3495⟩,⟨⟨Z472,Z5019,Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6320 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z7746,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5220 u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 Z1917 109),(R Z6778 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u63 (R u56 Z2789 56) 63),Z4115⟩,⟨⟨(R u93 Z1088 93),(R Z5479 u86 86),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u108 Z2166 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R Z3179 u61 61) u64 64),Z4563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),(R Z5489 u86 86),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z2176 108),Z7147,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3195⟩,⟨⟨(R u84 Z177 84),(R (R Z4821 u72 72) u87 87),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1442,(R (R Z5821 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2333 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3503⟩,⟨⟨Z486,(R (R Z5030 u39 39) u103 103),Z486,Z486⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z7766,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5228 u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1936,(R (R Z6788 u16 16) u80 80),Z1936,Z1936⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z4132 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4655,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1304,(R Z5554 u87 87),Z1304,Z1304⟩,⟨(R u108 Z2221 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3320⟩,⟨⟨Z261,(R Z4866 u72 72),Z261,Z261⟩,⟨(R (R u29 Z1483 29) u61 61),Z6000,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2365 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3585⟩,⟨⟨Z511,(R Z5092 u86 86),Z511,Z511⟩,⟨Z1762,Z6444,Z1762,Z1762⟩,⟨Z2575,Z7805,Z2575,Z2575⟩,Z3875⟩,⟨⟨Z750,Z5270,Z750,Z750⟩,⟨Z1963,Z6845,Z1963,Z1963⟩,(R u113 Z2934 113),(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4751 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,Z5619,Z1353,Z1353⟩,⟨(R u108 Z2286 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3385⟩,⟨⟨Z308,Z4911,Z308,Z308⟩,⟨(R u29 Z1507 29),Z6180,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7607,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3654⟩,⟨⟨Z551,Z5120,Z551,Z551⟩,⟨Z1825,Z6564,Z1825,Z1825⟩,(R u113 Z2617 113),(R Z3983 u72 72)⟩,⟨⟨(R Z906 u20 20),Z5305,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2045,(R Z6873 u64 64),Z2045,Z2045⟩,(R Z2998 u124 124),(R Z4331 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4777 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z5700,Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩,⟨⟨(R u1 Z408 1),(R Z4972 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6288,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2508 113),Z7724,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨Z579,(R (R Z5170 u39 39) u103 103),Z579,Z579⟩,⟨(R u108 Z1853 108),Z6704,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u56 Z2748 56),(R Z4044 u72 72)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z5448 u86 86),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z2110 109),Z7012,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3056 60),(R Z4403 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4604,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1165,(R (R (R Z5513 u39 39) u87 87) u103 103),Z1165,Z1165⟩,⟨Z2182,(R Z7169 u64 64),Z2182,Z2182⟩,Z3208⟩,⟨⟨Z194,(R (R (R Z4830 u39 39) u72 72) u103 103),Z194,Z194⟩,⟨(R u96 (R u84 Z1450 84) 96),Z5954,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R u45 Z2337 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3528⟩,⟨⟨Z497,(R Z5058 u86 86),Z497,Z497⟩,⟨Z1727,(R (R Z6341 u16 16) u80 80),Z1727,Z1727⟩,⟨(R u49 Z2531 49),Z7772,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3830⟩,⟨⟨(R Z693 u16 16),Z5237,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1945,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1945,Z1945⟩,(R u56 Z2846 56),Z4152⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4703,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1321,(R (R (R Z5561 u39 39) u87 87) u103 103),Z1321,Z1321⟩,⟨(R u108 Z2225 108),Z7280,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3328⟩,⟨⟨Z267,(R Z4874 u72 72),Z267,Z267⟩,⟨(R u93 Z1487 93),Z6020,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3613⟩,⟨⟨Z519,(R Z5097 u86 86),Z519,Z519⟩,⟨(R Z1791 u39 39),Z6512,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),Z7813,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3879⟩,⟨⟨Z776,(R (R Z5277 u39 39) u103 103),Z776,Z776⟩,⟨Z1969,Z6850,Z1969,Z1969⟩,(R u60 Z2959 60),Z4215⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4756 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1357,Z5636,Z1357,Z1357⟩,⟨(R (R u108 Z2292 108) u124 124),Z7362,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3397⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4923 u87 87),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6212,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u108 Z2467 108),Z7618,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3674⟩,⟨⟨Z557,Z5131,Z557,Z557⟩,⟨Z1834,Z6596,Z1834,Z1834⟩,(R u60 (R u56 Z2645 56) 60),(R (R Z3996 u72 72) u87 87)⟩,⟨⟨Z936,(R (R Z5422 u86 86) u87 87),Z936,Z936⟩,⟨(R u56 Z2049 56),(R Z6882 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4363 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4801 u72 72) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R (R Z5763 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨(R u65 Z446 65),Z4981,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R Z6309 u16 16) u80 80),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u113 Z2512 113),Z7733,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨Z594,(R (R Z5208 u86 86) u87 87),Z594,Z594⟩,⟨(R u108 Z1859 108),Z6726,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2768,Z4087⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z5466 u86 86),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z2157 u44 44),Z7060,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4627 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1172 u24 24),(R Z5527 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2210 u44 44),(R (R Z7191 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1468 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3538⟩,⟨⟨Z502,Z5063,Z502,Z502⟩,⟨Z1735,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z7782,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3859⟩,⟨⟨(R Z719 u80 80),Z5245,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1949,Z6813,Z1949,Z1949⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4737 u72 72) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,(R Z5572 u87 87),Z1330,Z1330⟩,⟨(R u108 Z2270 108),(R Z7291 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3337⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4881 u39 39) u72 72) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1491 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3637⟩,⟨⟨Z536,(R (R (R Z5107 u39 39) u87 87) u103 103),Z536,Z536⟩,⟨(R Z1814 u103 103),Z6528,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R Z7836 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5283,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1974,Z6858,Z1974,Z1974⟩,Z2979,Z4227⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4766 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1362,Z5678,Z1362,Z1362⟩,⟨(R u45 Z2299 45),(R Z7387 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3424⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4932,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1533 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2475,(R Z7696 u64 64),Z2475,Z2475⟩,Z3710⟩,⟨⟨Z561,Z5150,Z561,Z561⟩,⟨(R Z1844 u44 44),Z6624,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u49 Z2682 49),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨Z962,(R (R Z5426 u86 86) u87 87),Z962,Z962⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6937 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3045,(R Z4381 u87 87)⟩⟩,⟨⟨⟨Z159,(R (R Z4806 u72 72) u86 86),Z159,Z159⟩,⟨Z1411,Z5777,Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩,⟨⟨Z466,(R (R Z5013 u39 39) u103 103),Z466,Z466⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z6314 u16 16) u80 80),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2516 113),(R Z7740 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩,⟨⟨(R u108 Z607 108),(R Z5215 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1867,Z6766,Z1867,Z1867⟩,(R (R Z2783 u86 86) u120 120),Z4095⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z5473 u39 39) u86 86) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z2162 u44 44),(R (R Z7076 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u109 (R u93 Z3150 93) 109),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4642 u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),(R Z5546 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2215,(R (R Z7197 u16 16) u80 80),Z2215,Z2215⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z239 65),(R Z4859 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1473 29),Z5990,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3566⟩,⟨⟨Z507,Z5068,Z507,Z507⟩,⟨Z1756,Z6412,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7794,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3866⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨Z1956,Z6839,Z1956,Z1956⟩,(R u113 Z2921 113),Z4168⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4742 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1345,(R (R Z5609 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u108 Z2277 108),(R (R Z7299 u16 16) u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3352⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4904,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u93 Z1498 93),Z6138,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R Z7556 u64 64),Z2435,Z2435⟩,Z3644⟩,⟨⟨Z544,(R Z5113 u87 87),Z544,Z544⟩,⟨Z1819,Z6538,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z7845 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3975 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5290 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2041,(R Z6862 u64 64),Z2041,Z2041⟩,(R Z2993 u124 124),Z4247⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4772 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1375,(R (R Z5685 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u45 Z2305 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3451⟩,⟨⟨Z366,(R (R (R Z4958 u39 39) u86 86) u103 103),Z366,Z366⟩,⟨(R u29 Z1565 29),Z6256,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z7708,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3718⟩,⟨⟨Z565,Z5163,Z565,Z565⟩,⟨(R u108 Z1849 108),Z6668,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2731,(R Z4024 u72 72)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R Z5435 u39 39) u86 86) u103 103),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2083,(R (R Z6944 u16 16) u80 80),Z2083,Z2083⟩,(R Z3049 u124 124),(R (R (R Z4392 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4816 u72 72) u87 87),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u60 Z1423 60),(R (R Z5794 u39 39) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2329,(R (R Z7447 u16 16) u80 80),Z2329,Z2329⟩,Z3496⟩,⟨⟨Z475,(R (R Z5021 u39 39) u103 103),Z475,Z475⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7747 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5223 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1920 u103 103),(R (R Z6783 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u63 (R u56 Z2792 56) 63),Z4122⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5481 u39 39) u86 86) u103 103),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2171,Z7120,Z2171,Z2171⟩,(R (R Z3180 u61 61) u64 64),Z4567⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21650 ok21650)
