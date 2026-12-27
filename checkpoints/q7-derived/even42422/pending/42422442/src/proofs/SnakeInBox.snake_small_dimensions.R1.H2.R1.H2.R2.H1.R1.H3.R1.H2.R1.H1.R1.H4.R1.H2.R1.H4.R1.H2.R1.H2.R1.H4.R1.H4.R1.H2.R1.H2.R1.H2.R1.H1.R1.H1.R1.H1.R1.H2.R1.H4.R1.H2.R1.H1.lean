import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s39229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 130851816718356) (lf 57349)) (node (lf 85837127663780156267462668) (lf 756690508969213980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 9371909846634584522782) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 10403086356) (lf 827459) (lf 827459))) (node (node (lf 9740205152083657170950) (lf 3178857) (lf 11140726822) (lf 9740205152083657170950)) (node (lf 57727112224777) (lf 1179724) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996939) (lf 900814488574951468) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388457) (lf 138005084799012) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745239183) (lf 783709901133471768) (lf 1062977062656868388) (lf 11745239183)) (node (lf 4362461229) (lf 1080973871932833816) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206597) (lf 16107601972) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 1071984265065775208) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 900815593925050414) (lf 47830836387863) (lf 47830836387863)) (node (lf 11511056563710483300376) (lf 1144000075715411996) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810635) (lf 85221278253064) (lf 1810635) (lf 1810635)) (node (lf 141304291786976) (lf 9002983960264349253640) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1204363) (lf 3506497) (lf 1107966880113098772) (lf 1204363)) (node (lf 999886538786652302) (lf 10604380190) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 783718699239850024) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 85222218137622) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 3482023) (lf 13153992772) (lf 110512261243017)) (node (lf 3154485291) (lf 7895909108658213191704) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1144046258291195948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 1098969578946330662) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 954852741669879836) (lf 8707908129171172032550) (lf 1204243)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 1080981571198697536) (lf 14564384979) (lf 14564384979)) (node (lf 134706416615604) (lf 8559955857719852957704) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532435) (lf 1144013269854871604) (lf 118208171532435) (lf 118208171532435)) (node (lf 11584834534455200006170) (lf 1080956280149180446) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794717) (lf 1130534357481406472) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 135249326424076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 135249997512726) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 900814493138354220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1892553) (lf 1008898681950797864) (lf 1892553) (lf 1892553)) (node (lf 16443613413) (lf 2056272) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3539325) (lf 130856380121176) (lf 1155085)) (node (lf 7315234829) (lf 7084324427007554584600) (lf 7315234829) (lf 7315234829)) (node (lf 7718232147) (lf 11677564974) (lf 7718232147) (lf 7718232147)) (node (lf 69826438291503) (lf 1130522266879852612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 963857187447791646) (lf 8707908139066776682552) (lf 46731190542357)) (node (lf 846777897163571348) (lf 7822176177757792567324) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48934106505241) (lf 1008922871206674508) (lf 48934106505241) (lf 48934106505241)) (node (lf 1144050111280365782) (lf 134149546344456) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 48932092846101) (lf 123151745384515) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7822203200455068467230) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 85221547048972) (lf 8523604055) (lf 8523604055)) (node (lf 3178773) (lf 9445705820233207054348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 9002983967960930648086) (lf 10134560903)) (node (lf 1384489) (lf 12080775220) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 8264925065921484406828) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958119) (lf 17181925504) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 105562780491840) (lf 140753998184566) (lf 774698310208405636)) (node (lf 3154436111) (lf 7379508360984463310872) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632900) (lf 8265006135112823734324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 130852286480464) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190661) (lf 810742501865848876) (lf 1062968266563715152) (lf 99516071190661)) (node (lf 12819161239) (lf 9371729701549977747484) (lf 12819161239) (lf 12819161239)) (node (lf 1008925627905638600) (lf 16107864148) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358953151) (lf 8560117987306438590472) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 972861642219094152) (lf 1966243) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 7896071241543333707806) (lf 12684992669) (lf 12684992669)) (node (lf 70925010280529) (lf 85221680906254) (lf 70925010280529) (lf 70925010280529)) (node (lf 3408159) (lf 9445561706144642564110) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3162419) (lf 7231871355800711905300) (lf 155655)) (node (lf 990878240020267148) (lf 864776900026302492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 139648580960286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876611) (lf 828747553519894548) (lf 876611) (lf 876611))) (node (node (lf 110510650499207) (lf 3342697) (lf 130853024677926) (lf 110510650499207)) (node (lf 57728185999369) (lf 131955757809750) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 9371846803936382615596) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461608) (lf 882796796832153638) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 96217938911367) (lf 954846689523949592) (lf 1153055653616320548) (lf 96217938911367)) (node (lf 167130062766124) (lf 963853888912982040) (lf 167130062766124) (lf 167130062766124)) (node (lf 8117540287063797563540) (lf 109964048269376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 1130537662727225452) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777027746147745798) (lf 11677319203) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953526441) (lf 1080981568782778396) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 828747552714588168) (lf 1827019) (lf 1827019)) (node (lf 1157564758318907584) (lf 9445777875628221857800) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8707908119275567382548) (lf 1089541)) (node (lf 1335331) (lf 810740301567524904) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904130) (lf 7379508369780556333096) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 1107970730551590934) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3211639) (lf 134153572876356) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 6420178589958019465240) (lf 11611234443) (lf 11611234443)) (node (lf 1663119) (lf 98967723868206) (lf 1663119) (lf 1663119)) (node (lf 7315497005) (lf 101165472284728) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 10469269532) (lf 882806687403638840) (lf 10134659219)) (node (lf 29140480991253) (lf 7084261378811794538524) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384919) (lf 123158187999296) (lf 14564384919) (lf 14564384919)) (node (lf 2023543) (lf 675614716265152520) (lf 2023543) (lf 2023543))) (node (node (lf 14429708439) (lf 1008911880586788928) (lf 14429708439) (lf 14429708439)) (node (lf 1548443) (lf 6641602572536254922782) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 698136016963354636) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 972854491231846412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 1062931982679572502) (lf 13221601413)) (node (lf 10846892702916925472774) (lf 11543904300) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1761415) (lf 116559507521576) (lf 1761415) (lf 1761415)) (node (lf 1892455) (lf 16846225512) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3441023) (lf 130857453863016) (lf 42334217805837)) (node (lf 130304812884109) (lf 1080958478769815576) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 116559910174766) (lf 14295916691) (lf 14295916691)) (node (lf 1648386740300070958) (lf 1071964473856475204) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 46732801187861) (lf 131951999082526) (lf 1062957271447371844) (lf 46732801187861)) (node (lf 1098981675319574676) (lf 9371702679952213475356) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287234073) (lf 131955757334604) (lf 53332287234073) (lf 53332287234073)) (node (lf 8658002029) (lf 972852292208590856) (lf 8658002029) (lf 8658002029))) (node (node (lf 10330573028832560988168) (lf 131955623747668) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 95668115193886) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 1044920335097200652) (lf 1843423) (lf 1843423)) (node (lf 3211543) (lf 91268994875406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 12348489764) (lf 11208351879)) (node (lf 57727112241189) (lf 963875883037933632) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 7084360466799689891884) (lf 15638012101) (lf 15638012101)) (node (lf 1892519) (lf 138001057775652) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 123154966773827) (lf 1062940778772611108) (lf 1171471)) (node (lf 61026049777679) (lf 1080962876816392216) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726246480931749908) (lf 900818886621462580) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718383) (lf 135250333057104) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108525670533) (lf 900814494413422636) (lf 1062977062656868432) (lf 117108525670533)) (node (lf 1107989974287270054) (lf 98966515908636) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008925627905540248) (lf 1144046261109768278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099733975230) (lf 7969876220142187741192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684850651272) (lf 702645114417414168) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523358271) (lf 9371810767442782191646) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695248) (lf 85221681266702) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178789) (lf 8707908115977032499214) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 9002839851673342902292) (lf 77978150488493595035746308)) (node (lf 34636696838159) (lf 131951865495580) (lf 34636696838159) (lf 34636696838159)) (node (lf 1153027620231151800) (lf 7379472340983537303592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 972862741596012564) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454789) (lf 3309933) (lf 107764488110136) (lf 92918464454789)) (node (lf 128105521160329) (lf 1966224) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132727140421) (lf 1080980470344876076) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 972868789379727398) (lf 1925227) (lf 1925227))) (node (node (lf 6420178585566483398790) (lf 10201096216) (lf 9445561719338782097446) (lf 6420178585566483398790)) (node (lf 7717953587) (lf 116558433779736) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834291348) (lf 12885524544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852679253) (lf 7231754255613330292744) (lf 7852679253) (lf 7852679253))) (node (node (lf 118207768879251) (lf 98961147322420) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 9371954881531346681884) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 85221278613512) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 81373255860236) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 101165136543766) (lf 4630585349)) (node (lf 417827) (lf 954855489643642920) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 864783492532666408) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 11141341222) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3187075) (lf 15570108496) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7084306412609045069848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 8265006131814288850990) (lf 130856783528078) (lf 130856783528078)) (node (lf 131957302051044) (lf 1130533261190987832) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161207443) (lf 1144000075715338268) (lf 9002893914660080746552) (lf 14161207443)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650839) (lf 131954817728584) (lf 16577650839) (lf 16577650839)) (node (lf 1684411689229664342) (lf 91268592222216) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 13745439023113) (lf 1144019866924638272) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 7895981169550786134046) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 85221546688524) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 882782498147827724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 7231952421693516349462) (lf 1006706695)) (node (lf 11745435815) (lf 95667175915566) (lf 11745435815) (lf 11745435815)) (node (lf 57729796874309) (lf 1080987067146305576) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 16846274670) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 89620399390744) (lf 130857722298476) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 7379481339386699038744) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089988771796639890) (lf 117659421818926) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140203907735783) (lf 1107993270875504708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 774711505823563816) (lf 1153029265336959044) (lf 99516071190675)) (node (lf 16577405107) (lf 7379472334386467536924) (lf 16577405107) (lf 16577405107)) (node (lf 119311441764505) (lf 1144037459110920268) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711438234393477180) (lf 747672310303211528) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 101715094462601) (lf 1144030862041055299) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 810734799445983262) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 129751902421006) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1368199) (lf 3514795) (lf 15570108452) (lf 1368199)) (node (lf 31338833174537) (lf 109960827076680) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 98967589650476) (lf 15638012041) (lf 15638012041)) (node (lf 13282128667113555558440) (lf 138003205521444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365067) (lf 1335440) (lf 882806686598234148) (lf 87420906365067)) (node (lf 131403384938639) (lf 864774696439644184) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 131953475551284) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363561) (lf 1130531064315183192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822122132367603810436) (lf 1008900885470511148) (lf 8707908156658962727000) (lf 7822122132367603810436)) (node (lf 1107989973884518550) (lf 7896071240443822080028) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 761931) (lf 17047617662) (lf 761931) (lf 761931)) (node (lf 8658083937) (lf 9445615746041636225032) (lf 8658083937) (lf 8658083937))) (node (node (lf 1286299) (lf 810731505474502680) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 954849988058906654) (lf 1581247) (lf 1581247)) (node (lf 141302345474265) (lf 1044920335231418382) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309861) (lf 9932406804) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 972858889278717972) (lf 1335429)) (node (lf 10551960982613777399822) (lf 774706006990356510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441906360) (lf 94569274638376) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 10403102742) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111941) (lf 3244399) (lf 129754720993336) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 6641530511643681980440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 1080987067414741036) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1062940781927301158) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 783715955829489692) (lf 1062940778772955174) (lf 79724123619464)) (node (lf 16308936883) (lf 9371909843336049639448) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856315822162) (lf 1080980471687053376) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13724904574675183108148) (lf 666607514057605128) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268893319) (lf 12080021539) (lf 10268893319) (lf 10268893319)) (node (lf 499739) (lf 6346436652957855711262) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1044920334828765192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 107761535320076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 127553416003606) (lf 2483200005)) (node (lf 29140078370853) (lf 1144006673993547816) (lf 29140078370853) (lf 29140078370853)) (node (lf 125357748953220) (lf 900812289551695912) (lf 125357748953220) (lf 125357748953220)) (node (lf 6778560549) (lf 13153894427) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3416479) (lf 16509747280) (lf 13624254603)) (node (lf 7315234859) (lf 92369177608216) (lf 7315234859) (lf 7315234859)) (node (lf 184724396580936) (lf 1080973873409228846) (lf 184724396580936) (lf 184724396580936)) (node (lf 130307833233580) (lf 1153022670079524920) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 15944596496403) (lf 864777994370547742) (lf 1062950674377605176) (lf 15944596496403)) (node (lf 103916265447573) (lf 9371657643955939688476) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 9371909869724328706120) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323415) (lf 118756383326216) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48929945346057) (lf 13422362691) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056371) (lf 9371720695450234617886) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 828747552983023628) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1044912086343876620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 972859988790345750) (lf 2617368583)) (node (lf 15503532199) (lf 1144009972528431150) (lf 15503532199) (lf 15503532199)) (node (lf 57729259970569) (lf 139649252048936) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 16510050422) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 92369916657704) (lf 135255903092846) (lf 95118293082253)) (node (lf 3154468903) (lf 1080959578281459736) (lf 3154468903) (lf 3154468903)) (node (lf 64327403610181) (lf 9371954891426951331886) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735727) (lf 127553751547984) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 11275624488) (lf 9445705851019532632132) (lf 117110136283283)) (node (lf 16577405095) (lf 94568469331996) (lf 16577405095) (lf 16577405095)) (node (lf 123709622493385) (lf 1080981572540874836) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093889002893308837950) (lf 9445480638052814864392) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 119307280490633) (lf 14362001475) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 9371756724247253647390) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 1153006726154289164) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 140747018862606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061028098481635332) (lf 3228003) (lf 16509747236) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 1144024266179592264) (lf 2751766537) (lf 2751766537)) (node (lf 128107668906121) (lf 8265006130714777223212) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 138004547862564) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387271) (lf 139647641436227) (lf 1044953867785797668) (lf 96216999387271)) (node (lf 1071961176664260750) (lf 105563317338136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 1080981570393391156) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541484) (lf 1130537661385048152) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7822230220957885309060) (lf 11544059948) (lf 8781713156148537688168) (lf 7822230220957885309060)) (node (lf 31339638497305) (lf 9371810766343270563868) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 698139315229851656) (lf 680011) (lf 680011)) (node (lf 141304358904033) (lf 1098953083654373384) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1286173) (lf 954846693550620696) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 1080980469405351966) (lf 1564847) (lf 1564847)) (node (lf 140752589668572) (lf 1130534357884059662) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227943) (lf 9932767252) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 134150351650836) (lf 90117)) (node (lf 103914386137229) (lf 774704907478728732) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 123155906297886) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 85222083559444) (lf 876647) (lf 876647))) (node (node (lf 9740205152083657170948) (lf 3211625) (lf 118758396592166) (lf 9740205152083657170948)) (node (lf 3825541129) (lf 139647641436236) (lf 3825541129) (lf 3825541129)) (node (lf 12175328511995280900106) (lf 7822320301741961707564) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108474212521) (lf 135250333057060) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938911371) (lf 810737553325326360) (lf 1099005860212703268) (lf 96217938911371)) (node (lf 4362461225) (lf 109961363914776) (lf 4362461225) (lf 4362461225)) (node (lf 121510330671253) (lf 1144046258828066868) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679251) (lf 1130534363923857512) (lf 7852679251) (lf 7852679251))) (node (node (lf 47830836371475) (lf 95668450983982) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526453) (lf 1080980469271134236) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 137997836386312) (lf 2056413) (lf 2056413)) (node (lf 141304291786944) (lf 9445705818034183798792) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1153002877057892372) (lf 1335435)) (node (lf 999903581552459926) (lf 1144001176435408926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 8264925063722461151272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1089999768121016482) (lf 1071941933532561430) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 6198790635083801870468) (lf 3178869) (lf 118760409858116) (lf 6198790635083801870468)) (node (lf 3020251147) (lf 8264843990133075312664) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939107644646129676) (lf 139649520484396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1107976778201088038) (lf 7315742765) (lf 7315742765))) (node (node (lf 1543675923) (lf 954848888547205148) (lf 9003056034351061729318) (lf 1543675923)) (node (lf 31339638579237) (lf 6346391615862070296604) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 117660629778496) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416484532) (lf 8707529810309797806088) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 14429642899) (lf 105558217089088) (lf 14429642899) (lf 14429642899)) (node (lf 1564861) (lf 92369580261406) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1130537656016338952) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 140746884644876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 140747555733526) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 94567664287788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646727) (lf 11274911784) (lf 1646727) (lf 1646727)) (node (lf 15906676933) (lf 14496235547) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888523) (lf 3359103) (lf 134154915053656) (lf 24740957888523)) (node (lf 59926403915789) (lf 7379472332187444281368) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 1144009971320061998) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1648386740300103782) (lf 1044942876092203076) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46732801155093) (lf 1008895937332641822) (lf 9445831945212029468728) (lf 46732801155093)) (node (lf 1098981675520925874) (lf 7895963154052764991516) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332287332425) (lf 131955623100492) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 135249057988616) (lf 2089211) (lf 2089211))) (node (node (lf 48932092846089) (lf 1335372) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 7895990176750040891422) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 137998105182220) (lf 6376054815) (lf 6376054815)) (node (lf 3195157) (lf 81373390077966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 8707908120375079010326) (lf 11208302727)) (node (lf 2751782949) (lf 1144013271063314484) (lf 2751782949) (lf 2751782949)) (node (lf 12101460473106039078920) (lf 1080959579623637036) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911015) (lf 91269867290660) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523466) (lf 9664299075) (lf 828753594659684388) (lf 774704907479523466)) (node (lf 7449468967) (lf 810731500911099928) (lf 7449468967) (lf 7449468967)) (node (lf 102762089264516544363790356) (lf 1080969475765305396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 138004682096720) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235077) (lf 810742495423397932) (lf 1071975465952673872) (lf 117108257235077)) (node (lf 16577454247) (lf 7084360458003596869660) (lf 16577454247) (lf 16577454247)) (node (lf 8265118743802991411352) (lf 139652204838996) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304358887615) (lf 8707691939896383438856) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 972878684850667668) (lf 1966147) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 747682759824424974) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3440927) (lf 882783597659455502) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 747678907372978196) (lf 155659)) (node (lf 990895282651873428) (lf 900805697045331996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197744825) (lf 6420241649148895789096) (lf 141300197744825) (lf 141300197744825)) (node (lf 942147) (lf 1130504671472320532) (lf 942147) (lf 942147))) (node (node (lf 92919001325703) (lf 3178861) (lf 134151559610406) (lf 92919001325703)) (node (lf 101716168335497) (lf 14362476630) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388921869) (lf 131952938680364) (lf 44535388921869) (lf 44535388921869)) (node (lf 1049465172316979368) (lf 1130511269750145062) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 131952335323160) (lf 7231952430489609371686) (lf 10671480967)) (node (lf 167130062766120) (lf 10201169944) (lf 167130062766120) (lf 167130062766120)) (node (lf 9003002018649834406036) (lf 954868679756578880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777031044749778950) (lf 11678277678) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953526425) (lf 117658213859356) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 1130504670667014152) (lf 2056415) (lf 2056415)) (node (lf 141303352131776) (lf 8781713103371979554824) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 872488965) (lf 3227973) (lf 9445777882225291624468) (lf 872488965)) (node (lf 303139) (lf 864783497096069160) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 7822230227550390878248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 294939) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 135253084520516) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 86871619387416) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 9371756733043346669614) (lf 16040681615) (lf 16040681615)) (node (lf 13429720636300764741676) (lf 138001057972280) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 10940022812) (lf 8560172056890246201400) (lf 12013707411)) (node (lf 64324987412517) (lf 7379409283991684235292) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 16107700288) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260759) (lf 7969669054559328321544) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429642887) (lf 1008911876090257472) (lf 14429642887) (lf 14429642887)) (node (lf 2056381) (lf 7084324430306089467934) (lf 2056381) (lf 2056381)) (node (lf 761933) (lf 698139315498287116) (lf 761933) (lf 761933)) (node (lf 3227913) (lf 7231952416195958210572) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 1071939182068531222) (lf 13221666949)) (node (lf 10847144907794660253730) (lf 1144008873016803372) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 126458200129670) (lf 8265105207707556298792) (lf 126458200129670) (lf 126458200129670)) (node (lf 7449944167) (lf 15838961772) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 3506559) (lf 134155988795496) (lf 9887652997285959254020)) (node (lf 103365704237196) (lf 94568200896536) (lf 103365704237196) (lf 103365704237196)) (node (lf 16309215443) (lf 9371900848231422787630) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 1130534361507938372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83417800140907063963435012) (lf 10940039198) (lf 1071964470836330564) (lf 83417800140907063963435012)) (node (lf 1098981675520925844) (lf 6420241642551826022428) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12691792317210438467608) (lf 14362001484) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711438234930479196) (lf 1062924286098178056) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 10330573028832560971784) (lf 14228414548) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 9371729702649489375262) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 1130531059214909452) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 101164599672846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3440993) (lf 13153894436) (lf 1171591)) (node (lf 3825541159) (lf 131954281414720) (lf 3825541159) (lf 3825541159)) (node (lf 13490495625) (lf 7379508371979579588652) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 107762541953060) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 16107462800) (lf 1071947978161569828) (lf 25840603750411)) (node (lf 96218744414351) (lf 98966247473176) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400518164) (lf 109963242962996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372026984762366017710) (lf 138005219033168) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 94568939356204) (lf 1099005860212703312) (lf 117110136348821)) (node (lf 1107989974287270038) (lf 9371756723147742019612) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008925627771322520) (lf 139652339056726) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445881521099197104318) (lf 8560172030501967134728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269787) (lf 756688309945958424) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 7822320294045380313118) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450662480) (lf 137998239399950) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3195173) (lf 82473304375316) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 882786896194338836) (lf 1106053)) (node (lf 52228882882575) (lf 10470162460) (lf 52228882882575) (lf 52228882882575)) (node (lf 1153027620231151800) (lf 774711499985092648) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1071941933398343700) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499205) (lf 3342701) (lf 12348686392) (lf 110510650499205)) (node (lf 101166412513416) (lf 139654084034686) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928820162629) (lf 116559775957036) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130522264866586662) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 1144003925751349272) (lf 882796791798988838) (lf 79724190736521)) (node (lf 11289920812058490978322) (lf 9371900836136794882072) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1761367) (lf 1144019866924712000) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 8707502788712033533960) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301511) (lf 954862087988478004) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 16107405340) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 137997836746760) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 82472767504396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 107762206408726) (lf 1409392645)) (node (lf 1368227) (lf 963862688898400296) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 7822284270745919422504) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 16845684774) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3219847) (lf 15838576720) (lf 5033287691)) (node (lf 1417261) (lf 7895963151853741735960) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 105564793733166) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 1071957876786708536) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161436819) (lf 756694358199435294) (lf 9445615772429915291704) (lf 14161436819)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 13422395464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 101164197019656) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759301653) (lf 109962102145096) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 8264916051025648255006) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 137998104821772) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7969876222341210996748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 828744800177422358) (lf 1543577607)) (node (lf 96218610196615) (lf 954858788178526254) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 123156577386536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 16375513115) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 85771571191836) (lf 134156257230956) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 783709903146827800) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 9371909855430677545006) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 1153029267149291588) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108257235091) (lf 783718705078321192) (lf 8560262135479863541828) (lf 117108257235091)) (node (lf 12819308711) (lf 774704902915325980) (lf 12819308711) (lf 12819308711)) (node (lf 123709622509769) (lf 1966156) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711431637323710524) (lf 7969741112153366380552) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 119307280507017) (lf 131955757334595) (lf 119307280507017) (lf 119307280507017)) (node (lf 499757) (lf 8264952079822667284510) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 1130534357749841932) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 130851414065166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3539297) (lf 15838576676) (lf 1122313)) (node (lf 57728185999399) (lf 954873081829687368) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 9371756731943835041836) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 127553751547940) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387275) (lf 1179715) (lf 1044936275599491108) (lf 96216999387275)) (node (lf 855780147877691534) (lf 7822284261949826400280) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 12080218164) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347177) (lf 1130533263338471512) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957885309074) (lf 1008900880973979692) (lf 9003056061838852423768) (lf 7822230220957885309074)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 698134917183275016) (lf 761883) (lf 761883)) (node (lf 8658083905) (lf 972852292208951304) (lf 8658083905) (lf 8658083905))) (node (node (lf 1302683) (lf 864774701003046936) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 131951999156254) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1130531059349127182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 91269397528596) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1044916484390387732) (lf 1138823)) (node (lf 10551960982613777367054) (lf 783713206245113886) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 9371720700947792756776) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 85222217777174) (lf 1892515) (lf 1892515))) (node (node (lf 92919001391241) (lf 3285391) (lf 134152767569976) (lf 92919001391241)) (node (lf 1044936279962468488) (lf 7084252369413516525592) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 123156845821996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1130533259983028262) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948684) (lf 810733698323603484) (lf 1071947978161913894) (lf 9731948684)) (node (lf 1466515) (lf 1080987066072563736) (lf 1466515) (lf 1466515)) (node (lf 12617996333166656897046) (lf 116561118134336) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 134706483601589) (lf 6789068426640514777096) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118207768879239) (lf 12080930868) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 6420223629252828135454) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130531058946473992) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 9395896332) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 129752439291926) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 783720902826508332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276696404100) (lf 8265042157312772997160) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906709733) (lf 13154607172) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3441021) (lf 17180917840) (lf 11476787339)) (node (lf 4094009381) (lf 9371702677753190219800) (lf 4094009381) (lf 4094009381)) (node (lf 1513262256791060552) (lf 109962840309806) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131957302001836) (lf 107762542051396) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 29139004465171) (lf 86866519416862) (lf 1098979471933440056) (lf 29139004465171)) (node (lf 134702859493557) (lf 6641584557038233780252) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106603545) (lf 123158724870216) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 127552476479496) (lf 17114783975) (lf 17114783975))) (node (node (lf 48932092846103) (lf 116559171977292) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 7084333437505344225310) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1130504670935449612) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 1062926485121794060) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 1062931982679932950) (lf 2617434119)) (node (lf 11745419399) (lf 864790094165835828) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 6641611587432091074604) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908967) (lf 16846340214) (lf 1908967) (lf 1908967))) (node (node (lf 95118293049477) (lf 94568939913260) (lf 140753461313646) (lf 95118293049477)) (node (lf 3154468879) (lf 95667712540696) (lf 3154468879) (lf 3154468879)) (node (lf 48933972254741) (lf 16107552814) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 138004279394384) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657349) (lf 11274838056) (lf 9003056050843736145988) (lf 86321931657349)) (node (lf 16577405079) (lf 9371720694350722990108) (lf 16577405079) (lf 16577405079)) (node (lf 123709622493337) (lf 117661971955796) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093889002892771967038) (lf 7231952413996934955016) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 119309428007061) (lf 1144031961552699459) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559197) (lf 7379562407478526738462) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 698140415144149006) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 747675608838094862) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143286557491204) (lf 3260771) (lf 17180917796) (lf 9740205143286557491204)) (node (lf 7046766629) (lf 116557896908876) (lf 7046766629) (lf 7046766629)) (node (lf 1044953874296242312) (lf 1080969475228434476) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404841) (lf 130852286480420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956871) (lf 734172511369134104) (lf 1062968266563715108) (lf 9731956871)) (node (lf 1071961176664227982) (lf 9371810764144247308312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771141) (lf 117659824472116) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753663541480) (lf 1153040260453302299) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237015) (lf 11543273516) (lf 9003074085033454960744) (lf 1237015)) (node (lf 35737953443865) (lf 109961632350236) (lf 35737953443865) (lf 35737953443865)) (node (lf 12765570287955020955674) (lf 698140414741495816) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304358904001) (lf 1152996279988125704) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10478164980977407000588) (lf 131951597060120) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564831) (lf 116558836432926) (lf 1564831) (lf 1564831)) (node (lf 140752589668568) (lf 1107970730014720014) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309863) (lf 118757188632596) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 135249863294996) (lf 548869)) (node (lf 121506572181645) (lf 783712106733486108) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 9371954882630858309662) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 137998641692692) (lf 942183) (lf 942183))) (node (node (lf 84122371432583) (lf 3228009) (lf 127554489745446) (lf 84122371432583)) (node (lf 7046897705) (lf 14228258900) (lf 7046897705) (lf 7046897705)) (node (lf 1925323) (lf 1080973873275011116) (lf 1925323) (lf 1925323)) (node (lf 132506789159081) (lf 138005219033124) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671480971) (lf 83567984533528) (lf 1153049056546455588) (lf 10671480971)) (node (lf 4362444841) (lf 9371846792941266337816) (lf 4362444841) (lf 4362444841)) (node (lf 134704470204565) (lf 139650057355316) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 1071986464089030764) (lf 7852679219) (lf 7852679219))) (node (node (lf 47830836371463) (lf 1008901980485607470) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416622761) (lf 116558702215196) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 747682759421771784) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 8707908112678497615880) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8560262109091584475156) (lf 1335443)) (node (lf 999903581552459918) (lf 774711504548495400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042086981) (lf 95668786282536) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1098963531296833558) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3277173) (lf 127556503011396) (lf 7379382255801213173892)) (node (lf 7181017131) (lf 85772107743256) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114897932) (lf 7822230230848925761582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 882806692436803640) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570207763) (lf 963856087936163868) (lf 9445777892120896274470) (lf 5570207763)) (node (lf 31339638579221) (lf 6420178592157042720796) (lf 31339638579221) (lf 31339638579221)) (node (lf 14967054551) (lf 9371909865326282195008) (lf 14967054551) (lf 14967054551)) (node (lf 1103514964915290292) (lf 82472499068936) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546503) (lf 954868679756505152) (lf 10671546503) (lf 10671546503)) (node (lf 1548467) (lf 9371702681051725103134) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1107970729612066824) (lf 6241820749) (lf 6241820749)) (node (lf 3358983) (lf 828739301008506892) (lf 3358983) (lf 3358983)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 747680004066017302) (lf 13221568645)) (node (lf 1368103) (lf 963864887921655852) (lf 1368103) (lf 1368103)) (node (lf 14430052487) (lf 1144006672785178664) (lf 14430052487) (lf 14430052487)) (node (lf 16443547845) (lf 16846094424) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 3383707) (lf 135254426697816) (lf 42333143932939)) (node (lf 90673421238057828838834188) (lf 774702703892070424) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 7896161322331974303790) (lf 14430150867) (lf 14430150867)) (node (lf 1648378493627318318) (lf 1062957274601717828) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 29139004465157) (lf 1008893184392585246) (lf 972885277557784644) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 8264898035527627112476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 14227767372) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056435) (lf 140746616209416) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560988180) (lf 622659) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 8264925058224903012382) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 972862741059141644) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 675618011847245838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122439) (lf 3318163) (lf 9445777883324803252246) (lf 1122439)) (node (lf 31338833174565) (lf 105562780565568) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 95669054717996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023655) (lf 137999849668644) (lf 2023655) (lf 2023655))) (node (node (lf 774704907278172292) (lf 116557896908867) (lf 972868784883023908) (lf 774704907278172292)) (node (lf 7449468943) (lf 7822230218754297856024) (lf 7449468943) (lf 7449468943)) (node (lf 102762974726248130400632852) (lf 105565196386356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452463) (lf 134150821412944) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 864785697394393132) (lf 1098997064119550032) (lf 117110136316053)) (node (lf 16577257623) (lf 810733699934355484) (lf 16577257623) (lf 16577257623)) (node (lf 1008925627905638552) (lf 123159664394326) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445881521099734106334) (lf 9002839845076273135624) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7969822186296669536392) (lf 17046986878) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 1080969474288910366) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 1130504671069667342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 972855590743834638) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 828743700665794580) (lf 286739)) (node (lf 990895282651873420) (lf 85771571265564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728441) (lf 6641602578033813061672) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 882790749048438804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3195245) (lf 135251071254566) (lf 110511187370119)) (node (lf 128105521160359) (lf 1144031962760986710) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 11543347244) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110232232) (lf 91269867634726) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745222791) (lf 10200834072) (lf 8560118003799113007142) (lf 11745222791)) (node (lf 167130062749736) (lf 1143997876692156440) (lf 167130062749736) (lf 167130062749736)) (node (lf 9002984002601856041108) (lf 1008911876090331200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 1108016360619688046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 864790088998453300) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416524441) (lf 9371909845535072895004) (lf 12416524441) (lf 12416524441)) (node (lf 1826971) (lf 882790748243132424) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 9003074032256896827400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 9003074038853966594068) (lf 1409359877)) (node (lf 319523) (lf 900812294115098664) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8264952085320225423400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1269796) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3342711) (lf 140750642741316) (lf 7379454317793767399556)) (node (lf 11745452171) (lf 6420223625954293252120) (lf 11745452171) (lf 11745452171)) (node (lf 1826959) (lf 7822284274044454305838) (lf 1826959) (lf 1826959)) (node (lf 132507057873069) (lf 972878684984377400) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 10469531676) (lf 8707746009480191049784) (lf 14161191059)) (node (lf 31339638464533) (lf 711654508132024348) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650899) (lf 1144046259633373248) (lf 16577650899) (lf 16577650899)) (node (lf 69826975162455) (lf 9002686722688942260232) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7895918115861830975622) (lf 12886237248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 7379472335485979164702) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 698140415009931276) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 828739302619283468) (lf 3260681) (lf 3260681)))) (node (node (node (lf 882786900221427845) (lf 3473749) (lf 1098960780235407382) (lf 882786900221427845)) (node (lf 88859811084653856798556166) (lf 864786795630952494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 117659019165736) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 16846258284) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 135255500439656) (lf 9887797121270128132100)) (node (lf 129754989961386) (lf 9371720692151699734552) (lf 129754989961386) (lf 129754989961386)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 1098986071620747332) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840614172431630340) (lf 10603749406) (lf 1098986069003206724) (lf 83418980840614172431630340)) (node (lf 12416606375) (lf 6641602571436743295004) (lf 12416606375) (lf 12416606375)) (node (lf 123709622509781) (lf 131956428505164) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711438234930479164) (lf 1098953083654012936) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 7084360459103108497438) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 1062934733606715404) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 9530114062) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 655396) (lf 11208417415)) (node (lf 2751782921) (lf 12886081600) (lf 2751782921) (lf 2751782921)) (node (lf 15638143177) (lf 7822230229749414133804) (lf 15638143177) (lf 15638143177)) (node (lf 1621353597059760200) (lf 138001863180324) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750407) (lf 16107307075) (lf 1098969576328445988) (lf 25840603750407)) (node (lf 131403384971431) (lf 9371756720948718764056) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530437) (lf 954862082686812212) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107241) (lf 140747891277904) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 1153049056546455632) (lf 117110136283269)) (node (lf 1107986675349635222) (lf 864776895462899740) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 778333) (lf 16107962464) (lf 778333) (lf 778333)) (node (lf 9408965512754617893054) (lf 8707745983091911983112) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 237595) (lf 774702708455473176) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 109961766567966) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976316444752) (lf 972862741193359374) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3227941) (lf 6789077440436839301140) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 7969876226739257507860) (lf 1138821)) (node (lf 10551960965571011592206) (lf 1144000076923781148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922748) (lf 8264916056523206393896) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 1130537656821645332) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325701) (lf 3162479) (lf 118759604551736) (lf 92919001325701)) (node (lf 127555698237606) (lf 17046831230) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535388872717) (lf 1080981569856520236) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 1044926383417786406) (lf 7449960523) (lf 7449960523))) (node (node (lf 79724123619464) (lf 734173611149213724) (lf 8560172046994641551398) (lf 79724123619464)) (node (lf 1482931) (lf 1080981568514342936) (lf 1482931) (lf 1482931)) (node (lf 65426915254295) (lf 7896161332227578953792) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 5534689829625983565832) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 954862082686738484) (lf 10671562903) (lf 10671562903)) (node (lf 106115288604825) (lf 1144046257217454108) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056395) (lf 972862740790706184) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 9395535884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 10066984982) (lf 2483134469)) (node (lf 1400995) (lf 131952670801960) (lf 1400995) (lf 1400995)) (node (lf 125358554284229) (lf 8265006128515753967656) (lf 125358554284229) (lf 125358554284229)) (node (lf 7852564549) (lf 12349300792) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3375485) (lf 15972810832) (lf 9597722763)) (node (lf 3020251173) (lf 8264898033328603856920) (lf 3020251173) (lf 3020251173)) (node (lf 1513262256791060552) (lf 9371810776238875213870) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1080994218402152620) (lf 1130534360702631992) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 774706001822973982) (lf 972878680488017976) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 1080950782456741916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 116561655005256) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 107761266884616) (lf 17114783987) (lf 17114783987))) (node (node (lf 48929945346069) (lf 954873077803057219) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 1080958479172468766) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 747682759690207244) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 7969822184643240591382) (lf 2617319431)) (node (lf 127005338443943) (lf 131953073455150) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745221) (lf 9371954888128416448552) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 16846323828) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 89620802043934) (lf 135255768875116) (lf 86321394720901)) (node (lf 129754989961356) (lf 7822203197156533583896) (lf 129754989961356) (lf 129754989961356)) (node (lf 48933972369477) (lf 1080987067548958766) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192058031) (lf 118757658394704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 810740302842593320) (lf 8707836088069808390212) (lf 99516339626131)) (node (lf 16577454265) (lf 7822194192156302082076) (lf 16577454265) (lf 16577454265)) (node (lf 123709622509721) (lf 139654083887180) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 8707610875103090622472) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007063) (lf 14362001443) (lf 119309428007063) (lf 119309428007063)) (node (lf 499741) (lf 1080962877219045406) (lf 499741) (lf 499741)) (node (lf 2089183) (lf 1130537656284774412) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 134149948997646) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 15972810788) (lf 40133852209159)) (node (lf 57727112241161) (lf 131954818285640) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 7822284272944942678060) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059530792) (lf 138004279394340) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9731956875) (lf 139647641436195) (lf 1062950674377408548) (lf 9731956875)) (node (lf 1071961176664260774) (lf 7896071238244798824472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 116560312827956) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837160) (lf 1071975468972752984) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822230218758660702340) (lf 131952938606636) (lf 9445777919608686968920) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 1080969474154692636) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 1130480481410842632) (lf 778323) (lf 778323)) (node (lf 70927023611969) (lf 1044909887320621064) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1269907) (lf 900803498022076440) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 10603823134) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 1130533258372415502) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162407) (lf 101165002326036) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1062930883168305172) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 864777999537930270) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 7084333443002902364200) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 747682760361295894) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3309935) (lf 135252279214136) (lf 110511187435657)) (node (lf 127555698237576) (lf 7379400274593406222360) (lf 127555698237576) (lf 127555698237576)) (node (lf 100344237589254090412032012) (lf 9371954890327439704108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1071947981182058534) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731948680) (lf 810737553593761820) (lf 8560262118987189125158) (lf 9731948680)) (node (lf 1990835) (lf 123155503644696) (lf 1990835) (lf 1990835)) (node (lf 103367511432038939215151126) (lf 9371900858127027437632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 666607517010395144) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429659287) (lf 12080144436) (lf 14429659287) (lf 14429659287)) (node (lf 516123) (lf 7084306415907579953182) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 1130533257969762312) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 118756651761676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 130851950936086) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 810742500590780460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125358554259588) (lf 1080973873006575656) (lf 125358554259588) (lf 125358554259588)) (node (lf 16443580645) (lf 16845930564) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3473789) (lf 127557845188696) (lf 13624270987)) (node (lf 3020201997) (lf 6420241640352802766872) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 954858784151928878) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 138001863278660) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 954852741804097566) (lf 1153022668267192376) (lf 46731190509587)) (node (lf 134702591025301) (lf 7084306414808068325404) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 16107765832) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 129751499767816) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759285257) (lf 116553870311491) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 7379481342685233922078) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 882790748511567884) (lf 8523620447) (lf 8523620447)) (node (lf 3260687) (lf 8560262104693537964044) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9666265043505212620807) (lf 3391835) (lf 1098960780235767830) (lf 9666265043505212620807)) (node (lf 15503581351) (lf 954862086713409588) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 7084333445201925619756) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 17180917787) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 94567664214060) (lf 135256305746036) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 9371729699350954491928) (lf 7449468971) (lf 7449468971)) (node (lf 64327403610133) (lf 139649654702126) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718443) (lf 129752774836304) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339658901) (lf 1144006675268616232) (lf 9445777908613570691140) (lf 99516339658901)) (node (lf 12013854871) (lf 1080959578549895196) (lf 12013854871) (lf 12013854871)) (node (lf 119311307448473) (lf 9371909876321398472788) (lf 119311307448473) (lf 119311307448473)) (node (lf 14093884494345342271550) (lf 828737103596027912) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 119309428007049) (lf 15033720928) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 864777994974527518) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 10403037198) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 9445480641351349747726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205152082650513412) (lf 3309923) (lf 101166210285606) (lf 9740205152082650513412)) (node (lf 31338833158153) (lf 117657408553036) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 105564659515436) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 138004682096676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938927759) (lf 734173610880778264) (lf 1098997064119549988) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 900803493458673688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307415701) (lf 9371909858729212428340) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753663525096) (lf 1153040262265569368) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 17044108140563) (lf 810743601377476654) (lf 9003083094431732973676) (lf 17044108140563)) (node (lf 1405154423310975000) (lf 954848888547278876) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1827037) (lf 10402988040) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 8560262102494514708488) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10478164998020038606868) (lf 10201727000) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2089151) (lf 1080981568916996126) (lf 2089151) (lf 2089151)) (node (lf 140752589652184) (lf 698140415546802196) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326247) (lf 127553281785876) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 140747421515796) (lf 90119)) (node (lf 846763051944411276) (lf 810733704497758236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8657575993) (lf 16107421726) (lf 8657575993) (lf 8657575993)) (node (lf 843843) (lf 747682760227078164) (lf 843843) (lf 843843))) (node (node (lf 92918464454791) (lf 3309929) (lf 129753513033766) (lf 92918464454791)) (node (lf 7046766601) (lf 1144030863249358932) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 109962706092076) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 140747891277860) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222795) (lf 954852741401444376) (lf 1099008059235991588) (lf 11745222795)) (node (lf 167128854790184) (lf 954846689524023320) (lf 167128854790184) (lf 167128854790184)) (node (lf 9003002018649834406084) (lf 900825483691229248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 1130534364192292972) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777031044749778962) (lf 131953073610798) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12416622745) (lf 8265105201110486532124) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 1157564758318907584) (lf 9003056017858387312648) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 729663413244969092) (lf 3178821) (lf 9002983966861419020308) (lf 729663413244969092)) (node (lf 8191210140077751713934) (lf 783718703803252776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 7084360464600666636328) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 1130537656955863062) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3162487) (lf 129755526299716) (lf 7379454313395251101828)) (node (lf 11745468587) (lf 9371648634557661675544) (lf 11745468587) (lf 11745468587)) (node (lf 1958091) (lf 1080962878292787246) (lf 1958091) (lf 1958091)) (node (lf 7315693613) (lf 1130511270958104632) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422740499) (lf 1008892084880957468) (lf 9003074048749571244070) (lf 3422740499)) (node (lf 64325255864371) (lf 6641539521041959993372) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577667287) (lf 1080987068756918336) (lf 16577667287) (lf 16577667287)) (node (lf 134705476960436) (lf 6789077433839769534472) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118208171532423) (lf 963875879145463872) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 1153006725885853704) (lf 761941) (lf 761941)) (node (lf 3178761) (lf 76971182948364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 1044917583901655062) (lf 10000375941)) (node (lf 56628003266567) (lf 131952939237420) (lf 56628003266567) (lf 56628003266567)) (node (lf 1892567) (lf 8265096200508301541416) (lf 1892567) (lf 1892567)) (node (lf 1099008067021611204) (lf 15570526312) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 42333143932933) (lf 3408255) (lf 140751984918616) (lf 42333143932933)) (node (lf 130303739125901) (lf 7895981166252251250712) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309199059) (lf 1080980470479093806) (lf 16309199059) (lf 16309199059)) (node (lf 1648386740300103726) (lf 1130533261996294212) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 46731190509573) (lf 131952335372318) (lf 1044942872669454404) (lf 46731190509573)) (node (lf 1098979476296319124) (lf 92369446043676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48933972287513) (lf 1144030862041055308) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056427) (lf 882780298319003656) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252196339615170568) (lf 1008922871206674499) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575901) (lf 1080959578684112926) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1130522263121756172) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 9529753614) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 11140382756) (lf 10134610055)) (node (lf 22542605918217) (lf 954868683783176256) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 9371729710346070769708) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 101165472088100) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 117657408553027) (lf 1044926379994693668) (lf 774704907479523460)) (node (lf 61026049810447) (lf 7896017195049270280216) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974708232082422267924) (lf 9371810779537410097204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040911023) (lf 138005084799056) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 1153040260453302352) (lf 99516339626117)) (node (lf 855785096216887446) (lf 7896017197248293535772) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 977398781112287384) (lf 16107880534) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099734106302) (lf 882780299124572168) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 972878684850667656) (lf 17046683715) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592287) (lf 105563719991326) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695256) (lf 882790748645785614) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522847) (lf 1071934784022380558) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3211577) (lf 7969822183543728963604) (lf 548883)) (node (lf 8117414155484147122316) (lf 954848892573876252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 7084324435803647606824) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 85222083919892) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3244397) (lf 140748629475366) (lf 84122371432581)) (node (lf 128104447402121) (lf 15033565280) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 1144008871808434220) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992018976014504) (lf 137999850012710) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11745353871) (lf 10939990040) (lf 9002839861568947552294) (lf 11745353871)) (node (lf 3557187603) (lf 7896161310237346398232) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 131954280857664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 76974940848136) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 98961147199523) (lf 10268893331) (lf 10268893331)) (node (lf 106115288703145) (lf 123155772080156) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 1130511267736879112) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 9445795890026731372552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 10066624534) (lf 2483101701)) (node (lf 352291) (lf 92368641032232) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 98967321215016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 2056228) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3449251) (lf 14496235600) (lf 1138699)) (node (lf 15772016811) (lf 6641584554839210524696) (lf 15772016811) (lf 15772016811)) (node (lf 1958031) (lf 7896071250339426730030) (lf 1958031) (lf 1958031)) (node (lf 132507057823917) (lf 1130522266074546232) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 1144003926019784732) (lf 8781532985775163473976) (lf 12013723795)) (node (lf 64325255864357) (lf 7822131141761518780444) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577716439) (lf 139650862661696) (lf 16577716439) (lf 16577716439)) (node (lf 13798732086116386390102) (lf 9127100424) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7822194193255813709854) (lf 1564843) (lf 1564843)) (node (lf 761885) (lf 10403020812) (lf 761885) (lf 761885)) (node (lf 3293449) (lf 8707691942095406694412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3539285) (lf 747680006884605974) (lf 1105927)) (node (lf 10847144904496058220550) (lf 900815592649981998) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933703852101) (lf 9371909852132142661672) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 15973179502) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 1335363) (lf 140753058660456) (lf 86321394720907)) (node (lf 129753983303820) (lf 7084333434206809341976) (lf 129753983303820) (lf 129753983303820)) (node (lf 16309182611) (lf 1080981569990737966) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 1130537660042870852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657363) (lf 1144003926154002462) (lf 1107993268392165444) (lf 86321931657363)) (node (lf 12416606359) (lf 7084324429206577840156) (lf 12416606359) (lf 12416606359)) (node (lf 119311441764553) (lf 15033172044) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711438234930348092) (lf 7231871349203642138632) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 119307280507029) (lf 1144030864524427348) (lf 119307280507029) (lf 119307280507029)) (node (lf 499765) (lf 7379508364282998194206) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 1130533258238197772) (lf 1827031) (lf 1827031)) (node (lf 3408153) (lf 118756785979406) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1237127) (lf 3490145) (lf 14496235556) (lf 1237127)) (node (lf 7046766631) (lf 1144019868133081152) (lf 7046766631) (lf 7046766631)) (node (lf 14564270217) (lf 1080962878158569516) (lf 14564270217) (lf 14564270217)) (node (lf 1621353597059760168) (lf 118757658394660) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1215997189164187654) (lf 1179683) (lf 1153012772662198308) (lf 1215997189164187654)) (node (lf 131404458746023) (lf 7379562404179991855128) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771155) (lf 1008905279020564532) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419363565) (lf 1044953871208480856) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6641530511650192507012) (lf 954857684640227372) (lf 1099008059235991632) (lf 6641530511650192507012)) (node (lf 1107989974287171734) (lf 7822284264148849655836) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 761939) (lf 139653010145376) (lf 761939) (lf 761939)) (node (lf 2105473) (lf 9002893888271801679880) (lf 2105473) (lf 2105473))) (node (node (lf 253979) (lf 783709907710230552) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 9371846796239801221150) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 1130522263255973902) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260709) (lf 7969669061156398088212) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 9002893894868871446548) (lf 1204357)) (node (lf 10551960982613777399830) (lf 756691608480841758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 1080958479843557416) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 1107970730417373204) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3211631) (lf 127555697705016) (lf 110511187370117)) (node (lf 127554691580040) (lf 6420169582758764707864) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928820162573) (lf 117659287601196) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 711654507528044572) (lf 972868784883367974) (lf 79724123619464)) (node (lf 12148170899) (lf 117657945423896) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003799) (lf 8265096213702441074752) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852433461) (lf 81372987424776) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 1008905279020490804) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845361676440) (lf 139648446742556) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1663131) (lf 1130522262853320712) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 101164465455116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 118757322850326) (lf 4630618117)) (node (lf 1466531) (lf 11275468840) (lf 1466531) (lf 1466531)) (node (lf 116561655931012) (lf 105564391079976) (lf 116561655931012) (lf 116561655931012)) (node (lf 7852564517) (lf 16845832248) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3391869) (lf 16375513168) (lf 11476770955)) (node (lf 3020251149) (lf 1080956279746527256) (lf 3020251149) (lf 3020251149)) (node (lf 184723389907016) (lf 7822320302841473335342) (lf 184723389907016) (lf 184723389907016)) (node (lf 131957302050988) (lf 1130537659237564472) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1220629) (lf 810734798842003486) (lf 1044936275599687736) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 86871887822876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 117661166649416) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 9127460872) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 131954818441288) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 94568603549726) (lf 1466523) (lf 1466523)) (node (lf 123160135106716) (lf 1130494775330652172) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162383) (lf 972854491232206860) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 882787995705966614) (lf 1543626759)) (node (lf 11342766215) (lf 11678122030) (lf 11342766215) (lf 11342766215)) (node (lf 48933166948361) (lf 16107503656) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 16509747227) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 86871082819614) (lf 140753327095916) (lf 95117487743109)) (node (lf 1433647) (lf 7895990173451506008088) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 123156980039726) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114734831) (lf 138003205521488) (lf 17114734831) (lf 17114734831))) (node (node (lf 117108525670547) (lf 131952670957608) (lf 9002983993249698086980) (lf 117108525670547)) (node (lf 12416508055) (lf 1080958479038251036) (lf 12416508055) (lf 12416508055)) (node (lf 119311441666201) (lf 17046683724) (lf 119311441666201) (lf 119311441666201)) (node (lf 70927023792239) (lf 9002758780282980319240) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 101715094446217) (lf 14362632278) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 98966650126366) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 1107970729880502284) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 135249460641806) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 16375513124) (lf 40134926082057)) (node (lf 3825541157) (lf 13422952520) (lf 3825541157) (lf 3825541157)) (node (lf 128106595131529) (lf 7896071249239915102252) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353596925313064) (lf 129752774836260) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 87420906365063) (lf 139648916652158) (lf 1044942872669356068) (lf 87420906365063)) (node (lf 1071952929991475342) (lf 8265006119719660945432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 8265105214304626065460) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507124990184) (lf 1130534362850115672) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7822230220957683957892) (lf 11543085091) (lf 9445831962804215513176) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 698136016694919176) (lf 778315) (lf 778315)) (node (lf 8657838145) (lf 1062924286098538504) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269899) (lf 83572548010008) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 1144001175227039774) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 1071941932995690510) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 107762072190996) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1098959680724140052) (lf 1335431)) (node (lf 855771350710796430) (lf 86871082893342) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 7379481348182792060968) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 882790749182656534) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 3342703) (lf 140749837434936) (lf 110512261177481)) (node (lf 1400875) (lf 702645109854011416) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 16107536428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613))) (node (node (lf 9731932296) (lf 864776894858919964) (lf 9445705834526858215462) (lf 9731932296)) (node (lf 16308920467) (lf 16107372568) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856315822102) (lf 8265105220901695832128) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 134706416615636) (lf 7969660047360073564168) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546515) (lf 1144013272338382900) (lf 10671546515) (lf 10671546515)) (node (lf 417835) (lf 8264898036627138740254) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1071941932593037320) (lf 6510321741) (lf 6510321741)) (node (lf 3457285) (lf 129751768203276) (lf 3457285) (lf 3457285)))) (node (node (node (lf 78582687194285503361908741) (lf 3178833) (lf 134150485868566) (lf 78582687194285503361908741)) (node (lf 88255274378863047984037892) (lf 864785696119324716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1761481) (lf 109962437656616) (lf 1761481) (lf 1761481)) (node (lf 15638241477) (lf 1269840) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 129756868477016) (lf 7453250302387237781643)) (node (lf 7315234853) (lf 6641602569237720039448) (lf 7315234853) (lf 7315234853)) (node (lf 5839167571) (lf 1008901980485681198) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 972885282054144068) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 954849988058832926) (lf 9445705844422462865464) (lf 29139004497941)) (node (lf 134702859460757) (lf 7379454319987958022172) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348761) (lf 139651399532616) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 130851011411976) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 123156241842252) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 783713201681711134) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1130511268005314572) (lf 6510338079) (lf 6510338079)) (node (lf 3326223) (lf 8707836057283482812428) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 1153003976569520150) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 131953476108340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 783720898263105580) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 17181139072) (lf 16577847527) (lf 16577847527))) (node (node (lf 702640716170477700) (lf 95668451541038) (lf 140753863966836) (lf 702640716170477700)) (node (lf 4228243495) (lf 7084360455804573614104) (lf 4228243495) (lf 4228243495)) (node (lf 64327135043605) (lf 864790089602433076) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 138004547862608) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525703317) (lf 783720904101576748) (lf 1044953867785797712) (lf 117108525703317)) (node (lf 16577355943) (lf 95667980976156) (lf 16577355943) (lf 16577355943)) (node (lf 123709622395033) (lf 123159530176596) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358953199) (lf 7969822176946659196936) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 828746454143238280) (lf 15033172035) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 7822284265248361283614) (lf 12685058205) (lf 12685058205)) (node (lf 70925010329681) (lf 16845488142) (lf 70925010329681) (lf 70925010329681)) (node (lf 3359007) (lf 7231952417295469838350) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 107763280150566) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 16107307084) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181279307) (lf 9371810775139363586092) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 134150821412900) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671497359) (lf 711652308504789016) (lf 1153040260453302308) (lf 10671497359)) (node (lf 3154485289) (lf 7896107267041817853976) (lf 3154485289) (lf 3154485289)) (node (lf 134704738771093) (lf 123157382692916) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 1130533264412213352) (lf 1990771) (lf 1990771))) (node (node (lf 17044108140551) (lf 864786796906020910) (lf 17044108140551) (lf 17044108140551)) (node (lf 1405158271937216536) (lf 10469605404) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1810643) (lf 16845438984) (lf 1810643) (lf 1810643)) (node (lf 141303419248833) (lf 8707836055084459556872) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10478164998020038606860) (lf 1143997877900525592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 117658348077086) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 9932333076) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 129752305074196) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p39229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd692187f4a6030fc41b383a5081d4bfe32e828f08ef11dc97248278076136c091842d0312209c3e3c8b10f8d4bf60248438a5f71a4c35552f9867a05ca97bc7570d854bd60918188a553196c23692a8a5e7186c013434f869e0efa978c63b00924bbe2348438a5c318fc97052ed8a5a1662902c65908da48121b1c5d50ed90d7e1af8363077d4bae40d88aca5d31cc445188a79162229a973c65b08d24b9631f868aa5c7000c077408380420392040c0810002020a970c4690d0d4b7e20d803108594b76060811ea5b74b1c35852d98202047296bc7d50fc1492e257811c9053492c41452d5840605da969c22d0caa093a968c04b08e610ea967c2e104994b3620185d904454b2e171824ca5931acc963c61d0e3d4b1620d863509b210b291cc46b24714b0e14e8c3ea583154495fc4c50a654af626d842ca57715ac21f85649f4f00bc0158fa68f5f21943d752b983a64ade03080a8a56b19941b7c06508950db61b683ad06dd4ace020811324e14ac631e868aa44708ac91152af87ee4712956c22d04e6093c92286748f7722ac3dd52ab8c324aa6294844aa54f004c0d652a591361f2a951c291254311e4055434b82da0d1e1a583a5068d4a7e2d885c70be94a760af85b50a154a6e2e485f8a533175436b8764a3cb10048f2529787920f4c6345295a52a3fd40df9094a52b06f40e18ffaa5270dd49455291a5224a4c838827d212d4a4e140828920d14a4679d8f3304fe3cba947d0df20f60ccc803528d9e2e3d041998f2ea5172bac1bd8ce4a5134a247fd9095036640da944d2891fea06ec7f55289838206d48185287825205ba393c71717091c8e2d885590be91aee39386130e451ade35d86110d6d4a1645e87ff91421ffa27ac4f50b314a0e3838720844b0ea41d185cd04494a060828026a4ff0fe41b3527d825206b293dc60f0c221baa444c81b111108fe1158035058608fa93cc12902e949de34b86b8a4eb02d408852738b9e1662938c0b501c149be3a187848bfb055c93545fb8bfa15f42fd48198742209440c526d8c8a10f42da8505230949ae2da9184a4d31b5c3c25267859a0b5415480dea3cf0ffc8f3420d83e20832932c5cd0be9498e05a80dea4c307dc0f880de898f131c386525f846a0aa4013525da31a0e540b7525b87e6103a92cc0fb0239229644d88a4a433074c90c525787520eec16552558466198c311525390461e9a291c1310a461342928c28b0cc6018c12f524f80be4882926c07d0fd71fac925c8b30f5120164558804a49319c4923c24d248b208c440484390ca210a921c8b11001490615382f29d6f3adc1968e14a47f138491ec8bb109722bc425523b88ea48e6022843aa46f188c3a2870b0b3148d62ed878aa467195c34448b78456474c121479b916e1e6c43485e6a4630f1c204442b883610aa917d22f210a098c838522f84f609bc833522d845608fa912c745244948ae20d862b08a210aa914c7b50fd9489e2e485f4a44b1c242cc5223865a18b401c8240a4430a9c05d8110a43f04a40b840e78bb2100c3b540e381c6005407351a387f6468a90ec7430ba21cf43b4521b87a61aa43a844a590de21c4410422383e6088a24fc49f0ae2129228ec59d0a86178a20cc51d082f1e743f1417983da179c26e81fc82e705cc00b8178815b10641d18416815702b400980aaa43301840555217809610da90ac5e924271d6c908c8c310cd1f4645787d0a41f10043b6520d8c7e10d2905c64b0ce94826316823ea40f0ff43b352058a4e112a901c0bb05d60442900c63d0d1147fe18e83bea3fb0c541b451fba3de203a8fcc02103591db63a1876c9023226c40851f78c8610d26fcc64308791f0e45987c2912b22c444a4df79bf237dc2cc482d90ca20b28f7c8b30fd51fce09583be8f331e643f940bf83ee02fa42cc89b10b11f7e8f787dea3eb1af417c47db8b661f6a8f9c10f05f147c61f0820aa3df231443351ed82d2055c013416382a6058c01351eb821e47a615382f8841716d410551e78bae07cc0878224a3cb1d0c2ea86e90ed5478e1ed84148f6b22ac3da51e1a3c21df43bc8d0ea3c335343bd8d0ca3ab07c48ea47c591361f12447c8ab111d477e383871ea3bb22cc4144851918a21428edc7d510d147668cc8868a3af214446288b48f3b1e7442a51d587b608328e9c82d10ca1fc23b3c7430ecd474641488b31105473e40688af11751a3e15382f48d1b1a34307868ea39b1e8445f51cb81821a7c8e051c9918622d28e3c3d9081d47161c8918a85fb0dc41da82fca38708d411b83bea3830a9c16851bfa35e10228dec81f0fab22e43ea51bb87ba0b2a8dcc4bf0a3946de09b870f0a1546d618a91b3854e0f741df51b183da16bc0fe51afa332207a8d6c3df02ba46128d5c20d04120f7c0ba51a9871a079a8d3c5af0e9d46960b281e8a34707cc0ca8222a343191421d48758fd2208e45887f48f471e8c411478f8f1e21d4306519f8252009a8cec1f30449466e262850aa33322e445b5197903a465646287dea327232c3f2c8710fc9230e46288c2a3230304168518f881e0e941b4518d871e462e1eb840ea3130f7416647db87c208323d0c7a10fb5461e52480c91501082e0f8815f041546160f8820aa30707b42d183c703f946060f785bf07ce085a2f6c0a103d117ae2f6856d0bd545fe34e83bb0b31) (ReplayFast.packedGroup 6 0x1422922d24526e919de9ba88230ced210e25c88430ce94e8605493998082046a437d39910dd4e7e0ac8134a69700dc9a5536b8c6a10b2437d37f10de3f1a43dc4fd087521be43d936b00ca4dbc437539d85c209329cdc28f01514e6603188a08f231e4407753978b1217e29b5c06510fe112c307906d26d6011421c53958cb21a2a9c9c3db23094d9e1fa821ea09712c4823c0b901bd411618b813490df411402b907120ce21bc83a5045a08e41149b3904aa7231b6c346538f8de21a1a9c6c28f00c6029a9c5c233004d43ce18d8134a1cf07741b650e3a1ce43cc13790e28f231eec3c853898b1217d2539c4db14e54e1e420882aa70b10e421b86450a1519de44086758cee17fc33a51a18b9a0882282c50523414e0e022806508964e063078438a6ff019443f537d808a4dca9bdc5d9044d0bf61fc82fca6d31254215487b80c221fc9b4801700c222bc03081d103a621ec8345379a3a24dc2922d24526e14dde9b8862b0076220c8ee842ca6d3018443f9368a6e718fc21c536d890e12c29b4c06126d2074c95c936d26e54dd602c82e10c9e09329b9d06d08961924307856908724dca421c843110d4dce2ed826109722104442906b20e24dc63158670a6df1984225536d80c241b4225860f08724dae838845120d54da6030906d0896228433093651f8e41c4833907526cf01644375365a0e2116c8375357856e0c943cf534b892a48aa43dd06f20da41c422d887aa68f190c21c487b91423f1c838887b20cd4ce609488aea59f0fe41b452bda5261a32956c0cf004d4a4e3bf80aca49317348ce520b8b660822904c6f10d19439e142826b21cd46ae91385c926b145fe331825e918b159c2b488b98b624a6a459c5d708064672458c7c5002121ee02c887a915f06b41fd88ab8bae4672450c669089521fe32d844a904f06d441341798b4605e243ec46b26ad21ee32792ac90f307c48d548718c9e4922437c64f24152196327934a90c707cc9a348618e8e45fa42fc0512671217602a92ce90b71014949442f845648220fec1ed03f908660f78218847b08ac11e42438456090a11dc22b04750906115824083ff07b40ff420183da08020fdc1ed03f510a620d84288493106c217421d83de087210bc1ef042d08560f78214845b08b4124424d845a0932125c22d0495209622a92bc8fcf20943f347dd904a1f72405c871101520f6438886e903721c441e479790361e5a3dfc81b0f7d1ec640d87b08f4b21943d2479590ca1e5201fc8a1007d20ee450883a901b22bc4064809917220223cfc8b90f3d2056462881480bb231402e44839156120a420c8ab10810c4e45983128f6722cc3d944c39162130a3c9c8b10f251e36458878c8c1b21fc306484590fa183241ac87b0c1920ce43c860c8af7218c2bd481790be15ea40ac85b0af5202e430857a901321742bd44c3908a130a241c83309051e9641a84828743205c1d0479f902a0e82189c80b06251e4e404831280bb1e9402e403f8f3e00fa008c79300211e463c880108f1b1e3400847958f2a00423cbc79700214b2632092c8a60b07c498253638b6649929b0c54d253d4aae03792aaa5470774951525184664942263c745098d08fe319823ea5331d0c94c522384fe488a9afc3f3238d480e03492028fb707c43ed413583ea04d2386c7450e190ac611a82b08ecb1d0c3b247698e861da23b5c7430ed5097e119825e840f07c4103420983e20822107c1f1041d1a763a3869c844307cc110422783e6089a10fc1f3043d469e1ea91a6a41f175490745318cca14c290ec3fd2439039e3a180e6a6bb0634013535b81e2009a16ac5b502e90b3e16783a705a94d662c084b0a6af01149aac6450871226e36d86f68f9704dc0f147bd8f9603bc44d87bc85df15ec1d082ef10c14d4e16483bea57b00ec95e524984de49229a8c46f0a4e4ad29a7c64325f946d61fc91b485df21c440b42ed8466494417682ef248d4d3619081748ffb206c3fe5247869a0efa905c26f045a482c1719246a683197c9a05249845a0b8c92452eb808a11d495c47cd8e624bac3e6534b84e64b4c9a4d2450ce54d1e1fd821e909322e442452bd883618ac95e4503825a166227ac50309e94d1611682e9049910b620d842ca68718a4339424f845a093a9a0c75f0e814cfe32091dea67b00b40df807ea677041c01352cb845a4b2a42ac57b10aa22bc42f53398c9e4b3a99bc0b90b314cd6315864b0ce122263d888890ce14cce44487b0a41f1ba49075331905201fa994c1d726514bb692980788a5f14bc97652a980de4aa2997c4f10b3112b625685988a6301bc298844a8017002c0775215809610e2454c5bd242921de2a18b10801b19443498731115222b4459881b10ee1f34306800d03112236459888c8f6f22c43db489991562262996c2c10c62126497d47f58fea0c1a921c22d24854cae0ec9329808602a2993c6c5264b1ff440d889ea5a318fc9685323815e03ba990c779263f172c2fc531d820202aa968c4fd25a1204e462881307414c6e3e5889b0f594b8632d92e0a6330fdc3bd8414a62f0f741a452cf845a09b496753158b9217ca989c7070e814c4631d86970dda1ad2987c1d9261b010c052530b839a02a2984c4ff0ad5144602180a28a1b14342bf8510a60f18f43789232a60b16d41045303876a0bca921c24d0616)) (q (ReplayFast.packedGroup 6 0x1f744609506aa2b16cc913551387ae526a8fac0e923e954461eb946a86530ca4100550f8b664a6aa42c5b1290949ae1ed926a894312842bb85e2aa1b094417a550b82020be2a84c5350bf5541e35485ab0ea554162d5921aaa071b6c08084b0aa03026c1c981e8a9ff171c2fc54fd90961392a70c48729c153ee12d927ea9f31cd439d94f78d5e1ab431154f587d21d627e3c3f11f8d53ce08082f2a9e30f3c38b874ea9df0e2420754ed87c20364103814f02b6021492f94caa9d701bc0f354e381ae538aa74c2a702021ba420082f8a9cf1dbc2fd54e58cba1a1aa71c0d1004d538607a80bea9bf0c541a254dd8bf617d42e58782a9b71ca40bd836ca9b3095c1b354d78ef217ea19bc3cf066e1d3aa6ac6d908020bd403482f8a99b0f84a6654d38db60bd2a68c4c90269533e3ee884ea99b16cca4154cb81b20b2aa64c3d50b5e1a7c3a854c787b2526aa62c4470c45530e3878344a983155491354bf8b6252f62ad9226a8f3184ca3c54b98b6652e2a5dc8bf107a178aa5cc77f253552de2e691a2a96b0fb41f78bbca9170ffca4554b387de1d64a58d193043152be060869f05a1473e09f81fc866f473c19b54ad869252ae1da82cca953103ca53c3af059952960b59184a94734f42a38d60a9431d5c769549f9016232aa4ec84b09c1526e1f98414a9330fcc17c549789de1662a4ac5b32725524e2c38506a9230cac16254858b8e5212a47c3cb0b4a0324a46c1490401522e07e9248a913156c2fbc5b10bed521e1ca80aca90b15342fb548381b20832a40c7d50f9d51fe16582ab0d6151f60259346a8f7190439094798c3a1ac28c5c3f10706462aa3bc4ff0d7551d60bd872906d551ce12882f2a8e30e24346546f8b664752a36c5b3041951ae1f8838b082551a631c940ea8cf073493e546584ee516aa31d37f08e20674054537f88e24dfaa30d423065e47eaa2fc05100f151760de940d0fd60202a2dc03d2846474c962519f80ce467aa2cd24d281d515e017924d288151563278055049d4dae26f936aa7a301a49e854538f5e221c3278672a8a3011c96a817723864ab2a27c02d08ae4fbaa26c32d04751fee3fd844d0f5e01f2a25c2790c6e0ccc03c87eb04814d3631c934ca893174c8ce4381880e0e0296ac04725a9511e8da825e951329d421f8a88a88b214c28c5443809210da43dc46710f55106316940ea87f0fc48e253f98f5e4fe2a1ec81f081150ee4028306a87300c403f54378c5a192c9fd940ea86b014403e54338a52119c4504889911201f2292c5250a4216623e2c7c5048150c60e18080a85f13f490b542d8c724fba282c04b0a0950ae15e8306a5df18fc97744ad895212b2965c653259550a625b942790821eaaa11c32f28451b2631e86868d8f1b1c30186c8a84b18e421554238c6e0902a10c32d18514da631c9368a83f0c541b551fba3f60df23e2c7c502995076239868aa837196c23492b0a833494c12654178cb65056236868aa827197434554118cd2097a8e8c42b23a219c2a07c035057a48b2a06c03b065a0902a05c84b102d502618a83f906d5501e2be8532a80b0f748e0540388e2500632d868aa7ff064409a53fd80c2074405453fba3de220c33853f9910e19d2939c4c524e54fde2c385f4a7eb027404d8c3ea7e700f431c93ef065a20bc3cc8240a7e30af49f253ef89b610b29f6c27b08aa4f929f5c32d244647ec1c053e980b20b843279242a71f195c9c753e7857a29229f2c639245a474c21653e3875e0b429f0c06508e2029a9efc5d704451f163e287eea7bb00f43168671110647bc91693db85664aca9a6c03d085a0904269934ca48b193c92253d98c9e09d412653d78cd2040412f53d595162a3c9e9c53715094d6e094935b24f94f46178917ea79f009c0cf8110a6f34de49a5532f89f24cba7e3c38b081d000e0018fc6816f0b1c34d80b6a79b0fc420853cb8bce202443453c9862a0d029e3c66704bd4f1629f8a8aa7870abc31153bf85f20ed41568027026a4ce62c3858f096141d68e88674a05f04d401349ef85ca1b12437c28520d1210e30b86b08cef0dd4530400380064f2a05bc0b70561000e9e2906d0cee21bc226846b277e000c25c8841110a19d4142906b0c5619b4326906906b241e2001c46b0cd2018c421825f07f208cc83580030db64ee2001c62b05ae11349e3907505f2010432582ad0cda009c4418881024247743db87c7104a3fc499c902f00ae03bc001842d0a8a4f22421c063089a0984145809f108609842f0906b20d241ec33a8883110a47744208825096e3fc4249933920e640bc0dd89fb0dde094483a82e513dd4efe33b80630cd221bc83680a104be02749df86db15214efe05093c300ae4efa9e5c86f08de41ba9e4c53703114f1e226846b20d63e549a5849527614f16437847120e14f0e226846b20ea41ac817864b0c5607347f888252783474433653bf812e02740318233089a11ac334907520d6097c325862b05ae19b4441888123ba1edc9a5882501de3e547f880af004e053c06f53bd87ee10529ddc3f5082919de33b8fc6a7732c7c29f8d668cef419c437847110de1134917867720e14ede2d89226a76b195c31d86ed0d114ece1378676a45748ac9d8d387096d4ebe31d8688a75b0ff41df53ab8faa460a9d4c3a704194e9e2e48722a74b1c2c9a053a38b62) (q (ReplayFast.packedGroup 6 0x125cace80c500961e3409c8e0e800f001c02880cd092e224a522c4991919224e2578de8847f08fc03a4861ab3a323211fc2c100e608fa403c42b105201f211fc4af07520eec168811920da125c5214075847e201c13c8db10b0a165c73b858d0b2621841dd83b100ea0bd411f8261100e09e41438283148a0be41d482d12b3a0b044494891912220b42154a4580320edc2c98e7316a6399a403c23f04c20eec1d8807505ea16142c685970b26218473b8019076e201c5228421287609ec13b8d991b122d4e32e863f06b2188ca0d870c948b201c6b982c107520eec16883b100ea0be46c6849911270404521480787760ec403a82f9020239dc6e6804507520eec16883b100ea0bd411f8e4f0b1a164c403943b04f609dc7618ea506b20d5c9518ed11c3e3afc29985151489201e1dd83b100ea39dc6e68045008608fc17a82d700520ea416888071b621264521480784ee5674318869303e22d4c355888b1122224c44a882d0f321b1412482430ca2052470483591c2d08fe1dd807505ae39dc1d482d1100e00a497a823f1ae601146de8dcd1b6218c4782551fa3de200a11fc2c1060e200c44691ef265a08fca1dce6b008a360297acdd11b3e0b040228ec90932304c0488a42900f0eec1d8807505ea0b5c73b80291b9a201c3198f05a45a3b16a1d87ec98bf387c1ab8ea498b73b242298ee096af36f42298dc0900f00a46e68db11cf60c1c4018807111a1ecc3d7932d1cd6012c701897500f2001c066849720d925d60de81b11cce0d5c70d407580ea38b237fc5bf2ac101d662f807504c2566c13c827b04be19746cc407598be35f437f8e4f0d263734319823f0fda223c3558497100a1fc418382e31c6256741158dcd1cee00a400c83a907760b440f8804b1c1e19a412f8c5b16ae031403a844d08d250dc76c407592ea07c45ab87af190a22847628ac9027201d43ca4ec5835e067403c80531c41316e3348e0f0b0a16342cb859310c20ea41d883b70dee0a3431f868510fe3aa41a08623065a06f439b951f157d1bfe62f83a907760b4473b8e4f1b9a16142c685970b2621840148db11ae618cc13c922d0fd2208c76286ff1b6a015496546ff8d2636c4319802904f248b43f6888f0d5647bc44187e90f8e3c146e4865d051a56746dc8db1045600641d483b7009618fc6d583410c460cb437f896318b61e3c32886c11bae1cd46394f058c9619c4226845908c236f46e2804b286622846d58dad0a26014c0d892f49d8b0ea41dd82d11d8a305c7828db498bf36bc73b804507520eec1688e4f0d263734ac58c5f0c6608fc3f6888f2b3a1aaaaccc2e5060d317e02281f703e639ac24c8c5f18260b9404881111bc1562e02282612b1639ac24c8c5f19160b8c7828e62ab170984022827b04c6562c24c8ec327163a22ac5c2630c6609840218693005207c45a986ab1916224c5218799011e3c141218ac5027e381a9c5c65d04bd3c1612f865d0ded3b16171826d18153a6622f8eba9cef3b141d483bb05a207d41d881f71cee4e2c17a4e779b9a07d40fb958d1cee562c78282e327163a62ac5d58d2b3e07d40fb84971dc20b8c9c58e8c9cef56340fa81f71ba20b8c9c58db49b9b39dcac58dcc9cef0af41608e769bef37dc17282e11d3937de2cb858d0b0a164c6f182e31bed3b161d883a907760b44aca84af05e63b140fa81f72b46566401355a59d120b846f355a39b6a36a46d882e1057e5632acccec505820ea41dd82d11d8a5654ad189510c2a567cacc959cab475654ad18db504c636c2ad1c2c12b3e125c746826320d956861f38408ab3f07d40fb896b004d5676ace8497092636f2acecdc109323aeaacdd59b04c609e46c2559b9cc609b46c04edd9dba09ec1378e629dbb39cc1318e949d8b0ea41dd82d12b2a07d40fb8dcd1d32009c30a8e77057a098c4a88edd1d8a566621c846b08d20a5a76ec3a907760b4473b8dcd057a3b744b55597813e0a5aacac1f503ee4e2a76ec4951db9564e13d93fb085d564613d842f2b1f47bc441866eab1b07d40fb895f004d562e15f8db0ab13060410a5587819207faac2c38d0535560e0b2839303c956062a18a76aaff190c3208506aafb1ddc2d091bf0ea155ee11a823305e555e62da80bd016a16641d5820caaef168c8e741a78342069c01355758b7a07b42d18808aae713142a78508aae30ab417c556f87f6174c0d48222aadb16ec2de8d24aad70fec0ca821eaad3174c0cb8220aacf174c0cb8222aacb0fec0d2821eaac7163c2c48532aac30864aafc7df0bcd54de2a89536aabb16f42df8be8aab7094417b55598c1e185c35c86f6aaaf0304074811aaaab169c38b8753247a5542aa9c0870239554625f853b09c9553e2ea8768aa9b05741a3554b874e54faaa4cf4b220209d487455478136047aaa2c61d0e49550e2bc848909c50bee37482f785f60ebc17b554182be4c12a8cc3df2a3154fe08086db05f154f63748786a97701ac225521b8b3e52ec90d553b8ef254c636c9530aa731cf4a8f553782be1422a9ac76f253554ce3d1857aaa6310043b5552f8b6646b2a96c0e9235554ae3bf85faaa530fdc2075527829e54962668134aa47010c053552187ae0e4420954fda9fa22eaa8fc19d06d554761f785c50eb5546e24380beaa33057410354c3826e530aa8bc3f32389523e1e8948f0e2e) (ReplayFast.packedGroup 6 0x16342c9853311f2371424a8a8091f311341d8858d0eda23e46eb8e29092a014c0dc84b7284e01ea47cc44d150212546e88dad0a2a2a2454686f30eae376210dc58d0b2614cc6b98d911b1a35ec6ca8da5092a145453e41eb800e18ec6cc866903d6113447c837f03d6163410d83a907621dac2088ac31b22367c6c68d891b4e113c24a84071b2a344c90295aa95874f9c54eca9d1d7e114c76a4a9d88ae117475d421b96ae35ca0f5c37f1b32001c1d4858d076216140f5846d04362a743798685082217cca0882d7158637046dc8dc51bb20a0c20385e118692b0e561828315a23afc76a8efd092a101c6184ad18506070c04087ab2452201418584071d0d2b0e2c2858d0be63aa47528eb91d5a12547824a9d800e0eec1d488f484370dfc0038d731b22363424a821b1aa523d616586b6843736241d483b10de6369c20884071a2107ae1bf800707520ec40f58d731b2236346c484951a621bcc6d38411080e341a0f5c58d0b2e12c407481f31b320dfc1dd81eb075207c41d882cb1f4e56cc47a817b255214c43b68daf153a094456182bd16a22eb46408c890b5a52d42e2821b15a212343f093f1092a202426a8ed495a33a940e18ebe9587399c0e18e6e953b02043d491ef1c7635dc71648f5990e36bc15e8fa720da399c70d8e6b036e1254a14808086ff001c31d81f703ea366411980270b2e0eec1d481f10b1a0edc234804b059622842588d7911ea5074ad78fa706820dfc29881e52b6a2b0c15e906d1cde567470187ab12ea210454e80c9096d0dfe7d395b307520edc1a088a10b1a164c2998251033a56d456182bd1cde56747018e670f5a25d44088ad106020dfa561c1f116a231ac561813f1c1338440e18e08ab6b0ea41db83411b6236ac6dc81bd065a2b82ad9d4112b63040451655af8b1a164c14683572b5b4e54299541d8cd24f9c146941c91eb001c6cc83a9077607dc0fa82cb1af211a445085130466009c025802911ea37046d88dab08ba09e46e292a91b5a014c09181b110c23b963d387c7031123d62c6859708d212c445081f703ea08cc013804b00520ea41db88f520da383c15e8ee51daa06fcad6835706823aa4196819d157d56b613c8e2110c21ea48f7944d2b5a4b9a772c2790cd24aa4710805303622184a2587a91dca47bc958944d2b5b0a3475448f588d222840fb81f50466009c02583a9076e117447a9411051a0d049f38e6f1c223ab415e81bd065a2afca1dc19d03c94f9e1d883b7240a4aa41b548f5820223d49f38e7a91eb0b5c23481f703ea08cc013804b0c7600a433481f10b1a0ec452482bd1cde380c90292a90eda3a0c70d8053024623d43ab8e8711f31bcc34348f591f21b1c50a88f5113e030c3cb4d7983ee07d41198027009610840148d7328760af46bc92e6ab571d5c6d24d799af20ea41db8261051a36241a0944d065a1fb463788050de60c342038da6ab534aa41b8559f86421aea6cccd990b2e0eec2c683b103ee07ccad482f52b3e12c2a15d42b1cd53a3674684531d114bb602a92ed259556a6003863b07760ea4ad3c6970dda0b2c35a4f01a3a64da26ccc82507760ea46e48d991d2a09b4ad38f01059639cc14b82bd11ba2892ad3c05504da0b8c96587f9100a0c1caccc2bd1ce54fc6015827927e151061d483b1081d295652a8a6b0602291a914c7ab100a50aa7d3c2790506399a066d229019935de13c9468904b001c6bb8697104a0eec1d48e990c860b2c35c4e999f4e116474c4fa79b2211446c64d77904a07dc0f98fa71ae6367c6c082bd04f651043f688052b320c1c6bb82d72b3f047c0884fa783ea07dc230828708b2117c75d8ed51b823e9c770906d057a51043f687f1100a1ebc18382e31d1a08cca1980271c42012c4308e0ea50f506c70f4e23a7a20d5c14e48259afa20949438e231cde0a1ca2b943700a23bd42578dec9c4720946be92871c4638b230ec61d0d71388e143944128ae50dc3f8805100a61ebc04081af2836388c2578ddaa50f0a1c6e28db1005e4a1c3d78887050e19d2943c08100fa06bc029941b1b59389613d9440904b20947128d731b0209eca2091ef1106360413d86749c4b38ec14381f11c4a36c4316802f0cea220c44391ef0f5e09040408321035e06e40df8dad1b56012c9434e259c4a0a1c9fc959d8056020403e81c3037201547338e1b06ae398a712c287288236168f795a2904b361414393f91b0a0a1cacf9075050e00c43158825085a4b142698e35010201f40d78e2500aa07c475092f91c0d38960f88081035e06e4ace835702e60cf4712559d86ae37f26c2d59f1ae636246c2827b1b013616ace864d0c9e36941ac8d84ab3b18ac339888323de5672acfc2852b3e568e4418674ab3f0a148f78675110e1ebca188d732b3b51a46c0558b8d2e4952a0dc1f503e6504e29481aca763193433952f584e2070c03f52f383ea07dc9794f058bc2353a73bc6170d71385e3b98d049bd318ec6e6c6ed0d0d2d4e31f84732825291624a8a429127077498e4007800e392a430c053036201e211fc0b10199001e1d483bb05a239dc0038d7d047e011471d82c1148908fe6b980451b9a218203ad3b10855001e6d780751cee08fc13c8633281e1fc43d787ed0f6a1fa411582c100e600a41d483bb05a2001c03c889311bb12bc08c4893805207c45218a0311ba)))) (q (q (ReplayFast.packedGroup 6 0x369c76447b1808e01cc1778e4b03e21ec408e80e3056620bc3d487af23de221c217933526e2380c326936b1b6920be03e80511bb91ec641791dd0f62220c03e937100a2014c3268ddb06ca37ea6dcc143048136d673d8e831cfe369e34b87070c8249526c0cd8910be011c0098da505de360403e808100aa014c0d78e071c3a506c0df8e909b03362442f8047009200646d28da70f5e221c3d491dd05de392c7448d811c0e1a5c330936b26e23a8432686411d461c1c3114da785de1e9c411945490bf36646d28d8905de07c40fb80e50566217c21787f10f5e01f46cfc0551c61217e0fb81f101ca0acc6cc82ef1cc60154458807d1cf61e9c411885f1b3d36966c482ef03e207dc0008029005e366407282b31cc622c473d93b31b3f12bc6f04d95856603926c4c00700e60bbc038806b052e046451b4d819d2a3a7499a8e8885df392c1778db51b7135ee31d941485df18ec17782610b1a0ec4acd865d1b8a360413b8d8906ae341c6d393b51b3e0d643b594171b4a35ec2c685930a6637046ca4dc585de566c13082791f4e19746838e8706ae386c31d858d0762164c9da83591cf61dac74194170a6637047374d078c76341a6e0c5150eae35aa005c00b031136f602381169b730bbc6be4db59c5a0a047234ac3833a078a177cac30b1a164c17781dd03a201946da83590a66228411981f503ee025c0134db585de07440ee82610b1a164c76e863b08e256b49bf4db18226001a177c2ef1b5f004c02080069b5b18eca0b41eb83ea07dc0f542ef80ca0984054959508e23b72109c065000d0846108821305dd1f1631b83330f8936ae43a922c9b530eec1d481f1059a038a6ccc1f503ee08cc03880269b23011c0724d8d8c7200f4926922c9aef099c03e4d138b8a086259fd38708552b462d783d50ea12a368cb8408951301c4a084a3da30e284a501c5970b1a12c24f6c497191922c617187f525950536458814c9233123440a4799807a18e4689946883d71854013400783d6001c48c8b3f0f3227b476c828f276927b63cc8dc112322cfc4f6866304be0b5c836827b1c4a1fb44028a8c93db07ac48c82330f320eec0fa83a903ee0a2c1658a89004e41b475483a9076e010c0488e0f06820cb451e479983d624641198d77077607d41d481f1076e07dc6d78799051e0a2c16580270086024404c80950682282c6c6845115a2383450189ed027e28f26c6cec31ce60af45224d13a3a610aa635ce250c5a4fea3cccd13000e24640f582331aee2cfc33193b504be36bc1dd81f5075207dc01382cb1b2231ac9a5882f0f3238947164c6b83e22b446c68c6b1821364622886db15a2363460b4d13800e24640f582331aee2cfc9da8daf07760ea47618495059639cc15e8c8c981710141cb4b3f83d624641198d7703ea07c46058b3f04c20a2c6898d911b6237246e88dbd1b7200f43168451266a220c8ee91ef085a090491184d3064236ac02181769b2307ac48c82331aee302c59f82611a260ea41dd82cb046635dc2cb81f503e216340fb81f3004e024404c8a0b0962044416b8d91148a1144acc4d139b823aec7708ed920da51a4325862b2b1d2cfe60581eb1232344c59f8dc11db2504416b906d04f635e67628e24967f07ac48c8c0b1a2608cc6bb83bb07520ec41658d790052010ca0882d705f22cfc6c88101148936467618e6b1b1a50aca8f8e24967f37246de8451167d3636761827b1cd535e60fa81f7004d344e54482331aee2b4468984512b323722689c2331aee2b440fa81f7004e00a40218b3f057a12549158e72967f07c46d88dc91ba236ac31c827b0c964ddc99a84db110637148f7846f0482052459f4c0b83d62464003863b051e19746054a8995123702568cad11b79341e379868896af050caaa4ac39c5a09dc71a491983d6001c1dd83a907620b2c561891905ea2d5c1308edd0c76500a605c4710d152d5e6058b571b5d302e605958c923312bc48c4ac3923212bc71882e31c9d24661d483bb059638fc0f580071a0e24646fb93111dba260c15e8d131c4a1fc44168ac326965692561c643008a35dc46d8ac3013e10e2689cdf105c23a524c1ce6305c2378248ccd0707620eec17983a9059607c4689895f123203244c14d139c7e341c1d883bb05e60ea416581eb000e07d40fb8d771a26009c6bc8edd18160af473584511ce5302e51d8091181535e62cb858d1ae535de0fa81f7008a009a689cd0707620eec17983a9059607ac003859703ea07c42c681f7004e344c76e8d73a62212c2689cc6b1416024460f4d0787760ea41658e3f03d6001c2cb81f50b1a07dc6da8da91b62098c2588d13004e01146de8d07262249146e44d1387620eec1798db51b520b8408d88de9a0f36f498884511b91282e5388a0b01922902635c0990126280451780c914492d5e15e8e2c95a30af47354ac383ea07dc4a88026951b0c1c544c2bd20d929f61978c0c91f31a5c37686b0904b040408c41eb904a07ac723437f88a63c046bb41eb800e0eec1d4863b2b4e07aa10dc28d276907ae003863b03ee07d46cc8233004e00a433483bb0b1a0ec42c9837f03d60a341ab9411282e0d6417c876d0a6621fc9eb821b11f23b8476a8e211dd2145454687570d121bcc77648f9889a16342c9853307621db447c8ec91d7e3b4470f851515122a3437994a091f3) (q (ReplayFast.packedGroup 6 0x3b4e2e784b08dab0f7415382cc8d9f1b3c36a86229da309e4a2c4ecd8072512a764c26d25d93b0e0f895788ae315c4aa14ebf879255f275dc05525e93ace13d94569d5b00f49f64ea984de4fa2752c45126f13a8e22892449d43191421a4d998b76366274ec62927610ede31b83b686ff00bc1bf4e9987fa54e25abc3cf16ad3a5626295369d2303e4aa94e8d8b865622430c02d10c13a262e294b29d0f0f348e74e8387ba0d0a73fc039289939ee13d94369ce701c49eb4e6f806a4da2735c03d27c9399e01d93ee9c8f01649ce44c3883e130a3c9c2310f250c4e11883128907107424147a5883a1e92701c3d11c05379e2e28de6953b0f5454e4e3b807a509271ac06f283538c62d394f09c5b00ec9b54e2980c2519a710c3d32a0d387e1f094829c3b16d4a52487b809621ea70dc06f2865384e13793749c230fd49244e0f87b6082a113c5d7044d228603888a09c1b17648d14e0787de46544618e069c130fd4ab34e078b8a379c10b872902f614ca701c5ad2b0d37f62d68409237a561a6fdd185041a02d48f64df782d2083a6f8c5c5116a465446182191bdb0b94a8e4de787de1d626f1c3d50b5e1f548cc81fd2986469a6f0c5a702820f540fe4ddd84a249fa6edc5cb07fa1da2113c3ff021e089a296c6650a5a112a6ecc7750b7a179a6ebc0d92a31095612a86d50d1d37463c591e49b9b16ec2d185e6835306a443144198832085a6e4c3af07460b326e2c4b10b0217ca6e0c3df041505360588033029936e62e18181042d36d607482189b6317343bf85f89b5f175c6d2c0ff2339367e2f392110eb1366629b91b89b2b0fe4a394d898bb2100c3b44d81832a0fec1b340e78dae039a6b9c3b518bf0e941664c5b87ba52ac1a14a9d8b5e07fa501c4b100d649d2500c69f0df11d9e20086d90ecd260e201937a92a71904ac548f987f6088a041c0470406020c96a485f80aa4f6242ed1dd23de4d32417c47126f9204601e86390859163632092da876f0ccc1204213a6920932027c04f042635f2177c3950525084e10982ef0753017c6d842ef9c960ea41778065089a36bc2cb81f50b1a07dc003934f1b32009c2588e3f1c760ec41dd82f308a2113c7778ded1d221bb44c142ef842636bc17781f503ee01941db80271bba0ec4119957b13020b8471843b79b5e07d40fb809f004e0ec4119957b12a638c41708ddc84270edc10943818c720e021dbcdaf24c10ea61d4806508de36bc6cc92f3089614a49a883b707620dc23d8c0a5014e077414a4381807a0e021d4c04f1af9086e01e86392459013e3d88e4b0b2e16341d4804f089a392c9a7821b1b320eec0fa83b103ee204403584af1d1a316c01382f505c6262a408c04f089a392c3d8865b0c763734501404f9022086c3d882ef1c963664978804f1b3e38ec6cc882f006201f43d38823259612bc42f482f90ba3a22027c21b1b32013c02a80511bc5013e1d8821b1b320eec17981f703ea013c01388110f62392c97882ef105e1bb447c8de71d12260e170898691f30bbc10d8d9910ba00c403e87a7104607c40fb80e5056636344c1822c90bb07c40fb885d1cc5013e40887b11c964bc410d8d9905de013c417865b0c761bb42218686905f20bc42fc1f103ee39ec764885d9b2a3632417c1f103ee36544588e631b1a3a22408ce4b0f62165c2c683a9800e01ac92b8d72870310ac8e9922c8437004c00387b104360e0490292a9076e0ec412283708703015432d8047009200a400c80131c9618ec1778a9d07020ea4701807d1b1a1e9c159882325964c4470943a980922a7402a802905de392c03e87a90f4e477441192cb0752513c7378ef51b1a0acc98843a99c9618e473d863b11f10e0654e805505de392c7068e6b1d7e20bc99e92ed28961e9c7648ecd10461a5c31187071da2195442e84af1bcd086e72587b10026001c42f8e3118be012401482ef1b12086c6d281bf01021ea43d691dd23de20441c08ea5285a399a1c0c2ef0026001c02480471b020ea41db83410b26161428480291c960e0473584db26d639fc50086f328f528061d4858d0762161420885f31d0e101c2f08d1687030bbc725832d14025134a1182b31d9a369c1c08ed29b4f1bcc9644da59d7e39bc7568a078c725172500c639281927ae4f589f10282281a4f5c149028627a210dc5930b0a004c0038049008e14241778e4b077607c41d8828d04362a2417c93d7146228040a0814913d60e1c5144d898026001c0238e009b033aec707906d1d524fcc76a4c5f802618ec4ba93e690bf004c003804910be3a343d88013000e011c02480291c9618ec1778453153a383c83692a912ea18e47108ea910c21faca064975851a505a42fc013000e011c0248e0d10be20be0df882f1d7d217e00980070092011c70687b1089a00a41778a9d10fe144c9548e1f00a621840918ee48f6301cc7258d890f6211349a78e991c8d20be0d781b1250d1ec67238d8905de369442f8049008e36043d884af105e18ac4ba933526e239ec709864d28ba3c341ac8eb292eb004c441888723ba47bc3d7842d00fa020402981af12ea37f41ab941b1c1125d66dc8974905f39ac706862d1d92192c3388883110e47bc3d7922310c2317a3d8c049008e0bbc72587b11cd638346f3862d00a201f43d487af23de221c1208671066619343258ecd1da2) (ReplayFast.packedGroup 6 0x3a1ab34c0950539599e46388cd2ccb46c477e566384660a52b30c04101bd597e30786eaacbb0fd4b2dc3d90829596639e920eacaf06040e256558d0a1bf2a59c3fd2965594e1f883890821594632d8622ac9f0e941b542fd84a20bf2b26c3fd2c99592eb258d94ac9b1dbca08564b876a3772b24c6db2ab557deafb87d6a3630f548d8564786363772b22c3a7081d590e1c480acac8303a46ca4145827605143cb563f84b60bcab1ed195118650b41da91f4ac770a9c8e588c70fc247d2b1cc2170a2a1d62b1bc63d0d1218643905635833a173c96051b18faa46648d896338662469ab18c3cd0b5205240fe51cb87aa16bc3ea9199239547d61f791f4ac5f183c39051cb953a472c3a8562d8faa07f2b15c7d7101a0cd2b14c63d0e41589e1f98410ac4b005c00e80a2ab8316bc1ea95c11539588e011801901bd57b602383408dcb57b440e46df8dbe1b92b10c6850539587e0098170ac3b010c149561b8b8a0fbc10b4d1387de344ab0cc44d1c7554dea9b8b1cac2f1e1484f561587ae496a6a6c6a91a99584e31e8346aba3043cae856118d7a03a417b560fa89a1d6aa8dc2ad2a35583611a823305e9580e99d9602ac17121493954b1aa3a4a161f785c529611b9e94282c48dc31b843738622ac131af4a8e5607834a067c0135605876a0be2b01c2f72ae2096c013522b8e8a48aab00c047068d57fe79882691e5d57f634286faabf735bc3b98d28abf313342cc47e38fc657de3e881c4aaa31c3c09b9550a98b12c424294c4937f26fc013542d8b8a0fbc8ca88c3285957d61fd8368abe7121c07054d987f65362776c3151dd957c68ca8e8c8833170c29d8418abdf010c0b855ed9186379aad7c3f72b5d57ae1fb877b2a4157a68d791a6abcf124c71d51a38bae468aaf2c3f72821578e1fa91c4ab831f74ae055cf87d60fb460255af8ef65042acad5952b9e3cca32bc6572b5d57868de8408a90352040e555d98b525762aefd2750026498aabed5b9008255f2aeec19310c5576e2d483c72bb305040fe54fb833253eaa55d4ab1a51550e1ee9542ab130f74ac455d78cc61baaaeac5d50ed61da436e8f04a86f1ca40bd9436aba7162406980beaba31b6c17b55cf850e09b488655cd84d63d3aae1d5c30fc5572e1ea91b0ab930a5437980aca69353dc9a48622ab8f1e040564419897e1062a19c3ef0b8a50cca8e4db58b8636d28c9c3ef23253d667ac826f1f1150161ea9404ab8b0c541b355c38fa20722a78c3d529e157064608752ab7f037c16555bd8446019c8ce55bb87ba059c06d8206ab73010405155b787ba5692adac71f068556ce33d8622a46748cc34495af8cb21db2ad6d22124ea0b42ad5c0410149569e38f8348ab4b18f41a1559d80be028cacdc015022109c6acd827d04e2419aacdcf3104ca3cbaacad59504e609c479d5595a10a0a247984d81832a56546c05599826e0792a39c5d7044651cc8ce559586d6199c12f8069043d56361ee958b82ce0d02a12c3d52849562602082caa3270a9c179868f01d21af48c98d12ab0f018c9e3557d8036037aabcc043068d464e8c9951ca9b30694a6c5555854e47ca8d9c3ff23651b5635786d4a3e70ffc8f9554381b60b2a8dcc53b237154e60bd8222aa6f34ec2a38d5e82d716d40b5551f8b9e0ff439e94aeaa0f16ac24b8750a9e346c48d392f3826e4bcaa61c3b5069152d61e4874ea9671cf43b654af8dae1db2a55cb1d06f6314aa52d26f1cc147ce36d91f2a943173c450548382ca0d1aa3ac387158551ce0c6810aa8cf0abc9a4469d890a1b7434e54118dae5042a2ec161068151660248508a8af1604501545583aa088aa26cefd1199512e3c286faa86f379ca19d193042d50b66f39475042d50ae11b933ca3eb54748fa8d12a85312648945427a39a2a72a02d1990faa16bc54e875101821a7ca0251eb8dd247aaa12d1990faa0f742d78de3153a1d441da94aea83b1d1c15583bea6bb064c9ae541b8e1e3a0a940c18d29a1042e0859280a82f1a7c3878c5aa82317543b5540d83d2078c03080a6a80721f4284529d8aa2131494e53fb8b5e1d429f8c3eb04314cee086933aa7df07d418b91b2a7d316bc1ea93e903f94fb62ab81e6a6eb04249ba53e9a39a469a9f2c06d04bd4f660fb85970962110c08853d78a76357a9e1c15502ce009a9dac71f068d3b563428ed49e031a1478053b38cfe3c126d4c69f1b514ec68cb8218a73b0f941f38bc4a6fb069c111436387fa0d8a9bdc0c115394de61da83a707764b529bbc3b5074e0d0a9bac103004d4dae0a88026a6d30c6438651eb880247aa9a4c4850d394cf618b8026a5eb0f748d991c30632188a979c70f06913c1639d8f04a5e30c541a452ed809211ea96dd1852592083296ad1c327860efa964c04701c14a1e1069185008e49c2930c6d70baa0ff4a7c876ca4ab488493a91baa49b1b5c2ea924587fa1daa915c319077d0b4e1698348a4530efc8e182ab0c454846024843ca3a71dbc8f251cf81760ac28c3ce5f23693e9e2ec84030ed93c3638c88a5106905ae0b5820e8dcb1b943114f058e6a188a6fdc5b51bf53c0612880a105353bf63d184089deb170c10c4eef87ce0862776c3fb077d3ba61ef83429ae735cc1a04ee582f6078a770c3df1c390b4e1da82d29dbb1aa47cf46cd8d9a1b4c3114ed987be461276ac0a10539))) (q (ReplayFast.packedGroup 6 0x188c1a487070ed94cfe36b8401241e0bdc12d82f906b25c349bb933f2765557e2df955f042d4ec61f393b0a75b1d0c18a93acae3312cc51757179572152461f57158a56088a169c3dd0092012c169571394762c5c29b8b10ad675acc50e5711a17a428c7ce8ea5215d5c3e1c9828b0aca11eab86c6d70baa547c1fe844b0e761db270ece1d1a455c2e225861909a15c2685a90b11f3639ec83654c38c7a499c16782cd008e530ab82c3172e095c1e2a285491a695c160a88134941702ec2ea86d707fa1db439a873b2e0a282c52895df2d0653dc1674a51854e1b54b069348941702ecb8286d70baa0ff43b6873b2a3e2944505810d08954f669ec90af2146114485e4a45a17e3e7485790a305822912505c44b00265bac21b838714155bae03380692b89282e2ed856101c6566cb758f391f3a42bc8518453141529463bd80bb2e0a1b5c2ea83fd0eda1cd4a8f85db0b6e03a43b78a5127661bcc07185db0b425c1c29a8565070e3c045369603aac2580ab83c44d279e4f667ce90c1217a39ec83753b38dae0ff4b0685d50eda1bdca3393b294a31b5c2ea87432d4a4f64528570583e61b5c2ea83fd0eda1cd4a8f85db017616dc3a18223033e294626884ac949f42bc860908305c6293c2598a50ae07190c35c4a4d94a20c045214a27944e2932b80c3df03e24cf68e1933d077d5b8e60796e2a1130b941709088adff20f42f456d5a79e560621f93d5ab022a129e7c5db27a9303e1f396e8949b2934b6a93cf181d5bf61d6876cadf71864307871eab6b08dcada56f980ce017c0f256f797fe14dc5fd56e3943628741818a16ab5b5a0c332806b244256b491594f6ab6b188430a95b497775b8c5cecb9d17760bfc5d556f5a552077ab76d195103a5ba61e48408955b10fcb738a3b155a2b2ab73c685052d5b968cc9504ad6728641808a1aad5b16fc1f387df8bd21f7c10c560394320c1450b55b79a36150c68455a7aa0a2edaa2bcaf90a8a346aa0ec5bf07ce2a3410c53cf85fe28aa70ec5371a3502ee1ef8e1d0176515c2ea86d707fa1db4b7796e50e761cd41ef874303e2470c18a83bf279e05540139603283a0ac478282b329ee569cadb86f6ab4f175436b83fd0eda547c1c283590bb6159437b844300ca4b9cb7a541d8176175436b848509614f3ea2b85d50dae0ff43b6873b0e6a0f7c3a181f123860c541df834106b20bdc9e7941d29ee3c141a4863d0ded515e24396e6a79f0ac430895a6817707c41ef874307fa0c541df80bb0dae17543b696ef2dca1cec39a91c32a3e4f3ca2b81552dd25bb48da941d2dee5accb5656f781b2047ab56c2b30bb61594b5686af0dee19fc31f96f5add65bce8418f39214642fc83790af04da114c2498380add3017c013545783e20f7c3a183fd062a0efc05d86d70baa1db439a91c306825ba41ad91b52de6081ca2b8ed8ade7036407d96f1841e009c2bf8134addf0c541ef815d070e0d02b76c6d70baa0ff43b6873503e20f7c3a18315077e470cb7296e902aa02ec0358026add728ecb7056e9862a0f7c1a0835b2b4e18448e79603026a15fc76c56e582ce5b94b7385811db15b9e36b85d509615b9636b85d507fa1db439d873507be1d0c0f891c32dca53dc06d82ceadcb0f7c0b396e52566081a556c30506022ab2b72c3df0dae17541fe876d062a059c39a873b03e21d0c9e796e525aa0d2499f863d11355b9600980150222035408f56e3aac22e6eb718b9b06022e62b71c303060a2e9aab0c5bf07ce5582b70cb170a7a2c0ab6fc31729a15b5e0aa925e947714fc2a28d5a944f5b5c51d8305144d5b76342920cadb72a04a828a48adb316ec28c558b8a7e348a9e7c3df0e8607c420191c30dae3e9cb6385d51166479c11195bd020a4f3c18a835b2b155b5e180830314495b5617f8a3eada7230c8ca91f5854e0fe48fa56d18b6a387ab67c0ff2ad15b3600e801302ed5b2e04d811cad930fec6d74c0587d20f9c60256c781fe22cab62c3eb1b715b0e1ed96bead830e2c05656bf87e210529fdc3d50faa466454e93fb2d7b0304b4056bb8bae0fd46d256b984a253cab5bd1c90ea1570e0c095c2a77b0f6c9de56b582be083a12cc25905353a562da8e94ad67480c1af56b180fe1fac91656af8b6a0832b56d6830c45566e02f959b01495aae06d96a982b6081ab53c1d104455a96010801d02215a8e14a829301421a1ab50c393012a0a4ab4fc10d05ed52361e685a929195a760f681ef1665591e0c79646aa73175ca9c537d8ba64df2b1dc3d907e658eab4dd5631da55a661ba8d289bef16d41f080db1bed5a5e38b8d5ead2b0fd49ef563d87f258f2b49c141200d5a462e78e06ad1f0f243a8568d892634c2b45c04924e1577608595dd004d48de3329236a86f108c27053bb85420f2c3cf4753879e1d4a6eec3f904a20fbc2e28ddd286e0da26a6c3db277532666a68c98ad1346c43f0568783a6088aad9c6812b655a1636b8fa6ad07008c00f8110ad031a7c167562b879a04fcb158e86acff17543118f050dc61db2b3ec73d258159ee3b794c6acf30c741b4567784a20fe48c953598afa4d62b3ac2512ce70fe4347560f87d2583a267c4cf0e1959c6b33875aacdf008406f54efa32a230c8fa43378e2e169c0a1833683170fc4a774187831600240c3566dac624734718566787aa599ab35c3772bc2) (q (ReplayFast.packedGroup 6 0x17542018fa704460d941ad8294867f57b407242c78dae175419f82c7184232bc08e806526a24e849958a690ed932be237811c98431b5c2ea833f058e12c42c0858f00063084b878caf0dee55fc73b8165242a48bcb8b972c9cef142c284934f023132be32d95ad0d153086001833f058e1b5c2ea84b1090a165c2c0858f0e861104221843f183a1bdcabf86b9288e04742358507245e1c6c4ac8622983b4dfc08e4bbb8b7e1bfcab083eb0bce32bc56795f110cd2eae5ee8b9b9756380c59442c7867e0b1c8174ab18baa1d0c254844b09ee1994b7e83448e9b186c0138317862e4e7a0acc5010d72009c38e81590a1d0b1e19f80ff0ef60b1c29a86d702025b84074876f0e9a1bdc34f804f245e16845568bbb173655841f58c1c8e9b11b4163c2c7205e0cfa280c6150c3e1ae2279c31727fd0eee3078e76858f113436b833f02025b8407a80fb01fe03a4001877b0ede0b1c0898093075211c423586f7155a0eec30a871d2e750eee1dd869f0d72187c34d80272e122e6c18b84c902b2177409a850d02f61c3c10a93ad0fc20f048cc874c877742f4841826f2e210b1e254833f01ea03ec2ea800301761d0c1dd847b0866140434f804f09ea13cc08f80e507ba0b1c1a483ad2679140636b86f689e7140427984ac8777000c1dd838723490eee36b833f02025b8437992e70ede1dec05d811f0cfe110421f80f501fe308436b85d50e860c541fe876d0e6a2ac41ee922907760b32558c3fd01d203945cd80172e6a0dcca0e958b15622b0417f8ace984343048578f39217e420c851826d05c6124c6104a69875a0e8c0ee83408a17500c2854761aa3e15a219fc0bb0ef61d8419f8a6900061b5c2ea84b1090a4ecc1198a890802483c17c83151e0a0d641d3871d06854ece36b86f70baa12c42cb82f72e6129a636b877b08da5c3c17b94c3144d0cfe3b080bb00060cfc36b85d5096212142cb85810b1e1bdcabf8aad0d710cfe36b85d5096216042c7877b0de6196c97395ad0a12141c345816d067e110c9339497144d28769a8920e8ec31b5c9d9877b2e5e000c3a1876f0ec21004907810d0e525c7437b869f009e5bcc33394472a3e14d4074970f0aba1684b018a1d0b7e55842f389f314d2219c0c088510a3d5ce650c830514395bce34f868f05ea1a6c35c922f0e3a4ddc50b96f314555c760869205241d131e38d84c6adc301a4b8e5467adc214fc2a48d36a767000c3b0810d2e72519c90786d727661bccb9e835906ca078ca8f80ab014656e421993c5212a41bc13b9710ae7b100434782f5076a0e9c34d973d0d71519e0b2816d01454ece36b84012c1a041c086920f0dee519cb9f835927663c149b59612ae7f10042ea86d70dee195cb068107021a0bd41da83a727661a2c9b5973d8e3a0d22b9dc50d02b2009ab9cc0030ec20434a4b8107241e100436b86f72c1a1a7c027973906ca0c542ea874309525c3c23d843309ea5344013573980061d8408694970dae1bdc200868f05ea1a6cb8696dd88f610c435c54978de6525aad6c5810b1e1c7431f8506a92f4eccb8647618dae1754b6e86d7292e1bdc34f804f0ec25cbc3bd8a2707ba56b2b9bc01500260442a4bc6f32e5e02ec3bd95df292d4f169e289fcae6b547cb7581ad2b89525e1678a2689ef13dca4b572f880617548ce972f0dae5cce2ea8fa7080614c4111572fae5e043c0f9877b0dae1bdcb98caad144d5cbe08786d70ef619e433f8fa7080607cc3a183150e6a289c914c3dd24515c4685e97110c964302138c2711e6609e4834572da15e420c85e8fcf1d46428ab95c3a30ed950a6a149138ae4f1f54385cd1118fa380c5bb4003ae4e000c032970c80071c2c08e8002ae53027c08e572780061c2c05d86d70baa12c42cb8487023a11c437b809302365c960728aad87ba2ab2385c70b205e000ab90c23305251c2e001870b013e5c82b91c0e5023d5c86342971f870a0a72b8ec5d5278e5b72a56c3dd29595c6e09684ac8e17000c385902eade70dcc1f38ebea7b34664b474aad8e860ff48e192608e17000c36b8aad0e160274089843f08de11acb8993d88e17176c05d8003155a1b5c37b869f009e16dc3a1811f242211ec38584aca423190c908470b887e000c0808a890dae17542ed92bb0e165b761fe876c955b000c556902ea83b0f24a0e536b80864dac054533f862e0d22817c0fb2e192e76021834897372e6c5ce4aad8006040407d867904be19fc37980f50bb602ec2db85d50dae1dec25492e7087e11b4238811f267e387455683dd059a0ebc1dd8235205d2ab60728aad008e0e1c0f4533fade642fc15f906e8e171d8438584d1070e063cae24bbb8dfe2eea817c2ab246e1db2505c1d703a240ba001d33f01761b5c50596dd0dee000cb8f86d70dee5b561ee82cb046a4982001c6d70dee175425884850bb6038c35c86432daa5c6c001970faa3e2282001c44d087e5c3c14e846f000643047ce8e7b21795c6e14a93d907264aeab6ed33f01761b5c50585db0baa12c424286f32dba196c34286812e3a5c841ee971aae43038cb6a8a44ae3b547c2b0533f8ef602ec505933f1512289cb8e972129870f74379865b29861a2ab8ec6d70ef602ec50585d5267e289c54484b1090a1104b8e9721a45e28dab8fd62324c15c761ee86f30cfe5c6e93382cf059a006402383b5075e) (ReplayFast.packedGroup 6 0x3ea2b9ac64523355cc63ba94f4ae5f1aa453f4a6b87b6081a51aca47146a0c1453542138c9e084a6dec0431b791ef602b81af01362a2416b87bd031157de0a095f72bb15cb640f88210faa466441e817982f2469ab92c5cd07ea088ab91c39706d522de31c88b6ad630afc13c96b0a6170184021930aa64b1faca1146058c0a1c624f7c2e504d6194c126932513dd5c7602f80a49aef00bc6bb489180aa09b403e4037893200dc448932cae3341b489d900d86664032901d20329e95c5689891330e9244b2b88c3db2d5d350e64886a91a855c362d885070b0e17ca53aca75096629fab66d6cd2a4522de45b8248a1fb43f43a490feac3f0074b0f537d87ea4df28cdc5b10a9a466a2f1c5af0bc647648d35709ab964b5c10b56ff9d0e4b5c6dc56fd8722471405683f70f015be61ec8fc6ade719ec37b54fd9c621c5ca7e56f1879a07f2b23c069271508761f7821c9e030e347804ea384de3a8aabdc38d2c8d4a060a99280876f00e41db5577879a55daa8dc1072a35133e18f84cea77f00bc836535baaf64efa108c1ef0421019e033935a904f106c41355ad878e56b2b6fc5bd18115b7607f811cadab18f462d4df187ca37c2909c5bd2426179ab43c529273d3df6b4380e49ed33da42288f7cad672b2c29f8c96ad0f00840b8560387a207fab00c3a306d557c6a828b4eabbf006c00980e4ab9b2edc7018b36ab5b57840ff44f382a213caabfc5a10bcd530ea61910b04da3d6aa61c2832b99525e2de85bf0b763002a23c645087950762de85bf1445500e1f38db8a323378c54e83b5232148c61f39230a7ff0b946894a3faa0a28fa9d9d7210d154e862c5859509614e7e037844aa69319a4311533d96424bd62a48d3ea58f3b4c22542d385a610da933c62305564d2292ac60f0895493e1e881fca4075bfc46551a5875a0e8c1a1502f8042005c0704fbb89323e6a7a9c12d02e13d2613182791ea13bb61f488a882d70f7c0b54a0da40629da18bc4c9062d131e2d1859f14190c6618c84c69cef07cc7764dfd87a237f26cfd3c32309153e171854e9a2b16f42f44c21878e07fa5ddc23505992ac6b9c8a16955b2a0c2598a7894f758049384a6987be4f0ca1596f094cb1a7c02744f3899a13ca525ce030fba2304a824a458b3e167453d4a1d833a57123b0c2bf057a3eea3a6d7191459187621a92170c8a0d1a2f6d1f70ded165e32092c70d7115a65268a648a9f194c921450b84aa10da21dc63f087513de27b8af30a7e345227bc5450a6e2bd21a5ca4b14b20c0453742c79ad614dc6b142af8b7a367a12ac3df02ce0124103416d8c2618720acc0030bb61e1203ac4930c6201d205dc3df28560d0a04cc0991ea6098c7a4409984f209b4872404d8006176c8c5878480070b1c12a8003023a021c04f970c80070b1c02681590116025400185d50dae02ec12a8099096205942c78581090e142c2a881d30e9a112a0acc5d50dae000c1638255009a02ec04c85db00ca029400c816d008a12c42c785810a16143c2b4871d0e36531204cc2610d0a028404c84b1090e11ac237843f01be39da026c2c7000601341c9816503be4694294855d2552228414d404d8176000c1638255009a1b5c2ea84b10b2e05641ee82af155a499a0acc6d70baa09542588487090a16042c782c7000613dc37b86b90e3a190c1a5829700e2056227bc5db0176000c12a82c7009a1d8437980bb01c60abc9778a6914890abe009970c809b1b5c22186850baa12c424384850b2e16042c786f7155a038cb6e804d08ce0562026c4330099095605d8003058e0954157902f0dae03d404f86850dee047c34f804f0baa1d0c25484f72e4a0d2e1c2834a855f02ec12a82c701f603d4001970d0dae027c342847b0dee10ccb91869f009e2ab212ac255055e0b1c00180bb0dae17542ed85ed00be4c3c2a78a1d0726154404a9263000e017c2ea92b52e562ac250eca1d2b35153e2018fa72d0e153a528c2a7059517b600182c7055e176c12a951f0ad205941c981df00ce5c322a7d7150ad1095615782c7000602ec3bd876f0bda11bc36b86850dee1a7c02787430a9e1ab4357829700d24954200825525e9153e34f804f0baa153c2ae853501d21d0c071850114a2483c5dd835b04a20a6a5ddc4a908ce4cbc02696df267529462d08bbb2d6517b636b82c70d0a1bdc34f804f0baa100c08282232e3e026455685012c0d0abe2f682c7000602ec1578a512daa0b3a528c6d7016a037c0b680490a1a1c6cb9995df0802095452842af80060b1c2f682af07260594b7c970c949f29dc2598a80855f1b5c00182c70bda1754b998a4f00be0294acd816d008a1004286871d0e3654342008743055e4de435c86570ded293e36b85ed058e293c90782511841480e2a489fc809b05b40264c2188020b5c13087430eaa0bd461094670e661ce49bc8681052d308679c90c12106015436393252595293e2f68a4f00d25c32527c6d70bda293c534d51f28cd236e46f830111b517b6163800314d20e4c0b285ec94d302ec00182c70dae1a145348c2124060264927933ca40711ec14b843324064cf693191ba98431b5c05d82c70d0a09840718c21087e11ac73bd3c52e21308636b8003058e1a1437b8a690d3e013c2ea87432dba11ec242869b09ea10fc61084012a19308603596a5035a0e1494489fc94d3))))) (q (q (q (ReplayFast.packedGroup 6 0x5fac73c8e6d092632f201bce9b1d1636dc22780369907098c1718c2493033bdc7388e931df2371c13182e31f9d25a61de83b305ea0eac166982f12d226046418ed708a6365a641c457089e364a4c0c98119060afcc1697511d35320e2c885830a0e3994bf582e3196d26062c885830a0e3044641982d2fd525a61de83ab059a39f4c008da11dee3b8cc15845d1821257ead483bd0756162c1d985830e860a44c1482f5059a257c6d08ef71dc660ac22e8969306632124afc95f130239c47498d972eba3bca4afd06d1d1e257c76f49819302361c6c18d9d12bf0b8c15f8c6312be60ca4c0c26108ba260474d8e7905c6194c02a94191aed26064c096510c7e1a04b46982e930325a44c082bf05c63992ad4d74707720eccad458338d025942c18c2bf09263232c17ce8b1d8e363c7368ecb2ebb0afcbae582d84c609e46c3582b9cfa0afc78358298de617d43c05827807a47748f797630e2e0902c12c2e318c5608e0218061039a0292c10c60f0e81607e1bb9196b03b13142a68506add705040fd563f854e0fe41df804f0d3e0b32af6c3f9054e0c548da93ef03ee495caf680272dd658fac0dc3b5074e0d026bcc27b057a35e2956c0d52559605e8188f3303623fd26decdbd004e033c0b74b3b957230bc1bb8c36955f2cec55744f789ee605a953c017254d60666ab87751a213efe7df98191f6e124c7d95819892e12648a24fbfa2c23efc24a9154b02f345c68f853b15ed57feaff8f3b04da4212affc2872bfd60561c39408b0270dccb1e58118626204ac07c0fd2ad520e64258838894b168c6ec84a52f054eae9d58868b01b03f41ff91e8b0170f0c1bb8408b0135584c03c2e5242554d62d99534b00b172c3b25783878e5e0ac01c5830b1617e2c00c2791b415fe61f897f8afff0e0c8fe57fd87e61a3abfdc7712a095fe61c1941e9ec73d8c87a82831e953d8e13b82791ec55e8e1f78db8a21b5e8c83d50e3a1c609dc13d826322195fde1c8954cafeb040417b57f387e2593c7e357f18f361d42bf7c3db1f8d5fb604e811eafd739c473684d91d015fa615f906cafcf0ef41664f499e9241b2bf2d1c92a095f8e2d384bf028653f2bf0c3f12cb515c625f81410ae22052befc1ed07415f761c5935e9ddb1dd477653cd87ae4f32882d10504de43babd2d7a52aed0e0615f8380a96303a4a58579181fa5e42b5bd6b72a395f6e060811aafb312542498f9eafaf0e54be457d581d25f4e06081189f7742847dd90b2afa3027408e57cf8f02526abe6c3d1058207fabe5c3bd07560b32be4c3db081d3fbe0de8feeaf8f03f445957bb8b465eea8cbd403232e5682be2c3c72bed47061f091c0af8757640a0948090db20ec43657c18eee52d2bd9c4012f655efe2528408af7b000ca0857bb8bca476cabb57b987d65bfaa67c13f0389470606c91c089cb58c4a6784e4af6f108c7fb57b5aed63feabd9c6d905f15ec61c780aca79b0e0c9e657a987ae5ea2bd7c4032acd5eb6876826d1e995eae04e81e8a37b46f40fe57a9862a0e0c1a257a7862a0e0c1f88366af4b476c2f557a39e8a099c84757a190d24664718579f82f64602a24c5bd2e61447613d8263223949061fa9448913f0fcc92047bf913e1efc07757398c665ce2bcec2bf04355e6e2be91848c4f192c3135799a34a4632bcbc3d926315e5615e8fbeaf2717442cc48b7807a22dabc8c3ff233927be02c89eead635ac4ae5578f862a0f741a04a1d870e2872bc6c22f04621e7abc5c3d7062a0e0c6f15789826e572abc3c7d71096138abc2c3d708295e0e1f48408af03125c853577f87aa5df63ea91992a0e2a72bbdc4950926491ab58d1cd15a1509e38793c1826e4fa2976c69f0182491ea138ad0985701049764b418c665ac2355d34b08a24f021a9c353248d180e72386030d552cee0a1813f16812abe6158b3b02822ababbcc06326515dde028845f00f95dce0299772aeeb18b43385773805e06dc13e807eaee30f6ca4d576f87b637ea3ccc4950f315db637b82cf19093f3e31b82bd1d8a503a3dec063022607440ee809d26520d6411980410cd2228454494a12ac64b1c374838b0a66540c2bf84cd2982009c3c480af1ada3f3cbb687bd1ff63fe42f09006aedb40dc81a85e120851ef604e88a10a261ef27e7cfcf1f9a17847ec47bd82461ef2bb5d76b1fee1364801576b89ba136c85457618c665d82bb4c5b10be9425e13d8277212d5d9e13d8e48aecb20f42f3565f8d2e597c3585763807a10b2bb0c2bf04ee48b2bafc3d5237e2b42663c2e3198d5d7602a826d1161224613a864f11215d6e3308622a5730194237935101524ae40ee836aaeb30774054575784de38ca139ce3304e638dabaac407186d5d4e0ea8566838f1f440e3575185c6307aba7c1450c195d3602981b728715d2e9fc8080a6931d1c3a293488ccf1d143a186670e815d1e3a287432e8d5d266c9845b1b2d5d1e33285270e814b7e315845925bd5d1670992cb26673b8c2578dea912319c49998890aca31d1c3a29650a6634cc496f5743805601f2a1cc4592871189e313866eae830eac1d987432e7f103c3c14e459c8a116c7204ec19d82115422d8ebc9d833b042288ed6ae7b4d441b4422d85c201641164b3f8bea49ba25dc4930c622cfc25d573b80c60a2c0535739857e48b2109c05904de0b841094fa9857e) (q (ReplayFast.packedGroup 6 0xa2cbac430dadca207a01bc33d061a01149a38036842716bcad64037867a0c34022885f042600dc1459779015207743de4213808a162c1d996a71b4a029201bc3bd076600dc17a84af05e500de01b833d061a38bc3f6885f0a0e011424c84292742193c35e862d0fca0afc6fa82131d351f96316874319122eb4a8e88cb0fca344c1098e32885312bc21486f70dd6321242fc06506191fb613d82631d2d141e18680651cc200dc19e850706191ef62c185912709141e02283ab0b16160c28380a903ba17d47e3926e8a0f38bc24c83bd0766098414585071dfe3a5c15f864f095e1bdc78182f53049193e77f8633057e3a5c6f982e100b20c1c401880123de1edc971922c8a0f0a2c7198e2f0516011424c83bd07660ee428382f327424dbc3278c6505c237ac22d8def2e8e14a41b8464f857e3932283c3bd076612bc37b82f50a0e10a62c583b3022610a2283c6eb1916318c1718f071dc6125c6e9430d867a00dc7308507061a19bc3278e75057e3bfa337cd83057e3672327ce61006e0cf4283830d1c9a193422f82870c9a19d444288410d5212da326d7e91dbd0c36186864f20da364c13d862d005e1934217464f861a141c24c8d7f08be3214520924b0ded0c3632785071cea3b6c77f8d9b0c6609e4017922d0fda1fc440287af061a0c1c202804909320eac21c84370c2a19bc6f9806b016a37ec072466f9cea00bc13c805105c201f474b845d11423bc42a6926e8c9f141c24c86eb0c9e3b6c77f8dcb092e322c52188dd0ded193e28386eb0932193c33787bd1ae919be22f866e8f7b1bac337845f13da3672375c7bd0dd639e23dec2bf057a373a337d76d11ba2902327d06d1dbe364c6e1863304f63894326c7e923de208c441864f0f7a1934337464f80aa5d12283c4990e8e5c0a24cc3bd07560b2c9a797e6867b00dc724833d1cc21d1c327906d1d7a18e413d84991dc6141c42f933511061ae432098271dcd217e836827b09323b8c3258ebd1d8211646c9806503ba217c7128dc30082029408993a090bf41b431c958e8a0f41b413d8ebd007a0ef41d582b3059610bc3f691ef100a220c99a84591b26141c74782e3060d126675e86ef0932364c42f82b30d6d217e22c86ef20da00f43a38743085e1fa48f7965f0d62208c44182d70c82217c7738e9d0f791266447874709321854358488f877a0eac47a464f867a39841de83ab1c7a1144327888f0dde26dc47a849980ca0ef42c583b307721644020849911260bcc450828b06b20d5c95c8532912701041dc8591022602d450580a4911f3944717864b08a21d1c13d87992eea220c8f7821b05661ae4320888f27ba4e82447c62b12bd193e730833d1c7a11443158747077a0eac32782cb0d721adc32086ef111e0a1c449864b266a3a944418db312bf609c6ea48939cfa1e646e9488f91263682327ce61006e0cf471e84510c561d14327888f1b0609ec4498da112a6368cc1395a29127360c13d862b0e8e4cd444191ef04360acc35c8641304e368a447c33d1c7a38bc73080370c9e114469e82870062114431587470dde394499a8883110e47748f787af2ec6086c120808100fa0acc0a180530d72190411985950b1612c405a98271c2a389c445c047233d193e14b8e3308a218ac1de83b304de30f437782f5183e0b8c73e8da1007a2242283c04107721644119828b2ef2018cb9d93fd026a538a24cc7432cbd10a605296a724e90cf671e80370a0e18c419e864708521264327906d2fd200f4ac8464f8932124c2288d3289330ef41d582cd0e8e1d1473a8edb057e124c645896b2eb61bda214c3bd07560b343a387450c92188c2148e751db60afc249896a885308cc326864f09323a3c24989b2867b00dc28383bd07560b34214833d0c9a193c24c87bd0926320415f8e8506b239923deceeb06b23a3a24cc4511d825d1c7754429877a0eac16680371cea60c476d433d8c620ef41d582cd067a1144760845920da5fa46c9803d04f610bc03281dd0fd21fb4411888f085212646e192b3008237ac0548e4705163a3a214d7e918264bec14593331c8e3a3a19ec631111641b42498c81058236cc19e8261050e09bc6c18a711cca018c02087bd01510cf633891d1110600ec8ee8e0508520cf426986ba911718c401e82bf2b25141e76f8e791dfe00f431c827b08a2141c4459371110647748f797630482134cacf488b8c9a193c86a83591d35141e77f87470e8a191c78485070c92193c31182331d35141e73c863926e2609c44140379cc21d1c1de8745075600dc119865d051a188c3468d07256218fc37882cd0a0e591c4458e3d1c9a38bc15f8c11190209e424984991b264acc6e1488b91163af47368ec7057e224c959895f092e36fa449ce6d0b2a162c6c782792a062892445c7450e8e08cc311862506b2224c76f8ee71dd61c04771906d0456106c34986510f1e222c3f4932d2f3a370c13c92b31b25224e229844f13023bcc4498d9c9303124c6bf895fa566323415f86eb858236ca283ce61006e0a3434686f1274100de7308747077a0ecc3a180370cb612bc37882f30dd500de32d95a912be341c95883bd07660bd432d868b0c4a0eac166859525ce25a403292c701d24acc4c0803720da4ccc6418e8e806f00dc73e8e9f1e0e60ac76582630926304a01bc5910b06141c01b82e31906) (ReplayFast.packedGroup 6 0x3fc47fe82bd1f223aa40898fc285df0f6c1eb861504660064012862112b20a4c14b82ef24ba1c844958405121e266c30f861504664a3409f8ff31ffe015435986ed0a9e4002177c23305dd258630f80ad10be18847cf909920e6368cb148961065e434a532c235046e0f645dd8a65077d240e13c82631ead23ee481814911f5248609f89209bcb08cc00f8025046e57d40d64ddf87c203826eac61f0c2a0f846e9c6b11775373e1198237259d372e04d97209b8f0f9c1f4894e9b870fa43b98dbf9c6246bcc05491d8282050c48e49b78b8606044db4dbb82f6586a6dbc3cd2cd536ce1969223038247ea46dc8db05c225fa6d5c019004603826d2c1bb1e71368e16082bd20e536861d183669b2f1ae48694d938eee26b26c7cf05240d1ce639c87649b170fe415381f107c20efc18d8a5101a6036c0134d878db21db26c2c25123f9360eb978a469aff0be4b06937481bf006c00980de951b2a3410b4c818036004c6404d77862a0e1c1a24d758b4e2022678c1810a7e557a65ec0ff10c532de1ff80fd043d32261ff89ec9907138c09b8ed8990317349ae80f7044131be31e91de98c714fc2f34b3f87b616cca368b3f230930e62eb8c29a33a56f46fd4c1f8b761b72609c53f1b992eb62d18dd8967f5c944458e108f3716f42ce87710f3638c253ec775301526063ba898094e3172c3be83f70ed11efe3df86c494870f1c8de9782948346548c047658ba21d92505c3e9078616bc3b9966a91eb5f9c71788f52ecd27b62e69249233e088a4dbc3e70fc71f8c10b49b38faa4664ae591b70e9d26061f482ae89cb16a40a484e48833060420c47bd88a61ef2127c02f04ce01546d5824e812f508c38087e9114e1cc2046c097011a009a4b5c26d259525a6315805504ea514ca1c48078062114c02a8806911702d4445495f88ae50c246ed19d10cb0e8c106482980b24b2a3e4c63909b65d8a2c8c1b10b210c4e31c859110525d8a015c051005601e2093c12706261f240c446dd8b3a179a0a6d5cb029a2a72302c4bf0b76146a25dc5d5090a1b742584499a75a1d02214c4532bcd0cc6022846b087109ce3148605268500de1398499085212ec01b83b30772390422f973d1afd09ce24c8429097619ac01b827311ba0a647198e2f1c6e377c316805910ca4d4472d4273806e12ec24c82730cd60cc414c8c3e8dd716842de97f0866300dc25d849904e610a433583bd0e8a0eac1dc805f052a4cac1a08c2906621c8432082cd18224acc37548dd806e12ec46e8499806e126421448cb8cce0daa447c4bf0fcb169ca7e474d808a10da24cc3b91142149c1d986692d0e0daa214c429006e1d141d583b90fca00dc24c4595a78e0daa24cc49907720eac1a18ceb0e9a38ba2c8c02f00a601fa284c129039a010c42e44299c5e10a424c84bb006e39842848ea704f616542c88ea71196257c75a888f1cf636ea4afcea7077a0eac3778eab1d620b3415f84931901223e13d888e919709ec3a387432bae32e475a82e50c9639ec6f293dd1b75164613d83ab0766160c3a18eab0f3236ec44786db0b21223e75a93a10c964f722cac66b0b2a162c14e8a89187a540c5164509893212ec335803704fe4b0c25d827f085208cc9a48625093200dc284888f007a232c6c28240919712ec13f8499006e10a411993490cd614244478e610642232c32386751a7a220c37791ef1e164e84a34864b27ba3752465c03d04fe189435d84d320ea10b2447c3bd07563b3c320895f057e0b34643450987560ee4387832f068633aa24cc4bb1d8200dc25d84290a121c3c1dc83ab068608cc4658e71111e4d243218ef3093225a2465c45b0a121c3c1dc83ab068608cc9a486430c9a41b4465849918e125a615f8c7092bf19143208ec68a13142422d823326923b9c3228ec08a133be476082330c8a4d22214c4bb0a1210a425d866b006e142414c88dd84e630fa3c3d1c91bcd142625d8e45076600dc25d866b052a09cc1dc850926160d9a284c03707560ee41a08c290a120cc22c8c40f244e1e1a284c7450b06164439086bb0c8a1422465c88f08b625aa447ceaf065e3be23a6c8cb1c6d19be63786a919e112ee72480371cc21d1c1de87450756223c46e962909765d0437982cd11261d34337895f06624b444b4906d12d73aac1978ee692d325a461f84531d4e0cbc76749699cda39e422984931871257e1de83ab059a30a4606864d08a6257c15f92e71cd9257e9738ec691275c84ad9466f8e9a362c6c1866f14fa368a3a6c74d1b1609dc6c1474d84f20a0c73444bb9cc200dc1d583b30e86224c25d86812e7d12ee3a288dd2c52224c31f863b0c1e1a34378859512d22a2403892c70202257c7348d831ce241b47368e79050611743a680310975257e4af898112d6368c76784531dcd26067578ea708ae362a4b5c277065e28a24afc3bd07560b344af8f631de63ac4763945b1e11257e15f8c8691bb0eac1dc95a51127594430d93b2911f398401b8e49111e4aa4449488f9cc200dc1d983ab081e237444748f58e8e18ec35848dd806e0ecc1dc935106d5232e1978e5491270ecc1d5840f111f162c2c18b3e8663223c7348e8106623812447ceb7065e0ccc705485f8c761bcc35947e58a0a19141a087208f7b39bc41497428c9f01546bb450784f60a1c6c14429ae92117c2308ed6867b))) (q (ReplayFast.packedGroup 6 0x382c30a82330032007c01282372cc65c8404f803711b205bc6e7927f05864a0c0d6852b105e143246cc23707ba58fa2a7c9790466153c46c8e0b1c0a253c38a8dc71cd20dcc6e5893312a2257474996671c6d39a61e38e639cc61022702c235133e24aa4dfc401077d255e00c801f004a008cad68e110b4626fa4a7c54f125f255c1c68e0491b3153c497894f1cd20e3446c4e698c36185411996a311b1381630d861504665a8c4ab494f846a588c16583a31c09250e1c98e68925f0f845dd861f0c2a1ac41fc8e04922b15b447bd3d9103d23562d5968e8a9f08d42a788eb0e2a23dc74291f311a9153e11a899f0a9e0f1c495454f846a267c705826b122a251c38a854f1b8e253c9fd8943118e207c2de973108121ca41b98dce84d708d44cf94e91d0a09ac4978e65ab42398e9fd881e933f0f84a65426b846609ac13b83751cca398c8da899e9d0b0fe47424e799cf25682742c233046a0bd417986bd2961389e1fc96b89bdb37b46894dd38c3e18546e940cd806a03349164e15a1123f4c1718fc89c2316b4ad64d898abe17ea532d08f04c641ea42fc23310be275e131827b2249272e53280dc8e2b08cc11a871493930fcc532496d8aa6489a49ec1db24c9244e276852291f708a44d647ed878e16b40fe47158802389a389cbbb1a0e1fb2280c7150e26183219cc53d1b990b0e16189cb12550b0e483822980320094114854f058615340b8833911f6153417786150c421c7c80143398c2a08a416186210a9a1c7c2a78025003205c474285008587153c11482c306724d8419dc61500320094310817127690ce62a782291256185400c80250c421c840b7919b05de23ec74d93e88587153c114892b0c2a0064012862129ce3a7c2a7890f04520b0c39485c706725da42a782290b8e185400c80250c4208dc0b8871f06920e8c6c4433992da24ac114854f29ce0dcc1e38dc70812207c3ea8339122638f44dd95ca867324ac11494e706e625b449e89d706720cec8cd493d92560f1c4e7854f0c2a0064012862102e21c7c49e8e851c2125b6ab78228858724ac114854f29ce25b41f483e7058627226c4c7690ef227824e4c94b13c227943bc8d8892db0dcc1e384091c7a207c38787d52b9604dc8cd8e8b1d0a25b46f0890e93771c3c70a496d9376292c4b642c39d3a539c2a782291256185400c80250c423a7c39e8373080a1e0c4f283e913ae0ce419d82c32336272274ed4e706e624aca6b8ea71d3a0cec7544e9d86e6539c7538385045224ac74e919b06723aa64eb89e49d3b3a9c2a78229125600640128e9c9d4f153c114892b0c2a006401286211d3f1c840b7919b1d153a760b88e851d3a207440f88c30faa244c6f3956f12953a76495978319460c144ae4e518ee627922a7c92b0452153c1c38e50858716a41e38e3d081256b4baf881f0faa572c09b84dd1d0a43f416189789ca339444e58e9b8ede1dcc90e89e49ca3155494f454f9ca2186c30a82332d461a242a74e518c2a18847288721045224ac74d8e9d27d204dc8cd89cb939659b44cd4e9d8452394430a86210e42171c00c82ef0b62607439184389d371dcc4f28e7b13160c0c4ac8dcb11e1394673483dd0a0314044954e4f846a08dc7278e51077d08a611489e11d2f1de49264e93a7f61f82280c9790032008c4e1850101ca032476e4955871a5a8a4a8c95512a239b61ee8e6c9d1f0c044c54e8b85de23ec9f44e85846e4c5a740c4bf09c936161c28d849cdb08dc6f2c343284e0d024ebc3e9078e08dc2d787731c7a4bcc52148cf8b9a088a114c92b078e186c11486210e8227941f48773119e275c2e08de51cda243c4e78a0b2f065d7c71e881d0c5e230c3ad94f50d261cb43958f0c9cdb17042d788cf0ee60fa41e38229296e252cad08a8d2ebe38f452195ad103a05ec0c2862f232a230c73682191bce54744cd80b10e5a1cac349974e9bcb08cc11b837306da0da40bd8de507460fec734894b13365a2410b4e69846e39a273ec77901cd39ee2e5953a9cf320748ca88c31c6d39c607f88ae9cdb08cc11b83872b8a0e8c734c34102ca56d2726c69f2d1d36febb485b12925368e6d18f9f05820afc7ca43379b7e0e6c19b4e45857a3ab2720c5a12f8138f6af48408923b07cc48e49cf878e5784aed49139226576c4e74e379a265844a8e4e2f8b7e168c20495ad103a03048ca821901d20462713c6d905e9385609b919a9c23568440f87d52bb625b41f38dfd2bb626ea705c233046a0ffc4be49938a8a1b72490c61b0c2a08cc00c801f014a1a1c14b491d8e86100c8e149078eee277247dc91d11f6241a48ec91d1242264a702c233046a534a06ec3f101b937d6461881305ba1d6a6f9c2e505c63f7206ec50101ba25e44e186a91c991fb611997570fda39d26f7c5e723b6580a06ec97901ba1aa44e14deb857e41da177c2ef1335240e48197ac92fb03f417940dd809e03748e14961a1ca09bc87c485f84664412359d0f5057a3eba2a7d0e312b103761eb80dd1336186c1308615046648bc344823512f208e483986ed05fe0bd44c542ef8e2e272a06ec2ef12b20f6c1eb80dd0a9e24aa06ec61f0466006411a86210046598c05689612c52217c06e8113213241cc84390d305e63f4419782e112f9153e1ed83d7080a00640128291072a49744cd8979046623c4487813f1fe6) (q (ReplayFast.packedGroup 6 0x189c7eb802d219a401401c81cd0c5a09ec846823b1e86164486a86430cc6220c8f7842f24460acc84e92772172222486c46639e86433413d8331095e198a2c8cf43039a4234866827b00725ce43f891ef0f5e220c19897750b22192c8208e2321b10cc622f90b88477433413d87b123de220c19890d5219a12bc11d43318c860cc23d8c27b1c4a10bc9ed8fa08c4f189c3d8846b1e851ec6313844d20f200b4866827b200a00e4a1a87b10f521ebc86a91ef110e190c21782b324ee198e86c864b2ee9189e83c81cd211a00b4866827b200a00e431382d705ca436433190d50f661ec47a147b3a00a00e4928909d0f6621f482090dd036651823d9d09d005a43348028e1b1b6643123d8c02d219a41e413d900500725ce43f887af039a4234a1a886108c2410470d90c48cc741e40e6908d005a433480280390c4e0b9486c866305ae09ec321934f1f4238943f887af0872004c022825f1e860a744308e3a8c4f189c86a934f0f61189e13d8245ae720afc762423b8c4e4362016d0050fee3f5c01680efa11a032e0e69078805b20bc7a1802d00a24bbc02490791f4209e415e80b1019603bc16b8a89051a42741228e7f0fd6517a065c0b1005a1ee43dd87b323de1eac065823b027e00aa3fbc06b20f242e40e6908d0c7e1fdc3fc90c508e64bfc7a18b53051a4274122887109f610d2438d005213a0cb41a396f513e11fe680281cd211a1fdc23487f91e860a3c02280a68ff314d4039827908ba06fc51689f5051a07a23fbd2ff023e0124977424d82461f12122c1c3037a43149689004839b09347a181cd215620bc86687f71fae12bc86c82e3048a044c3d8cd791f4109160e690ab049a3d0c3fb8fd7095e436485c882f219a01142358065048a1ec4438845b21891fde1268f43039a42ac41790cd08d6098c1708e131af21fe47d08805269e0c1c327c2bf21a9073685c864f1fae1fdc3278fd7049a3d0c13186531bd21e647d0804102264f748668471039937a63278fd7049a3d0c131844d08a2113c86690c50cb65a1c820805b11620acc15e92b31f411fde25790d88c9f0b8413190b91d46433432787f71d8a086a3fbc24d1e8611c432d82bf1bd24352327c24d1e8611c4032865b00b203a413190d9258e121445882b3057e435431d86b8849b09348558e850fee433412690ab0c72015413190b90c9e201c6c690d909260acc98890d48fef09348558639005e1164448424d80aa098c12690cd0fee4b2c70990d910f712bc7eb47f7805e1fdc41191ef1cda3894b9c844d0bff3e849a790d4849b00bc02a826308d221ec7498fd705c250d43d487a723de208cb9c824d21aa17fc9a7940f1f413a4e257864f21b121ee43d90c508ba42e243dc4690c7e196c017826310f65a1c802904110c206c43d48ec923de436497097390dda4352745c4530c9d3a1622990b89cdb00bc3d3807c839b098c122806527c20294148909d06da4aa40e690c527e64012438c065048a20bc23590cd014e02943168871052a074402d90409cd308147eb80b51cb2396c11980692e36009a327c64f24a625aa444c64b08be22240298e3b86ae4102432c64b04c211449b8888323ba38ec83c485d8442087c2be8864824300c4998400980620484004885d0f5201fa732c123036606221a6c357069a04d2635c27b18d5398e7188b2e9c9f07d4a7192569c6755dc8ed8c129c0b0fa42de96709be30f9cc0549878ba2261a6e9c3c7103a207c8ca87d5230206d40fe4d9fa01e06c47af46058a6e18126c3c3c3303d281e2d496ea939307cc8d9428985125d324c3c19d2cf925ae02a896a92f30f64b13495d8802361a4abc3f12ffd25462d8981c929f0a2cbbc421d8b8a08721dec3af0779251e2e794c485a747dc169493387be367a497c6cd24cd242e1fe967e91fb1dcc6f848eb806a3b4246fc27d140d142e770850a91b318ecb6a48d187265172386c3fd2ba90ef61de937885bb0c7438642d9af7e179a161c3a31b5d09ae4bc826b05b20f645dd823505960b7406c861f0c2a1ac44c5823305860fd4b4188d10dde3852468d08f05c23f6216ec23507b20b2c0608bbb0d3e234216cc26b12f208d416e8bbb059e46241e083e1135a266c060892b0452262c1f2895703da03041198a9d0fa61f7446091a7064e0cbc40982d920cd0b761358979135a0b741d182350596030434f88f1046a267c468d24712550b7646888d9131608d44cf82dc91b3234446f82c307c20b72468c8eb046a267c6e9892b07820f744cd898707ca0c0c2d7966b125e242a16ec3e512560f1c0f6869f04662b44baf88b5117e0dcc3d08e6d2b96266c192832d10260b6416e90ef0dde43aa2a7c3731df90b0e34f804f238608cc7198e6105c61bbc727426b84d626b44bc82332ffa2724be583d90586374a135c9790a9e23640fc826b003208d401188d1074656fa468c8d904d608cc11a82f50db616bc47e869f15a222fc3d08a9d01820b2c1ee899b1d0e234247ec23504660bd40fc84050452006401282cf231203040b7899b153a1f7446091a70e1e54f494748d98c3e186c30a8233046a188411b892b03e20f845dd86b107f20bd496a82c38dde3982135c235133e24ac1e382c304d639947058933046a389a135c3c71c1609ac4a387151b8e398a161ce0b05862564135837b11f90b0e1b98235133e) (ReplayFast.packedGroup 6 0x41e2065c009219a01b406590b908de431432590d900f600b4855862b1cb2396c34b8675110622148ee91ef100a399c9a590051f4241e401e821b0482142440892c505660c8426990dd0106190417686b5213a1bbc06690e1015a0284baa40cb80da11bc01690ab00f6002486680cb0c5619c485c8ea51f424744244888323ba10b42d28885100a47bc03690c509aa399c80290790436090428493dd05760ad419090411fae218c066809d0142075c50b909d06460842066c21b056601049a6902f0256027c54483f905ae0dac605830a819700b4855803d20f101ee004807b219901b60368f430196002414390cc819700248668675019600b4855806d1e8600c400490cd0c56221c3d790b92eee3f5c25790d91122222484640cb819600249fc90cc819742e484e802d215601b47a1803100124334315977705123f5c82084af21b2192c33986ab11063e848ee80cb218a513c75d9005211a08cc44540cb80da3d0c00490cd005a42ac29496871142186c846888b12d201fe0de900480db0024866806d00f709ec83c406da0f201b4065908d00c601fc995900515122284294807b1f42010419e909d2812508203fc06d0a6a032c84688a10012433472c8e5b051641e484e807b1f4242e403f90d9094e1494ad1802d215600f400490cd0c5647748f7881124460904269900506420764102817280ff0024866802d2156192c99a886527ba220444284911fae2254402884105ca1b1c1858981097101ee01680cd215501b601690ab00fe098483c807b00d903363cc90b880f7431401690ab00fe0984065908d20f20a2c84e93f3200a002486694a1114201ec28495a280f700b485590c520f20a2c84e946521ba098401e807b00c608ccab18533099a132c01380b5019a220c8f7976121aa254c76940cd801219d4866407fa18a01ec065908d1142144ca508063046600b48558009219a18ac72c8e5b15120fe405480a7033a58d4c0a8101208214cc7eb8057099a209c013900528a2546a03dc009219a00b4855804100863e84802907909b6391201ac31b2a490026077802d215600241478f431d0a00b48558009051e3d0c018828d213a41e4130807b0f521eac8ee91ef100a2044bb0821b2846134c86a82b321ba369c98890e121b2101c004907904c200b485594691f4200d4802828f1e8601fc172830a80f700d4802802d215600241478f4300620a3484e907904c208cca1a97731fae4104445806da1721e647d04035805a42ac004828f1e860a3484e90792172114c46f4009806a3d0c01690ab0012401485c845300da427446f907880db00d47a183572082014c01690ab08a601b400490050076197403d87a923ba38b486e92b120f21f2423690c480db00d47a18009200a06f40d881cc806b00b48558009200a00ec83c803500da3f5c7d090b9005a42ac24a80b10c720af411f811b019a1ed413b882b213a39bc951844f218901b683c8063271619740049005217200b4855803b26fe11c498e9635020206bc0ce9041024601b486292b103ba437484e84df04ee1f12036c44f14e500d6020803502264f8201ac04100c64e2c1fc8009006a11c49c8935a806b0104031946280130024289803526fe3d0a01ad07904f2002485c806d208200d484e8053005a42ac22980310cba01f43d487ab23ba210421490d50c76341c87084b90bc225d48624035805a42ac31c84530062395c0db827d006a5dcc18990dd0f521eac26984bf23ba47bc4208429085648b486a849109120acc6d390e10972177c2f088552db101fe01690ab006218e491682b3008e3f5c05a8e6901c901b685c865d046600b4855812906ae01b49f2909d05ae0a0c83c92a9218a070c03f8fd711160dfc7d0407f805a42ac229803100a21ef403f8fa10f4e011c3db9323004d00d6bb9827d264900265448009006a3d0c238894e806b42e401690ab001241e431c83572082396472d805308a600d47eb82eb06a609e44758d8d1f420acc05a80470406039201ac07301d200d408e8279087e28ca01ac279217203a401690ab08a601cc11e4009805a42ac84e80351e86002409090b908a60a0c11ec11d1459048600480351e864274b238283217200b485584532b61002601a8f43213a08cc01690ab089a11b486290b90506070c83c81210f323e844af888b008e1e9c82081e70f8e014c0048188824300b4855945b21ba18e47a181c321723f5c028895f1b1a04843d487ad0566134c8ee8859085243546d390e10bc2152a01ac03508e24c2a01ac06327160fe4a04836b08e2010c11980630636009c1da938b07f2396472d938d01524dfcb1a945129c100b60168f43105e11ac01a90cc805b00b411e90cd00964bba11ec0cb211a00d423390c5089a0a1cba581c30372073671d909c806b41e419890c5039a189c016850521ba18a4197859109a600d43f791ef114a220c2178272806b00b428290dd065e508c11e80351f424d3c3274591a42e00b2198d42f0059073683c909d005a0734846942f06620a2c7a1802f0b2243141ab904100a606e47598b410bfd13d624384f48b230cc4316828b0b210cc63318f430662189c61f4663805a253c316c1cd2119189e0168627213a41e414082691e86253c846462784fe41e22c8c3311e8510be22d90b8805b00b483c423b850e42e422f974a805b)))) (q (q (ReplayFast.packedGroup 6 0x572a3e4c41d03de1ea4913859b083e170c40487e1118e0f9cb1c47c58f52489c2d9892c8f671ecc3de4117813a045a3dec43f13b11eee04e81e48f731ea42fd47b38b8607bc20f841d12221ee4429851b02f61ed42bd88170fba212c3d487bb0f6624b23ddc41b083e54bc4ce87bb139a1c5c27047bb9c1e47c40af89af12f6078c1c6830512b51ee60f786b10f6b16ac4e247b38836428cae5846b026e07823d4c55f0f5224423d8c5c30f5b1e6442b87e72f451eae37d847902391ea62a985590f5227642e189cd03de107c20e8d748f53154c3d485c313b11ea642985350f3227623d3d49d102d1e6620f81810a35139e273856f09d51e462ea94ae8e3f1a0414e4713abf61ddc38995fa8e3744744b047158e360092389c7711a5d1c361538c5e8dc30fe412882f51cf20ed41b98ddc8dbf16d406e850e8d9f1d442d585a71a8d1b3642d8b3a8d8f398c59346b5a32a230c6f646b1883a107c40445758a8a38c43f288bf0aea20f44c946ab9a6e150c6ad469780d621fa129c4db275202fa10dc21b04a519d60a784da8ce75a5c67f466384ca4b4a327c0472cde05c2318c5cd0662088a316c77727d118a631d868a82df008c0b7817501a65aba313c0e92d59188e1f0820c8c43044cadc461f8c821a640124019803230e230dc0191c9d185600c888a8bff006464045f38032363a046c0190119178600c8c888bbf00644f645918032362a2a5c0191851142600c8b3e8a0b0064af644db80324ab226ac0191b79124600c919e89130064bb7442f80324df2216c0192ca110ae00c893288530064497440b803229a21c0c01926d50dfe00c93c28677006491b43318032581a191c0192bb90c4e00c935c85df006448542ed80321b82175c0190dbd0b5600c89468577006436642b5803251ca135c0190e19093600c933a82170064085423b80324dd211bc0191e0908d600c94f8846700649304229803237ea102c01929ed073600c86ce834f00640d341638032058a06ec01923d9019e00c94e2804f006403340258032188a011c0270033008c3b78025046600640e690e30046187c30a8205135a03745dd86f30d6108161d183ab139626b20e6c1cd00461dbc01289ac839b008c00c82610c3603741ec87130046102c4e540cd840e08241d1807f8afa088a012c019060a09aa011c0232fc20372011c023004a278403f89ad045200e62d99320804b0064130861b0c2a09ac42f830505fe1a2438a897e80470064102826b060a26b200fc039049900664ac82b50032008c47885db057608d44cf8e0b004a007a017c6852b2d009674789ac8047277447880190586256415a82bb0032008c2d99321040a08d44cf81f1041a0fec11991c3249200dc95996e68047256415a80190b9a16cc30d86150466008cb51893d230a0e8ca2a93628047256415a8019057617342d985f90f065b1c4ac82b500320aec2d985cd0bf21e0c48e83df12424d8c11d81cc803f25944b8877704d500660178959004600644f088f104660a5c04f861b003e08dc1fe802506e21cf42254025803e0094a8f81ac803300bc4ac80230466007c012823700320a441fe836706d21cf40d6401992b20ad4011823511e2267c30f86150032278434284390dae033435c86f8819b08cc3b786f304d6033415f906d20d63cbc83384930c62201a066c23320e6421c79e90b3214e3a2c868402f92b20ad4017954123e236ac1c68dca805f18544ac82b500460b541758621019a1c8438a876f057608cc177802f2d06422c7ea826b0566236a017c959056a008c16a82eb019a0bbc30a86210e421dbc0d7823301360a5c37886f3046609ac6f59127220e3e348be802f1d910bae30d86150466255216ad24d13c1008e4ac82b505aa0334770838500450b564ac82b50576081430d86150c421c8416a82eb05de252c4d680091b8e1d0494e890f13ca379c46687a33016266a175c2b512b20aec10289ad1b8e09ac1e9872906020bac20483731b9e262a175c81f233254144e142d58c3e185483b826b057e0acc6cb42bb81ba37541c480dd07b22eec11995c8856b256415a80dd056609ac06e83d90ede594a15ac92b057626b447d82d5056a09ac18087850e2a262a16ac2bb11f61e2c15a42bb935a23ec48342b5a0f609ac15e82bf248d0a262d8856684fb000c0734273aa9209cc89082671f0909ce14082691ea9094ebec8f98847f125c85d423d85aa081a11dc019004a1c8c2af817484373eecbec97808423275c83d42059ca226b205dc5b10ab217ca011c6150032007c31080230e3e02ec19d41cd8b66006401191851bbe482a090c55f244d03be11c9076819b0f7c4a140cba32a230cb0d94db1bcd02c6262854d0a6501fe6c98907135101f60dd81b71e7101ee129969e80a30d841ae83be805b015c058879080130024866802d2156014422890b880a301ec0658f43005a42ac0188051110e1ebca1a8fd711064774066908d04660024866862b21724d2c257807d01023e8486c80531112410484e888b00fd01b6bcd822280a301b4862807b0012433401690ab266a43640658f43006242e4028807d0f521eac8ee884125be134c25c85db257606bc11d405180a221ea036c009005a032c036853508f5033601690ab01963d0c0188009219a18ac44840cb81de01ec01690ab2172032c86a84930702) (q (ReplayFast.packedGroup 6 0x1dbc6a647eb900a16943f3841f0b76146c3ce886b0ff216ec20d89390b421dc441589b11c72390c23387ea902f1aa425148058b4a107c2dd851b0f3a21acabf47f98b421ddc2f347e78b7607bc2d0882a8fcb0dccbe447a981ba4c122a5c3db07ea152a073c4170fca039c3f38927128a1fe447484171382169c402857d0b061ea44cb8b570a721aa43b7877312e659744d547a989a6106c20f83df04aa49b43d4884709c604dc1a48207075a0ed406795bd2e011ea628987a8900b169c20b841b083e107470f89730d522d5c4cb83df1db2083409b80c109c620e425147f989a6144c20b841b0aca428a3f3c0e70fce16742e0841f083a1dc49e547a98ac61ea23f3c4d30a26158e20b841b1c86158c71c47b187ea01fc9c947ad8eea1022073c7e513ce039c4a6456388ce158a073c7ad01ce278a3d6c5a709a6144c20b841f083a1dbc2b287ad1c8616ec9e547ad882e5b1c47445a593be105e2d285a7082e21c442c4417a53617ec29a87ad0f62105c2d988570bf614d44f3885914e20fdcad7872911da36bc4a485c30bc11ec642c87f913b656bc4e947ad882e16cc42b88590ff21eb42e085c5109e25023d6c7ad02f624b42d2841f0836107440b884b09c605243d885e10e522164bfc899c8f631fe44ec47ad8ff220144ec47a9883e10742e088148b4b105c4d785a5139a279c3be85b1263d178620f887a8b4b1fe44ec885910fa1f9c2f087b1139a1ea470789b90b4a25343d6891090fb178449647e78bc21f9c42c47b18ff217042e289250a1225022f0c8590bc227342d8855b10e24c522f0c85903da1fe43d489b913b224442f085c10f622534b92817b0b5e20aa427d6bb11cd20162e0882a8ff321643fc96bb11e51fe6444887d0aaa20143fc880510b2222443e85550a9a242409f918b1329201644488050b5a07b443e854d083e1074427893f111627442e288150fa6572a445c8590efa4872427c889100a16b443e85550a6a106c20f84e3109e1f744888de111112016444887d0a9a26f42d4841b0a6a107c2aa880512092226496885910e2543a43ec87d10b1221e3be85fa90fb17ec438c77f13c5216620b89ae90af07b40f788d3123e5aec48b482b883e20aa3f5c8b3095e5cca3e5d1990faa572c4dd91a68163171c0584417882e27123e2c7b908c714546f3441793c6118c20b94d68f331de42e586d72532371433294ba88c7118c2d88417244d17864ec85a58a82244228cc3e10fb6034c8c280db0bc1118e28c94b708c514e620d841f1c621c5c91f45198a322164231841726c5146623189cd11e61ea44dc85190f521e6228cd6cf0a71118e4f38463139a169428c45398a7227623ccc9b90a8e24422d2c5b30f5226e42a38539122253044ec4519882e17ec3b7894d125a07b42d283e9082e107c20e85c5102a1ee43e288710fa605ec48883730f961fb2231c9e7082e146449f84632a2a248a231c5c503de1ea44da841b083e10742d683c7102a202447287d3106222d43f08c211a26030407481190ee601cca8384628a3316944f3841b083e10744a681ef0b8a20543e98847116a1384271870f026e14642d987731c623b644ce4519882e1ea420d892d2c62380c4ce90a305a625ea20bc41713ce1e6449689e30fd6039c2d687eb10ae14d44a681ed083e27642e186b110a614643948dda90f71ac4a224857882e279c2a685550a6a21643ccc03913c5105e29a84170ee621ec3cc854d129a24442e683e9083e27642e083fb044605ec28d885310ae1e8cc05899d1dc224b40f685ad0d6121eea5b894c90cb10dc21a801324a91e663d48567082e55bc4a64609a816138a20bc7730b8a07bc1f485350f52106c20f8609083a105c43d887d0b66219440a86b1103a211c46387e12a3a344c3cc84e3026e24442aa920b230a510c1e0840913de228483f47998f32242243ec41710fa16b42d2892290fb105c2e281ef0a6a107c20e88150fa62074423841b083e24b44e687ed1c065e0cb1884e1026e25ec1b9899d0e1e0f74a6f487b882e14d40d7887b10b32164496487b882e17140f783e9083e107443d8865102a2074c05899c90f7105c43284170b8a273420e841f03de205442385b30a6a106c64144178a6a156c2a68417122121c60f7841f083a16aca998c0e882f105c4ec48658b4a27323ccc55b1399029602280650149105e2e18799082e500a430c14f0645217e3c185fa8f531ea44a696c911e5216e0d384332ae521664e689110836107c2d481412f0e576a42ac315070e3a62415c6b110a6146a413d5050d52204645e88079076128a402c1412f0e37823fcc14112211fbe3bf965a8fcf142449647e58b8607bc20f841d0a7635d43f247c5883e107440a87d31bc224b23dcc1ef083e10742bd87e7042d1ea63d487b88f671f843ea95da8f531fac3d485c513cd1ea63d987eb0f8a1dbc3d481ef083e10742d783d5102a20243e9881d116a1f84ae595d91d0e1d3c09b870f0fde1fdc0c081b32b4226948cd89a68fef586c10b83e713611fbe09b87ef2c365ea44d047ef883606d40d890a308d63ce23f2c8530f311f262d985f48f671ea43d989e30bf61dfc4d747b38f521ecc2fd47bd813a07823d9c7b30f7a1ea491385b30b361724391876f03de107c20e85c3102a1f4c45a94b50f921f943f5c77913c51f964e8893109ba) (ReplayFast.packedGroup 6 0x8a073c5d50b1103361f080d9041d003e47b980a800b24b40668221000a039c0a589110b6a152429f89e7137226bc4ec800f098a17444a692cd1166069c761885a8297039c2da81f123aa4e4c48885490a7e279c4dc89d90e8613142e885990172111406e40e787322442007c7770b42107c20e81ef0b7e0f9c40a87b9103a06ec6074005800a27144e691f11c1e550406089af0b421ddc07386a912f500160668221138a168420f841d09a6090c2b18005001e279c4d7899d2f5e1c5c4a68e530b7e202c45f89e31c425e5c4bd400fafee26ba002c0cd09a6158c2a181af0b4214d420d841f083a1c3c35d832107be54640cb8005001e38e41618814801f01249364005819a14dc2a184d30442168420d800f000a107c42384e904aa052a121c5a10eee090c09b815d133a106c20f87171c620e7691e84e88487033411089c50eee0f2429b854309a606bc2d0841b001e001420f8607083a090c45a88bb117a212c41d850b09d209540a583210d76394c1ce88150bba41dc635849c84ab182c20d86070c021f043e188a711061cbc3368009073a1c1c12a8c6f21490956322843d04aa1c921cec41b21520e74865450b8b42107c20e84dd1bfe20542ee8ff88487134c00286070c0254143a78e310e1e1374bb58ff1048647bc441866d1ffa0e76234920c858716fc4a642218b4203342de87710442276429b850b073a0b0c2d089d90a161d542b191f11c1e5504060884f12f5158e4ec853713990b0e4de893b11c60b0c105450b8a7e24421cec41f083a07bca4f83ef0f89088611087710b7a168420f841d073a383c10591f12a824a741d183c101821c3cab3874f116a20540f78826873b088406689cd2ade0e720cbd569032e0574a8c84f303c202d404689b8873b16f42d085350a160e740ae85630722078c0bd88d707de1ee22b1d1ad0afa15fc4a687710b7a1d542d0841f083a07bc1f78809118e1f843ac87290a6605ec3fb450b8a6a14e41cec50b0ee216f42d0841f083a20541ce453982ba13cca8c84db033602140f0450b83de25321cec8b51c622672110c0cd1222152411043998a8a2732110c43f1371069e2e984c502ae05a40d38ec3088a008a0d3c5d3098a16d40f88221233a23740d383b3266d0336066892d0a7216943b885a113b20e641ce956f0ae623fa1cec5a10ee216f43aa8417083e10741ce894d1c1220121cec5a10ee215ca1ccc9d90b421dc42de841b083e10742b9839d2796179c1cc886923321d3c71c8e4308ce142c715942f0f6a37fc1998936873b20ac4d785a1083e106c2de87710bce21a442484e1083a4f2c1ce82af000a181c2b1837b012e38aa415c8371056269241bc5a10ee216f420f841d27960e64375882b13461aa44b396d111c120ae2d0841f083a1dc42de93cb0732179c43491990e9e0e74157860b0c0e180441c92e90e31205e38797a8902307c49398449090e0372402d3cb0f0a39723dac5d3083649041fa8a6b016a088c21780490a52428a3d8c4a7296514e64f385a50f6214e44f195af135d1ec64a68605ad8e23ca2f0c3f70ef6478a2c4c7690eda1b5c3c54573883e10740f785bf2795068626681a102aa411229cc5bf0b422012066c92d019a23ca073c41b083a2044b4740cd81ce033470791f1041655041d283a301aa033c29c87b50182105c20d841f083a15cc4e0894512e607bc2e186a9102a20dc25145738182107c20e85bb10f607bc4028815106e21c22b6c18f0332136a29cd28110ae0c4c10f40cd81ce1784066859b0ada15cc2d091ad0b110336066814f02b604dc20d841f083a14e42718847109a214441d8605018203643d8893b102e24d23d8c0d9019e030442b831326ce21ec41588708c0b053c0ad84170c0a21644a24605829e056c302817b129a215c42e453990b224fa066c417083e14e44e3893f137a16ec3d88a6b040e03344d283e102f61ddc4b7851b23ae54123d8c0d5019e1ec443d4539882e14e44e0894510fa0354067882b0f6226aa43ec4170836107ca8c8207132e0f8438b897310a7138491e8e209057105c06a80cf01b20c4c4b98cb70602261229cc82b0b76107c43d9519040e0f8443e88530a3605ec0668939126e1ddc29c487d8836107c424919909c21c5c4c8898d12c61ddca82487b8182035406780d9104e0c4c65e484f8836107435484a3107622f4a8297fb0eee26c2413c41b083a24e449a893b0eee209a415ca6b01aa033c4a687b186261ec22f0c0e70b8607bc20b841b083e107442791ad2a32375c2cd80c1102a178441588370e5205ecbfc8871100a25cc40b89c090e3106c20e8967102e268a427c5c303de1624bf7884e8b13105c4e38589132d2166ab5885781ee03c4011484f83de168442788058eee2012427c9a50b1226323d3c3ff0476087a29cc5a70a71162620d841f083a169c38b87a681cf039c488425381ee0fec2da821f233a067c2c484db04a61ea207bc0f72ac9201620f841d03de4f2a3f3c3db0031039e3f3818101ce245c3f5c3fb2a71158e20f841d0bce201443383991029039e3f381810b4a16ec07385130fd6213c20d841f083a16843bb83c9279620142b18e391c8606cc27e8dfe909f05ec49c83fb27bd20e61e18377100b107c20e82d9073a4f2a3f5c181129a05ec9b3806b091227323f3c5a5100a1fac49687e7129a))) (q (ReplayFast.packedGroup 6 0x219c0bc4973af6a430c26f90a28fe707d43f94971a8fe0b3a4b7d37723751e6e5e78beb0f362fba283c5071b3523fe26288fe92d310fc01b49678eee29b24b2cca9199205245af415982b2258e3b785db243a1c4a47dc46108aa3d9a39cc7771a5513fe371873882b3056453641a18ba254c20acc8fb0342056473091868343258c0ac81a10aae293c85d41a1887e2a4447d89632a3e14d40d084c707ba176c2b583152ade50742f388730f4625941c2834109fe0d0a4b2d6e3146e0dec4fe496391f6258c4b2816528e925960ac9581218d258e0ac90c7128b10fc506415991f605644a2496187ba35ca4aec06f257d256e2ed8dd092b31cf41b649538b7a480a491d1b110d123ee21f8a6d034223ecab784c7144216fc2f3886910e61e8c509888b14c123ee4ac8535034255bc49185a1283a254c5108a4f11f52566a8f894492ab1a0437b49238d76248c4a285db2a3e1e124a9d41d0b42288c5418a1514c629e4259894d8bd2252e43488730f46222a4a2d235128925260229346928b10fc4a24947894e14924a2ca752175250e1d193e2928307d4afc493f93d6283c4fc813f14b924f61c98ed492771d0c15389be92730f8401188db02b6083a49bca8514c215d44fe493587fa039a499c3e123091f7e2df87de863f0c7ca9247b18ba21ec20e5c073039524c64768bfa925f06ac0d180228deb1b5c94c87390e66081421486810de924b63c5921c83430684495c5db083924966798b0b0aea351248ecce50e2e346a488c8db0c45068621f89111bee068448bc9171d290686488843f0342168450681a9283a3b842f388730f4629b451089fd1be22982488c43f0342168428993d5123a06bcab4941d1222179c4338869232a46645108a952c36015c461951d001a29b248ed3d50bb61e1448e491f8afe501a0d0c3e1123e082c48f80e90bb61e1421f81a11249249e5308e311509249635d8923a1be2486542871714c1247e03583e1045215142ed8785087e24762b590c6922f4d5494e41a18b424f540d08911a83a179c4339195144255846898a6e8a8b1514542490f862a0dc22a2c54513f9242e1f48a7c85a73a841694575828615d2484c5430bd502fe2c080be91d7066c47548db81a6236a483c5e710e61e8c482cb213016341247fc3e10afe1334311918501b605d247dc5e904aa219a006c8c31bce46548c08e412d1e1c04317800c91ef342c7188cde91e72aacc058bd68b3b16742cf8bf0834355a443881a12a32034c035802291e31c5c5f848ed8e2e2f5a28ec4b30a39065e2e8819691d7064401148e98ee22a52473c7711811239638b8b1091c712bc37b48e1962e55dc67d48dfae263592436c82b162d17960a2860c893f167c2a184230bca21b424f48db81b6008a46bc3c707862d9a469c18900234a9400848cd8f1242ea453c1f3070a0c549d6981b29b25634b6b48a587f2543244cc7790dae4a6c37d93590d0a1a5a445c3c9236256823d3c2a70e86100436c868f06be1e4211dd1b12f0501b61ff82a707c221c403687a704760c4cae9919c80db06340a7806c91130f340ff48839496325243ed47b059921ee2ad976882130fa4084487187c25aaa42ed1c91c61216e069857f06460c4c09a485999f61c5c6ad484f8b7e2ffa3e2c7a50f891e563ca87c4909b1004bde48478b4217a4422d1d92a0920e63ea9190906f541464b47b98db61be43dc86fa90671c0441948358db61b82419c6c511321fda415c37719f5209e31787c38e3222943e1480b8e8a47fa403c135004520161f483e7180114662d98518805b1dcc6b54005800a00b2280c0050a010536002814c828b00140a24011800a00423cbc0050f2d1e36002878c801b001400647f7800a20ca3e2c00510891836002860c8f87001441a478f800a1e3a3cac0050f291f061f383e5178518c61f086308f7711b437d434f87e60f64153834f26bd1ee634f804f0c760f644bc82a72ffa1ab432e80250e8a0d4a10dc21b1f751d4e2d387170ea51ed60a097088e5f16bc743410987ca334a081c2a707c20ffc0f986d52456550c0e682f91afe042408193ef0b0610aa392c6bb2185126691584988e1b1dc46b5470799f255dc5c446b1826e49aa336cc970c8b292c6a546318b6651b48c280470c0d182e1ef946d0b663b640b3860787f618c405a92488c0b0814386407fab7646b4a8c815d0afe034c189807f075a04d4191460187e20e24be445dd87ba0c546f245d38aca431a2d2c77d23c916261b994168af70c541c28ddc8ae70a9c1fc91b5232648acbe5825d0409158e2d787d3116a5f34568450b8efe5dc2274c7e1118e379cb0d872902f65fe21ccc4db2d5100161cc86050009107e3e98867116a2a74a8385e8883b0ff439e80e6800b00144a6441781360462002c00507aa00142d285a30b7e107420f81ed082e202c45f8ad1000a16942d185bf083a107c0f6857b0fba07fc20b86b110d217a424b89c487330e644f3449d8aba1eea222c5352d350e662d285bd082e00142d1841f083a55d443485e903da202c45f83990fba0f5454e95071389106e394954e882f278c20b85a50ee256bc4f344178b4a1ddc4d74399800a16942d181ed083e10742de857a8587201c3ec4255898a5a42121c857233908861fe87350ed9069e1f395ac832f1cf44ae4005882e00144ef414b8172) (q (ReplayFast.packedGroup 6 0x2b6216fc125001a09fc3bd804d067a0b7a261ca8914210cf62f586b510cd0c262f5886923320034ab783f107120c24a8291c7176d0c2600683890bd6219c1f8827f0ef60c2426a840e86130fc48c64125801a55bc13f877b024a33742f5956f17920fc4be48867118646542028d131bce5474b0d80e900ae1944857811b023a035419e906d2102098c92141258bd621a48cc87d50b3e0034202851316be2f240f68e030b7e178c56895cb153a123c404830909ae1c0c09284c3100113561d2942d05bf26a4590427fa1760b7c13f868d2e2e2a24137427f85be176c3c085d10a6a21dc00689850ebe257426284af0a660fdc20283890346265c8c6811b023a424c26a828f1ff241b485881c104fd265e1c483f7231d240648086e385ca0b8c7ed42df8bb61e0401b82df03e242bc2b585b50f6249ca16fc00d2d762d4c371800d0bb61e043af868d0b3e265c5238a8904de42045d082df05c21bfa4cbc3f7132d2d4e2ed8985930a1e0259fc3d92a511b8e00683890bb61e0400690af130a1b8cb43875f07ee593c2074ad9a16a0b8c8404ac9aa0a2b22523cad916be5e946534997932e0e0ca0f86e327c926964d28ada94230b848404953a4f64e3a495ca111c06291a480d11b05c23f9a43bd70710ed00364808777087e55bc480800d1256254c5858b3f1aae2fd42d0980919812d060d993aa967f152469948a787ba229a3d6c3e90f590e6600b839890c3056c4304aaf8b46374a19bc377066d255635789548f731dfc3dc4aa98a6e307a366c4050d990cf6031833c894b1dd42524a8d8e7235b2541c5b3024129f618e8a8a814b11ac052462180be188253cc2a71b2929ce1fc8d8494d30e3c35d4a5d878e38f2519c3e7151928b61ea972c8dd71dc43754a1b835e2aba282c3dd0a09224622f889093a3194497b427f84fe4faa0d4c3e507ce2efa006c9010eee167c00684b31202176c0d4843f17da29dc65d8301190e107469f844511fa5dfcb478b7b0d3e2742507c3e507ce2f22506c3e507d20f9c5e549f5896627be21f8d3c93db0f941f38bc6835324040d4831d13d7277c52b49e387ca0fa452c49d181b20b3a4b1c5a107920b624a9c3e507d2330a482c5a3078e0b62222c5bf118e1f844348de72a3a586c68985e70e521af40bd80e908892406688800d087e12cc6844705aa0a2b020acc3d52efa21a2006c963001900467018c7e801b24ac38289e30a2655bc2d0800d002224144e883e70b7e17a443987a33016330465485bf02b2211c632415987ce5ab407485bf0bd2219c8ca821702f6176c4a987291dda1af40ac80d902d624024e8c3e70b4216fc2f488730f46602c4349199198632ac18a8847296a303c633870f06e63a0a482c5a1177e2f2c2de85e9108e21a45d3919902b20364b40968e801b2b7455483e90b7a3bb4b5685e910ce21a48ca9199042e015c00640118b4200445e485bf07ce2412008cadd00222aa2482c5e910ce21a443991950faa1e8c10b890516bd240621f89d080230f9c2df8ad312022a5c2cf85e92d5a219c4348873232a1f543d1821723063084bc1812300ae399401980c500211e568d38701153a2b4406380c50d421a943ca49e38e0a32ca482c3c7230606ccad047058b42278c1f2956f0e0a16f42f4886706021ad42de85e90b122eda382c9e307ca1c14495956f0bb61e1460485bf0bd2219c43991950f46085c180830313d6303c1b981bb036606dc4828ca318b2459c8118f7b062a3a0c04f930893d70c741a549e38b42278a4f3c0d902d5278e4f1956f125655742f48867084f1ad46974425884e10943ca4819806a136a382c5a12ade2be4555851307ce16fc2f48867232a085c43987a310d24664b5680ed03de0f243a78c0f05b620643828327024d21de43b8b0291e70c045db4589879221a443991990f465a3c3a788f30b1210224f2c37318b5278eab78be693c32ca47438bcc835303fc0d449df860229224eece031d0e31a24edc37310712766170911093af019c08d416787be059c10340bfa33a0ebc05f88dc93a315acb4d4979879e4a5a18ec15912f2531c0ac89d112f2274c3b7831c93a7013c6d4925693a3176c4bc89cbacb21e024e3c3832c2925e60ac96f9128a2a440ac89cb2bca23a44bc8a950b4250741ec85e710ce230c4e38a2114ae0fbc37f80e92ca62a246f94979939625e24e6c8691073466441c49cb8b4210fc5488159141a1dbc3bd956f152a0fc4a0e83d90bce219c46189c70d7a28841f786ff14ae103c84483891511271e909951d07da286a4e2d11f04c643fa4e1c21b150109be858826f210120e6a6488389383014c0d88ecc937f1d1cb0549bd87b2062a4ddc7372cf1093e32a824e93730a1c1369124936b1dc459049b19ef6417c0d89022935f1dc466e49ad8e8a26ae10297ca93533414bd28b96934f1bec37c863b087e111c34549a58a9232ea4d1c681004926863208348933b0f34be1499b8ee234fa4b4c3f110151816197900c8b230e5414d43bf913e096c2c8431d87e60a9c1ec86db2ffa25a41df831d04ba18124cbc73d12ad26563a19792932306dc82c498d8c760b3a4c5c3b5026a497a4c2c5d1296525fe9e896e08997132c4bf4035834600d24bfc73705b925ee22b8e6a92f359740ac4975a52a3c5c79981c11e71210e307884282f31f848ca87d52332) (ReplayFast.packedGroup 6 0x68417e8b21085e219c00688692332253a4facacb1c062a924a7c3f329de0a9c56449458f02478a217c5bf0b3e17a4184c4b3087e2c0217ec1a106120bf400685db0f0a2d4a17ec2fd03420c264ff831d085e2b2a17ec00d034216fc17e8ba110d24664a828acd07b2267c8e58aa685fb0c2440d8aca83430bf43b7800d23ca06823d5c7711ae1068617e81a111d11e263548bb489ab065c00642fd85fa596400642fd83421e2417e88692332068418e95a685fb21cc3d18867118646540d0800d09aa2a54b0d8d132a3a379c0bd80e90d7a1ca417e85db0f0a29b453a83c928120dcc3d644d589aa068418e87ab10d246645e747ab87b600341f98867232a230c18e85db2c36379ca77817b0e520ab43d592bb123e4b6a3d5c3f329de0ab41ed831d0b6a4b6a3c4d41d0b3e25142f344d583420c7426a430b86f62d1a0d0c00d0bb6253c185876f0f12068454647898616253c2ed871286171eac1858789001a301c2cf8197133e2edc4fa84b306122f0a4fad6df0bd11eae3d5886923320c2c3c489f500192f361f48c0893eb167c5b595a68f570c2c4a78be686170c2c4fa800d129e1e241858867133e21a48cc85db0f1648743d58bce969f22d4a82430b801a065c1858789129e2d3c0064b6b9c9a47025a7c5db0f0a16fc5a78ba110d246644cf8bce969f0f9c2ed87ab103a22d4c05899f103215ec5e64819aa0a31c2185c00d032e1e244a7830a8f57230c6f387292a3a1af48ca961b02f6344c0748e3707f21eacb1e825b04a253bcab88397074e0dfc01a84db041e247c2b5846f02311eae1fc85b5232a230ca778e37074e0ab412d80dd1032083a185c00d1a5e167c2ed878507de176c1858ee128ae1bfc863921301d215ac35e87aa86170b5c53a826104a20c2c8478801104608b412586551d112abe1e38b4f155e56843e981bb14812ca63ea8b29280a27825a7d183078e2abc0e095a0925b1f545bc8e8723960f746734789929e307c39c8c1f180e0034b2c800d07f224b44a785db183e167c3c489f510ce21a4439919511861f543d18b6b062a219c35b90d7169e0dcca1686a919412d3e43987a318721aa46078b4e987321cc3d188690faa0f5470195a118f52dae53a8b6b04a238da496c00d129e176ca528c1f125a1e2472f91b514ea0a9c7134c2990d21f54ae64a11823604742438a10983f302c006401180222de2605c1010db6047408d843f2ab61124600c04101512fe61f389ce96d72d9c5bc8df116d52fbe080964894eb0e5c84f89cb96760de4945494f94ea253c00683f323c6272c0064beb80e604724e5c5db1395253e00683f314ea5f2408086db26b210fc08e82f7129e4e4a4cfc2a7133d17f61ed97110bfa136a5e7d50519452f3636d89a6978f3a1c7018c7093eb16fc2cf89f50bd12f0e21f8bee97773a1c7018ba89743167c2f3843f2679107e1ea859f083d2d9e7438e0318e52d5e5258c9e96a7040436d955b134d2b66328879494eb003456c876f0ee229d490e8d7094eb1dbca638a7495b3003456c83f30202483c37482fb05f20e9c1ac925a95b300342ed8ad90f02531c35b90d70d52327a56cc00d103629d61f981010db655c4523c11b023a284602080e490370fcc153953e8943167c41e881b09410b7e259906c824b56bc6a9400d801a0b7c092879bab5e2a42092c12505be23a238ec2bb0df10b7e3cd8d530f361c7416f800c93530f4c3548e0301921f4c3ec95c110261ffca48499b82f65c224cbd6bb180d1e6e092871d0f3635c4408c76f24391e6e00681250f3656bc408481781220a5a408d6bb11cd1e6e00681250e3a1dbc1f889a9279a478c4da8b971a0a16fc21f92f5133612ccbdd471d8ee2049216fd5af1aad049609282df150116e638e850c85bf04946a9800d2b5e049416f8d568817168c5bf42df801a049458596bb17ea0b7c205918b1249102e21f85b5006e20449c942df8b4211148cc87d516fe55dcae591a719e604dc40b4125824a102c16f843f14e90b7e2058125001a0b7cad7843f15590b7e20582df085f0f4c35489450dd5102e508800d024a12cc2dc800d05be5aec184c59f07a6541435491990dd6111418442df932e10bc66d842f001a0b7c006842f024a5aec5e496bb0966167c1f784452efe2d7c205879a885f10bc508c9f5024915d65fc857517a910be092842f001926a63bd921c88170364b68840a885f10bc259879a934b112426d479b887e321a217c42f096616e6ad7843f1a7d10be259859f07da16e406c96d114d6046c08f8043081603c4217440b881610fc43b440b94d6047c021811b00be03a43aa86ff087e03d43cd8491081516e62dc96bb134a0c2621f8308934b12cc2a2859f2efe11122dcc5bd0966167c2f388692efe151621f8b7a824b0034092831d132e541442388bf0b7216fc41e85eb0a8a28842a584d4932f0c745244985aa0a31924aeca8921111c0ea828bb889ab29245258a12898754145da433d994e55dc5ae4125887e049216fd5af19b9049609290ba84ff1abc1674125801a09fc3bd859f2ade049429a8877134a4cf426285bd07da22a42f486bd10ce0b7c184cbed0a922aaa16fd1951a26381ca509088824b0034ab7827f0ef6167c09282df0c020cf430083eb09861f7a16fc125001a09fc18482df2ade1dec2cf833d98120fb490986bd1512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac7018ca280bb16ec29f85e710d2466472088730f4620f443383e5081206f40d9805c848f091c6b5859f0b7614fc2f38867232a500c1d0886923320c543818b3916c227241e487510d3e5f2a381c3c70b3e16ec29f85e710d21f540ff80c10e060f7452847038b3e16ec29f8cdd07430f945cb85e710d21f5418a83dd078e460c16c813706e60d02123c2470b3e0e842dd853f0bce21a43ea87030e32219c8ca94030f1a1c1cc06478d96723a1c5ec471994c655dc50a47078db6340cabb8b948e0732acabb8b608743167c3818cd3100a55546b442478b3e0f9438185bb0a7e241a02ec71911461e3c3c9878d0742091c16d805c8e0733f46db8b8c86570cac00887030e0e1f0c2cf853f13021ca45248301060a295c5398a368f870044383859f0a7e376443491992a0a1c0c383859f09d25b245db47078e060cac00882fd0f2e334464b83050e0e1ca4bf294488f2f0c0464b470794e63132381c32b00221c1c17e87970e06167c410883d0fb11c0e2cf87c306f61c0c43487d9a7723762383c32b00220bf438387978a7e167c18a8dd910d246641ee83e90b7a0f2472082d90e1e1c2e1b983428e0f2a2c2de859f0f2e1c1c3e1881f104220f42f489930e1603644cf816b19891c1e2cf837b0e0d1f0e1f496e88f2f167c18187068e175dfc5c547078e0e1c0c1f485bd080a231c3ad86bd189a176c3c295fd28cd1c1e6ec88690e07466418a83dd189a0e141a185018e1e390200cc69f00310cae008859f05fa1c0c29f8dd910e61e8c4858a610022167c17e87030a7e376443987a3121621a48cc881900220bf4381853f080a176c19585008bc708bc11897df123514062cf853f1bb221cc3d1890b10d22604396872b0b7a2da44cc83c70a025dfc2f186eb0d421a943e1470387d2167c54587030e0e33e40078dc30d523564b688c94807f16d406c83e1007d1c1e20285db0f0a21b467d83e90b7a167c1e1960f0d7a2804007470399f6282c5c546d58fe605d200cc2a707c20b32008c01114da004400c8a948413246427140198022082417e8a8b0b3e13a41f88a2123160f6c00c89368a0321243ea853f0b3e12fc0a08a072aea12342714209802208240ac853f0b7a167c2f388692efe284a104c159231614fc2de8a132f7629820acc2fd1515004600882090a0234b4b5d82fd07b6176cbe781588ba714fcb2b41598b3e0562280c50105fa5b242cf86d48a0308240088500811303f404445018bb60fc44a2421f99c6501463d4209ad92004417e82091ad234b4a4b859f0a7e179c43487d5172a3a1c8c58d0284130bf4a4b80110b3e08242748be50b3e14fc2f388690faa13a459a8e8723162f52104cd2127720822107c88317110826a4b859f0bce219c43487d517fa230c8ca961b1bce05ec39497f90e0d02261fd919d043e15f404441cb8da61bea044c0f704a6067c26d8879022a010c104403f9bee083c0ab803f01ba497ca70403f81f6022408c4011807e479c17e8011007e14046918d2f0b3e072a280c50101fa5e4465b857d2726475409484db0b17018408e450187e65f241b9899f0b3e525c280853f0bce219c434886b232a46643e8858b0e06060474681c901d22faa2c5c59f0b151406a4b850110d246644cf8836807f5b2401f432bada21e142e9403f8b3e0bf401f832b0dab348c0e5c4e917cd00fe00882fd2d76167ca4b81cb0a7e179c43587d1007e05642cf94970a7e179c43491990b1713a4ad341cba92e167c0e583ff0a03167c2ed85e711be519c2fe830981f60c221ffc869233220da0e5d4970bb65b4446f85e710d61f4401fc0d914d604dc1f897c906e6072c08f4011807e0bf40088b772d762e5ca4b859f10362e2c29f84e90bce21145914011807e0bf400885010b3e55b4ac585e710d21f5474380fd07fe07cc38582a723d2339436a83dd24560732280d6bb00210d3e65b97910b1607cc1a74011807e167c17e94970a02562c2f388690faa1e5c49680108f2f1f542cf8d2309d22ca45cd45018a02304c3cb88690faa167c40d978b16cd1e5e60988690faa167c274881b2f162eea280c2fd103619b2274c3ef19e10cae5f48cb502fa3492173cb5f171605f459b417fad76348a0acc17f181100fe2cf82fd007e056419582e682b3167c3368c1310d21f545e3978b0e1500fe17e803f02b20caeb5d8b7682b30564b5d8d2e82b316f42cf832b0b3e5aecac581590bcd0cae2de85e927f621a201fc59f05fa00fc173c2e7171a2d840be8b3885cf2cdc1f78cf1171500fe17e9497007e302417e9497007e167c0bfccdd1ad605f61f58cf0807f167c01f817d18262ffa0bec8690faa3a1c5f388cd17ad00fe4fd859f07de33c40f68cd11a4627544a7977b083e0f5446387e110d213a46f3951d2c3608642f38cfb11c2194435f817d02fe03ac17381b9036a1f643ee881327d2230419585012a0e00fc3cb49fb8b3e0fbc67885e910d2253e3ea88e11a4623361c19424908f48740cb878a89ab0f1c2d185bf07ce2abc2f382d91682557a17ec2fd001a354a17ecc1f05f910be5bf8e8719e50bf60068a80834312f440a400d801a479c0d082fd15550c26044811c85fb068426a89fb03420bf426a800d23a60c242df842f29d2003226ac4d505f910be4238aca85fb0bf40d089b485fb0bf40d0830905fa10bc2ed88cc885f) (q (ReplayFast.packedGroup 6 0x4604484050022040cb6385db003201743c591e514a9017600c8089080a004408184030bb6039c2cf82fd2d8e2a2c29f85bb0bce21cc3d18869233209f440c980b07ca2614ae88365044d006604480110206167c17e80192d8e2a2c29f85bb0bce21cc3d191eb14ae0f94181980b00b9040e00c80890022167c0be85bb0a7e179c4338869232a4664a0195a70b3e14fc2dd85e710ce4654a018c0707c214fc2dd85e710ce4654a0181f102061e9c5e4417d80320224202801105fa176c0be82090f1647940628c9684130bf40088089003205f464b8bff018a1aa41f384011d7e5ef4436417d951603646b383fd018f08cc3c886d70dee1cec39a898d085103161808cd080bb28dc4538a608033006404480110b3e0bf406280c7171616ec29f85e710d2466409c91e700b904e61808b58818f0314201866d182621a43ea859f16ae5ef45e340c58b3e03145c585bb0a7e179c4338869232a4664a0182e6818b13540628c291825031626a8a4b17610176a828b4a80330bf400880890032167c02e85bb0a7e179c43488730f4603141ee859f23325a3c34f8e410e1e10142ed878b23ca031c5ae8315043d031e1e483e513ca1022062c59f0b7614fc2f3886910e61e8c433919528061f5419591eb067a0f94c058d0080bb004417e80891ace006600c81c50b3e16ec29f85e710ce4654a0188690faa01748f5824680bb167c2dd853f0bce21cc3d1805d16be0f94c058b6880bb167c2dd853f0bce21a48cc968f0d4221243ea886703da08248c18c211d0e031c0628139091e20242608ca90b7614fc2f3886923325a3c720862f107a0f241f285e300b9006636b8a8b29d207142cf882b00323e9c07f898306ca33441f289011d7e125cad68b8a803320ac1e487c10812006440f41038b7614fc2f38867232a500c1f285888113022400882fd041e0efc107817d01120bf400881030a7e167c2dd85e710d246640e2950518f5040e5f08c770b7e040ca82420fa31605f6044801105fa083c0be8351077f0efc2cf85bb0a7e179c43491992d8e28fa1dfd6c715150d462cf83510112083c0be80110b7614fc2f3886710a21c1c5f3920f03021ca428f43518112083c0be82fd1a45040e45f883d020505f600882fd0bb605f42ec95af0a961adcb898565217e5b1c6c1417d80221e6c1ed801106a205f492d86e90202483c1ac82f682fb17842cf85bb0a7e179c4349199098605f44c2435185fa004442785e12772167c1ff85e6841f022417e820f06a10e8612882fa86a3167c1a885bb0a7e179c43487d523322774af8435196e2292c63b420f8112167c17e80112b5e083c29f85bb0bce21a48cc87d517263a1c3378ad085cf541459141098e8610049f782a707ba535403382ca811300443a185db011204248da8e5f13a61d0c8da82a7138e186ca6a878a821302242cf82fd02120b9c69185bb0a7e179c4348a6d0b3e152406c816b06a214fc1d084bf0b760bf42ed85650f163bec7e08d750916459a1d0c1c500210b9e084808905fa0b9c691435197be05f465642e78b3e14fc2dd85e710d20c541ee8b77043f46643ea94f0838b0ff4bde4109a3160226008859f05fa022408481c5133e29b20e2c743133e0efc54580e90b7614fc2f38867232a3a340bfd1eb1441042604480110b3e0bf40bf81090b7614fc2f388690faa1c642cf853f0b76179c43487d510ce46540e280e901fa3a344f041c58faa0a9c15997b30b06087c5b1417f811200441ec94e913a624ec9af8351241d0426a748a8a81130bf4084808902fe1e3400883fd0fc905fe1d08d228113042404482e706e62cfc008408980220bf40bf808882130bf408481c51a461e36536853f0bb65b4448e85650e491c1e5f3817d1965071617e8011074207143cd457582fa295a0e2c59f0a7e16ec2f3886b0fa203642f0971114d604dc2e981c502f64b342ba43a18bb62a2c06c971111be159435d885921850426008859f05fa04240bf85bb0a7e179c43487d507421c1c38cca091d0e296a383c59f0b7614fc2f388690faa1c1cad78a5e8e0f55dc5094583aaee2dd21d0c1092d760b9a104c1ed097e281c0a0820885cf167c2dd853f0bce21a43ea8ce52aee2dda0bfc17f15150426044810905cd0cae59a8e8717a90b9e2cf85bb0a7e179c43487d5048f2cdc7438bd68213167c2dd853f0bce21ac3e8817d0ba632a409f82e68113022442781038b3e179cac595af2771022643480198faa23845c5401185fa004419582470032167c6b585bb0a7e179c433919528062a5408180891811040eb648bb906022f2a00cc59f07c204242dd853f0bce219c434919510924664a0180190742288c7708a870b0628e41818a5902062a4a2c1c315070a0d04aa88e8287431c0c2a48b6b0741152606c83e12b76188c10380f70b06055492f8e7687432f2c1818ba4803304242cf85bb0a7e179c43491990742267c53183c300321d421d0c1090b3e16ec29f85e710ce4654a0188730f460e8453189e330150e861d0980b07ca5b4419b8cca87435b245ec41099516152408483a119fa1c0c6278303133e334a381c0d9070a46ecc0d82a906fe021c12b82928213267c0844549ad92525a1d0d80b104220f41e183770b3e0b644c985491aba00fc69c424786562e5c195801105fa091c6b5859f0b7614fc2f388690faa) (ReplayFast.packedGroup 6 0x24de35e8a11096101feb64807f14ad24b6be684029233049456d407f80fe298240cc81919e51dd66498543190d01fe3ba89df00fe10144b3801913f91dd620289670eea277c18183dd14fa284c5488a37072624f441c8a7710d20ce23bac40512ce0f944ef8a7d063a0f742dd93c50ff2258c43483731072284a373c77500322a92194c5af079603243739505116a22fc40987a106511f0eaa0815f0f850ef61de82f48dcf1aa406486e72a09201e04781d7100d0e6e3b783fd28222a3213ac39b2c5509a61348f4d220609d4876428191f62462134c92d04d20a047ab492da246099c7c348fb925a23ec245492d889e116c22e8f6a924b42fc79e81bf1ffd246e7fd8feb03723c5a48ccf691ee5242e03781ac82472ecc0918bd2920f1904aa286b891cf035c16748e38b2a0d9a46fc1af11bd23866938cd506063142176c10105da0bda46fd3d711bd147e1f3851f3015234e2d68db6919b078c0ef88b3813a1582453c7a71805224e0cc88a684b300944498258914f063c03348a38d0a238a44cc42905765bca441c0c12a8d21b646387e11bd921ae36d97f490a3577c072816328b1213e079957090931f8419293ba906f0c6c0a994d08dcb1b94bc14827b01e335a40dc3050602308a402c09d0aba07a215bc09b2351051e15b8812824708e45cf40058246051c002413d827a234a3f3d7d303fd1f9620287918f2233fa3d4d30306e11e9e3d4808f0f4d1f8e04e93ec81e303c404d815103bd045608a82a90fb303ec01147c38ada077a3e0c1012fa11ea66d78cbd075e06340c9831300ce53823d3ccbd01fe06340c9806702291a76155869c8f2702140114791ad32314a0a8c15102c2008a3c6c17b2b311dc61c6964a85530aa4a70422f845e08c4409476b879e0f5454c4769a6de4d6238cc067059d1c2e3bc932129ae1b5c94c93590df603ec902420f87e21dec36c820f0ecd1c1e07d95528deb1a5c25846b18efe597229fc53f163a1ac458f46d187124a4a366c2a113511ac63bf93cd07e2478c45c86b08c530eec31446b18d7605cc5528aeb11ca400c0a48b108a971be46d686fa8a7f2c7c29f86b10a9515ce1ee85728c13182497691888d6327f4350c2a707f254fa2a5cb0b0a962be2272c71709c919b61ea89b28be7172c3bc83fd1bb61dac11a87350e761b2c37e898d0049152e4fe8b1d163e14fc2a58adb06062ae22a5c54b0be62aac25280d70c0d182616786090d3e0dccbaf4609a37625bca13981a8be753342d583c90ee62b6c55288fd0bb21d44b5e8a9c8bc7030416745d98d6a1f4a2a5cb210a961de4590454b8dea226229fcb1d163e152c29f45d3874e0ab496d454b93fa152c5854589b02622d22a5caf90a962b2a2c1d1f7241a1bf22b8ce030fa60fa4c098dfc8a970f14a45854b07d21dcca8288b511821e8c20483732c7a2aaa2a5ce7b164105561ef8ed902aa136c10645498ee62c8229fcadb15f20c04565451f8d6a2072261d44d29e913062d68c20894b03fc08d448ba28e457c22b8f74885f196c23d44198d9a2be2209c971076a26820a6c123029910461b98c0e881707c41f0893a84fb236c3ed420987d2599ca8e888b0fc24ffa092c125003200443bb8d10824b0044092833082cf168416c401984fa0064104833102ce00445404167a59a03dc459819f09b6059c42b44038b425a3a104c01104122a021a8c83d0ff1082600c827d04120044492433d8c1e0d4200cc0111aa6004417e833d1a96168400c43ff87fe2d940a18b7c87ff04fc0a08cec86a31b442f9433dab5e0cc213ec0111aa60cf41a8827d06610d462d082fd00220d446a580198032219c8ca8d1128062fd21a8c5a100220bf46a5801910d20cf4bc58b7e867b168417e801106a2352a198c5a1067a0cc21dfc30119190cc60088d57077e0cc400882fd07d216f46a5853f003221a443991990f46242c1e48e4119e60b6438783df062a1c2a1dfc011077e355a1edc8c90f3a46e21dfc331077e00448c58d10877f004417e8d4b09d22fd41fd8d110fce2492198c01108160cc4202801130320bf4008833116fe352c6ab83c9003221a43ea8e872bb6466429f83e91302484c395872d07b612941b983bf0e9e0c54a0d8c8c87b7263c375874f0d26209a1dfcdd90dd621a43ea97cc86630044205833084a7094c3e94331867a004419883511a222dfc00c978b10d10d4600c88690faa10ba19ec0110ee2355a198c2fd0022352a195c0471ef9091e1bb94ce80bb125424586088023091c02e873900210b9e3e988511b31094e42891b882071f4c08187d6848f087c02e96bb1521089e9539278843f004402e821f044e1ce4603801105fa359c0c0853f0b7e0f6c1fb876f0baa47943b48cdb08261ca41f5837308321f8c3588d60844f087c02e80110bb62a3417e80111ace1dbc2cf8c07044e1f849e687d517263a1c68042278ede36e41f591e519b5087e02e87ab0021017602e964d0021083ea4d80ad074e0d6417a420981ee094c07882290f5203741d280d509b60cc4a6841039096040a0bec0ff26b1040e0f6857080bb004417e805c81130ab4523405d80ba176c38996bb11d10176386805d0bb61c4c3b796c280bb239c2ed87130ede4f342ed87130ede167c3b88b971a0a3a1c09f83f12f721f5c4d787d111d2174ca9f8373074e104200cc5bb18c5))) (q (ReplayFast.packedGroup 6 0x3c42ed8713109a2a32241c9b300310c8e19080f1001a2134191800d064203c4426848289831c14578448385fa120c09284c12d662c2c5258ee11549130617e84c1292e120c2d085e710d21f5477081251231120e006832101e22134092832101e20b5c26082fd2e261a8a157c1ef0bce219c8ca886907de484c1578d132c365e3434986510e56145c3fb93cb0166120a419c77715f11a8e2d08aab292e07bc2f38b2110d20fbc8cc9213055e194456583d30dd61d3cbc686a30c5e20ca4d9c76f0642544c07849af935e15ec5a349af972e065c5c5498985fa26224d2c3d12bed263eb16886892c31164851493d93723d62373caa70dce2a6a48cc9f5161520e61e885a303f91e5e1c2964a8f2719f434180248e2b5874c0d44c18642479c078449d86fe081a078d18b01e1087e7f78f2a81e303c43bb80f1024a000c4c1807f0bb62aac10f849d16421e142d088fd0bb23b84b4786e7161642ec24b8c20893b0f9428997130b426024590421f838a00360928b1e8007087c0018919001a049458b421f80fe000c00685db2dfa352410f8b16801b000c24e943f0019127617e8003093a000c17e839113660f5c2608a812bd61c548e283ad0b422dfc6ab8de30889130600182fd255e176c260471589e60574a8c80cf01aa136c475808503bd182633687e08a73023c3c944c18f025442008c61503cd000e0018a8b09aa260c03f84c10a7200445ff87770b7e1c543cb86091716107c35a8d6a8c130f94bde83af0c122e2a38acdd70f2d00460088b168a73000c69144c18006352a24fc0191611109e35a841e88070c045914003884e1ddc41c842713060fac2df82fd09aa176c24f859f0a72130400187850806107c2a783030d6a17a462c84b3127a34fa201c59f07d62e5c47e84030d3e1be435e88a909661512260c5bf05fa277c42a84c10a6a1c541808ca316b2095420f4715887e0c043ba44c1860616fc2cf85e7060221a43ea83eb0dfe03a4c048b5b1836130404d97d28a730bf44c782fd09e626944ef449f9072109c4c183eb05fa135424f83c90a7215444e48a7d0e2a547c4d7471582ca2074204830306e6310c4b0809b053a1c7ca4186ad0cf61c524e4c3bf130526be12a8d568a73260c4d7853913920f742d083c907d616fc2f3980905b221a44ed8b808a73168429c89c9887e35142a18d32935f215417e453987d660241808c8e893f0bf40ae83eb0b7e13cc1e485a1150214e4a8c853509b60b64042819b06e6077a213c4d50bb6109ca8f8712884f0bf42138551107216fc26a849f1a22547c5bb841f04aa34ba4ccc3d50b7e1bfcaaf85e723b6030a24fcdc105f9109e4c188390b7e135424f8d1116ee292c20f8c7d0006109a24fc5bf05fa34444c78d1b14da31f429c95190d52155c060849f1a11263e6eb8a7c907301fc4cc807f130613544c785a107ca26bc4d988f3166e153c21f951f17da30242598d148a9f0f741e4886910e6153c41c49b380fe2fd23fcc93d06062e8a399c90506e61fe2001c00309ff1b5c94c84ff0df21ccc10249af85fa13cc4d789a5934a54624d7c31d11e505e61ea81789343358c2a18d3e933716841f598090602328a4ccc77717cd262600c8b14930b3b948c04127824e204a3c6c8b5117e46543d082170f1a572a26ac73909a91b26b7d86c889ab13546b3493b80322bd226ac983133216fc03f8985131234ac4cd85351726168c26a89a1135e2c7c6a983010966327c49d85e907ba0e4c4e649af8b7e0bf421f8d31083e0c0c8ca8c3d2302026c0bd9582934335842a189ee933716fc5c985a32ac2179c07488690faa5f6c610499980fe301a4c7c07f17cd26264c789891bae264e00c8b16931f301c4c78d23060232524c7c5bf131e0bf4279815d2a3214e42d080d5019e136c29a88eb010a179c0ef887306e61e8c607498f8bb61e2c17e84f302ba546429c80d5019e136c2ab88eb010a077c7a28393186e1a3414390ce9313375c17e498595160c7452a4983829a32a24b3c0570065203e346929089c35eac04e81371336079a212c42509c11fe61ee89cd0ff10df61f383c90b7e07bc2d085371552258caaf886710d20c140c1919906fa3904201880f0e220ae4c0840058b460f9c2df886710d246543ea91810432460c0028c20893f12cc24f491987220134056414d923250fc0a6449d8ede54420a6c96700fe2f246598919029a33244c18b5f079226242df85a1035e127465d8cc1083e12cc8ca96ad0bd221cc3ee80c3230112760b28a5707920f9c2df809d198238bc20f8373232a5e7c24e414d829a14dc2a18cd1087e32ea4c1c9831b8233224c1c14d0a6a14dc668853914ad05361f385bf0b42179c4b188690faa466472084030e1e05345af813d2f9a31920a6c3732a9904f61ee83e70b7e16842f3890513b621a2061c057029a07f2019c3d12c06030c0fe8033027925be0e081bb2e11259e3bb8cb2929f1864b17407fa34601fc0928aea80ff01fc706807f2d8e064e09289fc81e3049457c407f832603c403f49459a4614f4684407f832601fcaf18a6c925b14dc5c2439980322be20c9c19300fe0cc4b5d8af886470cc44da4193866227f20c6c0ff0bae36bc65e83a3031a064c26d8399017e0c8a0cac7d5233224b2078c3fb062a55ac1c381951b0203dc078493b8606315a441c8831841) (q (ReplayFast.packedGroup 6 0xf1c2d181af19d212dc04e87d30fcd00ce0198301130500ce0d7804d0066341225bd195096d0c461e385a307ce16fc0f7886710d2465411787d52302259c10c40338b4600ca152c3c70b461c42151cb59170a0c042d085bf0d4e465443383050bce2aa42a18b5f0a8a2fbc5a141899186015c0f7875b0eb21944151881303120c443e642a385460a943df46a7a30205ec18286c6896f0f9c2df9181096e08620c4c1ef10260c3c0c4400589c216fc5c985eb000a322c64896310faa21a4554851d192a10fc6424005800a13846b085a1172617ac2df96310faa21a418085e71552150c3538cb9087e333a353c3e7172616842f58301060a58c43ea881f0b7e21a42f487d3232a46040bd81af0bce150c5548219096e0f1cad083730ae235c43748401109e315c04d81191b2207922f5c04d1a0112de02b84b7107e002e3db87c7001513868d184e10d4e1c12002d1a3009a14d42d080050bd62f9c2df85e710d21f543cb8c750f5b58c463447979c0620e4685814919bd17ae5bb80058b4214d42f585bf07ce179caaf886910e605ec3d1800507860b641ba888b0d8f1b1c09cc13916bd1b1e3b88b46800b14d42d085bf0bce21a48cc87d5035e013436383c703fe03043cb800513060c0c20b8c0c800b0b5c0024797878e0ae2363c04d16ca54145a645eba3461c142f586a7acda2ebc5258bf08bd7468c29a804d165e2cb436385eb155212cc35346c790d246643634705809a2ea45e88a4b164d1ad61fe83708d4f2cc42ab8b2a89c3468c59b443182ee07d428143d1a3621eb21c8c3cb07d24d5c3d643298a7a29da157c04d16d10a8615081ed065109aea828c92846323dca828c68842b5e84554414d8a6e223a093c8690faa0c045d540c38dd61a9c157404d8462030c0268321024e01fc4f08321042a01360a685a10099053611880c39b820c8a026c321024e0e440a6804d06022132026c321024e000c061853d0a6a05341f583230462059426985bb035e2d641e88c870e1e14346468431083e327c35a804d04d6328a061c5a104620c8c6e08321024e000c2dd85e710d21f540a683eb2abe219c1c8823109a60c8c0d784e10602030c5bb44e187d60c8419181af16b2030e1ea80c287230c8c118816507210f465ac83d5055a469a118c321024e01fc11883d10e0a2cda1e8c3d10642049c1188003064606bcb778b8516b20df45bb43d1a87e0c8a118c321024e01fc0a68231176e0c045f38321024e000c289807f04625bdc6e688690faa168c5db924f026e0c8c1c8c3d707224f22118c7970642049c00185bb0a26053419183eb119a08c429a853d0a6e34d41808e1d07221382118c8cd07a20c8409385a3000608c46e648cd8642049c0a680030a26233464f81c51392266c63e48cd83f20c8409380030a2627244ed88690faa05341f585a32abe05ec3cb83230bb65e241c888cc8f2f168c19081270006144c0a68323062a0e1c52493cf1b9a21a43ea924f060204dc53683d706810856093807f176d049e10a8323024e479c6e08b370f2e08548f389dc8f2f26e410ac323024e08546e089c70f2e27ec0798305168d27ee19181271b821e5c5ac49cdafa630823cbc9c70646049c1c387968fef46542b142ad916a22fc8ca87a105591e5e2d083c907ce16fc190832302ca134c0d783470e1e1d3c3cb87f71169271e19181271b82545c4d7cc7d109b2ddc5258d108fef030c5204797864605943ea87dd103e23046078e4109070dcc3fb42ad842e030e8ca81ef043208bc06140f387260c54128957b29f65a8401180f3055a365210ac323024e05942418797090608548ca8a490ac6284a10ac3230b7e0e4c18a83f904a255eca7d83672d42008c0bd82ad2c8208523cbc3df07264f223c6c53d16f5049e0938705adde0c8a093d1e7024e2edc0938b5906420c8c0d782d70b42049c4e680050eea10fc4e4400587ce0f542df81ef0bce5584aaf88690faa5e3400280c2824f479c3c68b370f1a049c2d091e70f2e213452589a110d21c124d0c3d102f1213619195170f1a479c5f34797909a479c603878d824e1684191878d2a2e2ddc2df85e710ce4654ab09181060a03a40bd8797168d1e3609385a107a21c462df82b98bce08c643481798faa4664be68750824f479c0938b3723ce2774093c127064624b4a8b8b9316ee0c144d74127857227bc2df83230bb6292c09389c70f0a2a1468583e70ac64654461821901d205e44d083872c7905e604e81190182491c34f86f92c12358a093ca4b05720f442df81ef0a6a0c8419181af0a6e150c0bc8a2d138e08c468883e70ac64604204821900ae0c141b9812727ea1e32118ca951b7608c215cc84d13dd08c629a832327aa120c1c980a103cd00ce2df817907a207bc1f385632302086402b812701d222fcbd987a1053e204c1188032824f0f448d38ad10e220ae409349ef9496354a4f2c43f2b6d278659b89dd94962fd24e4c9c9192d276e6e68aa916a927565258a80939b271c63e49c98a6e324a241c48314da271ea8b83229373479c5db49b3860a28da241c483146d24663c2913e906728945258a2e8fef1c3c1a347059bb22fda351c53d0a6e34d2241c30514910c8e19080f10646120c351967b10651a8e191832101e2176c35194a5236a397c91a884d0f091a8e19089c701e1120e24180190642) (ReplayFast.packedGroup 6 0x6a40b3804d0bb61aec649871721be08c620e87848353167c1e485bf0462208441e85e90bce12cc29a89c90352321a118c3110792568464b837306ea085460c8c930417026c3e141a9813a057c40281e106e61b1a0c3c033046102060af8e9504164c1421980cf11d500ce01981a90b3e02040c38a91061a0f14ad0830513d60dcc51b819d1e020e845278626830f02040a340c3833a46a2040c1a9000a02042df83e72a0a030c45a9195043203a408e811b010a19d2040c005035200cc28991a3035e0134a828301117e20f4182819d04161aec5d1809b01022f040808770810323b416c903f1e82020498d81868417057c2a884c504164c140f181e1074a033c042880685b312cc48442c78966167c211851d0aee126a135c5bd069506a65408033000a059c02680330bb61aec6798d450e2e437c3c587850602065c660416782be154474a93050092033c48b88eb0f7900ce00291a304d6057c0b3803317fe16fc061403382ce09ac00280330b76057c061c3e72a0a0b1c45f853506a100ce8d18a212346030c01941679a9609ac00291a30b760b640d48a810342057c1e293050ada136c04287c303c20dcc29a816685b32a04061c00504d6030c200820b074e54fc4ad80c284d709ac2d082d915160c041be8cd10f821aaa1bec5bf078a1584182809b18990b662d0826b035e0df416c84450a8a14dc2b4c301199115162df83c50ac20c14180809b18490b669e783e70b7e0f14ab0955f05b203a4182817b06e60e82222c4170a6e14f43e08d34882f16fc1c8c8450bcd0df61be8d4484d7468c5ff804d23465bdc2ce85bb082d030e8d194970186051c1c88a810b3e17a41808a4f1522295c78089b28187468c1e2800504d6057c10583a3074e11141f380c31a96151435482c70a6a1baa061d1a3000a082c1d183a7088a525c2d083e702be030ca8282c7117e14d4bb240c382be4c141e28d57018634cc2b6809d0aba0782222c4450bb61e1435b90d70d522fd2163d5050d5222d475f919506e62612135c04d0bb609ac3c286bb10b2437a135c04d234615a4a4b83c50bb616843c28571058e14dc2318d45116a09aa2b8c5db0ac222cc863456187ce176cab0955f05b203a40bd83732fa215840f34569a92e1674b7b8417882e179a2a2c30119a60c1408096cb189d13ae08b950488ff0f9c0f78aa9097e14dc43388153012558490989812abe11fc24080570ca21efa270c46310391116180953f1791105e43491992a0a39044788bd088071a5436287a511390e8651b964b13d50e461e2886710e61e8c18095a106e62a54b1e8a5686fb08541be434b87d20b6209cc7171c6248f42754005827229b409c800501d204041a585bf109a5c9c62e87e127e10d2e09c854485f70fbc1f58cb4832b079c0ef855d02ed04e609c8195149104e617d81390b7e001407483e70fee086217dd1a3032a28648d18139032a292c50f41958272001417d85bf01d20f9c10c87e1232a20740ca888b06210bee11891a3000a040401941a1831e20da0cac5a3032904e65098005020204e20c4d51d0d7a1b82002c00514da001452483a1000a0e442df81a10b4606242f4834b05f6292c2b442fb860a0bec128883286970f1c2d183050696100c7018a4d106a28ba1a5c305155a0d2c7808a3887430e440d08005082e29541d08a34882f168c5498403125629fa201c5bf0fa61f548ca88c310d211148c094490bce14545454391a346001451041a1800a284a0c4c5a310d21f5451e8c20828f468c5104127834219b2002c005135d045e35488b508c61baa061c53d0185001627080050e0a049c0a385bf0312168c1c8840306021b5c2ea933926b212c42438311129617a42f384b30a6a321c42881168807292c63241898e0a04e20a3c7052346051c0c488f314962e9a0c4d1a30e0a15c20a3c4031649049e3828127013a06241c8859f0272051c1808ca30bb227320a3c14718c906268d188f31791049e382812707221c440c4830119460c042cf85d91842030420b83bf09660c0c608418998ca33742cf8e030fa61f548ca88c310d211148c08bad0d4e33420a3c983078e16fc8d18a0d035e380c0a387d3232a230c0c48cdc8e232d7c180859f16b62d4425983bfad5a0b947764391877e3302093c70523461684388812711e6260c5e58ba7177a16f42598390824f16845958b23164a2ce425981271a291c468d18570872317a443488730f461f54610918303da380c1c88bf68e0b1384be8886b0db6291c00d84870cd24b1a363c17b14651a9e19c8515289234fa270cd2b193e13841808cda89c313845c98c9f1aa6380c18287d318ae4654bcf87708ae323cc5df44e1a346301a118d1a3176d00ce1808bc8800b00140198b6f18ea292c6854033800a013401984e10fba2304b3682308a8b468c5f344e18f2e1eb225bc7d308c7465446182a388c6586a019cb77000b138400282a3006612dc188400b8b460f9c2df963102921f4c3ea85d914864654434837523020864554830700ae002c40044b7acda324a188c04d18e100ce1518033054b59b41524189a30208640c48758854b292c6a241898a2a06220a3c3c70b460f9c2df81ef120a179c43388690faa07f40ff8325028d00ce151804d0066292c6764033835e013415285430a6e00cc18883010b4616fc2f489830ae2)))) (q (q (ReplayFast.packedGroup 6 0x1a7437b867f05dd08ee45a88bf232a1e8410c97d5111104f604e97d1023e03a4060821925ae2222001c005047653a412c8d3d094216fc1e582590476168c00281af2f2e32ec68483eb078e12ec6758003027a14dc35182ad02ca5a3c8d3869f0e1e52b225dc259000a08ec1e597971a120f1c1f585bf05b6175436b8d332efe1f8440f83030432568461f80e906e6026c4aa84bb0a9d128612c823b2d8e2fb212cc23b000a53a412c4321adf2001212cc0052df20f2c00282590942147419084d50a7a04f4695451d84b234ac25082591a02336c28e82da8943096411d96c7180d09661e5800504b2000c19c8869070e509212cc23b0796168c12c8cb30a8a2f9c1f586d71a2212cc25087de84b308ec1e585a30a86155c4c185d50dae33cc25996ad060603a461784bb0442026c1c6871f04b1155e11d85432a3e155c29e8cd105b612cc6a545578b7e0f2c2d1894b0bcd153e11082588a87150c019c03317ad150e11d854f0a7a150c7068bff130e2fea2a7c23b07963834507966d17f6261c5ff85bb0672248c4b14545ad8e08ee2a2823b1a7915162a2823b1ae115162a2823b07960014c0785bd0b46301c2a7851d0bd1153eb6988668a8b0014b7c823b1ae208ec1e596c91a56301c2a785570a3b12cc6a9423b800a1a8411d8d3f047614741e585bd17da32ec2138d328a3b1e9c002423b800a1a8400296f9000a1e9c1e585a3047614746048d2f1aae34142df82fb0a8914764c185bd0a3a153c2b0451d93060fb42de8be70a3a1ccc5eb423b800a1e9c1e5823b181234bc66e8d5709660b6a11dc5db0f0a16f411d855d196615862138d108abb168c1c886bd0df21a7c2ab84b3198223f4b4745578b7a168c4a6423b8b7a168c5fa84b30bd221a443987a30475153e4c185a3077e0c44259853d000633ca11dc23b17cd1516259854f0bd1147629e800317ad0f2e002811507951286074970f1201105e0b1837310090f2e5bf8417000a0f2c21f87a72fa203a42cf8b3717161474ab081a11259105e5bd8b7f0966167c00287a7082e5b2c0748b372d5a147220bc005082e1a84250851dadf22dda282c3ed1be912865af8303168d127e1c3850489374894267444581a21f6220bcb93000a045606c83e1040e053c43894ed02290b6e2d083e70b7e07bc1e196ad0bd20b6c43488730f3e46643d194b5064e56821e5d7ed0612019a09cc5a702710e8617e893a8277199c09d43918ee638121bec2fd093d0d7e51d88de869721dca9b42fb87ce0bea19ec61706790cc62d0853e84ab0acc12a40f1864203c2001c32100050aa60d78330803306bc00c40d181a20aa2092c1af02490c461f2980885bf0f1c717413b876a0d7a02bc3ab11e900cec07807e800b095452480050066015c04e855d06f9015e00282df2b5e095400291a30066383c5db85a1191a321c2df84b30bd2219c434919511861f548cc831116b225dc65195cb07de22a4689961b1bce04ec02b8ad885bf327c12ac25513aa001401982df04ab00cc12a855d0722001212ac34b04aa27521a5c255000a00cc16fce0f14250abe3b0906c84ab0abc12a8a4b1a6509561d082af0b46001420b85bf0066292c4d087e110d2179c19c838b015a1dec16f825507de0fac66e42558a6a168c2df821901d2046c06096030fa6355c12a8d4a85bf0fccaa5925a855f001416f809b072a00cc70782af0a6a1e340f3819d17150abe00284170066383c16f94870ef62e5c15783cb06950b7e00280331c1e2dec15780050066383c5a3823905be2dfa1a5c34b16fd0abe00280331c1e0aba219c53511f5105e4f780050066383c5c943a1800a00cc70791a313c100ce0198c9300660e842df83111c6222fc10a883d192e1b7421f8774830f061c92d43a1a3462edc019c033150a0014bf7804d00662984b368a1286a30d441608fa886a35e5487d4033800a5fbc00280330a6a0e44002803306a214d402683a1072a026caa396cb002300440f443a19a6a33d429a8c49047241b4227845d26ca41ac4178f2e86a300140198535009a150c1a88391813a0df6be8811f0716027400897aa86a30d446754187874e061a1a8d66d16f500ce01980052b5e013400280330d760fdc1a897d70d6e17ac6a98d6118ae1aa411c8717220d0d460268d0102cf059c5c9434b8d521baa019c0052fde00ca163c5bf131e179a019c5a1000a00cc8d1838b033a0fc47e383a507820dac394834b058e16fc1a885e72cda219ca168d6286a31c9c5cb87870e9d0b1e8d182c7069701345eb8b3717f6523c5fa42c7809a2da40d48cf2857319bc86b418782025262019c1870b3e105c00291a3009a5fbc01941a98b7e167c0648dee830f0014bf791a3009a168401985bf030e0f2c15c8b7e830f01346794167acda3582019cbd717f62ffc59b8149029900160198c7d0066001453640819a36108c6844005806600140b3818702be4c1406a8081035225120c3c1670066279470e4167800a061c0af930501aa059c040c081122d061e0028033234601342d081870d76247486181670aae105c1638bda82cf00cc0c385a12346059c1c842d98c821c82163d505117a20ec45f883d0d520b1c259921b094216fc060954117bd06a604e815f260a15742b681e0830f00cc68841678b7616fc5f0403382ce00cc5244167830e00cc0028c8d0622) (q (ReplayFast.packedGroup 6 0x31c548410b8216298205fc03f017e00120bac12d02e904ee01f82fd063a0012085c03f003200fc00589fd042e00fc0858003063a0b1c0bf83e1081607c42ed8dd108021b64347813b241d05fe163803f00060ad410b82a7063a2a2c2dd803f1502284c20f919515225ecc0748eef02fd0b1e10b82c7017e0ad401f8003042e0c7454585bb0b4200fc5098a5707ca2a4425d85e704b20ca2163c2b5007e000c10b803f1442295c16d8a9104b2293a15ac03f02160ab60018a6c84af08dc073410b807e006408542558b4200fc2ba410b821600fc001879a842f00fc002810b93fa031e01f800a817f031c0a78861017e006c46d40c790e20ad41d683e1040e216c8c240bf8bae056c0a78861021602fa01fc03f018e23a20d4c5b52d69053603081ac807f031c54895af007d03b621180ec818f05343b787ab243a031c6b3414d83520bf40a6876f2d8106a6063870d2b5e05362ed87130eee05320cac8eb2a4e008a0a6c76f018e487469140c784aa1eac8e9814d032a03c412a80c7163e2e4c66d8d010b465ee44cb419584aa1eac0a682550ede0fdca908d0104aa05343b7946b19b65aec60383eb2df2327ca438c57018e2e4c1d2838b07ee54842dd8239042e41a40d4817b0b2a00740098085032a203a10bc2552df21dbca358c9f290e315c0638b93074a0e2c2dd836906ce1ca40bd8257042e35843f087d5107204dc402868d21c509ae1d2960084af0b9cb184255824a05343b796c12bca26d210cc5351d0106a61f581ed042e2124b84414d8bb600fc3894117897e1392063c0c70f561dbc9de8739018f1dbc2ed80c72d861c4a076c71710a5031e2f0803f8bb60e6a019c86b02025f44450400b8006006458f800d2b5e002a006c003007e000c191801915d600cc0018019064a00344cf8b0b16422b2c1e784ea801b002c01983f3064a000c00c85bf001a2c2c59082a729de107c552403380060c8c00c8aeb018e002c001801915b6180455c803305fe2b2a063c32500060c8c00c83310b7e2b6c5858b21121a2a943b5841f232a230c2318d132a3a379c37582c701da03ac36086bf0e561a942f24033800603c400c800b2da20364535813715d60534588400d80322c2c5908aa5159606a44fa400b80060e64019800d12b6002a01fc2fd132500ce0068019000600cc565830517de2ae2019c00b29d200360198003001900ce00182fd00322c5c001832300322bac001801900662b2c1808ada8067002c1fe803301b2031a019c325000600640058259121a2a9458182150559002e019800300322be400180191616000c1918019022e2ba408b800300320cc400583250786262410c8ac9007e22d210cc3c3064a006400196772da62074ad08375156d045e00180190662002c191832505fa086457383c9022e00fc5a78abe8433000c00c800b05fa086412a8ac717de0c14559425580060bf400c8255133e2a8212ac3250b7e5b4c20f42198016045c19283c3000600641988acb007e2d3a08bc6a1001500fe231981304d5002e0018323064a0bf400c800b022e2c3458c8add15f62bb4180821505b62b3458984b3007e2c1208bc00300320cc4005832505f60c8c10c8af107422b7c5678215079e2bcc12a8ac1022e130212ac5b50006006457882fd1bee00fc0668aef02ae12cc22282ef1151086600180190662002c191832505fa08645698ae316120c0410a8311158a2c1c29e803f15f90866005832500060c8c17e801904320954573830111fa0b6c5638e3109662c3c01f8afe84ab0c9400582190006006419883230b7e0c0412a8abf077e11fc2598ae5007e2b8212ac00300320cc4192800b04320c041888acb0016000c19182fd064e00fca3342198006006419282fd13062b5c1e1821515aa5b442758abc806700640018b2080170c9400182fb064616fc17e801900162c3458c8add15f62a9c576894b083e0ce48ca8303160a086455d80e92e51002e19280030b7e00640058af1159e109c54d400b80060c9400585a106460bf400c8ad715420df446b82568017000c2d08323064a00640058ad315c600cc54f400b8006168419183250b7e006412a800b1532107c23183108017000c00c832504aa16842df83bf079e006400586e684ab16fc4c183cb152e09546e641a9896e06a2192c0032d920c92005c3e500322c2cbbf800b28790f2e43987a310d20f3c5678a9707a22b72193c2fd0032176cb8985650f0a1aec4729176864b0064555416383c6079c042816281972a2406542ef91421b8a16fc8a101950b7616e82ee855b0f9c2d1853d0672252c4cc403386221384104400b878e07b400585050fa622d4b19918280170c94193862c8007000c3e0803300160fac1e58003013a5f4407482ac84af0efc2ec88fd2a0e308212ac463083d002e66d800500165be4659400b800a260c00180d1079600cc04e8255035e0f9c16f837306ea30943428259053659a466e82570016008c0d08cc880670014b7c80050f4e2f240198c07000a000c3d387f917cd00ce00287a70066301c0028259000500ce00280330f4e2f2400287a717ce0f9460485bd0942001400187a701a20f2c2d183092fda030421f95ad082e5bda25dc3cd10d2599443944a18796000c04e85a30bce21a43ea92dd11110ab62df82190fc21f549bd811e84b31b5c2ea82330442) (ReplayFast.packedGroup 6 0x292c8ca88c32c36344c6f3951d0e5a145c40a80b30805031e00180c701ce2e3c6b680031aca03ac07880031aca03ac67f8d4f00060f9c0f68e0313520c043e9829f19ae5ecc8ca8db481d7000c6b680031ade1704389878501d6300c0018301104d03ae00183e919fe599ca8e86bd0291039e07380c72d8e03ac5ff8b8b19f607bc1f38d671cf633443668d4a81d75b1c2e580eb027a0c3c2e58e7b29ae21ec507853503da086436681171a8904f66808e7b01db0c0465440eb96d22e4c2e5877929ae21ec6c4853516fe2e140768b7a81cf031c0738b8b005a1912073c0c701ce03aca5f82a50ede17ec29a8117021503ae70b8a4b19e5039e0638b93060200cc5af40c7818e039c6b58d67000635942e5877910f636246a586bb1ab621642c180eb1a6d039e00180c7027a2e3c64d8d6f1ada000c07380f19c1a300a073c39b07fa039c36b87350e7610a44aa93fb058e03c209ec209018e0a8c09e96c70f4e328a09ec2df027a39eca748c9e861f21ec6b087172cda3a043b79508827b283c09e870b180d04f62e5887b027a086666d8cc929ae1c5c10c413d8b9621ec09e876f0bf614d408b870b1ac104f62e5887b2cda04f41818c4885bf30246b883e7027a3164181803319b90a8e5c9870b172d08ee04782fc8413031c6828d0100061c2c67f413daa8e5b2c06080e9153a4b5c77a40c780061d5406387850e2605145c78d6d1936229c1f496672a3a1af409e41498b5e1be434f975f15a20b1c04d823a827b000c6a78d650b821d542d786f9289642ec34f977b15a242b4417823a818f1d540638e1716d231c4680813d0f4e2f5a09ec5af006632a418185d9110630ba078c81f2461031e0638b590ee659b4a5f8c92818f1d5415180c7171600b4b3694bf1ab5031ea5f87a70ee600cc2e083c3018e24a45c28b3716fe2d7c2d38717097e38c40f788b511762054425848101e1031e2e083e90b5e031cb368cc9041204f4181881d05be0e3462440c78b5e07b45fd8bf5029212fc71888b5117e20543d080c729190a8e1f487550f0607345c98d670b5e1e9c603966d2cce35842ad94890b62431c2c3860905450bf6033811e824b07145459569024a559a177c0030d7619cc86f42e7800657fc61d4281850210cc4b0848b08a6454a16dc0030d7619cc8a141238006048a163c0030f210ab60018d3a8553000c6b642558006438c629422f8de60b3210bc85d1bcd085600c85b3038a530454541c5838a54bc00c41c5838a2982076c4bf0b4e03b20e2c1c50ede543c00c41cd9a561dcc6b841c5803216cca5e8019150a249c25f87170b4e22ec4258a810b662a0c9138a770a6a50da0d4c00318a5064e1cd871282ff000c64d415d8a4612b20acc003180505160018cfe82774684111812587464a1a085c7731ac503c64618de70e56547436086bf232a12fc2e181ef0a0a0b94187821d030a145421240eb884642a2063c5a70e2e1234247839d0ea502fe63d86a91a1d01fe0018cd6809b1c24268403f8006357a00cc003151d00360018d6e8017000c69440058746088a001c03f00060134191800d2a2e176ca52849e8007031c53080c70016000c09d93c4800702fc0058a9102fe000c01f80050b76003401f8a81083e118caaa8a20801700fc00580eb0032168c01f807f0b7a179c43487d52aee27f203fc07f02b100660758019024a2a92075c0f1007e05fc2de810b017e168c2f380eb0b4616f401f85e710d21f54abb89f2821702fc0bf803f0006373401f8a6d01d70fa425d407f821600fc03f40bf8032284a03fce331641006608582a9003101b615383f91016073415383f910161a3c12e82050599006606389fd0032003401f800500da07c40bf8a2114c215cc5484019801a00fc002806d000628841f0817f07f200642da81a90342034c49c825b2325006601f82151509000e01f8005000629f2006c10b0552003403f8ada801b042c154800d00325aec4fe807fa3460062006c0bf00fe042c01f800d032501fe075801900fe05140ae83ed007e000c0028a7d0216176c5098785072212ec35e8bad06060ca4afe8a3682bb00fc1564145807e000c54840bf8032031c05f89fc81d7042c15480eb02b903c601f832081d700fc001817e8033031c5108a5701e2051400c81c5042e00fc26384d309d227a407589f6828b295c0788019028a05fa075c3d507d616fc0f7803f083e08bc0754145898e00fc0028a7d035e134c50988ef150203ae1ea83eb0b7e07bc01f841f232a230c231961b1a261d6c3ac8dcd0dd626640c280eb0d821afc39588690d4a051430640f194ae03c410b415d82162c82078c0f1007e00140ae40f1803203c4707815d84aa27f2078c01903260f840d480d302be00fc2d0817f14da0efc0d08311149e236c29a8463011a066440e841103c90066078803f0032260c529966d140900660bf803f02ba001400c415d8b420b1c53e40f182762a2c0ae82e700325fbc16d401982762a2c01f801901e227e410a89f085cf00fc4c1821514a50b6e09d8a45007e4f3c1888a6c82bb04ec545810b007e07145438005042a2aa41f08a6310d205748cc97ef1aee140453742c787d600fc9e998070dfd071601f8019021627fa0a2c7d5079a5bc4bc6814482ff2a54085c10b038a05fa085c03f0016042a15ac92f0a65085e09d8a8a82ff))) (q (ReplayFast.packedGroup 6 0x5f2435f8ba3023a046c02092b9244e166cb5b46bf9692292c62242778d7e09dc14291008d671acc90795c68d67496c1ec83f9074a0da4128876f2f921bc435946bfa28209ec87a46b386ea425c437907086eb0efc1ba8a4b06711aae37786b68d4f0fe43d446a58d6e131c89c46a3992608e467a46a18cb655622f6d20d0bd91a5632993448d1f1bcc4e14689827e050c5c245579a0204fc2ab467f8b6249ca33dcd090ee634fa000c655000119ce33d89a28cdf1aec0b9893f12424042333c1930e26585a1e2c713006d0c361e28773061a1022177c71305dd0b6e389878505b5198e90b8437008a0792250c5a70b561282209c3dd08260b3a328c3dd11ce104e20982ca8c8b0e14bc7463986ca4f443b64637801653345bb442f8d1210bc3464635a0ca3e240d8902a8c5b414c7ae81b9226918ae3a181cd006d189e0a096b08c473c9481b81c32061185e2bf93f68c130e5c304460d8bfe0e5a304c9cb302d17fe1ee92f0847b05cc11e45eb97ea34445bf8bf91a89179681d85e51e7917a622484430acd179e71a837e8bcb06c47ff45dba07206c47fe45d7a07a06c480045bf8b7e41dc31a906a8b7f18e431b90a881d7190c07545bda25a44e424a8fae8b771494b8545a3838640da2d0c91b0b4206c40df90368b433ce40da8f248b3f2ddc28e8d228b3b16bcb5b4595870e50ea2c3c581272d160e063891c8aef16049c44575923e53022b9c7b3280515c609b96b0824f16bc0f6881d024e207a2b0c8b5117e46543d08eef2aae30822a7c2a90a9e2a445c994cd180e327ca9a94030fc246642aed5051aa5155e68081431705153eb648a9089870fa426145458ede59b22a1c5af1b6d019e033898c82b717fc2e685b30cea056c42b88dc8a7f47dc167453d8a7614f21edc5c107b653d2008c113002114f61bb8143136d14260bf82390289087e0828218837b605c79281bd1fd50706284821f0386070478a45099e4e41540df8fec8a0b309c619966d1679130665086a91aa912263c48bf286ff38046be81b11c3106963bf949a820b55bc1fa93df2d762a2c0e2819f034a22bcb5d8a8b038a067c0d284e90a1212240828a6b11b64acc1bf4383a1323cf40de8ffe86ff15944ba8383021104160d284892d762a2c0e284e90a1204141bf81098aca0d7c272872481e700640798bef0a0903ce0c98019301e05641b9831529f603cc084861b0e2615cc00640f38032064c07981a9068b0c140bf42ef8f0a0bba0c9c403035e13041b9800b06ee051400c853d03260d1229ec00b003206bc26082a902fe2fbc1e644ff82fe002c1e6c30100fd0e062d584b4868b0c5474183dd0e061c3c9e493c1043108ee1e681810759064631f86430df9054e25a8219149605fa075c04b0879025eb7c8097022a03ac0c8815301a2047408f80fb00ce05440c781de83374dbc99c419181a214e40d0809d0136021406896f929da025c075838107ba054c047942b068a5bec225409782a603442e781910fc6066c29c84f3088e025a0cdc0d102a606440b196f903be0aa408e811f01f6019c0a8812b09ca1aec0cd8e990f09066e86f84ff0e250646068819b11d6064411d4153adf204540a9838701d50b9eb7d92b084ab1bdc93486fc82a7054c0cd81d103220bf20a9c255023a03ec17e815303b600d20a9c255023a03ec17382fd0c36047c06c81e102a6111c4d642e784aa034408f811d01ae036407d80230c360b9cbe5803502a713340a985b709590b9e1c68255023a040408f80d701a203ec011843f269e133430d80d915121a34173828103b61544a9285b7077212b212ac0d1013a021404d8539265200d204bc0d10a7200d40688539011e23aca7681630b6e14f43508097099a021430d812b04aa5f2c2cc84a70df21bdc6d0822f075e0d9a12ac6a1012e026c357868b04a914f6068808f11d6058c04d96f904622a3416382da82c715440b1453783a2201a04bc0850136097a03ac45300e9000638080970e62000445687fd0cc514762e181810f69000e001939c8a0b000c3f2450180062382275c003103513a6001853e89cb000c33944e18006301226ac0032d39131e0018c988983000ca5544bf8006573a25dc00323c112e60018c60896f000c5e244b58006353a259c003097112860018d40893f000c68b448d80062e1a245c0031a3d12060018d6488ff000c599446380062f4a222c00317c510ce0018af6884f000c6864425800633ba20fc00319ed105e0018ce08823000c58d440b80062a8a201c00316390fae0018bb287a3000c63c43cd80062ad21e5c00318950f0e0018c2c877f000c60a43ad80062e7a1d0c00318690e760018b728733000c5c84391800631521bec003188d0dd60018b448673000c620433180063142194c00309690c9e0018cbe864b000c6664323800632c2190c0031aa10c760018cd88623000c64e423d872e2cec50d8ff4803b004c00e823d0c450c3e13d82791b350b7e3b98b9685833d140d89006856b1e0ca4a87808513172c2fd82890bf10a9653c84af2ce90a8e05a81132cc1084e1f487730425040e39e82b480bb05047fc81410b5214ec25f85c303de040c02e8a06853f1d143a380248433000c5c742098d660afc1608fa48293228409ec4a90a49045e018862b112103c62d98ed881d7031c00540b38b8207b42d787730ac6) (q (ReplayFast.packedGroup 6 0x169c48e83c909ca0cd4a4589311a0239ec70b8d052da659dc3e9881d106222d467982c52b9607fcaec923115a2125c142828309ba137c0608aeb08ca5fb467543359a02247465483e519ea139419a834f067224c21a7c5cd296e0fec467919d15d603dc0cf89cf10ae0bf404889ca867332a40f685a707923a5c68285d910da23f42e295cb03fe2b4467984d7091e35d219ac91d05e21392198cca9123a0c0463842f19d2e385a175cd010e2e358215cc06b02a252b213bc5c5146509d60da8a3284bb0e742138a4b07a108ee1e483d307a1016602c88230d2908e620082eb077908a605e932e842f08ec27441a585221a320b3c0850a6d03f610d8da3191903be14e94e5052502261f980ef01121dbc056841506b203f207cc173265e17da044c0890b4a03e2091c613304103f61d394f281f303e412e918b01de02240b38229034a522c39480fd042e0e2c0918173251d03f6044948b01de1ca411c88b5118609d4368929301fa31646f38ba284eb35c46f38c068473022412e85af02ce03e4a4582391ace35c460383ef2dfe2c7cbee855d193d08e611c808884bb069407c8089291603bc3948b37172e379c46391991c622e145c986d1252603f45a341678112069407c948b01de1ca48c593610d76085c1c5817302ce1dfc9474217a52635c460382171ac108ee0b989748453253c989421d9bce58b446341a5811251bc0609495026e0fccbe483730c02267c285918b045103e6044948b231603e45eb4187853e4b5207ec0ef06b20e24044877f043a4d8488685fb0cbe08443a084790c264e5207cc0ef0e52061c8c5808907e603f41ac80f91a0a3a2407482f3074e069468040f9830e03e4159808923161df473d86b70571061e07780fd06b202241f9872923161dbc20a83a705ea0bcc35e80e90476061c73d8d00847717141f792850eb9061e8c58d0481f3462c07c82a718e103e607780fd06b203e207ec08923164a4c68040118abe5fb404e801102390226044823b030e09d412e918b01fa5b0413b94c7043213542d7817f035200340ac850908060fbc19c4277a316051207ec4b504761dbc044818701fa083c10c800d2c760562044c23b01de0fcc044964504ed03f645a88c30ede061c077872907e603f41d38277001a379c0ac4277996e0d944be40fd916a230c11d818701de1ca48c583f3081e3f1c04480fd0732379c23f423b855203bc1f997c906b221aa107d50502fd061e0c380ad041e061c07794c707e6478cb60873d0e7609d48c58277080608ec10c427786b25b0410c8331221a084434684790822271419a835e830f03bc3af818706b25fd20c3c0ef0ebe061a13ac38907e6103c1d38e2684bb0fcc1b9840f074e389c12e980f02b20fcc1b9840f074e02b49af80ef0e5205fc13a875f2a1509d63b7800d1bce231c8cc9505096909768c5814508060de40d440f987e653ca077c0f901dd08e63bf88b8843b0fcc12e40f984724e9c13b838b0712040408d811d180203e42c5821c84bb06943bf86f9074e17ec37d863b05ea156412e868a81df03bc0fc82770716100c044918b04ea0514077872f0fa646540ac800d07de586c689817b01d2087435382a904ee0e241b980ef0b5e462c0a281a903da0bc40bf8509067358ac1cf89a909690bc612e83f9054e0f6430d880b13560d4a07ec4e90b5e22fc3d08e870289022607e82f1069e022219ac38928e258dc23b84790a1a131c2b8427584ea1dec15442758ece0aa211dc76f243a5f1c2d7838906e6462c0a281a902b2120428482752dfd08e60778277047608e401f918b09ca1aec0fc838b02e6050480142f187f203f49b3835712f908e611d918b04ee1aec07781f9071605cc11c82f1027e400a178c6bb2006050467a42398472531c11d80ef03f209dc1c5918b02e60f541c48373058a17ec29a82f119ea0504be182791fe10bc638b813f0d463fc2162cc490e2e30ba11dc277071613a211cc0ef04721dbc8c581452cda00fa11cc0ef02471dfc8c58d010a8a3582077c0ef02461dfc3b78a7104ee0e241b9918b1726267ca3782b5018204dc114c2291a02354c62b8c9f0d52541417888bb117a20343ff8335073e0b12114c3cf07a631c2091d77102462e4a10fd2a70151048e1fc954b082903be0779771043103be154827707120e2c8c5812302f632dc10e821f133e17f427484e50d7605fc07784630302302c20f40ef82f632dc077823b18160f2a10fc17b196e0e2c205847f030208a2091c2770716462c10f812301d208642748239067208742fe84e50d760d7c2b2906086730e2c274838923160d5c17b86f1023a018471485fd09ca1aec1af85650e36409c1e1814306f908e613b838b181508a6605848c824709dc20693190712462c1e0821d0432267c2fe800d09ca048a10ec25b01f21a9a091c21d02fe048c2128239067108767e2904d01f208a435d41238d52388445a9195043a048c8248fc5209a03e4114890687830d5c4354277830e09dc05642f19a0208e464f427787f2496c1d2836905e20f6412883c10ede1af435586b30efe1df42ce84c11ec609dc23892bc89831af43b7925b074a0f641fc86b30efe1df4a45836b02f61304a1984888b3b0fe41b482510b3a1afe6a986a9182d1676a4583f906d20944be486bf16b2306c2ce8b988d7f522c1fc836904a2) (ReplayFast.packedGroup 6 0x31e2aa80e6815f2c7c5c98d2b1a02359c09f89b6806b0e2c01a408d875e0b2a01ac167018e077401a93b703ae07740468231015d059e118808d006a07740eb861708d64e8c057c3870d762fecbb58972811b023405780c7806a172443d874c815f031c057808d0d19031e06380af011a059c01a81d103ba019445092b526de17240f783c1068a162c43d826f0a090f0695a80091516061428a41ef8ede60140e640c783ae00d404681dd018e02bc346818303ae00d404681dd018e06160c2845108aa42ba0c2d0a308b642820c1d0bd214a113c85840c7808a0ce2057c0af011a00d40e881dd03ae489c2bf90f3018e29b404284b30a71031e01a81dd0bf61de43b781d703a2489c2bf90f3015e059c1b9891f0e52031c2ee8a08818f17ec3bc876f0b92489c2bf853901ea046c0608b77153a1f4c7038d2e815f059c01a81d103ba075c1b983e70b92489c2bf859b0bf643cc3b78779015e247c39480c70a7203d41e48409023620740608e072b5a2e5a063c5dd142a17141e484c2815f00d40ee85fb0ef2059c0e88373018e02bc54540c7868a031a057ca950b860f243b98184811b059c01a81d103ba075c1b9809d087e2a2c2f98d890bae1dbc30b90f3011a02bc0c18a6c830b0f04b07881d0d7a4654a968eee83072a541f385c303de0f241e08a330986583c40f8a1311de060c0c285170e5a1cac3ea91990b5e5d7c52e88090f2a18bc34987c48a2b42f428a90388be7027454845dd94da1b9454a45d78ef23622259d36f096514268ad844f22e512ce07a91aa868b021404e92270c2e5c1429c80f50ed1059e01a821503ae16cc8c283a524160774067861702cd08c6a5b8035803206a41c5834504620e2c90e87132ade075c01a8085070e07440ee83730016056400684b3043253b42e985090d76139488444b38e261b9491882ef0e52207c26284b28ba7136c9824345870e0e2c005858b29da0d12137c71b04de116c227911504c643da259c91f0ae111362268670865311341944457889a12ca156c4570559116622c82ac88ab1154156445388a60ab2228c4510559117622e82ac8a831504156446188c20ab222fc45f0559116e22d82ac81cf101407341ed83da1b32000c265000115d62aa85748b4b1bc44a941038ba2040a00ec3e100390b7615385d2846f08dc16e453fa88614fa24ec3df093901d601880748b3b06bc4e5415b829e056a2c5c405018d16261d593c88ae316bc3364561853e48a22aec7731aad151e1bd8c4289d71dcc66e44b98b66482c021887884eb17142d7896f04ea290a227c44f05590efe27584b906060efa0e1c1c30c5915162a382ac860f101c69542e1857e18cc17083071006200444688230c050c5e0d1831683cb079427445378c2a25d2287c4af0df5143632d84dd827a112a26bca6d06ee298210fc091010e008a030c061043d12360f3961e837b07a44ba84e8836b06d424681bc89ab07841d344c18bae3cfa0e0c4c116f106d60e08d9f036a06e478d442f885e0a02211c1b904f225ec82b41c38846070c4c8447b8f260a72140c28108f60ab21f6c3ed1a450136256813d09de0132260c1411a3912360d981bb036e3c7a23fc497285111e610d8d528337066c09a44778926354a232c0c71a55118e0429258884b132428742c38b5a0b0c0fd44239ee606ec794441f8026005c73881ac8823190c91d440b827e050463643f59ac61c5c68243ed8a76346a1e7ce87027e52021e2ca950ee629b203bc07705590ef62de8fab09263eb21cec4230559094e12995d8867b1de42e585f3067a376c92280c1046a1cd436595ad0dfa00941b988d8861b0e142ee40b187d2602c40e88c306ee17146c38de7146605ec39480b115150ab61568c8707ea2fb41e28d3f079e342469983e9077a0c32156c3c51a7e0fd45f683cf1a120e741568cbb081621b2156c3c51a7e0f3c684839d14ee0fd45f682ad299a2dec20882a723960e8c1ee94ef07d9104646387e123e9103e1fc91e8881729dc15694cd16f60f1469f83cf1a120e749fd43f5ad9229da1f6c81d111633aa1e7ca7707e20f3c5f681ef078a34fc1568d3d0efe022465d83ed23c6596cbc28b7b190e33ac3668d32879f34f4156877f07ea04143588db12f0a2dec6998c870b6233aca478d34878b0ab474b8d3c87831dcc60743bd8ee60dcca828301116a58f465d43a78b4213a21cfca17146228a429e8a2a873b10143aa867a87331cf42aa819d0ae90df6a66821486f30fa4186433988725cd421b4335820a002a178c74307890a0e04b8018844b58c48e6875281db16cc90591852b56017c112405d81da1dbc272950f1a021394076805d15d60cd4178891c80bb06bc0b98cf516d2050468084e501da1d243b785fb19e601744988e7d1c2e247435896bb147a038c7c8405d99ea050402e8fff10b2154c67591f72f6d03b668084e501da0cd4a5c8b6909ca3404076877f19ea0ce457540ed94c25b2448e8d0112620a0c5b48a6109ca533463880ed09ca340401c8d05299a31c41f38cf310321624186434f92da00da19cc1732d250cd62728d0106631dfcb6042858efe3622141ca61123a0f9c67a84e5050a2bacaed89cf0fa60dcc14183311cf658f4682428583f2169c1e480e70b8e155430b94d71a0a33cc2e28e070ac21f4cae581ff09ba541c857428399ea))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc20285fb002a0584274816b0afa06ac2d085330c9e1cf43478782835704642d881a304de10142fd801502c205acab7858103560b2c1c2868d2412196c37992c705be48848c442df81c60b366d18a48859717ec27489750c9e1a3c18a885f0d1a1b2439e8a731d062952137c1a30232058427485b1002a0b2c8c582cd0be20b7c8fb921728861d3430e892506e60e14073826f062f42bc24b8f9c85bf428c2a28a66859b48748c582cb034604642d883c503490b2e8c58d11023216c40d1839d14cd09fe62c8773186d09d686382ad1e8909162ae8d10842342ec2298f44834b42b485d920d0e9a433c22f8f44834704642d8803b0be248748c5816109d2005418a85270a52068ca04836d283e2a241d183af034a047c08e80c1016a0cfc741870f059a1a7c1089043213e06dc7a241a5875e0e8c10e828f27924694af7870f0042069408d8a4701820b3434f8165042357040fec2df16ed069610e84af02261bec2c68478834700ec08c85f1243a462c0b083850346019499480a90082046c257854b020207340d286511512084435b86bf21ad068e1c2803b023216c410e85f1243a462c08e84af0a9607343468165a15a433c22890ba8077058408c85b1002a17ec0b281a3043a05ac0fe90af2146114c79c95ef088e14c47fd906f007609d41c283571a0e482484190bf21820b8c131824484eb584c9e4868b07460a3c8fe41fd823216c410e816109d215140fe8d44843b510c3a6811e83fb0464ab785b102c213a42a28bfb02ca068c0d585fb0ede462c00a859b0afa05ac0738b8507ce0f1c52582751926358c19e830d00ce0ff49194183822614da0b2c119231655bc0b085b1002a16042be857f0a661ca439e885f2a06059425785ed01d2462c42f85fb0ede13a42d8859b02d6060c37981fd026e05042d08bfb02263a2410d8d5683fb13a40fe80e707aa5ac485790a309262f7410e8d5683fb28341e381fd0faa1f7440f88c108120dec13f821d0d9e316418682ca84ff2fec5fa8545073a428a0c1cb971d122cda0b2d18b10be17ec2d891ab023a1bc43a6816a82c304642d88555070e13cc0ce866302c2079c04d85390bf603d48d5920902d5058608c85b10aaa06742bf857d0a660e1c33181e7158605840b2816b830a060a0b2c387271a31bc8d28a1c8233006408c8855287e1e140ce84f3070e0aa418a8581088e11240b286fb0df23b4c31d80f50d1614e40a880230b2a234429383a3283d0596154811910aa50fc3c2819d002a15f40b292c10b6d059639b8527057606442db81650b71046615485810afa540c00a801b151205ac0a98785023105aebd3853112ad046600a85b7279a4874389801b0552005418b8119279a1bec257844902f2275c12e4119a43a1c4c544865b0d1618ec37c84af0892275c53283748037006c00a918b02a61e1200dc385243a4f3433340158b660aa42d985b502d6462c19296ef069615ac18a8327083a0d2408c83850b0a00541aa873f0e6e0d6400d886b077d006e06c827f0ac1005619285b50b6605ac8c596ef0ad60dcc1ef857d0afe14cc0d581a309b6005400d892e86931e143899158864f0f7c750921706910b9e8ab82e722a50c8e0c98322864b16cc8c5841d0b66462cb7785b503261c4c191c34b0ad624620b5c5b30031046624f839d084d006e20e87130f0a0c541a5856b227e0e148b384470036209408c8f830a0212bc22985ed22b1006e0228b9d22b24ac42289174802b462c20e87130f0a0c8cb7780150036033c07a816b023210fc95d834b01520e1489f4323adde462c0c9431d877e0c8c1e882ff07410c468c580d913ce09fc2508301879252d43a8870f0d3e132c3c2871c85af0fe4080886b0db655c412d9359085502ce00c840503f208fc0bc81d105ae2fbc0bf8305075a02cc1e541d18432054c11f83cd02f207440bf821906020c9405984b682f300640a983cd09c2086418882a906020c140bc831d17de0e420bcc3c70ac60aa40bc881f08120dcc182832717de58f41d643118432054c1e6823f06220e6c3e9881d116a572cbc191a7026e120a1cdc15306220fac2e78019232a230c689951d01d224da193ca4b06020c9a0bcc5af02f108fe1e6821902a613843c284b50032025c0c98e11047e5d7a0a9c25700320e6c04b815287cb4ec4918425784ae0f943b7840105510f9612b8019108e53a427491e7043209740c983d502b20b468cb848084af064c20183cd0432095c16880030b5e05141cd8db685a316bc222841d05a10f36b64801885a310cc19184172f72122a12bc2a904ae13fa155c3cd02fd095e005807f073608642d783e507ba0ff4baf95ad0d3e0304168827f0556095a200c401282118be035850c8c5b0a9c1fc91b50da915262a48af8865b0cb480f426f9a1630c45b683d504dd184e13182c48c07011c93145fd9f623ee422a8fb6838b071454545f7acb60f64a534591914216422f9d0b108b242822eec5c926de412a28ad3510a29046608c801885d31a4c414865305d24c9a28bc0a100691456450836c8a0b149c3b643d3a6b24a6a0dccf33212a06e481843c189263c421a2ca810d522922190ca8114262a14a478a488597355c3548ca284df151403b97c28463133408141ef87d60c0425b41d787aa0f4c5ac41d18622292c1904167928647a2073c5451a35) (q (ReplayFast.packedGroup 6 0xac01e828f255225641a4403d8ede00dc0d2811c805702bc02990930c7e046400080af20da17c411686830ede00dc029863d04c2428485b8e3f007a4aa43179423206a3f343f887af005613a40db8f37051e019a015c1af0aaa08549bf887f1e6e037c0158f9a834b17543178697095e0ec42824067a55225649bf4001823218f431d8053015e18fc340868304c241b40338001049e0c9412494230fe21ebc0d282bf193d06968a4916112be3dda000d06d051e2a4404d84e9034a45bc0009138834b41b415f81a5215d00068b091190a8206ec000905b0a624352033c1c3045a11240f280d100ce005c11841e58d022a420e1c32f0d0602bc02981190c1e0ccc9bf939f03860792199c0530d06183c91385b326fe21fc9cf848c865f18f431f8dbf023308b4340878b07ee014c057863b0c7a1a0483691c70d4a131c8b7832f02320512116c22d00a602bc849424fa25244d41568f5c84930e4c8a6422d8d02014c31e822d0c7a02bc836832f216d08b668091a5231a1e0a0d2c5450a82350c4a88c968233014c31e979880f3425479982ad2121014e116840b015e41b4148863f0c7a4aa40298f67229a404c4e0905680a708b42058535015e41b431d863d0d06183c130833300a645bc0d2801f2039014e057828d045a4aa4199805308160a4431f832520da18f4341862504c25ce415f87f10f5e20b403c81af0232092426985670a4e093c26f8400849f402c127902080a70154029904e866708b420580af052241b431d863d1eee3de478e82bf0666137c08c88b6845b02bc148863f064a41b4146863b0c7a1a0c312826108460e4c1168f771ee65ce426c87f1105a0464124422d88460ab488b91612e721fa4411896b22c612bc1168fe4884745148a48f6722265ce415f87e90fe2208c3d7896b229612bc7f18e4728be19542a2914f0a62108a205c0af0c7618f434184270d0218ec05784330862102a219d7cb0c9a327a218c0af1c7d109e85b81db09f215ac85985f10e9242ea205c2910d021a0c317811d1521007e26f81b1003d04663408119152110060d8905c87273de4156916486931c1c43f411987120464341839d0d020e3458f83851a020e4c1a496c91a560aa44f688d31726153c01c434986920aa21c9c29125b10de61c9858a869318fc31e837882331a04154876f0d0618f431f839d1ac225441c481cd0b96522414440af8c7e18ec31e86810d0602bc01b82a91aa62a4408c844f0926114c725834905223dfc7c785f1023a1c1c286434985522a44249839d06924dfc1bcc9511ac10d267258453089e00dc7bf8f8f052617c40a4811c82331a043418a91055202bc01b863f0c7618f41308119013602440438291051e4dfc58f81eb12a2528c854937f2146144c9548527069241ac83f800100110d268969133221643c482885f1057e016c4a388b1225d0466340868315220aa431f863d1e6a117408c8b1f023a172407a869710f615541a4915682331a04548811d035e1a0c340863d0c7e3cd4154869712a20de408c922686f31a04548811f25521a04154863f0d061a5c54880fb015e00dc1bc813d0be242b21bcc1eb008e0dfa1a4c2a90aaa0d24175419b88a63cf2057c6830d0218f431d863f06f20aa43b78a912a1e100458f80af2f6222e40b9855705d640b2057c6810d0618ec31f876f055218f46a98a9108022c7c0cd950f039a479420584271ac2151490e80ae884f0aa43b789512e1a14d4057c76f180e34ac2039715070a02ba205c2a9092a0e746b0895117262a743e99195180e336cb628d668803118c2fd855510fd0de66a984930e9242a20cdd6bb2d8e0732062c97f00bf48bc62b40399ace00e4a5c8d228073017c2d98e1f192e00e4415837b06aa313474880c4807300e42d98e1f192e35ac1bc8d4a829f027cb10405f962e359c0cd814f00be033c33a853924b1066e2d99185074a482c0678401022614e404e80852a2a074c0cd44018b66387c090811d00d612bc350844a80bf053c08f97ed0236017c29c81d9096500e601c8d6686331cdc18c433988be0ce4906917086eb0b2c1ba8f3507d7114479d437588be0dd21e8cff91ffa117c78b43bd87a20ef422984511ec10f468948f5d08b244da1d0cf330742424a1e5d093212212547cb43bd9eb6117c89543a188a642421cdc5290bb50e461bf813c86eb429422985f286ab16cc0aa4349aa020e4ca758150867f160c134c269186d07ee45f87a103f62dda061c55501850cf663e86a91a210ce6229845d22a90c9e03580f509520544011814f08610c9683693bf007a3d9a18bc2eb20050bd62de847f07790b7e233942f0672112a165c5f31e6d06fe2058b58834b4584b43905a823300542d9817309d204640d283ff037e47dca218317124909be8ba845f22cd06fe8518453215d069680c845f08a640949069014823306fc156846108ba404c906901a802b04640b081a304de16c400a85f1243a069413ac0ab070a149c2948065261a507c1d193c8834b09d410881a484eb10141e240158232058427481a30b6200548fb82d3242e1d341a28924835709d48564015aade005408c8161034609bc20285b10bf605ac0d580ab051e0e1416586f10d9255e42fd86f1062a4e3c42f96130e7a487c35a42cb81560e148d5959b2e3a0fe438a82f4835715fc08c85b10346) (ReplayFast.packedGroup 6 0x1f4c8ca88c31a26547435e895c80370f641f8801905065f2406c86012da2081c08f801d09d24ca421f81088017002c001c01b001a000c00c803f080a00640a981a102be118c2e94003880a064c1e48097000613a416880c2800712d404b8405003600340c983c9079a000c204881f2332006401f80b30b6a17440f88743098a1664243844901ba033410740b3880a064c04b83c9003600341e680030812207c3ea801904325d7c54e869f0182047c12a882f043612d204bc0970ede006c006929905561dbc00d800d0dae006c00682350df1025e202801b001a095c00d800d0ede1d9c00c86d90df6196437c863b133e05fc0b68305047209440d4401b880a1d543c2871300361bec37e86bd0d3e025c0c983c907d2102448a960e812f10143aa80972dde04ec07982ee812f025c202875500321c4c1e682190166162a09dc0192dde02140cb81a109b65502079c019023e04740d080fb09b5006e1e681590276006c20287550e2600640c680f3032a07442c5419586e60064b7782c704160bba0c6c5c5080a1d541e487130f0a0fa4204960f103e1af48cc86f90d3e0e043a8413b803610143aa83c90e260fa400c8193081220748ca80c31a2603a460e401b8036063404bc43f0275006e202875500321e145a9871307d2006c18e8097047e064c18891af2dd1006e389878500321a141c2803b00360c8c0c98eb9137e0c64339418d880a064c27484050eaa1c4c00c878516a601fc1e483e9032a46fc0c6419586060f341d6851f078506363408381080a1c4c180418590fe004c9b9417988760586022818c82231b6c45240c3879a056204ccf251b4a06e204ac073037206dc2d1408f8c8648e2046d16b229a11548b2408b82764d84046813b018602542aa838d1586022c0bc803b2ade08542fd9227011e058404c8177004255ec08891ab124216948654179873204ea04cc13b033a1554046838d0cc60612047c13b0aaa489c0b086ba811b04ec04680152981023609d85550076067404681e715860854b66408d827615540ce803503c2485c01d857505020d6463789210132023a01dc13b0aaa173c0ce887b298215d415b803b043a1cf435d81791512023401a808f01320b147a4845d089e3d1c1318f4e81330694124408f850219ac35d8099058a092417384531f0102362e7813b0aaa0674a6085750e7a05e401d82b708c61f2443d85fb03ce2b0c0478177004204ac04641798aee0224a81885e811b08743e488e307460ebc1f8885f011a0394117816a811b0e8c10e808d01fa058e379816a82b70d447df8c8c827704ec00c841d02b61e145a982a882b705e409d81c30376006404d8085083a067447183af02c6056ca704163837606740b1853909e6065a0adc1790276006420e809701360aa43c281c3011e021408989a722fe056c05c819501c9056e0ce817903760db409d81c30032021404d88e307620bc420e852f26a200ec561819702be056a0e1c1bb0032026c04285cf076a0c5418d8539090e03d4a7084db0552540c544815a827705e40dd819d07e204ec00c4179803205e4b7c838b038615440ce943f1f8e077c041811e82f3006404b81c3083a1544177841d0e265bbc0bc825c8387070c0ce81e707160e3400c809700160aa45a983be838706740e1898703ce0e2c3c241c38386079a0cbc1bb0032065c16d413b810a026c044813b1f8d070e1c580190f1600fc3c241bb871a00d20d2c45d089e3dba0cbc09b058d02ee54880bb14420fbc00c833109d21dfc9e68a810b5a07e453096ff027e2a2ca428a8512421aec0b982250996407c34f84930df21bf480b863f057502ee00c8a910efe4f341ea8a810b5a07e42e697250d6255bca5b80ad02f61b445248a8b09d20dcc0648a61146e0c8409f80bb0402150403b81c70fad0636024811e82d301dc797827b1e75056e0a982c70e261e1403f89d91fc104ee1d288e2820b0fbc28e40cf8abe13a201fd5af126a56bc0a986d702761bdc63783fd0baa195ca08876f007e547c0f883df09320ed41a18373020a00fc08a95af0476547c06796ef05ae100c16881ee8277041401f86d70baa56bc34f804f02a60f7c9d682d70d360ac48e7936c822b56bc005403f820a547c09d85e1007e00cc27f403f82761784a8f80cf09ca1aec2b28115080600fc222849f0916105c0c0814320c2089c813403f807e0564240853d028904eead78152824b047c08e81e100d619d208cc50f023904561af8402820b025ca8f8565020a0ff4ad7815304b208cca0884f701b214fc7df84ba820b10140a980d92a3e04542b28259046614fc1a58fbf0969000e0cb8002819f5b1c00c40af88a63ce2033d20900024e3a029c3d7071e46348d2858d29510016029806706fa17342d9812502b6482c8c280d5019e0c4c002406780a6063400c4053879a182c029806701b2479c05783bf066902be06a860680cf00643188105015d014e08c920b0fb6129403381290b6613a4082926500a651dc0b483970b3a248484d4119894a0062057d1e7144d019e2d985cd027501561cb83bc80a751b41d583a30b9a16cc46e920b03e6177c1148878807b044c25786f708f100ae13680550ff625aa000c00100a602bc31d863d005644f489c8749227500ae00080af21761a040298001015a0c1a000c0530d0608b408c80010be2))) (q (ReplayFast.packedGroup 6 0x3e088805302a61dbc0b181090de605bc12581a10d3e013c29a80370a4e149423e8487089204f42238cbd0236047417880c1043e003c0e88205099e1c3c09c92470b561d2c45e883b09460e745c24139a48e2dfa007c11d02360104060869f0b2e0394215800f031224741458138831333cc19b8d44801f16ac13e839d17f60a2c48e83f511aa0f241f388b511fa003c461818919490a2e85b8451219504e66858cdf028604e213ec5ab094620ec45e89790ea1092e3b7803702c6042402981530de61bbc09f81af0222159c34f804f114209d41b793510c920eec15980d104fa12b470a922f0fea092c840908508a241fa13ec4ef099213c410f860d06d909d634f804f023a03ec256830309920bf41dd4111827e014c37786f302a6058c3b7811104ea228470a82f714ad09d634f81af06ea02acaad8449261e06bcad581c3034209d470a82da84eb11240d795ab261e14840d08a89051609d4879827d09ae19ba088c76f006e058c084869f009e04f402986f3027e058c03581a50dde23e40d78a8b08960eec9108111059602acb3a959a822306bc088903303022882088c45108a63cec05581112b3504fe34f8053009e1bcc0b181a502121dbc01b942f23ee190c9a7894905ce070c0cb84fb09da13a42cc86990d720f442ff8a13027e2982029c8430d6e014c548430380d61372029c05302c6042434f876f006e013c3c18303023a0dbc29087b11329014e00e8163034a042434f876f006e0514a3c8a9101120b9c0e8804f2cbe0c0c08e84b106de022c178861f034213a402981730622155c7fe84511fed0c460b9830785d6155c80f430381f61372178c06506de022c054813d2731058e0b182f105e7196c00e42f185e205aa0b1c16305e3190c9a7894905e60bc4181840d12e21ada181c94905e247dc180c17f03c10bc637982f085e751f44a481bc85e30a0416891f685df036c1d342e782c24d1a16fcfb308a23ef216dcb5f0c4e332216bd37f0d2e0472168c17f01650b1e302832c84c70114032846b014d056e167815a83733cd483f826720d503f619493872c31002e005827904c63d52045c43f011503ae16780fc811b0234284845b08a2455a047c19302760b1c0dc808f01d6064c21f816a811f0b4404781931585023e0dc808f032600d428b829102d50b460dc82d1087e47da168c19302760a04163c6f30c76210c21f8686857f5fb405a811c857748bc35f40dd830e0372158cd19073a354a001c2df000500e601c800285570d5400140cf819e000a063c0c700050aa62eb8002850b0a1400142a5a746000a150c3d300050a262ee8002850718c4001427d8972000a058c0b1000503e607c800284f719fc00140ed81da000a008c011000509dea7f800284bb182c001425b8f92000a12cc5870005095e30b800284ab15dc001425190be000a078c0f10005093e74b8002849b0a240014249910e000a11fc6d100050486090800284772a0c00142398f72000a11ac7ef000508cea95800284631f2c001422f8f32000a116ce7d000508a64b68002844f22e40014225a972000a10cce7b000508565388002841f600c001420daed2000a105d4950005081e949800284034c8400141efa8da000a0f6d48500050796a6b800283c3537400141d1a99a000a0e3d1ab0005070e905800283774d8c00141b9a6c2000a0dbc723000506a62e38002834b17bc00141a18a9a000a0cbc55b000506562ac800283271554001418d8aa6000a0c3c5c9000505fe2d8800282eb157c001416f8ef2000a0afc5cb000505662e6800282a71dfc00141458efa000a09dc5fb000504ae2fc8002822b17d400141098be2000a079c5b30005037604e80dd01164dfa06ec003013a21ec10e816a81b7078c0f0809b0069036622e917081a70cec24d40cd8e4e0172061c599265e05d203fc003006e1dbcc0140578b3a106201fc0030b660f848c28003007e03341f082a707f21fcc13e403f8006030ca668215007e0e5c28c807f019a49f402b83b90766232a066c25b00ad01fe00183e10b66461402b8071000609f400180c300ae00fca66821507c207c400b96250256055c094866907f25c8c1ac80cd0aa601fa066c2a707f2202c31681870c561abcbe540c384a2015a059d227000501fe00194cd042a01fc2744099a536000a04bd50f00050256a8a800280af000c1f085b300ae461203fc0950131015e152800300ae036c3ed40578006533410a803f072e000c1f085b3041a034c15383f9299a0854179849106ce0c6c035816e807f000c1f082a703e25254a3783f3298e034c06d876f12d2015cb39889f092212ac01f934106e20c6c12640578006142c1f082a70c0221f4a3780d326be52540f8825b06a6037472a8057058900fe00194cd042a16cc0f885c711fe0d3c2cc401d8d1a0004343401b90864eba001c00305510066031917e801b1dcc1e4827680173d2c13690e88007002c8c580030036002c00c808900fe00340bf83f10ede478c10c83cd097e05140f684b48037000c1e6800b0032022403f84bf001a006c10c8145096a0a840bf401b80160064044807f001a18040d482ff02fd000e0018114801b0034bcb8019001a00fcb688152801b00348c5800a801b002c006876f2fc1003614183cd0016006c0ac82190032022403f89bd0b5e13a400681451d0e) (q (ReplayFast.packedGroup 6 0xb5c0cdc11d023212bc0c5c0530ded03f60c98464817f05d40c98197017e114416b88a108c64dbc22586f70c32183c6a982ed09260e748908cc722f102fe0ba81970326014c05f839d01fa02146b08189a6fe4dbc37d40fd82ea014c0c9811d05ae01ac225850f108502fe0ba8053032603f408e82d7017d03f60ba8053032603641b781cb108503660ba819305ad02fe2878d5280eb03cc095405980ca251c9b7402788de009c03a80d9032a315c13c86bb05d641da013c17501b213a402c818d032a03f403a811d023e05d406c84e900b206340ca8173008e009c01c81d1000a51dc175848903023cb203ac11f01b202fc02c80d900ea05d4274818d032a03f60cd85571e2d01d607e811f01b201d405fc175032a05cc0e8818d007207e410184e900b2153c0c580be80eb05d406c84e900b206540c4818d02ea13a40cd81950d760c1c03a8467202d066e0fc8039041607442a780be831334042ab814303a2350a07ec0d9032a0baa06cc467019e036402c819502ea03f40c480750336081c02b90908337047408f839702a60fc437c8235082a478c9e88083033606e450d419b8d76405c804826d0589062608e811f0312054c35d86f927a217dc1f88f49082a478c1628a1b0106407a0c4c39700ae424a07ec8a30239036602c8195023e047406780d90112054c35d96550dfa591c23985f707e210548f1808303123de407e8f6e83130b143a4910c81fb124c07e83ff1e3105f602b8f3281b3036406781950d763d0448e8f3306ee017206cc11d02ea062202cc17d00b205d40ca817308de047404b8153095e1bdc342839701b105f6067846f023e05f402c846f0336054c105811d0bee02d4072419b88de05d408e83830313228c1cb417d88de06340ba96dd254e179206cc057213101660ca86bb05d6434a009c01300b2066c7bb40598026114c859401380b2004c77f8ec70c7e10b2009d0a7030e004c02c8e4b01b205f413d9217241a45a422e8339073605aa0bece4b10ca06140bf91690b321174276917081b3004c02c84a9094e03644508865030a45a4139845d22e213eca1791011fd245e4890917b205220a443a83b681b3004c02c844701b25a1c0d0942f02d6483481481b120c503660be80d922d105f601d937300920b3c524835108ba0aba009c0591eda3e1431f8435087205fc009887f034202ca02cc17d1eda01647bf845b1eed016602c8529285e17940b540598cd622847aa8d9d1c9650bc4328f4b04e63c8c0bf84fb09da061c2568f8d0b323c4c1db84a70fd201647c5417d88be42ca0b5c4e902d3065c0c9886482c71adc27481730aae3ffa001c065008a000a0abc1a5044d05268509093080e0ac209fcd2f2f462f9a09ac90f072d00ee0c3803b041a0872016c02d1a4504b6307921481f705fca21403b82d600ec17940e781ce444c1568f5081cf113c22e8f4e80c7018c9cd40af89260b8201dc16b05ae02bc01d84e8815f04ec37880b326b203a4080817d01e60b440a9876f03ca02bc2a28bfb170a358c2e280e705f625bc1f240af82761bcc07d90af015e428a07dc25502761bc4032865b258e0254151815a81a3003459b40b980e626c422f863480ab015c02a403d807a047408d80650082000c17980b880074e0400140b9807a047403281a50962046c05c804100464ce402980d101ca03ec27481d903a604d44c58c5e81f7047408d804100ca06bc05481a526a237243b689bd0f050346029803d023a01940d284b1023602e4020802326a20aac096947703b2055c26785670c8e0b52063c16126e500f606880c701ea03ec0d281090ede00dc254803d095a07d41d4804f004604440c988a10dea205c15d41118bce13a201ec0d1018e03d407d810900a61dbc01b85930a5a18bc181860f0222005c21c812d01ca00f408f412d834a042415a972b23090446084876f006e164c0a4862f01f6148425480ff01ea014c01185bb032e174c27492a702220a8c2f2881702d21afa088c16100a611e2068c0fb02121dbc01b80d10b1e164c09684f10b750346a17810900a61dbc01b80d1022611e2068c0f501f6047c023802303ea12b2063c05301f6034406380f50046186c084876f006e044409ec303088e12b4099c4c90acd0446029861b02121dbc01b81931b922284256852d02660dc2068c0170e31031e07d861b01ea04243b78037004604c42564053801e014a047c3fb033e090a007c08f0d3e013c007816302121dbc01b92ab0a5201bc06393471226005c25688ae818f058c084800f00de5a1c1dd808f0a52159c955876f006e031c068841f04ea4adc0118129084a191416c40c782c60424007806f2d0e0eec04785290ace0444379876f018d044649981571221031eb438669077605ec29a84e9018e01cc055829506e6284c0e493fb0f9d031eaff8297146d023e34f804f0de6003c0b181090ede00dc047819703a6075445092ab0536565429184ad023a28da007c163001e13a4063808f03ba1452063c05302c6003c274808f018e065c09f86f3027a077c08883870d7504f645081db053604e6aca8a368223065c0ef8387011e1bcc450958501ae57fc16240d7851642a2063c163001e13a40cb8053011e1bcc0a981a502121dbc01b88a108c6112c1dd96fb0cca0744873811f023a0bf406b82c9064e0a5c99f80c7067d) (ReplayFast.packedGroup 6 0x57c12d83791a55026e042801d001e0942042c175032e0214007920d006a026a042c175006a065c0c9886506e900d601a808b001e037404e808503264dbc01e408b806a037404e80bf03ba0724113801d001e052485d401d871602b4045801d0245026e1798374803b0e2c00e81750252022c00780ad028a04e404d85910b4a00f209cc16b003a05d4007868d02724c040ef81292b0e5fca0b5c0ad003a05d400781d9039e04740b5930127a200f20b5c01d03b204740ba808b0d2e1642094c089006b003c548401d803a03740458035015a048e0a281c50175007600e818707163f1c8c597ef03d2079ca2083ab009604a40cc802309ea05da00ec2810116003c00e8469047609240b5838b0246079c1b28293085d05ae1c58011042a02ea00ec65b001e007201ac3950069059e0bf819701650046008803a81db35ac5ff8b8b1a460fbc4e7404381da010cc11971d10c505762a28a84807f10ac01f415b82ce0b32099c4cd0265051e2b3803a824f0b3c093412d86ee385a093c209031504663b7813a81cf0394aef91f881bf14a42b3403180623cea067c153023100c6018817303e203cc08f811d0c2a061c05984a901bd00c614e829706ae176a015c4e9005602540b985a112ea0d5c0ca8ffc8057047c0139211095e00ac0b98031214900ae08f80272422429473984af006206540158f2080631084140811f019e39cc013869f009e01ac07981d109b600c409b820b230a0e5c02b83ab02da0574c0b40318056366cb8d8f20805700c4842802b2191037e06780df02e6176a06fc0f301aa392406185da8143003c274408d877605b43a0406f83ca05bc36b87ba8067346c2b48c92801f00cc007406787ce2f32007c00f01162a2c037800f01160a1454597ed018200441b9817503ca00e45ff808d1ab62e2c01685a9034e348a019c00f00ce00440468387006501be0ba80dd2db900ce037800f02ea0374142808b0d760284079858b0b0600cc61b8a8912050286090800e811b003c0ba82d080df003cbf6817501ba5f443428281095e1bdc9088187036d019e033800f0d0a02841c6829c80cf019c1e4806f0ee62a042d58147011a46643a8869f011607143ea96db1426178c0ff408d8ee60fa42e083c9118e1f8440f87590eb6344cb0d8409146e1ca4172817b0cee605452b407b891e049a037c00f05522a52033c00f050a29b2007c16b0276003c045806700de00d41b786190c1e198435080531131019e09d869700ce071a037c08b02d60a041688864801f081c045806f001e22840c293830531003e037808b02d600ec0e280df007601ec140836f0c32183c330800f147a17f416f845b089e3ed2007c899001e1bea03dc22f114200ec9bf887f0d2e023403d83c5035501ee01d806700f6240452b408d80760f140d5805300262a047df845d049501be0b5803b01be022c037812d114208bc1e2808d035e4dfc0ad807901ce117422782651e8d06be45090e282b74dfc0d5805302b502360b5803b146d01be045816b04ae04b403781af03c60a94836939f26fe5bec046834703aa01720d7c03b00ca548a037c28103ce01bc43f412d811605ac0d781cb03ce04b49cf41cb8076098a0d7c03b03d20114a06416b8116037c0e58065023e07140d7816a8397037c045887f0396036408f41cb811607140d7816b03ba072a0b4c1530df5037e0b4808b05ae21fc0e280de82d309e4045816906ea019406c4279811600ec0e2803b01be112c43f860f25fa0a041518041051109d61f7892114ba284a139c0e3008e0afc072426d82de4a62125c497078105ae0b5837510fe1a5c1ba818701be2a0410d80530dda0964258424381e6054c13b423587aa5f0a101cf7108be45720edc493221644bc1748fde807300e454541d5858e5c62047c3fb011e088a0e9c0490096070a05dc0bb1529018629480770ace018409c92eb03aa4a4451b413980c24bac03b9443023d0186030852900ee04e42b380bf0595018609c81d3256e010425281d30a52018209cd2190271069603b8566827301dc294975302710656aff8a1a827314a4450813882fb28dc075c37b14d902ee05d8a1280ef076c0cb819500ee065c0ca81db0156069479a80eb044e054c79b868d07d503ae0ca819703b602ac0d281871e6a05f477080eb0d1a080a0bec39702f903ae0cb819503b602ac0d28f3501d6080e79d8451059503ae0d2819503b606840bf812b10fe1bcc06f80ea80ef01dc4fe41a5832a076c0cb84e900ee065c0ca81db015635f40ed84ed09fa089c0d281950ede00dc1258203032a089c0ed8a81032e02ac11a800f0026090c24b8f0e849705fc0f893051266166402495f2840701241014243832e06540ed80ab1e6d08d60ed8a90840713b40bf90470b3101de03b8a3683b7065c0d08195044e014c16b81db03f3047408d80651801076e257819b8dee00f20c5c2f51919062637d86290df103f687891310c26442a077c0a9008203aa06cd36f0316062205fc0d901fa02fc0c98175039605d40cd40bf81fa05d405f868d0002026c07740bf832e05d410e80be8393065c0ba821c817f03f405f819302ea07240e5c1d30a2907260c98175023e0474450806b29860a6c225866506da224c42186bf002503f60ba81dd023a0e2c0e48387095e061c01e807501f907260ba81dd0326)))) (q (q (ReplayFast.packedGroup 6 0xec019868d014e013c008865b03f2505403584af0c7603d425486f9021225043178023000e0ea40238110806700ec02d8033021201fc053801103f214841d484ac80b70dd4001c03b000601dc10e400380b6000c01d405b807608740d080c711420a5a027c03b002206a40ab81468053004401d804f044e159c0d48075016a0394014832b09d209dc07d8259008214a42938035240e073428786f9031218ec35c859704c2540c34880bf098200242df868913a21d5c44b81c123de13ac12082e320cd013e08e80418066013c02d80410022089c0bc806501dd0106008805b044e018c020803302f2013c06e802d04c20a4414782f50226424c7e59069212241f40579098809f00cc031805b02760044020802d0dda013c0f6841104b2037402e82911da6044c1e5405d8066016c31d9400809f016c0474033802213a401980630dfa1bec320869f009e016c09d806526de19840f6829f0d76068c02c403380c61bf437d805b027600cc032936f03da104406b40338066004402d806300f21bea019c13b26a2018c02d86fb010e09b404b936f0a4207b433086db0dfa017429a8011008200b4039808926d208140eb81fd2f8600ca044c91d019a385c4ce810a80bb018c02d813b0a6a0044020802d00e602b41138567048609dc274874d0b360224bd8829114d2035c06683cf00b9022609d801100b6036c0314079895e07e2031c227002213a402d813b008200b40398567035201d429a8b93046a358202dc46f0275010609d846f006a00442948078806b015c01a84e90082015c04590430276059403292a3261e427c0d990068083015c821803b008212bc08980630df61be432d863b282a098414790db211e3e8c83d805b057a22c2031c08b0111010602b808b02360104031808985e60592031c16505420044032808904c2018c37690ad2176423c86b8fd9015e41ea045c0570116023c0f6874c811f049c01d408b80ae022c0528056810b0b0482140578102015c7a2866b08b2117c8a88085011d015e04e8f8900ae08447b8409da176027402b8453215902762298081010a080c047c4e9285e02e2040c1ab00ae0204047916d08ba3e22047c46108b63dea040c1ab00ae09bc7c14057a41a07b40c2404bab863a32016c76f044e0204025814700de0dcc3b780ad0a9200b40a7827f00ae0dec68d8d2f013a19e408c8be723ce023c07b825f012609c208cc0ad020a025c5bb409d815a346c0378d2f062a1bf4b648be7020a18dc5bb85971dd102061b9804b09d21dbc05681cd1ac2057c03a8b931ace5b1c60385730302170c2cf83d507c6106c129404b8ede012c4088373015a0732025c09d06e61dbc05681a900ea20442a48119031a14d40258b771a3602042d481411bc21f5c42584e309ce15e4387891d0e920c541618e83019231f2025c3730ede02b4408854902320634096801504ed0116022804b254e1682093c08511890496037816f049901e6113814680cf04640338095166d019e1198be7001e2aac01d806f00ce01e44e78bfb02fe3024bc1881f04ae15c203cc23317ce003c555803b06e60dec0a78ba280e34a44138865d04c204a454481250ede01c41fc8079021211b490292a927ce00dc1b583032c0901e6094827104c24a4454483f9027e04940a986f3001e025403c82cf23d2040430181bc80f3098494892e71ec613a403c837b067901e62748079024e10fc07180e5008e107c0da413f820e55c209cc26100ae19ba094c27104c21b6c544412584e24a4432e82610df218eca0a813a811f056404740ed805a03b2091c261072e438a090cd1b16ee281c3e98d23232a04fa067c557163d02a63c181cd1279029e04281a4811302a400880a681070c3c28382871ce901a6131846b008a0044054401d80d2026407982a302fe04ec00e80b52d7e0f5c1ec808301c6577c07280170092504c04c817f0d76022478b8ff31fe2400c05f826705d600bc1624089811202640bf80f30276007427481bf07fe1aa40b184af0a9600bc26080cf206640d42298f24819f06c44b282e31e6102fe7fb81211e2d01a604c80f300d20fc4b2d80e3011219a4b21825e813b027409180bf019e2a0205fc76f017e0274b4a92a9027502fe3b78097013a0374119818d0ede089c05f801d020613a2091c09d01ba11bc119410396fe35146ab8bf5020a352a06ec09d01ba040c103412188a63fe2081c3890139037604e801d0ede2a0411980db83f212bc2a540bfab5e02766a9824f0489026e43282808023021406e811d00765fb400882811856059c04a82bf04ae04ec00e800f0f06511c04d809d056e040c73985830b1609a204ec08501ba004401d97ed18560afc08e806b031e008a04dc08500765fb406e811d00220a046158167012a0afc072944724220ae2008c085003a003c180808501ba00ec15f811d0136036c008806b02a10046042803b2fda026c06d809d026e0374092813b0ede030400e858b00221a7c090859b0b0607ec3a54011810a026c06d80dd00760494bf68273013a021406e809b024a162c008813b023a00740078dc903c21e0c35d85830afa12bc3b682b706b2240c61b409d810a10fc01d409b833a003c04d809d0cb6480204ec08500220e1c04d808501ba00441ab803b2fda00742b6858b186e160c481409b810a004400e800f0136) (q (ReplayFast.packedGroup 6 0xdd4030807702d2003c274942f05a6182200cc009030e0a0400c820d086d00660009737038d005e00481870882196c22380a7041a026a008c6d302a60eec37c400b8002292451b82ff14ad0026000800f015611bc000800f0156029422195b9027656740e3800115021bbc10d400792161352001c001205e01240a540018002000c3b78006800700040018007808204ec019811c800700f40c3800100121604a8180f30016000c037801109d206dc18496c902a6042403380070502027c00b81210182046c07484af0dee1a7c00c8d130fc246645688b7680330704b588b78802f00442748019078e005c1bd801b18b1005e8cb80168037004427483730a8e0dec065802d0fa61fb200ccb970616005c0c080d0802f03b46ad4007800600040378153030e00242c095032d92042403382fb007a03cc2cd801109d206dc378800701d211c408f80c10242005cad68b972dda344a00bc11f002213a41b9807d0306188a004c187022a000c2368187022a006c00080030452002c00884e9036e0c2400480170126107c17e811f2496006401480470dee13441bf85970b32020c72485bf0039006e00180f5195d00260c3811500060024237801989520472004c0030612008c0fa8001030e04ac0a981150452002c00884e9036e540c00c80070dee11bc220811f003603942cb8155007200243128611003e097c2ce83970056048c07e82c522763d9408b910e803f061c08a800308de06dc00086f70b2e00a409581530ede004427496c904c200bc23d803106e60d5c00e80c31caa247449883c9232d0076005801109d2000c260864b089a2214420845720da42847fc8f37216e007c81a4009830e0454001846f036e000437b84410036165c014822900de02340fa812b02a60044274829f004a166406186910262182413080310016004427480030b7e1304004864b089a2204442889510821b0c22b872b20da08ac3c7401b83ea081435786ad01a500660c380012a06000c184802302560454114800b00de004427481b72d921bbc01382ab2856492c04f8a890032039402d40198dde07d40a9818700225f2c1ee85991ea604c49d283411b9204d2005c0010006061c0db830902c2511c21e863f03d6190c37b800b022a11d4013811d023e0aac07a84ab00460394be585032959002e001843f000205840018187036e10f431f86430dee002c25797288017000c000806f02c2061c0db843d2d920644084806701e618fc321889b002213a4544922f18b231346248105168d00060c3803d003a0004020811d095e4912000c00118ae00840c3803d003a00041fe92330c7e006408e810112fe006c7a481b908ee002a000c02100320474080811f007a007402787430006061c0db83092d9200440008051254e49f40d6813101ce0ff40fa812f0c8a00ec35d869d046d014600180210cfa000400c811f023a00f400e804f030e06dc00883fd00ca0454177858502e60cac257831504421582010c019007a0074027874300420a5c028971f0006061c0db804f023e047414b81010e860044274817300b20dfc35b82c9016e0d4c14e4051823a040408f8003030e06dc18496c900224a9c93e81ad0262039c1ae83610c8a0d340fa803b004e085a010c03d003a006408e810112fe57fc62b401980ba00f400e80190006027c08080c480330084001809f007a00740a28011000e1ba43b1875f003204d41b640218006027c01e801d028a013c00883092d9249f40d683fd063600840288007148e1ba43af801906d20e5c98b930700bd0146001809f007a0074b64801107fa061c31c8113061249f40a2804f09d206dc0348471095e0d8c1ad84790d6e104c871823c807b10fc001401d802213a40018187036e5b2401e804100ea047408f80f5003a0734031806b00a20cac072841f010901460018187008201d408f811d052e040404c8585041e096409d801109d25c7c07c8027010a0b2405b805080d700f409d806588da000a031c03d008204ec08e81012d92047c00e8c5700060984544846d015100f601e878280bb11c4001405b8436040a02cc003030e06dc0088173004e0bba01ec04f0006061c0db803d23161aea027c0030612061c07981d104b6055435b8026807b000c0c381b70022462c0b980cf062d00ee05b93528067000c236850e805b31240a18141185e0aac5a3402982da1bda003c11d000611bc0e340038076001c0018041010e1dbc08480370052087c0fa8059005a0b5c06c803c805b000c020876f006e001c014821f03ea004401d813300a604240278599090a04f408d80590122068401680e5007a1bdc14782910ce637244dd402d800601043b78037000e00a410f81f5002200ec09980530212013c2cc848500b24d4404381550d7600f426786730ded00a600180410ede00dc01d8109009e07dc07a848700b212c2001c03b0022000c0f880f300fe047c08e80b501aa01ac09e80228007000c08e84af007600a404c8053033500a608e80ff000612bc08f803b002205fc084856701be007401a850f0a4e1d940e64003823a047c03f803b01fe00a43178109003a000a014c2d7023a01ac01d81a1023e004430d832b0221000e00882d7023a01ac01d82f3095e48140d0865b2552001c000811f000600d401683a1051a00a417e8429063e4be4267400780fe) (ReplayFast.packedGroup 5 0x1bdc000800f09d201dc029818d25220e7c54540178002004407981f1000a000c083810f0db600240b4800f09d2001c31092712d164b2400b8001205e16240268a7a802303cc0028003021a041c36d800902d2003c21583968007001436d8007030e003c9ac8011000604aa008c00108de02aa001c001000a001c8f3800f00ee1b6c2f481870962121c004816909d2004496480e301c2000c078801780aa006c30440118002001400391e70db64d640048169002207bc16e83a305f10046000800f09d201dc29a8a49004228841a28013031a2a2c0c080108027014c00940098002001c00286db00124d64236865b0d1618ec1fc82f905ba038c0ad40098002001c0028009021a041c007801704320f14524801f072e00947a2846d25520272012c00102121bcc21580e31b45007e000800f000e005c0388a3680370634953401780024a82008c00114262694542400982a6001436d86f9000e00446bd4007802e006c0008007001e001409d889b00a6110c21f95b90011006e000800f09d2001c00286db002e05a409d801b054e226c0298443087e0024b128511014656240a683972511006e04a8001001e13a40c380050db6005c0b48a3d041a3e740ae843f15160fb429d8c49060a324a00bc001000a086400b82250175005e0008005030e003c09d86f300360254071957d054e005c000800f041a193c0de401b801e13a40108095001e001c0c3813b0de613a43b7820d0bd64b9c10d4017a3120e5a004c0050db6061c00786f7050213a410680451bf1001e8f38005800e08b40008017078a000400b876f000e001409d80090175005e0038005003e006c00b401f800e00943f5801e804b02840108007003600140008a6d14262a544f189cf2f065d7c1098a85103e05fc1188a8b1502170403d4021800205f200fc00100ee14d400380a1000a28dc00f800114da284cbe28a84803f0004075401b8002003c037816f2d0a02ac04080350a56029a004c06f042a1cf40534007800e002436b8225002f000405d400b800204e411e4009803601dc00380170012007c12f800b00021b5c378846d25520f1401a401f801e17a200dc007001204ec3788a89001757fc00e40078002003c00481870016006c21f80b3036e071c07997372d4a05c4003401d800228da00dc001146e002400d8a892bfd006e236800a80330004510400b8002006400581870276014c16782551405006600080191512005c00784e90016002495880a70d164b94357801325521484293826d0036007401b80570212274c6e484ad026a01c462d859d2126076c540401d80020f1200dc153134d006600580090032))) (q (ReplayFast.packedGroup 4 0xf6c3948008801700040038003047e55bc00283c5151606ec12e853501422a14bf18a60800f061c00083e92ade2a2c2e08003047e00141e283fb1156088c0cf817b2b7a07cc007817f041a06dc095853500fe27f400394f50e520024509828300860d140094009800216bc6db8a61061a29cc4f54007830e00040bf88c71192230c3ea91990fa21e7428d84bd0ade1664a5a80bd0e1e008c0038a132b96091c2b1813714c21914524400783a61b7a002c00f0249000e00286db0006103c0028003054e08e400784e9000e01dc083810d0016004400a86f32312002200ac005000e1b6c2a54011800a03cc01f400b8002001408681070006274c11c800f09d2001c36d86fb11360424357803f00ee0014007806d07ba00261cb800a8007000400784e9000e14d400286db001205a400180e9021e005c1b9801100e602ac0c68a8b00962ac2008c001000a001c36d800902d2003c00b83970006043c00884e9003a005454595ff0002038c00784e906ae29245408a21142606040648f92802b06341ba806100fe0054a178390802f002400b92910039005e0008007001e13a400286db001205a40018011002e043403b8511068e165c37b4017801e01dc005401180020014001810d020e043c36d800902d2003c0038011002e12740e18511012e) (q (ReplayFast.packedGroup 3 0x17141e495a10986003413a881f0e5205ec1c2831504d6378c50940058002000c11f8005078a2a2c003800b0012004c0504011830e0004003800f000608fc005817f041a0684095820115161dbc004801113fa004e00083e9142628842a18db914c246541868563149100460008a6c80170004001823f14da061c000800f0006001c0798201001204ac3b783c913fa28840058a850b4e0cdc53083850af60c5452b88fd296a1c3c74189de8017000477080b114c100260008a94800f0004ab78005152a0004001823f14da061c0008003047e55bc00283c507f6088c0bd8a8b000e002c00083e90006003c4fe8a851426) (ReplayFast.packedGroup 1 0xc0008a9080070004001823f14da000400789fd0002000c11f8007000a547c00483c50022002c00c800d09ae2a14509857b1bc2176452b400d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39229 : (runProg 6 (evenMask 217) (s39229,get4 s39229 0) p39229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h62 h80 h82 h88 h91 h99 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s39229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R (R Z7198 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z696,(R Z4752 u8 8),Z696,Z696⟩,⟨(R u93 Z1594 93),Z5302,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3793,(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z166 u8 8)⟩,⟨Z1005,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z1005,Z1005⟩,⟨(R u45 Z1880 45),(R Z5464 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2667,(R Z6392 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z336 103),Z4065,(R Z7552 u82 82),(R u103 Z336 103)⟩,⟨(R u24 Z1203 24),(R Z5017 u56 56),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2179,(R (R (R Z5647 u56 56) u60 60) u124 124),Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z6658,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,Z4382,Z519,Z519⟩,⟨(R Z1439 u60 60),(R Z5164 u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2315 109),(R Z5974 u82 82),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z6866,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R Z7270 u104 104),(R u65 Z28 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,(R Z5331 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z6262 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z3830,(R (R (R Z7445 u16 16) u80 80) u104 104),Z187⟩,⟨(R u29 Z1044 29),Z4915,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,(R Z5505 u56 56),Z1948,Z1948⟩,⟨(R u62 Z2742 62),Z6438,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z406,Z4162,Z7618,Z406⟩,⟨Z1307,(R (R Z5055 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u99 Z2217 99),(R Z5739 u56 56),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6758,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4467,Z551,Z551⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5204 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6016,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3337,(R (R Z6944 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R (R Z7305 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z907,(R Z4803 u8 8),Z907,Z907⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5385 u102 102),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2553 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3879,(R (R Z7470 u16 16) u80 80),Z247⟩,⟨(R u24 Z1111 24),Z4955,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2095 45),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2805,Z6544,Z2805,Z2805⟩⟩,⟨⟨Z472,Z4231,Z7718,Z472⟩,⟨(R Z1354 u82 82),Z5081,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2251,(R Z5797 u102 102),Z2251,Z2251⟩,⟨(R Z3046 u124 124),(R (R Z6790 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z581,(R Z4603 u102 102),Z581,Z581⟩,⟨Z1500,Z5228,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6070 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3412,Z7021,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7380,(R u65 Z116 65)⟩,⟨Z989,(R (R (R Z4835 u8 8) u60 60) u124 124),Z989,Z989⟩,⟨Z1838,Z5426,Z1838,Z1838⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z6348 u16 16) u80 80),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4007 u8 8),(R (R Z7488 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R u24 Z1154 24),Z4981,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2157,Z5603,Z2157,Z2157⟩,⟨(R u103 Z2829 103),(R Z6614 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z499,Z4318,(R Z7798 u104 104),Z499⟩,⟨(R u91 Z1403 91),Z5114,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R Z2289 u124 124),(R (R (R Z5847 u56 56) u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3244,Z6833,Z3244,Z3244⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4710 u56 56) u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z5262,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2452,(R Z6114 u82 82),Z2452,Z2452⟩,⟨Z3462,Z7127,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z7217,(R u1 Z9 1)⟩,⟨(R Z719 u80 80),(R Z4757 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z5311 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2500 49),Z6190,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z174,Z3800,(R (R Z7419 u16 16) u80 80),Z174⟩,⟨Z1009,(R (R Z4890 u8 8) u56 56),Z1009,Z1009⟩,⟨Z1925,Z5472,Z1925,Z1925⟩,⟨(R Z2676 u124 124),Z6410,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z343,Z4095,(R Z7565 u82 82),Z343⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5023 u102 102),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2184,(R (R Z5714 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u113 Z2927 113),Z6680,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4409 u60 60) u124 124),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1444 91),(R Z5179 u56 56),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2319 109),Z5986,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3315 u124 124),Z6873,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7278,Z35⟩,⟨Z830,(R Z4786 u8 8),Z830,Z830⟩,⟨Z1733,Z5342,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6286,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3852,(R (R Z7450 u16 16) u80 80),Z191⟩,⟨(R u93 Z1076 93),Z4923,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5518 u60 60) u124 124),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u62 Z2754 62),(R Z6502 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4177 u60 60) u124 124),(R Z7689 u104 104),(R u65 Z434 65)⟩,⟨Z1315,Z5062,Z1315,Z1315⟩,⟨(R u99 Z2224 99),(R (R Z5744 u60 60) u124 124),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2999,(R Z6771 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z557 91),Z4534,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1487 93),Z5209,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6030,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,(R Z6952 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7315 u82 82),(R u65 Z68 65)⟩,⟨(R Z957 u27 27),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5400 u60 60) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2575,(R (R Z6328 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z267,Z3883,(R (R Z7475 u16 16) u80 80),Z267⟩,⟨Z1141,(R Z4962 u56 56),Z1141,Z1141⟩,⟨(R u109 Z2116 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6554,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z478,(R Z4239 u56 56),(R Z7743 u104 104),Z478⟩,⟨(R Z1358 u82 82),Z5087,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2260,(R (R Z5803 u56 56) u102 102),Z2260,Z2260⟩,⟨(R u62 Z3169 62),(R Z6799 u82 82),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4658 u56 56),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5232 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6078,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3424,(R (R Z7069 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R (R (R Z7400 u16 16) u80 80) u82 82),(R u65 Z126 65)⟩,⟨Z993,(R Z4853 u8 8),Z993,Z993⟩,⟨(R u99 Z1847 99),Z5432,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6360 u82 82),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z300,(R Z4031 u8 8),(R Z7496 u82 82),Z300⟩,⟨Z1167,(R Z4987 u56 56),Z1167,Z1167⟩,⟨Z2161,(R Z5608 u102 102),Z2161,Z2161⟩,⟨(R u103 Z2833 103),(R Z6622 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z503,Z4330,(R Z7803 u104 104),Z503⟩,⟨(R u91 Z1408 91),(R (R Z5124 u60 60) u124 124),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R Z2293 u124 124),(R Z5859 u56 56),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3260,Z6841,Z3260,Z3260⟩⟩,⟨⟨(R Z617 u80 80),(R Z4733 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1557 29),Z5267,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2459 u16 16),(R Z6138 u104 104),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3488,Z7158,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7245,(R u1 Z18 1)⟩,⟨Z741,(R (R Z4764 u8 8) u56 56),Z741,Z741⟩,⟨(R Z1654 u88 88),Z5317,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2507 113),Z6206,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z179,Z3816,(R (R Z7434 u16 16) u80 80),Z179⟩,⟨Z1035,(R (R (R (R Z4898 u8 8) u56 56) u60 60) u124 124),Z1035,Z1035⟩,⟨Z1935,(R Z5490 u56 56),Z1935,Z1935⟩,⟨Z2681,Z6422,Z2681,Z2681⟩⟩,⟨⟨Z347,(R (R Z4111 u60 60) u124 124),Z7587,Z347⟩,⟨(R u29 Z1261 29),(R (R Z5039 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2188,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2188,Z2188⟩,⟨(R u62 Z2952 62),Z6721,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z542,(R Z4435 u102 102),Z542,Z542⟩,⟨Z1451,Z5186,Z1451,Z1451⟩,⟨(R u109 Z2323 109),(R Z5998 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R (R Z6902 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R (R Z7296 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4792 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,(R Z5364 u102 102),Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z1091,Z4941,Z1091,Z1091⟩,⟨(R (R u103 Z2027 103) u104 104),Z5537,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6516,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4187,Z7694,(R u65 Z447 65)⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨(R u99 Z2235 99),(R (R Z5757 u56 56) u102 102),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z6780 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z567,Z4551,Z567,Z567⟩,⟨(R u93 Z1491 93),Z5216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z6046 u82 82),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,(R Z6993 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,Z7343,(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R (R Z4817 u8 8) u102 102),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1830,(R Z5408 u56 56),Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,(R Z3974 u8 8),(R (R Z7479 u16 16) u80 80),Z276⟩,⟨(R Z1145 u88 88),Z4969,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2133 u97 97),(R (R Z5574 u60 60) u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2818,Z6562,Z2818,Z2818⟩⟩,⟨⟨Z488,Z4254,(R Z7747 u104 104),Z488⟩,⟨(R u91 Z1390 91),Z5092,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2272,(R Z5810 u102 102),Z2272,Z2272⟩,⟨(R u62 (R Z3182 u61 61) 62),(R Z6810 u104 104),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z599,Z4671,Z599,Z599⟩,⟨(R u29 Z1508 29),(R Z5238 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R (R Z7077 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3763,(R (R (R Z7405 u16 16) u80 80) u82 82),(R u99 (R u65 Z130 65) 99)⟩,⟨Z997,(R (R Z4859 u8 8) u102 102),Z997,Z997⟩,⟨(R u99 Z1854 99),(R (R Z5440 u60 60) u124 124),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2651 u56 56),(R Z6376 u82 82),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z328,(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7512 u82 82),Z328⟩,⟨Z1193,(R Z5003 u102 102),Z1193,Z1193⟩,⟨Z2166,(R (R Z5621 u56 56) u102 102),Z2166,Z2166⟩,⟨Z2871,Z6632,Z2871,Z2871⟩⟩,⟨⟨Z507,Z4350,Z7818,Z507⟩,⟨(R u91 Z1412 91),Z5142,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2299 45),(R (R (R Z5870 u56 56) u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3267 62),Z6847,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4738 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5278 u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2473,Z6146,Z2473,Z2473⟩,⟨Z3495,(R (R (R Z7188 u16 16) u80 80) u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7265 u104 104),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R Z4769 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5324 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z183,Z3821,(R (R Z7439 u16 16) u80 80),Z183⟩,⟨(R Z1039 u82 82),Z4908,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1943,(R Z5499 u56 56),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6430,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4134,(R Z7607 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1287 93),Z5046,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u35 35),(R Z5734 u56 56),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z2970 u60 60),(R Z6750 u82 82),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4457 u60 60) u124 124),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1471 29),Z5193,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6006,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R (R Z6936 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,(R (R Z7301 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z894,(R Z4798 u8 8),Z894,Z894⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z5373 u102 102),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2532 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z227 65)⟩,⟨(R u24 Z1099 24),(R (R Z4949 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5547 u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6530,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z460,Z4211,(R Z7707 u104 104),Z460⟩,⟨Z1345,Z5072,Z1345,Z1345⟩,⟨Z2244,Z5778,Z2244,Z2244⟩,⟨Z3042,(R (R Z6786 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z574,(R (R Z4579 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1495 93),Z5221,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6058,Z2382,Z2382⟩,⟨Z3384,(R Z7010 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R Z7370 u104 104),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R Z4825 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1834,(R (R Z5416 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,(R Z3986 u8 8),(R (R Z7484 u16 16) u80 80),Z287⟩,⟨(R u24 Z1149 24),(R Z4975 u56 56),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2150,Z5580,Z2150,Z2150⟩,⟨Z2822,(R Z6606 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z495,(R (R Z4302 u60 60) u124 124),Z7753,Z495⟩,⟨(R u91 Z1395 91),(R (R Z5099 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2279,(R Z5839 u56 56),Z2279,Z2279⟩,⟨(R Z3234 u61 61),Z6817,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z606,(R (R Z4683 u60 60) u124 124),Z606,Z606⟩,⟨(R u93 Z1528 93),Z5246,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),Z6098,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3455,(R (R Z7081 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3769,(R (R (R Z7409 u16 16) u80 80) u82 82),(R Z162 u8 8)⟩,⟨(R u24 Z1001 24),(R Z4867 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1864,Z5459,Z1864,Z1864⟩,⟨Z2660,(R Z6384 u82 82),Z2660,Z2660⟩⟩,⟨⟨Z332,(R Z4047 u8 8),(R Z7546 u82 82),Z332⟩,⟨(R Z1198 u88 88),(R (R Z5009 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,(R Z5639 u56 56),Z2175,Z2175⟩,⟨(R (R Z2890 u88 88) u104 104),Z6644,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z511,(R (R Z4358 u60 60) u124 124),Z7833,Z511⟩,⟨Z1427,Z5147,Z1427,Z1427⟩,⟨(R u45 Z2306 45),Z5962,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3298,(R Z6860 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z671,(R Z4744 u8 8),Z671,Z671⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5294 u56 56),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6156,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3501,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R (R Z7199 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z714,(R Z4753 u8 8),Z714,Z714⟩,⟨(R u93 Z1595 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2495 49),(R Z6178 u82 82),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3794,(R (R Z7416 u16 16) u80 80),(R Z167 u8 8)⟩,⟨(R u24 Z1006 24),(R (R Z4875 u8 8) u102 102),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1894 u39 39),Z5466,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2670,(R Z6394 u82 82),Z2670,Z2670⟩⟩,⟨⟨Z340,Z4070,(R Z7554 u82 82),Z340⟩,⟨(R u24 Z1206 24),(R (R Z5018 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2180,(R Z5649 u56 56),Z2180,Z2180⟩,⟨(R u49 Z2901 49),Z6660,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z525,(R Z4386 u102 102),Z525,Z525⟩,⟨(R u91 Z1440 91),(R Z5174 u56 56),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2316 109),(R Z5976 u82 82),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z6868,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7271 u104 104),(R u65 Z29 65)⟩,⟨(R Z773 u80 80),(R Z4783 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1723,Z5335,Z1723,Z1723⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6278,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z188,Z3842,(R (R Z7446 u16 16) u80 80),Z188⟩,⟨(R u29 Z1050 29),Z4916,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1949,(R (R Z5507 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u62 Z2743 62),Z6442,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4163,Z7620,(R u1 Z408 1)⟩,⟨Z1309,Z5058,Z1309,Z1309⟩,⟨Z2219,(R (R Z5740 u60 60) u124 124),Z2219,Z2219⟩,⟨(R (R Z2995 u124 124) u126 126),Z6759,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4519 u102 102),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1484 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6020,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R (R Z6945 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R (R Z7306 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4804 u8 8) u102 102),Z908,Z908⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2554 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z255,Z3880,(R (R Z7471 u16 16) u80 80),Z255⟩,⟨Z1114,Z4956,Z1114,Z1114⟩,⟨Z2107,(R Z5558 u102 102),Z2107,Z2107⟩,⟨(R (R Z2808 u39 39) u56 56),Z6546,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z475,Z4234,Z7731,Z475⟩,⟨(R Z1355 u82 82),Z5082,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2253,(R (R Z5798 u56 56) u102 102),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z585,(R (R (R Z4610 u60 60) u102 102) u124 124),Z585,Z585⟩,⟨(R u29 Z1501 29),Z5229,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R Z6072 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3413,(R (R Z7038 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7383,(R u65 Z117 65)⟩,⟨(R u24 Z990 24),(R Z4837 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1840 u35 35),(R Z5427 u56 56),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2614 113),(R Z6350 u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4015 u8 8) u102 102),(R Z7490 u82 82),(R Z297 u102 102)⟩,⟨(R u24 Z1155 24),(R Z4982 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2158,(R Z5604 u56 56),Z2158,Z2158⟩,⟨(R u103 Z2830 103),(R Z6616 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z500,Z4319,(R Z7799 u104 104),Z500⟩,⟨(R u91 Z1404 91),Z5116,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2290,(R (R Z5851 u60 60) u124 124),Z2290,Z2290⟩,⟨Z3246,Z6834,Z3246,Z3246⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4711 u56 56) u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨Z2456,Z6118,Z2456,Z2456⟩,⟨Z3463,(R Z7129 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R Z7219 u104 104),(R u1 Z12 1)⟩,⟨(R Z720 u80 80),(R Z4758 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1639,Z5313,Z1639,Z1639⟩,⟨(R u49 Z2502 49),Z6192,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z175,Z3810,(R (R Z7420 u16 16) u80 80),Z175⟩,⟨Z1023,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1023,Z1023⟩,⟨Z1928,(R (R Z5477 u56 56) u102 102),Z1928,Z1928⟩,⟨(R Z2678 u124 124),Z6412,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4106 u56 56),Z7578,(R u103 Z344 103)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R (R Z5026 u60 60) u102 102) u124 124),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2185,(R Z5718 u102 102),Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z537 u27 27),(R (R Z4410 u60 60) u124 124),(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u91 Z1445 91),(R (R Z5180 u60 60) u124 124),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2320 109),Z5988,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6874,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7282,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4788 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5345,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R (R Z6293 u16 16) u80 80) u82 82),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3854,(R (R Z7451 u16 16) u80 80),Z192⟩,⟨(R u93 Z1077 93),(R (R Z4934 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),Z5520,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2757 u56 56),(R Z6504 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4178 u60 60) u124 124),Z7691,(R u65 Z440 65)⟩,⟨Z1316,Z5063,Z1316,Z1316⟩,⟨Z2225,(R (R (R Z5747 u56 56) u60 60) u124 124),Z2225,Z2225⟩,⟨Z3011,Z6772,Z3011,Z3011⟩⟩,⟨⟨(R u91 Z558 91),Z4535,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1488 93),Z5211,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6034,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3353,Z6982,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7316 u82 82),(R u65 Z70 65)⟩,⟨(R Z958 u27 27),(R Z4812 u8 8),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5403,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2576 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3885,(R (R Z7476 u16 16) u80 80),(R Z268 u8 8)⟩,⟨(R (R Z1142 u82 82) u88 88),(R (R Z4963 u60 60) u124 124),(R (R Z1142 u82 82) u88 88),(R (R Z1142 u82 82) u88 88)⟩,⟨(R u109 Z2121 109),Z5571,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z6556,Z2815,Z2815⟩⟩,⟨⟨Z480,(R (R Z4242 u60 60) u124 124),(R Z7744 u104 104),Z480⟩,⟨(R Z1359 u82 82),Z5088,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R Z2267 u60 60),(R (R (R Z5804 u60 60) u102 102) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R Z6801 u82 82),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4662 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),Z5234,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6080,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,(R (R Z7071 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3760,(R (R (R Z7401 u16 16) u80 80) u82 82),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z994 24),(R (R Z4855 u8 8) u56 56),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u99 Z1848 99),Z5433,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2628,(R Z6362 u82 82),Z2628,Z2628⟩⟩,⟨⟨Z314,(R (R Z4034 u8 8) u56 56),(R Z7497 u82 82),Z314⟩,⟨Z1186,(R (R Z4988 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2162,(R (R Z5614 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2835,(R Z6624 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z504,(R Z4334 u102 102),(R Z7805 u104 104),Z504⟩,⟨(R u91 Z1409 91),Z5126,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R Z2294 u124 124),(R (R Z5861 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3261,Z6842,Z3261,Z3261⟩⟩,⟨⟨Z618,(R Z4735 u8 8),Z618,Z618⟩,⟨(R u29 Z1567 29),Z5270,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2460 u16 16),(R Z6140 u104 104),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3489,(R (R Z7173 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7249 u104 104),(R u65 Z19 65)⟩,⟨Z742,(R (R (R Z4765 u8 8) u60 60) u124 124),Z742,Z742⟩,⟨(R Z1655 u80 80),(R Z5318 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z6218,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z180,Z3817,(R (R (R Z7436 u16 16) u80 80) u104 104),Z180⟩,⟨(R (R Z1036 u82 82) u88 88),(R (R Z4900 u8 8) u56 56),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1936,(R (R Z5491 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6424,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z4118,(R Z7589 u104 104),Z380⟩,⟨(R Z1278 u27 27),Z5041,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2189,(R Z5724 u102 102),Z2189,Z2189⟩,⟨(R u62 Z2953 62),Z6743,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z543,Z4442,Z543,Z543⟩,⟨Z1453,(R (R (R Z5187 u56 56) u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2324 109),(R Z6000 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R (R Z6917 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R (R Z7297 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4793 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z5366,Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z207 1)⟩,⟨Z1095,Z4946,Z1095,Z1095⟩,⟨Z2041,(R (R Z5539 u60 60) u124 124),Z2041,Z2041⟩,⟨(R Z2782 u126 126),Z6518,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4190,Z7696,(R u65 Z452 65)⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨Z2238,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2238,Z2238⟩,⟨Z3037,(R (R Z6782 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z568,(R Z4554 u102 102),Z568,Z568⟩,⟨(R u93 Z1492 93),Z5217,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R Z6048 u82 82),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,Z6994,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R Z7345 u104 104),(R u1 Z90 1)⟩,⟨Z968,(R Z4819 u8 8),Z968,Z968⟩,⟨Z1831,(R (R Z5409 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,(R Z3979 u8 8),(R (R Z7480 u16 16) u80 80),Z281⟩,⟨(R Z1146 u82 82),(R Z4970 u102 102),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z2136,Z5576,Z2136,Z2136⟩,⟨(R u103 Z2819 103),Z6566,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z489,Z4258,Z7748,Z489⟩,⟨(R u91 Z1391 91),(R Z5093 u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2273,(R (R (R (R Z5811 u56 56) u60 60) u102 102) u124 124),Z2273,Z2273⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6811,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z600,(R Z4679 u56 56),Z600,Z600⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5242,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),Z6088,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R (R Z7078 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R (R (R Z7406 u16 16) u80 80) u82 82),Z141⟩,⟨Z998,(R Z4861 u8 8),Z998,Z998⟩,⟨Z1858,Z5442,Z1858,Z1858⟩,⟨(R Z2652 u60 60),(R Z6378 u82 82),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z329,(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7516 u82 82),Z329⟩,⟨(R Z1195 u88 88),Z5005,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2170,Z2170⟩,⟨Z2877,Z6636,Z2877,Z2877⟩⟩,⟨⟨Z508,Z4351,Z7820,Z508⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z5954,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3268 62),(R Z6856 u104 104),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4740 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5281 u56 56) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u104 104),Z6148,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3496,(R (R Z7189 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7266 u104 104),(R u65 Z24 65)⟩,⟨(R Z749 u16 16),(R Z4770 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5326,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6238 u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z184,Z3823,(R (R Z7441 u16 16) u80 80),Z184⟩,⟨(R Z1040 u88 88),Z4910,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1945,(R (R Z5500 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6432,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4137,(R Z7608 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5047 u56 56),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2211 u35 35),(R (R Z5735 u60 60) u124 124),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2982,Z6753,Z2982,Z2982⟩⟩,⟨⟨Z547,(R (R Z4458 u60 60) u124 124),Z547,Z547⟩,⟨(R u29 Z1473 29),Z5194,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6008,Z2329,Z2329⟩,⟨Z3331,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R (R Z7302 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z904,(R Z4799 u8 8),Z904,Z904⟩,⟨(R Z1762 u97 97),Z5377,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2549 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R (R (R Z7467 u16 16) u80 80) u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1106 24),Z4951,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5548 u60 60) u124 124),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6538 u104 104),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z465,(R Z4219 u102 102),(R Z7709 u104 104),Z465⟩,⟨Z1346,Z5075,Z1346,Z1346⟩,⟨Z2246,(R (R Z5780 u60 60) u124 124),Z2246,Z2246⟩,⟨(R u91 Z3043 91),(R (R Z6787 u16 16) u80 80),(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨Z575,(R Z4594 u102 102),Z575,Z575⟩,⟨(R u93 Z1496 93),Z5224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6060,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3385,(R Z7011 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R Z7372 u104 104),(R u1 Z102 1)⟩,⟨(R u91 Z979 91),(R Z4827 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1835,Z5418,Z1835,Z1835⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z6344 u16 16) u80 80),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z290,(R Z3990 u8 8),(R (R Z7485 u16 16) u80 80),Z290⟩,⟨(R u24 Z1151 24),(R (R Z4976 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2151,(R (R (R Z5581 u56 56) u60 60) u124 124),Z2151,Z2151⟩,⟨(R u103 Z2823 103),(R Z6608 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z496,(R (R Z4303 u60 60) u124 124),Z7756,Z496⟩,⟨(R u91 Z1396 91),Z5101,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2281,(R (R Z5840 u60 60) u124 124),Z2281,Z2281⟩,⟨(R Z3235 u61 61),Z6829,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z607,Z4691,Z607,Z607⟩,⟨(R u93 Z1529 93),Z5258,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6106,Z2435,Z2435⟩,⟨Z3456,(R Z7099 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3771,(R (R (R Z7410 u16 16) u80 80) u82 82),(R Z163 u8 8)⟩,⟨(R u24 Z1002 24),(R (R Z4869 u8 8) u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1870 u104 104),(R Z5460 u56 56),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2661,(R Z6386 u82 82),Z2661,Z2661⟩⟩,⟨⟨(R u103 Z333 103),Z4050,(R Z7547 u82 82),(R u103 Z333 103)⟩,⟨(R Z1199 u88 88),Z5011,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2176,(R (R Z5640 u60 60) u124 124),Z2176,Z2176⟩,⟨(R (R Z2891 u88 88) u104 104),Z6649,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R (R Z4359 u60 60) u124 124),Z7834,Z512⟩,⟨Z1430,(R (R Z5154 u60 60) u124 124),Z1430,Z1430⟩,⟨(R (R u45 Z2312 45) u61 61),Z5966,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3299,(R Z6862 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4747 u8 8) u56 56),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5295 u60 60) u124 124),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6162,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3505,(R (R Z7195 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R (R Z7200 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z715,(R Z4754 u8 8),Z715,Z715⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R Z6180 u82 82),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z172,Z3795,(R (R Z7417 u16 16) u80 80),Z172⟩,⟨(R u24 Z1007 24),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5469 u56 56),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2673,(R Z6396 u82 82),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z341 103),(R Z4087 u102 102),(R Z7556 u82 82),(R u103 Z341 103)⟩,⟨(R u24 Z1212 24),Z5020,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2182,(R (R Z5651 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u49 Z2902 49),Z6674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z530,Z4403,Z530,Z530⟩,⟨(R u91 Z1441 91),(R (R Z5175 u60 60) u124 124),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2317 109),Z5978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z6869,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7272,(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R Z4784 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1729,(R (R Z5337 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2522,Z6282,Z2522,Z2522⟩⟩,⟨⟨Z189,Z3847,(R (R Z7447 u16 16) u80 80),Z189⟩,⟨(R u29 Z1051 29),(R (R Z4918 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1950,Z5514,Z1950,Z1950⟩,⟨(R u62 Z2751 62),Z6494,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u1 Z415 1),Z4167,Z7622,(R u1 Z415 1)⟩,⟨Z1310,Z5059,Z1310,Z1310⟩,⟨(R u99 Z2220 99),Z5742,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z2997 u126 126),(R (R Z6764 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u91 Z555 91),Z4527,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1485 93),Z5207,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6022,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3340,(R Z6948 u82 82),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R Z7307 u82 82),(R u65 Z65 65)⟩,⟨Z936,(R Z4807 u8 8),Z936,Z936⟩,⟨(R u99 Z1800 99),(R Z5389 u102 102),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2556 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,Z3881,(R (R Z7472 u16 16) u80 80),Z256⟩,⟨Z1120,(R Z4957 u102 102),Z1120,Z1120⟩,⟨(R u109 Z2110 109),Z5566,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6550,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z476,Z4235,(R Z7741 u104 104),Z476⟩,⟨Z1356,Z5083,Z1356,Z1356⟩,⟨Z2255,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2255,Z2255⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6792 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1502 29),Z5230,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z6074,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3417,(R Z7054 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3756,Z7387,(R u99 (R u65 Z118 65) 99)⟩,⟨Z991,(R (R Z4850 u8 8) u102 102),Z991,Z991⟩,⟨Z1844,(R (R Z5428 u60 60) u124 124),Z1844,Z1844⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6352 u82 82),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4023 u8 8),(R Z7494 u82 82),(R Z298 u102 102)⟩,⟨(R u24 Z1158 24),Z4984,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2159,(R (R Z5605 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2831,(R Z6618 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z501,Z4326,(R Z7800 u104 104),Z501⟩,⟨(R u91 Z1406 91),(R Z5118 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R Z2291 u124 124),(R (R Z5854 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3258,Z6836,Z3258,Z3258⟩⟩,⟨⟨Z615,(R (R Z4726 u60 60) u124 124),Z615,Z615⟩,⟨(R u29 Z1555 29),(R Z5264 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),Z6128,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,(R Z7145 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7240 u104 104),(R u1 Z15 1)⟩,⟨(R Z721 u80 80),(R (R Z4759 u8 8) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1645,Z5314,Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6194,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3811,(R (R Z7421 u16 16) u80 80),Z176⟩,⟨Z1024,(R Z4893 u8 8),Z1024,Z1024⟩,⟨Z1931,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1931,Z1931⟩,⟨(R Z2679 u124 124),(R Z6418 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4109 u60 60) u124 124),Z7582,(R u103 Z345 103)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5028 u102 102),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2186,(R Z5720 u102 102),Z2186,Z2186⟩,⟨Z2942,Z6694,Z2942,Z2942⟩⟩,⟨⟨Z539,Z4427,Z539,Z539⟩,⟨(R u91 Z1447 91),Z5182,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2321 109),Z5990,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z6875,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7284,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4789 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5347,Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R (R (R Z6294 u16 16) u80 80) u82 82),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3857,(R (R Z7452 u16 16) u80 80),Z193⟩,⟨(R u93 Z1082 93),Z4938,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5535,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2764,Z6506,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4179 u60 60) u124 124),Z7692,(R u65 Z441 65)⟩,⟨Z1321,(R Z5064 u102 102),Z1321,Z1321⟩,⟨(R u99 Z2229 99),(R Z5749 u56 56),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3016,Z6776,Z3016,Z3016⟩⟩,⟨⟨Z560,(R (R Z4542 u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1489 93),Z5212,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z6038,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3355,(R Z6984 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3712,(R Z7317 u82 82),(R Z87 u82 82)⟩,⟨Z959,(R Z4815 u8 8),Z959,Z959⟩,⟨Z1818,(R (R Z5405 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R (R Z7477 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R (R Z1143 u82 82) u88 88),Z4965,(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨(R u109 Z2122 109),Z5572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2816 103),Z6558,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z483,(R (R Z4243 u60 60) u124 124),(R Z7745 u104 104),Z483⟩,⟨(R u91 Z1388 91),Z5089,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2269,(R (R Z5807 u56 56) u102 102),Z2269,Z2269⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z6803 u82 82),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z593,(R (R Z4663 u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1506 29),Z5236,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z6082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3430,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R (R (R (R Z7403 u16 16) u80 80) u82 82) u104 104),(R u65 Z128 65)⟩,⟨(R u24 Z995 24),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u99 Z1852 99),Z5436,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6364 u82 82),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z317,(R (R Z4035 u8 8) u56 56),(R Z7498 u82 82),Z317⟩,⟨Z1187,Z4990,Z1187,Z1187⟩,⟨Z2164,(R Z5618 u102 102),Z2164,Z2164⟩,⟨Z2867,(R Z6626 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z505,Z4342,(R Z7807 u104 104),Z505⟩,⟨(R u91 Z1410 91),(R Z5139 u102 102),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2297 45),(R (R (R Z5863 u56 56) u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3263,Z6843,Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4736 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2461 u16 16),Z6142,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3491,Z7177,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7250,(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R Z4767 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5322,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6224,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z181,Z3818,(R (R Z7437 u16 16) u80 80),Z181⟩,⟨(R (R Z1037 u82 82) u88 88),(R (R (R Z4902 u8 8) u60 60) u124 124),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1937,(R Z5495 u56 56),Z1937,Z1937⟩,⟨(R u49 Z2693 49),Z6426,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4122,Z7591,(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5043 u56 56),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2199,Z5732,Z2199,Z2199⟩,⟨(R u62 Z2964 62),Z6748,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u91 Z544 91),Z4443,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1456,(R Z5189 u56 56),Z1456,Z1456⟩,⟨(R u109 Z2325 109),Z6002,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,(R (R (R Z6932 u16 16) u80 80) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4795 u8 8) u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1759 u97 97) u102 102),Z5368,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2530 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z1096 24),Z4947,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5541,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z2783 u102 102),Z6520,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z455,Z4195,(R Z7705 u104 104),Z455⟩,⟨Z1328,(R Z5069 u56 56),Z1328,Z1328⟩,⟨Z2242,(R (R Z5771 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u91 Z3038 91),(R (R Z6783 u16 16) u80 80),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨Z569,Z4563,Z569,Z569⟩,⟨(R u93 Z1493 93),(R Z5218 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),Z6050,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,Z6995,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7346,(R u1 Z91 1)⟩,⟨Z969,(R (R Z4822 u8 8) u56 56),Z969,Z969⟩,⟨Z1832,Z5411,Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,(R Z3982 u8 8),(R (R Z7481 u16 16) u80 80),Z284⟩,⟨(R (R Z1147 u82 82) u88 88),Z4972,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z2138,(R Z5577 u56 56),Z2138,Z2138⟩,⟨Z2820,(R Z6602 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z491,Z4262,Z7749,Z491⟩,⟨(R u91 Z1393 91),Z5095,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2275,(R (R Z5813 u56 56) u102 102),Z2275,Z2275⟩,⟨Z3211,Z6813,Z3211,Z3211⟩⟩,⟨⟨Z601,(R (R Z4681 u60 60) u124 124),Z601,Z601⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5243 u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6092,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3452,(R (R Z7079 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z150,Z3765,(R (R (R Z7407 u16 16) u80 80) u82 82),Z150⟩,⟨Z999,(R (R Z4864 u8 8) u56 56),Z999,Z999⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6380 u82 82),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4045 u8 8),(R Z7517 u82 82),(R u103 Z330 103)⟩,⟨(R Z1196 u88 88),Z5006,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,(R (R Z5635 u60 60) u124 124),Z2171,Z2171⟩,⟨(R Z2888 u88 88),Z6638,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z509,(R Z4355 u56 56),Z7822,Z509⟩,⟨Z1424,(R Z5144 u56 56),Z1424,Z1424⟩,⟨(R u45 Z2302 45),Z5956,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3274,(R Z6857 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4741 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6152,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3498,(R (R Z7191 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7267 u104 104),(R u65 Z25 65)⟩,⟨Z750,(R Z4773 u8 8),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5329,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6242,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3824,(R (R Z7442 u16 16) u80 80),Z185⟩,⟨(R (R Z1041 u82 82) u88 88),Z4911,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1946,Z5502,Z1946,Z1946⟩,⟨Z2731,Z6434,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4138,Z7612,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5048 u60 60) u124 124),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2212,Z5737,Z2212,Z2212⟩,⟨Z2992,(R Z6756 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4459 u60 60) u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1475 29),Z5197,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),Z6012,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R Z6939 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R (R Z7303 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z905,(R Z4800 u8 8),Z905,Z905⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5378 u56 56),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2550 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R (R Z7468 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u24 Z1107 24),Z4952,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2083,(R Z5552 u102 102),Z2083,Z2083⟩,⟨Z2787,(R Z6540 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z466,Z4226,(R Z7711 u104 104),Z466⟩,⟨Z1349,Z5077,Z1349,Z1349⟩,⟨Z2247,(R (R (R Z5783 u56 56) u60 60) u124 124),Z2247,Z2247⟩,⟨(R u91 Z3044 91),(R (R Z6788 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z579,(R Z4595 u102 102),Z579,Z579⟩,⟨(R u93 Z1497 93),Z5225,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6062,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3386,Z7016,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3735,(R Z7374 u104 104),(R Z113 u35 35)⟩,⟨(R u91 Z980 91),(R Z4831 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1836,Z5420,Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R (R Z6345 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,(R Z3991 u8 8),(R (R Z7486 u16 16) u80 80),Z294⟩,⟨(R u24 Z1152 24),Z4978,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2152,(R (R Z5585 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u103 Z2827 103),(R Z6610 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z497,Z4310,Z7758,Z497⟩,⟨(R u91 Z1400 91),(R Z5111 u56 56),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2283,Z5842,Z2283,Z2283⟩,⟨(R Z3237 u61 61),(R Z6831 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z611,(R (R Z4698 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1531 93),(R Z5259 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2440,(R (R Z6110 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3458,Z7106,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3773,(R (R Z7412 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1003,(R (R Z4870 u8 8) u102 102),Z1003,Z1003⟩,⟨Z1871,(R (R Z5461 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2664,(R Z6388 u82 82),Z2664,Z2664⟩⟩,⟨⟨Z334,Z4054,(R Z7549 u82 82),Z334⟩,⟨Z1200,(R Z5012 u102 102),Z1200,Z1200⟩,⟨Z2177,Z5642,Z2177,Z2177⟩,⟨(R (R Z2892 u88 88) u104 104),Z6650,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z513,Z4370,Z7843,Z513⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5158 u102 102),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2313 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,Z6863,Z3300,Z3300⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4748 u8 8) u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5299 u56 56),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6170,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3506,(R (R Z7196 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R (R Z7201 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z718 u80 80),(R Z4755 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u24 Z1624 24),(R (R (R Z5307 u56 56) u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2497 49),Z6182,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z173,Z3799,(R (R Z7418 u16 16) u80 80),Z173⟩,⟨(R u24 Z1008 24),(R Z4888 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5470 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2675 u124 124),(R Z6398 u82 82),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4094,(R Z7558 u82 82),(R u103 Z342 103)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z5022 u102 102),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2183,(R Z5708 u102 102),Z2183,Z2183⟩,⟨(R u113 Z2921 113),Z6676,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z535 u27 27),(R Z4406 u56 56),(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R u91 Z1442 91),Z5178,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3314 u126 126),Z6871,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3632,Z7275,(R (R u65 Z34 65) u97 97)⟩,⟨Z776,(R Z4785 u8 8),Z776,Z776⟩,⟨Z1730,Z5341,Z1730,Z1730⟩,⟨(R u49 Z2523 49),Z6284,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3850,(R (R Z7448 u16 16) u80 80),Z190⟩,⟨(R u93 Z1070 93),Z4920,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5517 u56 56),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u62 Z2752 62),Z6496,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4171,Z7624,(R u1 Z420 1)⟩,⟨Z1311,Z5060,Z1311,Z1311⟩,⟨(R u99 Z2223 99),(R Z5743 u56 56),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6768,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4531,Z556,Z556⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6026,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3351,(R (R Z6951 u82 82) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z7314 u82 82),(R u65 Z66 65)⟩,⟨Z955,(R (R Z4809 u8 8) u56 56),Z955,Z955⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5398,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2574 u82 82),(R (R Z6326 u16 16) u80 80),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨Z265,Z3882,(R (R Z7473 u16 16) u80 80),Z265⟩,⟨Z1131,Z4960,Z1131,Z1131⟩,⟨(R u109 Z2115 109),(R Z5568 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6552,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z477,(R Z4238 u56 56),(R Z7742 u104 104),Z477⟩,⟨(R Z1357 u82 82),(R (R Z5085 u60 60) u124 124),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2257,(R Z5801 u102 102),Z2257,Z2257⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6796 u82 82),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z589,Z4655,Z589,Z589⟩,⟨(R u29 Z1503 29),(R Z5231 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6076,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,(R (R (R Z7068 u16 16) u80 80) u82 82),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R (R (R Z7398 u16 16) u80 80) u82 82),(R u65 Z125 65)⟩,⟨Z992,(R Z4852 u8 8),Z992,Z992⟩,⟨(R u99 Z1846 99),Z5430,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2616 113),(R Z6358 u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4027 u8 8),(R Z7495 u82 82),(R Z299 u102 102)⟩,⟨Z1164,Z4985,Z1164,Z1164⟩,⟨Z2160,Z5607,Z2160,Z2160⟩,⟨(R u103 Z2832 103),(R Z6620 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z502,Z4327,(R Z7802 u104 104),Z502⟩,⟨(R u91 Z1407 91),Z5121,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R Z2292 u124 124),(R (R (R Z5857 u56 56) u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3259,(R Z6840 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4727 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2458 u16 16),Z6130,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3467,(R Z7148 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3582,Z7241,(R u1 Z16 1)⟩,⟨Z722,(R Z4761 u8 8),Z722,Z722⟩,⟨(R (R Z1653 u80 80) u88 88),Z5316,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z6202 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z178,Z3813,(R (R Z7422 u16 16) u80 80),Z178⟩,⟨Z1025,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1025,Z1025⟩,⟨Z1934,(R Z5480 u102 102),Z1934,Z1934⟩,⟨(R Z2680 u124 124),(R Z6420 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4110 u60 60) u124 124),Z7585,(R u103 Z346 103)⟩,⟨(R u29 Z1260 29),Z5036,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2187,(R (R Z5721 u56 56) u102 102),Z2187,Z2187⟩,⟨Z2946,(R (R Z6716 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z541 91),(R Z4433 u102 102),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1450,(R (R Z5184 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2322 109),Z5992,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z6877,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R (R (R Z7293 u16 16) u80 80) u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4790 u8 8) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R (R Z5349 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R (R (R Z6296 u16 16) u80 80) u82 82),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3861,(R (R (R Z7461 u16 16) u80 80) u104 104),Z194⟩,⟨(R u93 Z1083 93),Z4939,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5536,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2773,Z6508,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z4186,Z7693,(R u65 Z446 65)⟩,⟨Z1322,Z5066,Z1322,Z1322⟩,⟨(R u99 Z2232 99),(R (R Z5751 u60 60) u124 124),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3020 u60 60),(R (R (R Z6779 u16 16) u80 80) u82 82),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z565,(R (R Z4543 u60 60) u124 124),Z565,Z565⟩,⟨(R u93 Z1490 93),Z5215,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6042 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3357,Z6987,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3715,(R Z7324 u104 104),Z88⟩,⟨(R Z960 u27 27),(R Z4816 u8 8),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1829,Z5407,Z1829,Z1829⟩,⟨(R u49 Z2579 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,(R (R Z3963 u60 60) u124 124),(R (R Z7478 u16 16) u80 80),Z275⟩,⟨(R (R Z1144 u82 82) u88 88),Z4968,(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨(R u109 Z2128 109),(R Z5573 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,Z6560,Z2817,Z2817⟩⟩,⟨⟨Z486,Z4250,(R Z7746 u104 104),Z486⟩,⟨(R u91 Z1389 91),Z5091,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2270,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2270,Z2270⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6808,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z595,Z4670,Z595,Z595⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5237,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3433,(R (R Z7075 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3762,(R (R (R Z7404 u16 16) u80 80) u82 82),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z996 24),(R Z4858 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u99 Z1853 99),(R Z5439 u56 56),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6374 u82 82),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z4037 u8 8) u60 60) u124 124),(R Z7500 u82 82),(R (R Z323 u8 8) u39 39)⟩,⟨Z1192,Z5002,Z1192,Z1192⟩,⟨Z2165,(R Z5620 u102 102),Z2165,Z2165⟩,⟨Z2868,Z6630,Z2868,Z2868⟩⟩,⟨⟨Z506,Z4343,(R Z7809 u104 104),Z506⟩,⟨(R u91 Z1411 91),Z5141,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2298 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3264,Z6845,Z3264,Z3264⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4737 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5276,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,Z6144,Z2467,Z2467⟩,⟨Z3493,Z7181,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7254,(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R Z4768 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5323 u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6226,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3820,(R (R Z7438 u16 16) u80 80),Z182⟩,⟨(R (R Z1038 u82 82) u88 88),Z4907,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1940,(R (R Z5496 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4123,(R Z7605 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1286 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2205,Z5733,Z2205,Z2205⟩,⟨(R u62 Z2965 62),(R (R Z6749 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z545,Z4451,Z545,Z545⟩,⟨(R Z1465 u124 124),(R (R Z5191 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2326 109),Z6004,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,(R (R Z6935 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R (R Z7300 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4796 u8 8) u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z5370 u60 60) u124 124),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u49 Z2531 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z226 65)⟩,⟨(R u24 Z1098 24),(R Z4948 u56 56),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5544,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6524,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z459,Z4203,(R Z7706 u104 104),Z459⟩,⟨Z1330,(R (R Z5070 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2243,(R (R Z5776 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u91 Z3041 91),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z573,(R Z4574 u56 56),Z573,Z573⟩,⟨(R u93 Z1494 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6052,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3382,(R Z7009 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R Z7354 u104 104),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1833,(R (R (R Z5412 u56 56) u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,(R Z3983 u8 8),(R (R Z7482 u16 16) u80 80),Z285⟩,⟨Z1148,Z4973,Z1148,Z1148⟩,⟨Z2146,(R (R Z5578 u60 60) u124 124),Z2146,Z2146⟩,⟨(R u103 Z2821 103),(R Z6604 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z492,(R Z4298 u56 56),Z7751,Z492⟩,⟨(R u91 Z1394 91),(R Z5098 u56 56),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2277,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2277,Z2277⟩,⟨Z3216,Z6815,Z3216,Z3216⟩⟩,⟨⟨Z605,(R (R Z4682 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1527 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6094,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3454,(R (R Z7080 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3767,(R (R (R Z7408 u16 16) u80 80) u82 82),Z161⟩,⟨(R u24 Z1000 24),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1860,Z5458,Z1860,Z1860⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6382 u82 82),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z331,(R Z4046 u8 8),(R Z7525 u82 82),Z331⟩,⟨(R Z1197 u88 88),Z5007,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,Z5638,Z2174,Z2174⟩,⟨(R (R Z2889 u88 88) u104 104),Z6640,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z510,(R (R Z4357 u60 60) u124 124),Z7831,Z510⟩,⟨Z1425,(R (R Z5145 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2303 45),Z5958,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 Z3280 62),(R Z6858 u104 104),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4742 u8 8) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R Z5284 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2484 u80 80),Z6154,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3500,(R (R Z7192 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7269 u104 104),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),(R (R Z4775 u8 8) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5330,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6254,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3825,(R (R Z7443 u16 16) u80 80),Z186⟩,⟨Z1042,(R Z4912 u102 102),Z1042,Z1042⟩,⟨Z1947,(R (R (R Z5503 u56 56) u60 60) u124 124),Z1947,Z1947⟩,⟨Z2734,Z6436,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4147,Z7617,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),(R (R (R Z5051 u56 56) u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2214 u35 35),Z5738,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6757,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u91 Z550 91),Z4466,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1477 29),Z5203,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6014,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3334,(R (R Z6941 u16 16) u80 80),Z3334,Z3334⟩⟩⟩,⟨⟨⟨Z61,Z3689,(R (R Z7304 u16 16) u80 80),Z61⟩,⟨Z906,(R Z4802 u8 8),Z906,Z906⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5379 u60 60) u124 124),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2551 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3878,(R (R Z7469 u16 16) u80 80),Z244⟩,⟨(R u24 Z1108 24),Z4953,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2084 45),(R Z5554 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,Z6542,Z2802,Z2802⟩⟩,⟨⟨Z471,Z4227,Z7717,Z471⟩,⟨Z1352,Z5078,Z1352,Z1352⟩,⟨Z2249,(R (R Z5787 u60 60) u124 124),Z2249,Z2249⟩,⟨(R u91 Z3045 91),(R (R Z6789 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z580,(R Z4602 u102 102),Z580,Z580⟩,⟨(R u93 Z1499 93),(R Z5226 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6064,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3390,Z7017,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z7376 u104 104),(R u65 Z115 65)⟩,⟨Z985,(R (R Z4834 u8 8) u56 56),Z985,Z985⟩,⟨Z1837,(R Z5422 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3994 u8 8),(R (R Z7487 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u24 Z1153 24),Z4980,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2156,(R Z5599 u102 102),Z2156,Z2156⟩,⟨Z2828,(R Z6612 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z498,Z4314,(R Z7797 u104 104),Z498⟩,⟨(R u91 Z1401 91),(R (R Z5112 u60 60) u124 124),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2286,(R (R Z5844 u60 60) u124 124),Z2286,Z2286⟩,⟨Z3242,Z6832,Z3242,Z3242⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4699 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z5261,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2443,(R (R Z6112 u16 16) u80 80),Z2443,Z2443⟩,⟨Z3460,Z7118,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z165,Z3774,(R (R Z7413 u16 16) u80 80),Z165⟩,⟨Z1004,(R (R (R Z4872 u8 8) u56 56) u102 102),Z1004,Z1004⟩,⟨(R u45 Z1879 45),Z5463,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2666,(R Z6390 u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z335 103),Z4055,(R Z7551 u82 82),(R u103 Z335 103)⟩,⟨(R u24 Z1202 24),Z5015,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2178,(R (R Z5644 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2893,Z6656,Z2893,Z2893⟩⟩,⟨⟨Z517,Z4378,Z517,Z517⟩,⟨(R (R Z1438 u27 27) u60 60),(R (R (R Z5162 u60 60) u102 102) u124 124),(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u109 Z2314 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3310,Z6864,Z3310,Z3310⟩⟩,⟨⟨(R Z695 u16 16),(R Z4750 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,(R (R Z7197 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39229 ok39229)
