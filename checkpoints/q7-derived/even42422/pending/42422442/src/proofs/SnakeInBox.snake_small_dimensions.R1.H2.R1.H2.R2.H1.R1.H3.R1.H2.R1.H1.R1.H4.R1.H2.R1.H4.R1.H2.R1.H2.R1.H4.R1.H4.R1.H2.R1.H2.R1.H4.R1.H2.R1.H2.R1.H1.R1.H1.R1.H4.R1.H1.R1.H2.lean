import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s22963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135023667417153620) (lf 57349) (lf 57349)) (node (lf 15906218149) (lf 9298167914032467279916) (lf 15906218149) (lf 15906218149)) (node (lf 16980353237) (lf 1130534358420930582) (lf 16980353237) (lf 16980353237)) (node (lf 208915598770268) (lf 8560226106682844512324) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 22541129293831) (lf 963880277192015888) (lf 22541129293831) (lf 22541129293831)) (node (lf 135252212596902) (lf 9150593965840568942644) (lf 135252212596902) (lf 135252212596902)) (node (lf 7986815079) (lf 138004682096710) (lf 7986815079) (lf 7986815079)) (lf 3408175)) (node (node (lf 12147925125) (lf 7896026205547059920926) (lf 12147925125) (lf 12147925125)) (node (lf 1026937276495052932) (lf 8855401035659521736776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135037413930598572) (lf 81373255860236) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3441021)) (node (node (lf 125906229469349) (lf 8265042157312772997160) (lf 125906229469349) (lf 125906229469349)) (node (lf 8929188018558074372242) (lf 1130538755527983112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 1044917583901933590) (lf 139104933028053) (lf 139104933028053)) (lf 13087653934))) (node (node (node (lf 1597575) (lf 900806791724777488) (lf 1597575) (lf 1597575)) (node (lf 12953444525) (lf 8855256906177794457646) (lf 12953444525) (lf 12953444525)) (node (lf 15101321425) (lf 1130511269750145062) (lf 15101321425) (lf 15101321425)) (node (lf 3187075) (lf 16375513158) (lf 3187075) (lf 3187075))) (node (node (lf 1006739467) (lf 1135024762163740688) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 123157516910646) (lf 1548467) (lf 1548467)) (node (lf 1908841) (lf 1071986464089030764) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 14429642899) (lf 131951999451166) (lf 14429642899) (lf 14429642899)) (node (lf 5436416069) (lf 138553498501216) (lf 5436416069) (lf 5436416069)) (node (lf 16040943791) (lf 107761535320076) (lf 16040943791) (lf 16040943791)) (lf 123156241842192)) (node (node (lf 127005338443943) (lf 8855446054063609479208) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839052823) (lf 1130537656284774412) (lf 5839052823) (lf 5839052823)) (node (lf 69827109511283) (lf 1098968476816965668) (lf 69827109511283) (lf 69827109511283)) (lf 1144021519816441908))) (node (node (node (lf 4630683653) (lf 954857684640038928) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 139649654702126) (lf 16308936883) (lf 16308936883)) (node (lf 1925351) (lf 114359611818040) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 1171471) (lf 8855193846986918133790) (lf 1171471) (lf 1171471)) (node (lf 532535) (lf 9150485886046581620800) (lf 532535) (lf 532535)) (node (lf 136905372803273) (lf 78074452492296) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 10067542152) (lf 9298167906335885885470) (lf 10067542152) (lf 10067542152)) (node (lf 127556839309448) (lf 9298276022413756923988) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507192074449) (lf 1044913185855422478) (lf 132507192074449) (lf 132507192074449)) (lf 1008895937332641822)) (node (node (lf 57728185999397) (lf 8264952087519248678956) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510256201) (lf 1130534357884059662) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323415) (lf 107763280150566) (lf 140204310323415) (lf 140204310323415)) (lf 1008913531800387648))) (node (node (node (lf 2617319431) (lf 1135006070465789968) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 8264961099116549947444) (lf 134702322458773) (lf 134702322458773)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 1225023080250851336) (lf 7895990176750040891422) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 614467) (lf 9150593972437638709312) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 8560172030501967134728) (lf 68727060930667) (lf 68727060930667)) (lf 3162479)) (node (node (lf 319523) (lf 8264925063722461151272) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 1130485978969063432) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 1044916484390305812) (lf 68727329415221) (lf 68727329415221)) (lf 954870334661230632)) (node (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 127550328717368) (lf 8121131113) (lf 8121131113)) (lf 15033983072)))) (node (node (node (node (lf 286727) (lf 1144031966183538774) (lf 286727) (lf 286727)) (node (lf 61026049777679) (lf 9372080991117006307372) (lf 61026049777679) (lf 61026049777679)) (node (lf 8523620447) (lf 90170355810340) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703804) (lf 130855037943876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 9740205138888510980100) (lf 14362001424) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737953558581) (lf 9372026952319524274228) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449927751) (lf 1130531063778312272) (lf 7449927751) (lf 7449927751)) (lf 3277113)) (node (node (lf 954862087049461892) (lf 105563719991326) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98531217821732469624815622) (lf 9298276015816687157320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574767) (lf 738667308461096972) (lf 69826572574767) (lf 69826572574767)) (lf 89620801110032)) (node (node (lf 125906229436549) (lf 116559507521576) (lf 125906229436549) (lf 125906229436549)) (node (lf 7852433429) (lf 1130484879725854732) (lf 7852433429) (lf 7852433429)) (node (lf 136905641074869) (lf 10066903062) (lf 136905641074869) (lf 136905641074869)) (lf 1008913530592428078))) (node (node (node (lf 1335443) (lf 1116979577059786768) (lf 1335443) (lf 1335443)) (node (lf 16174817455) (lf 7379562416274619760686) (lf 16174817455) (lf 16174817455)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 130855843250256) (lf 3285391) (lf 3285391))) (node (node (lf 7453250302387237781643) (lf 1135039055815114768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466539) (lf 9371900852629469298742) (lf 1466539) (lf 1466539)) (node (lf 108807751488355205487820872) (lf 1108015261108060268) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342663)) (node (node (lf 12282159239) (lf 7896161313535881281566) (lf 12282159239) (lf 12282159239)) (node (lf 4899512329) (lf 139654083887216) (lf 4899512329) (lf 4899512329)) (node (lf 9372026984762366017710) (lf 134149814779916) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 139648916504592)) (node (node (lf 8486322024707362447522) (lf 9298275998224501112872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 135254830145746) (lf 1130485979371716622) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204444672243) (lf 936838887815823396) (lf 140204444672243) (lf 140204444672243)) (lf 954870335600754742))) (node (node (node (lf 11074084997) (lf 819750793317302288) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 9150548926545760272430) (lf 1482805) (lf 1482805)) (node (lf 1990891) (lf 129752774836280) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 10671480971) (lf 6420241643651337650206) (lf 10671480971) (lf 10671480971)) (node (lf 450607) (lf 131954281152576) (lf 450607) (lf 450607)) (node (lf 9150666052579048063176) (lf 82472499068936) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795)) (node (node (lf 19059671060) (lf 9372026940224896368670) (lf 19059671060) (lf 19059671060)) (node (lf 1663115) (lf 9372062999808240975958) (lf 1663115) (lf 1663115)) (node (lf 16175177937) (lf 1107963581578133518) (lf 16175177937) (lf 16175177937)) (lf 1116999920575774750)) (node (node (lf 10920940896786378424328) (lf 9150404810258172526636) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1549304248285167688) (lf 738675560972320788) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957968363734) (lf 1071947978161831974) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 13423108168))) (node (node (node (lf 4764852231) (lf 954863182198259728) (lf 4764852231) (lf 4764852231)) (node (lf 1098977826827436180) (lf 109963242962996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733)) (lf 3195173)) (node (node (lf 14161191059) (lf 6715425577628246376478) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 9372062987713613070400) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 9127378952) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3482023)) (node (node (lf 1466531) (lf 98967321215016) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 85221278416904) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329169461) (lf 9932685332) (lf 68727329169461) (lf 68727329169461)) (lf 819749701120606252)) (node (node (lf 15772016811) (lf 138550008840236) (lf 15772016811) (lf 15772016811)) (node (lf 2056395) (lf 16845537300) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 573496) (lf 136905708437736) (lf 136905708437736)) (lf 16644595832)))) (node (node (node (node (lf 1106053) (lf 1144046259834699888) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 8855247898978539700270) (lf 16040452267) (lf 16040452267)) (node (lf 1827031) (lf 1044925283906158628) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 1071971067906097222) (lf 2089087) (lf 2089087))) (node (node (lf 9740205152083120300036) (lf 16912449552) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 6912794663) (lf 1130538760359821392) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 47832447049751) (lf 7896107270340352737310) (lf 47832447049751) (lf 47832447049751)) (node (lf 4899528773) (lf 136353669906516) (lf 4899528773) (lf 4899528773)) (node (lf 132507192090799) (lf 8560036924712169029644) (lf 132507192090799) (lf 132507192090799)) (lf 109962102112272)) (node (node (lf 8412526037914533249156) (lf 136350717116456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 134704470204565) (lf 85221546852364) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 130851950936086) (lf 134705544077493) (lf 134705544077493)) (lf 1144021519413788718))) (node (node (node (lf 872488965) (lf 900812289282998288) (lf 872488965) (lf 872488965)) (node (lf 16174817449) (lf 7896107279136445759534) (lf 16174817449) (lf 16174817449)) (node (lf 843843) (lf 1130534359494672422) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 134155988795496) (lf 3514795) (lf 3514795))) (node (node (lf 3020038157) (lf 6346436652957855711262) (lf 3020038157) (lf 3020038157)) (node (lf 2056363) (lf 9298167919530025418806) (lf 2056363) (lf 2056363)) (node (lf 108807751488355205353373736) (lf 1130538762373087342) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178841)) (node (node (lf 118209782145171) (lf 9298113863140357341214) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729796874249) (lf 8855401042256591503444) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 738668408912248846) (lf 62129856913489) (lf 62129856913489)) (lf 878296495940796446)) (node (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 135254830145686) (lf 1130511268139532302) (lf 135254830145686) (lf 135254830145686)) (node (lf 140204444672215) (lf 11006427172) (lf 140204444672215) (lf 140204444672215)) (lf 1135007172595253302))) (node (node (node (lf 13221601413) (lf 1080959575597105168) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 9298167915131978907694) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 138005084799032) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 11745353871) (lf 7822194193255813709854) (lf 11745353871) (lf 11745353871)) (node (lf 1040431) (lf 7896161332227578953792) (lf 1040431) (lf 1040431)) (node (lf 9150666052578913616040) (lf 90169080578056) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342691)) (node (node (lf 10671546511) (lf 6715389554328785485864) (lf 10671546511) (lf 10671546511)) (node (lf 14966988943) (lf 9372081019704308629600) (lf 14966988943) (lf 14966988943)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395)) (lf 878297596123529256)) (node (node (lf 11342766217) (lf 8265006130714777223212) (lf 11342766217) (lf 11342766217)) (node (lf 1827037) (lf 137998641856532) (lf 1827037) (lf 1827037)) (node (lf 9372063017957162926262) (lf 127554489745446) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 963880284506996808))) (node (node (node (lf 9597689991) (lf 1135007169977434128) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443613413) (lf 16845930564) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 8264952079822667284510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 136352864600136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091621) (lf 129751499767816) (lf 139104396091621) (lf 139104396091621)) (lf 3309941)) (node (node (lf 88255274414894044227608610) (lf 8264961092519480180776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16175079633) (lf 137997836664840) (lf 16175079633) (lf 16175079633)) (node (lf 112434676557187076642734132) (lf 90170020102166) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 11543273516)) (node (node (lf 164929764360204) (lf 9150539918246993887276) (lf 164929764360204) (lf 164929764360204)) (node (lf 6510321749) (lf 85222217941014) (lf 6510321749) (lf 6510321749)) (node (lf 16712106216) (lf 15838576696) (lf 16712106216) (lf 16712106216)) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 756691601501437968) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1826975) (lf 16845668388) (lf 1826975) (lf 1826975)) (node (lf 140204511772894) (lf 1108013059601662022) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 13490004101) (lf 1117009263874179088) (lf 13490004101) (lf 13490004101)) (node (lf 66524279119913) (lf 8855337975369133785142) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527)) (lf 3260741)) (node (node (lf 10256777044239291965446) (lf 9371846796239801221150) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 44535120453641) (lf 138552827412566) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114734831) (lf 936825693676175372) (lf 17114734831) (lf 17114734831)) (lf 1597456)) (node (node (lf 88859811084653856798556166) (lf 8855392010868080934952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1098995421161226388) (lf 1130531059214909452) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150688575524852891828) (lf 8560036937906308562980) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 12080930868))) (node (node (node (lf 1409392645) (lf 1134999473395925008) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660584) (lf 123156980039726) (lf 131954281660584) (lf 131954281660584)) (node (lf 1925349) (lf 107762541953080) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 135255768875116) (lf 3211529) (lf 3211529))) (node (node (lf 94567463469188) (lf 7379454321087469649950) (lf 94567463469188) (lf 94567463469188)) (node (lf 16980123837) (lf 109964048269376) (lf 16980123837) (lf 16980123837)) (node (lf 136905372803301) (lf 16510050422) (lf 136905372803301) (lf 136905372803301)) (lf 3342681)) (node (node (lf 1237141) (lf 9150548917749667250206) (lf 1237141) (lf 1237141)) (node (lf 128106595131529) (lf 9371954912317672259668) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657386792662138960) (lf 9529917454) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 10603749406)) (node (node (lf 31338833174537) (lf 9297942734051098345516) (lf 31338833174537) (lf 31338833174537)) (node (lf 8120885333) (lf 1044920335231418382) (lf 8120885333) (lf 8120885333)) (node (lf 136905775308983) (lf 91264163184678) (lf 136905775308983) (lf 136905775308983)) (lf 13087801408))) (node (node (node (lf 7231862348606289805445) (lf 12080021520) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 9372062977818008420398) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852597349) (lf 2056248) (lf 7852597349) (lf 7852597349)) (lf 3440925)) (node (node (lf 44531361898505) (lf 9371720695450234617886) (lf 44531361898505) (lf 44531361898505)) (node (lf 1581245) (lf 9298113881832055013440) (lf 1581245) (lf 1581245)) (node (lf 15906726059) (lf 91268592222216) (lf 15906726059) (lf 15906726059)) (lf 3260777)) (node (node (lf 1843359) (lf 9371720700947792756776) (lf 1843359) (lf 1843359)) (node (lf 130855844003982) (lf 698134917183275016) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577880243) (lf 9932570644) (lf 16577880243) (lf 16577880243)) (lf 900812295390167080)) (node (node (lf 15637749925) (lf 7822320301741961707564) (lf 15637749925) (lf 15637749925)) (node (lf 1810587) (lf 1130531059751780372) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 936856480001851448) (lf 66528440393785) (lf 66528440393785)) (lf 14362001475))) (node (node (node (lf 11208351879) (lf 1008911876090232848) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 9150539922645040398388) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547813) (lf 138004279394374) (lf 16443547813) (lf 16443547813)) (lf 3457321)) (node (node (lf 10182981059645083369476) (lf 9371756724247253647390) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1026937276696404162) (lf 8855392028460266979400) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1135039063399416036) (lf 666609714423037964) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3187075)) (node (node (lf 99517413531813) (lf 8265006128515753967656) (lf 99517413531813) (lf 99517413531813)) (node (lf 16309199059) (lf 1062934733338279944) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576213) (lf 1107967979624529942) (lf 139104664576213) (lf 139104664576213)) (lf 878300895061114926)) (node (node (lf 11611234445) (lf 9150548925446248644652) (lf 11611234445) (lf 11611234445)) (node (lf 761941) (lf 1044920335768289302) (lf 761941) (lf 761941)) (node (lf 2056427) (lf 1044942872669372484) (lf 2056427) (lf 2056427)) (lf 963886881576763476))))) (node (node (node (node (node (lf 90117) (lf 1008923977362178134) (lf 90117) (lf 90117)) (node (lf 15906218125) (lf 9371954890327439704108) (lf 15906218125) (lf 15906218125)) (node (lf 138553499295956) (lf 1130537656955863062) (lf 138553499295956) (lf 138553499295956)) (node (lf 1711436585663037532) (lf 114362363281476) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 40133315338247) (lf 1117002666804314128) (lf 40133315338247) (lf 40133315338247)) (node (lf 135252212596886) (lf 9298167918430513791028) (lf 135252212596886) (lf 135252212596886)) (node (lf 7047274567) (lf 138005219033158) (lf 7047274567) (lf 7047274567)) (lf 3424565)) (node (node (lf 14295408773) (lf 8264961087021922041886) (lf 14295408773) (lf 14295408773)) (node (lf 12027736550504451858498) (lf 9150548940839411433544) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1135039063399366828) (lf 7674521151578461880332) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3506557)) (node (node (lf 99517413499013) (lf 8855337967672552390696) (lf 99517413499013) (lf 99517413499013)) (node (lf 1744981) (lf 10402988040) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 1062931982679851030) (lf 139104933028021) (lf 139104933028021)) (lf 954858784151683107))) (node (node (node (lf 1204363) (lf 10603446288) (lf 1204363) (lf 1204363)) (node (lf 16174669997) (lf 9150404811357684154414) (lf 16174669997) (lf 16174669997)) (node (lf 15101305041) (lf 91269867552806) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 16509747270) (lf 3195139) (lf 3195139))) (node (node (lf 9597722763) (lf 1080987063388209168) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 131953610063926) (lf 1548459) (lf 1548459)) (node (lf 62129454243881) (lf 1130534364192292972) (lf 62129454243881) (lf 62129454243881)) (lf 3227975)) (node (node (lf 10671546503) (lf 136350046027806) (lf 10671546503) (lf 10671546503)) (node (lf 57729796874309) (lf 139653010145376) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 114358605185036) (lf 17114718439) (lf 17114718439)) (lf 123158389325840)) (node (node (lf 100616656707719) (lf 9150593959243499175976) (lf 100616656707719) (lf 100616656707719)) (node (lf 7986667543) (lf 10403020812) (lf 7986667543) (lf 7986667543)) (node (lf 69826975260727) (lf 11006312484) (lf 69826975260727) (lf 69826975260727)) (lf 864791194952532022))) (node (node (node (lf 4630814725) (lf 1116987273641295888) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 7896161322331974303790) (lf 12282388627) (lf 12282388627)) (node (lf 1990887) (lf 138002668585016) (lf 1990887) (lf 1990887)) (lf 3244303)) (node (node (lf 17043571204107) (lf 9150341752166807830558) (lf 17043571204107) (lf 17043571204107)) (node (lf 532527) (lf 116561118134336) (lf 532527) (lf 532527)) (node (lf 136905372803241) (lf 81372987424776) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 1302683) (lf 9371954882630858309662) (lf 1302683) (lf 1302683)) (node (lf 127557309112456) (lf 9372062998708729348180) (lf 127557309112456) (lf 127557309112456)) (node (lf 16175194345) (lf 1062927584633339918) (lf 16175194345) (lf 16175194345)) (lf 1008913529518686238)) (node (node (lf 57727112224777) (lf 9150395803058917769260) (lf 57727112224777) (lf 57727112224777)) (node (lf 8120967253) (lf 10403037198) (lf 8120967253) (lf 8120967253)) (node (lf 140204310323383) (lf 936839987327451174) (lf 140204310323383) (lf 140204310323383)) (lf 1080969474624847936))) (node (node (node (lf 4764803079) (lf 1144013269854748688) (lf 4764803079) (lf 4764803079)) (node (lf 846776247694688404) (lf 9297978767246163886132) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7852564549) (lf 1062957274601717828) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 1225023080250834952) (lf 8264925058224903012382) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 680003) (lf 9298167925027583557696) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 107761266884616) (lf 68727060930661) (lf 68727060930661)) (lf 3285391)) (node (node (lf 1351843) (lf 8855220874082240544808) (lf 1351843) (lf 1351843)) (node (lf 62128917192777) (lf 738675560167014408) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867093) (lf 1071938082557181972) (lf 68727597867093) (lf 68727597867093)) (lf 963877533915988008)) (node (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 8121131065) (lf 130849266253880) (lf 8121131065) (lf 8121131065)) (lf 16107462768)))) (node (node (node (node (lf 548871) (lf 1117015865977405536) (lf 548871) (lf 548871)) (node (lf 1360147563759845390) (lf 6715425586424339398702) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 6510338079) (lf 882795697320525860) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054572732) (lf 134153572876356) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 79791760605864921497911300) (lf 15033171984) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772813353) (lf 9298276004821570879540) (lf 31339772813353) (lf 31339772813353)) (node (lf 7449927719) (lf 1062963871671484496) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 1237015) (lf 7822284265248361283614) (lf 1237015) (lf 1237015)) (node (lf 12027736550504384708614) (lf 9372081006510169096264) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110621361578709332567834670) (lf 90169349013516) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 100066497314832)) (node (node (lf 6641602578041397330052) (lf 117659019165736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 114359276273686) (lf 139104664461525) (lf 139104664461525)) (lf 1080971124630487086))) (node (node (node (lf 1597587) (lf 1134993975837704208) (lf 1597587) (lf 1597587)) (node (lf 12953428137) (lf 105564793733166) (lf 12953428137) (lf 12953428137)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459)) (node (lf 3318163) (lf 134154378182736) (lf 3318163) (lf 3318163))) (node (node (lf 1155085) (lf 1135043453861691408) (lf 1155085) (lf 1155085)) (node (lf 1466523) (lf 9298122883533751631926) (lf 1466523) (lf 1466523)) (node (lf 108807456308923179341512744) (lf 16846258284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178833)) (node (node (lf 14429642887) (lf 8265096195010743402526) (lf 14429642887) (lf 14429642887)) (node (lf 57729259970569) (lf 138555109113976) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 666610814874189838) (lf 1974385) (lf 1974385)) (lf 139646432993296)) (node (node (lf 8486285992611741450374) (lf 9372062974519473537064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122060220809366) (lf 1130494775464869902) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905775538391) (lf 1044925280483328036) (lf 136905775538391) (lf 136905775538391)) (lf 963870386754863158))) (node (node (node (lf 13221568645) (lf 11677319184) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 9298122879135705120814) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925315) (lf 138004547862584) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 11745222795) (lf 7084324430306089467934) (lf 11745222795) (lf 11745222795)) (node (lf 450591) (lf 136352327729216) (lf 450591) (lf 450591)) (node (lf 9150666052579048063144) (lf 6125057697579801018376) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539297)) (node (node (lf 19059671052) (lf 9298275992726942973982) (lf 19059671052) (lf 19059671052)) (node (lf 16040730827) (lf 9372081014206750490710) (lf 16040730827) (lf 16040730827)) (node (lf 16175145169) (lf 9530032142) (lf 16175145169) (lf 16175145169)) (lf 1135014319085289502)) (node (node (lf 11342766245) (lf 9297978762848117375020) (lf 11342766245) (lf 11342766245)) (node (lf 1549304248956256328) (lf 747682760227078164) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9372063017957968363702) (lf 1098969576328708134) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 13422362691))) (node (node (node (lf 2617434119) (lf 963870381587218448) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319459988) (lf 9150485879449511854132) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645)) (lf 3260709)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 8560226073697495678984) (lf 139104396091627) (lf 139104396091627)) (lf 3178869)) (node (node (lf 1351717) (lf 7822230227550390878248) (lf 1351717) (lf 1351717)) (node (lf 1513271052884049936) (lf 137997836550152) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 112434676557187077582389332) (lf 127553281785876) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 864785697394393132)) (node (node (lf 8633859947400709554314) (lf 139649520484396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663131) (lf 738675561106538518) (lf 1663131) (lf 1663131)) (node (lf 16712122612) (lf 1044949469739221048) (lf 16712122612) (lf 16712122612)) (lf 16912769148)))) (node (node (node (node (lf 1138821) (lf 1135043458626453624) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 9297969756748374245422) (lf 11745419407) (lf 11745419407)) (node (lf 17114587351) (lf 1062939682415673380) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884563640414) (lf 1107999865461932102) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11342520455) (lf 17046683664) (lf 11342520455) (lf 11342520455)) (node (lf 66524279136297) (lf 8265006136212335362102) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040927463) (lf 16846028880) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 10256777031044682629126) (lf 8855337962174994251806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57729259987013) (lf 139652204838996) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735783) (lf 91268860657676) (lf 140203907735783) (lf 140203907735783)) (lf 109964249595920)) (node (node (lf 8412526040113556504708) (lf 138549740404776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1098999269653364932) (lf 1130511268005314572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 134150485868566) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 819754099167117364))) (node (node (node (lf 1409359877) (lf 11274616848) (lf 1409359877) (lf 1409359877)) (node (lf 105564794618024) (lf 8265042160611307880494) (lf 105564794618024) (lf 105564794618024)) (node (lf 942187) (lf 1130537658029604902) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 135255500439656) (lf 3547567) (lf 3547567))) (node (node (lf 9887652990688889487364) (lf 6420223629252828135454) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1126003272882405530) (lf 9371954895824997842998) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 136905372803303) (lf 16846274670) (lf 136905372803303) (lf 136905372803303)) (lf 3211609)) (node (node (lf 100615985488007) (lf 9371900839435329765406) (lf 100615985488007) (lf 100615985488007)) (node (lf 7047028745) (lf 9150548947436481200212) (lf 7047028745) (lf 7047028745)) (node (lf 62129722695761) (lf 747675608167006222) (lf 62129722695761) (lf 62129722695761)) (lf 878300893987373086)) (node (node (lf 31338833174565) (lf 7895990184446622285868) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553951382) (lf 85221681184782) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 114360215797796) (lf 140204444672183) (lf 140204444672183)) (lf 1144021519950659638))) (node (node (node (lf 11074183301) (lf 1116988373152940048) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460663054372) (lf 9371954891426951331886) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 8929278100447367282850) (lf 135250333057080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277079)) (node (node (lf 783713206178758790) (lf 8264916051025648255006) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1040415) (lf 8265096213702441074752) (lf 1040415) (lf 1040415)) (node (lf 7449976939) (lf 747672308692598792) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 14966579351) (lf 7084324435803647606824) (lf 14966579351) (lf 14966579351)) (node (lf 16040730767) (lf 9298276037806919712880) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 82473304375316) (lf 16577896691) (lf 16577896691)) (lf 810740302842593320)) (node (node (lf 15637749927) (lf 9150449846254446313516) (lf 15637749927) (lf 15637749927)) (node (lf 1810643) (lf 1130511268542185492) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 134151559610406) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1144024269602144328))) (node (node (node (lf 10134560903) (lf 1144014369366392848) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 136351522422836) (lf 65424767508519) (lf 65424767508519)) (node (lf 15906676933) (lf 114359611818054) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 1220629) (lf 8855247890182446678046) (lf 1220629) (lf 1220629)) (node (lf 11953940565910645915652) (lf 138551887888456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057823917) (lf 134149546344456) (lf 132507057823917) (lf 132507057823917)) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 8855256902879259574312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 132506252353737) (lf 936833943771676680) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104933028083) (lf 747680006213517334) (lf 139104933028083) (lf 139104933028083)) (lf 13087637548)) (node (node (lf 164933992292364) (lf 9371900847131911159852) (lf 164933992292364) (lf 164933992292364)) (node (lf 8389402717) (lf 137998776074262) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 15972810808) (lf 2072827) (lf 2072827)) (lf 17046683715)))) (node (node (node (node (lf 1138823) (lf 783713199668314128) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 7822239238048180518958) (lf 131403384938639) (lf 131403384938639)) (node (lf 17114587295) (lf 91269867438118) (lf 17114587295) (lf 17114587295)) (node (lf 140204511707358) (lf 15570108486) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 13490266249) (lf 1135023662652096528) (lf 13490266249) (lf 13490266249)) (node (lf 66524816023593) (lf 9150485880549023481910) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 84023517546408279781031942) (lf 116558836432926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7047028807) (lf 139652339056726) (lf 7047028807) (lf 7047028807)) (node (lf 140203907735727) (lf 1044912086343680012) (lf 140203907735727) (lf 140203907735727)) (lf 116553870237712)) (node (node (lf 88859811120682653817520134) (lf 9150539916047970631720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1098999269653250196) (lf 1062934733606715404) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 91270471270436) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 954870335466537012))) (node (node (node (lf 2483134469) (lf 1144006672784883728) (lf 2483134469) (lf 2483134469)) (node (lf 131954281644200) (lf 131953073193006) (lf 131954281644200) (lf 131954281644200)) (node (lf 1990885) (lf 138001863180344) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 135255903092846) (lf 3260681) (lf 3260681))) (node (node (lf 11543879818) (lf 92369580261406) (lf 11543879818) (lf 11543879818)) (node (lf 12685058221) (lf 7822320312737077985344) (lf 12685058221) (lf 12685058221)) (node (lf 136904835899593) (lf 16846340214) (lf 136904835899593) (lf 136904835899593)) (lf 3391835)) (node (node (lf 10134659209) (lf 9371909846634584522782) (lf 10134659209) (lf 10134659209)) (node (lf 128107132035209) (lf 9150666041026793046100) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657386792527921232) (lf 882783596988366862) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 13087522846)) (node (node (lf 57728185999399) (lf 9371729710346070769708) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510272585) (lf 1130531059349127182) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421719) (lf 1044926379994841126) (lf 140204310421719) (lf 140204310421719)) (lf 954870336271843392))) (node (node (node (lf 1105927) (lf 954862082686615568) (lf 1105927) (lf 1105927)) (node (lf 134702322573461) (lf 7084369478396991160372) (lf 134702322573461) (lf 134702322573461)) (node (lf 7047258181) (lf 138001863196740) (lf 7047258181) (lf 7047258181)) (lf 3473693)) (node (node (lf 44531361882121) (lf 7379481342685233922078) (lf 44531361882121) (lf 44531361882121)) (node (lf 1597507) (lf 9371900858127027437632) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 1044909887320424456) (lf 16040943819) (lf 16040943819)) (lf 3309929)) (node (node (lf 1843393) (lf 6715398561528040243240) (lf 1843393) (lf 1843393)) (node (lf 1071978771065159822) (lf 1130480481410842632) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16309182643) (lf 882786895523250196) (lf 16309182643) (lf 16309182643)) (lf 900827139132686376)) (node (node (lf 128104447385737) (lf 9150485875051465343020) (lf 128104447385737) (lf 128104447385737)) (node (lf 1827027) (lf 1062934734143586324) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 1044942872669356088) (lf 8121147497) (lf 8121147497)) (lf 14362894422))) (node (node (node (lf 11208417415) (lf 1116998268757737488) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418967) (lf 9298113875234985246772) (lf 135801968418967) (lf 135801968418967)) (node (lf 15369543845) (lf 129752774836294) (lf 15369543845) (lf 15369543845)) (lf 3506473)) (node (node (lf 12147925139) (lf 7084369466302363254814) (lf 12147925139) (lf 12147925139)) (node (lf 954873085387358340) (lf 9150539933640156676168) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9298240007368016167084) (lf 7231790286609372577804) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3219847)) (node (node (lf 95119098552453) (lf 109962437656616) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295916691) (lf 1130533257969762312) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 10066788374) (lf 139104664576181) (lf 139104664576181)) (lf 878301994572759086)) (node (node (lf 15906218155) (lf 9371909854331165917228) (lf 15906218155) (lf 15906218155)) (node (lf 1024093) (lf 1130531059885998102) (lf 1024093) (lf 1024093)) (node (lf 2072701) (lf 1071964470836248644) (lf 2072701) (lf 2072701)) (lf 1008922877850550356))))) (node (node (node (node (node (lf 155653) (lf 1080981571400237142) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 9150666019036560490540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 127556503011396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 40133315338245) (lf 1135017065582231568) (lf 40133315338245) (lf 40133315338245)) (node (lf 135252212498582) (lf 9371954894725486215220) (lf 135252212498582) (lf 135252212498582)) (node (lf 7047274535) (lf 1269830) (lf 7047274535) (lf 7047274535)) (lf 3178809)) (node (node (lf 14295670933) (lf 8855256897381701435422) (lf 14295670933) (lf 14295670933)) (node (lf 12027664485213765386246) (lf 9150666034429723279432) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 125906229502117) (lf 9150485872852442087464) (lf 125906229502117) (lf 125906229502117)) (node (lf 7852433477) (lf 16845438984) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 1071939182068809750) (lf 136905641205973) (lf 136905641205973)) (lf 954870335063883822))) (node (node (node (lf 1335435) (lf 954849988058529808) (lf 1335435) (lf 1335435)) (node (lf 12953444521) (lf 9297978763947629002798) (lf 12953444521) (lf 12953444521)) (node (lf 123709958095056) (lf 137999849930790) (lf 123709958095056) (lf 123709958095056)) (node (lf 3219847) (lf 127557308317776) (lf 3219847) (lf 3219847))) (node (node (lf 11476787339) (lf 1117015860944044048) (lf 11476787339) (lf 11476787339)) (node (lf 1548443) (lf 139650191573046) (lf 1548443) (lf 1548443)) (node (lf 66528037642313) (lf 1099008061853302892) (lf 66528037642313) (lf 66528037642313)) (lf 3260743)) (node (node (lf 12282224791) (lf 138549069316126) (lf 12282224791) (lf 12282224791)) (node (lf 44535120437257) (lf 136355548954736) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 127552744914956) (lf 16040911023) (lf 16040911023)) (lf 131954482479120)) (node (node (lf 100617059360903) (lf 9298167911833444024360) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426780905495) (lf 16845471756) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 882795691616272420) (lf 69826975031351) (lf 69826975031351)) (lf 900819991971561526))) (node (node (node (lf 9463472261) (lf 1144008871808172048) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 8855392014166615818286) (lf 16308953267) (lf 16308953267)) (node (lf 1892547) (lf 127553751547960) (lf 1892547) (lf 1892547)) (lf 3408145)) (node (node (lf 25840603766799) (lf 9297915704756752678942) (lf 25840603766799) (lf 25840603766799)) (node (lf 532511) (lf 117660629778496) (lf 532511) (lf 532511)) (node (lf 132506789159081) (lf 6124994647185017716744) (lf 132506789159081) (lf 132506789159081)) (lf 3473761)) (node (node (lf 1269907) (lf 9150666011339979096094) (lf 1269907) (lf 1269907)) (node (lf 1044949476249731208) (lf 9372081013107238862932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175194321) (lf 1071934784022298638) (lf 16175194321) (lf 16175194321)) (lf 1080953531370700830)) (node (node (lf 57728185999369) (lf 9371756731943835041836) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120868937) (lf 16845488142) (lf 8120868937) (lf 8120868937)) (node (lf 140204310192311) (lf 1044926379994955814) (lf 140204310192311) (lf 140204310192311)) (lf 1135014321366990912))) (node (node (node (lf 1543626759) (lf 900819985864507408) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574692) (lf 105565196386356) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7852564517) (lf 1130533261996294212) (lf 7852564517) (lf 7852564517)) (lf 3522847)) (node (node (lf 1543675923) (lf 8855220868584682405918) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 936823494653034504) (lf 68727060930605) (lf 68727060930605)) (lf 3408241)) (node (node (lf 1368227) (lf 9150368779262130241576) (lf 1368227) (lf 1368227)) (node (lf 53331750363153) (lf 747682759421771784) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867061) (lf 1098959680724058132) (lf 68727597867061) (lf 68727597867061)) (lf 1008913530189774888)) (node (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 8121032761) (lf 134148203790392) (lf 8121032761) (lf 8121032761)) (lf 16107724912)))) (node (node (node (node (lf 548883) (lf 1135030264486920288) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 98967723868206) (lf 11745452199) (lf 11745452199)) (node (lf 15101321431) (lf 90170355925028) (lf 15101321431) (lf 15101321431)) (node (lf 1139548160517701820) (lf 135253084520516) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 9740205152082650513412) (lf 16107044880) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524279136309) (lf 9372062981116543303732) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986798663) (lf 1130533262801600592) (lf 7986798663) (lf 7986798663)) (lf 3408193)) (node (node (lf 30238650327059) (lf 9150449838557864919070) (lf 30238650327059) (lf 30238650327059)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 747674507715854348) (lf 140203907735787) (lf 140203907735787)) (lf 105564055535632)) (node (node (lf 8412526040113757855906) (lf 123156577386536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 134704470319301) (lf 747682759690207244) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 127553416003606) (lf 139104664461493) (lf 139104664461493)) (lf 1135014320159031342))) (node (node (node (lf 7158066364012550996100) (lf 1144001175226662928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174653609) (lf 8265006131814288850990) (lf 16174653609) (lf 16174653609)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 1140957195) (lf 1144050653250650128) (lf 1140957195) (lf 1140957195)) (node (lf 2056371) (lf 8855446061760190873654) (lf 2056371) (lf 2056371)) (node (lf 108807751456828358694338600) (lf 1130537662861443182) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211601)) (node (node (lf 14429905047) (lf 8855392005370522796062) (lf 14429905047) (lf 14429905047)) (node (lf 7047094345) (lf 139654620758136) (lf 7047094345) (lf 7047094345)) (node (lf 62129856946281) (lf 675618014128947214) (lf 62129856946281) (lf 62129856946281)) (lf 139651063988240)) (node (node (lf 8486322021408760414342) (lf 6641611587432091074604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1108007568553951382) (lf 85221681070094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538359) (lf 1071946878650204196) (lf 136905775538359) (lf 136905775538359)) (lf 963877534855512118))) (node (node (node (lf 10000375941) (lf 954858784151683088) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 8855446057362144362542) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925283) (lf 130852286480440) (lf 1925283) (lf 1925283)) (lf 3195157)) (node (node (lf 10671480967) (lf 7379472335485979164702) (lf 10671480967) (lf 10671480967)) (node (lf 1040439) (lf 138551351017536) (lf 1040439) (lf 1040439)) (node (lf 8855486620552901755048) (lf 738665109437841416) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162467)) (node (node (lf 1302559) (lf 9372062969021915398174) (lf 1302559) (lf 1302559)) (node (lf 14027415695) (lf 9372026976508780085344) (lf 14027415695) (lf 14027415695)) (node (lf 1085498367919587536) (lf 114358739402766) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1144021518340046878)) (node (node (lf 92919941079177) (lf 7822284272944942678060) (lf 92919941079177) (lf 92919941079177)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 9372063017957968232630) (lf 11140644902) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 13423370312))) (node (node (node (lf 4764917767) (lf 1008906378532012048) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 9371846808334429126708) (lf 1499191) (lf 1499191)) (node (lf 15638241477) (lf 1130538759554515012) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 14161207443) (lf 7822230222052832739358) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910847266882) (lf 123158724870216) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507057873069) (lf 114358336749576) (lf 132507057873069) (lf 132507057873069)) (lf 3195253)) (node (node (lf 29140078370853) (lf 7379517376979811090472) (lf 29140078370853) (lf 29140078370853)) (node (lf 15101206729) (lf 882790748243132424) (lf 15101206729) (lf 15101206729)) (node (lf 112434676557187077582258228) (lf 134150351650836) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 900814494413422636)) (node (node (lf 1417261) (lf 7896161321232462676012) (lf 1417261) (lf 1417261)) (node (lf 9224371956932425629850) (lf 747682760361295894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437736) (lf 13959299128) (lf 136905708437736) (lf 136905708437736)) (lf 16912449603)))) (node (node (node (node (lf 1204357) (lf 1144050657881211000) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 9371756733043346669614) (lf 16040452263) (lf 16040452263)) (node (lf 14967038111) (lf 1071946881670430756) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443678942) (lf 13959299142) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 13490004103) (lf 1008922871206674448) (lf 13490004103) (lf 13490004103)) (node (lf 35737953542185) (lf 109963377180726) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577798375) (lf 1062977065811017832) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 10256777044239291965458) (lf 9150485867354883948574) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 40136939708425) (lf 123159664394326) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 882782497342423052) (lf 16175194343) (lf 16175194343)) (lf 1335312)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 990909030104334484) (lf 936833944040112140) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513076) (lf 747687701855387684) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 864790095440904244))) (node (node (node (lf 2483101701) (lf 954855485616750608) (lf 2483101701) (lf 2483101701)) (node (lf 131953073684648) (lf 116559910174766) (lf 131953073684648) (lf 131953073684648)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 130857722298476) (lf 3383707) (lf 3383707))) (node (node (lf 94567463469188) (lf 6715371534432717832222) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953559221) (lf 9150666024534118629430) (lf 12953559221) (lf 12953559221)) (node (lf 136904835915977) (lf 1130538762775740532) (lf 136904835915977) (lf 136904835915977)) (lf 3277145)) (node (node (lf 118209782210711) (lf 8265105202209998159902) (lf 118209782210711) (lf 118209782210711)) (node (lf 128107132035269) (lf 9298122900026426048596) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577312605488510992464) (lf 91268994875406) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 900827138461597726)) (node (node (lf 22542605918217) (lf 8264925065921484406828) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510272597) (lf 137998239318030) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440087) (lf 127554355527716) (lf 136905775440087) (lf 136905775440087)) (lf 12886237248))) (node (node (node (lf 13221666949) (lf 1135002771930857488) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460663054356) (lf 9298239972726016966702) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1876069) (lf 138005219033144) (lf 1876069) (lf 1876069)) (lf 3293463)) (node (node (lf 9346855575561) (lf 9150359766565317345310) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581121) (lf 8855392024062220468288) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 747672309632122888) (lf 16040960235) (lf 16040960235)) (lf 3211625)) (node (node (lf 999886538786652302) (lf 8264916056523206393896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130856783577290) (lf 9372081028500401651824) (lf 130856783577290) (lf 130856783577290)) (node (lf 16443662547) (lf 747678906701889556) (lf 16443662547) (lf 16443662547)) (lf 819747502097350696)) (node (node (lf 128104447402121) (lf 9371810775139363586092) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810635) (lf 137998641971220) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 135251071254566) (lf 2039929) (lf 2039929)) (lf 14227767363))) (node (node (node (lf 11208302727) (lf 12885426192) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508503) (lf 139650057355316) (lf 65424767508503) (lf 65424767508503)) (node (lf 15906676901) (lf 138002668585030) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 3556941843) (lf 9150395795362336374814) (lf 3556941843) (lf 3556941843)) (node (lf 117111478853765) (lf 139651399532616) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104396091565) (lf 6124958620587021942796) (lf 139104396091565) (lf 139104396091565)) (lf 3277175)) (node (node (lf 88255274414891845003001860) (lf 9150404808059149271080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131956429430984) (lf 1044920334828765192) (lf 131956429430984) (lf 131956429430984)) (node (lf 136905641320661) (lf 91269531746326) (lf 136905641320661) (lf 136905641320661)) (lf 954870334929666092)) (node (node (lf 1351139264859242508) (lf 8265105209906579554348) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 794717) (lf 1130511268676403222) (lf 794717) (lf 794717)) (node (lf 2089211) (lf 16375513144) (lf 2089211) (lf 2089211)) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 810734797835190288) (lf 1204359) (lf 1204359)) (node (lf 1071952929991475342) (lf 7896026214343152943150) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843297) (lf 137999849816102) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 15838576710) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 900812293645844612) (lf 1144030862041055248) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11511308765289750364200) (lf 9298059833138968330294) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16577781927) (lf 1130538761970434152) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 10671546515) (lf 117658348077086) (lf 10671546515) (lf 10671546515)) (node (lf 4899528713) (lf 131956428636256) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 1098955282677432332) (lf 16175194287) (lf 16175194287)) (lf 116561319460880)) (node (node (lf 88859811120685952352403462) (lf 9371900844932887904296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761367) (lf 1130533258238197772) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 882795691481956388) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 963877534721294388))) (node (node (node (lf 4630618117) (lf 783720896249823248) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 136351119769646) (lf 12282405043) (lf 12282405043)) (node (lf 1876163) (lf 10402447416) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 94567463469188) (lf 7822176178857304195102) (lf 94567463469188) (lf 94567463469188)) (node (lf 16980091061) (lf 8265042170506912530496) (lf 16980091061) (lf 16980091061)) (node (lf 136904835899561) (lf 6124949611188743929864) (lf 136904835899561) (lf 136904835899561)) (lf 3539291)) (node (node (lf 1237129) (lf 8855446048566051340318) (lf 1237129) (lf 1237129)) (node (lf 127557309112516) (lf 9298239993616737894484) (lf 127557309112516) (lf 127557309112516)) (node (lf 132507192107241) (lf 107761669537806) (lf 132507192107241) (lf 132507192107241)) (lf 954870333990141982)) (node (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 8120967255) (lf 1062934733740933134) (lf 8120967255) (lf 8120967255)) (node (lf 140204310421687) (lf 11140530214) (lf 140204310421687) (lf 140204310421687)) (lf 963877535526600768))) (node (node (node (lf 1006706695) (lf 1008905279020367888) (lf 1006706695) (lf 1006706695)) (node (lf 103915996881045) (lf 7379517383576880857140) (lf 103915996881045) (lf 103915996881045)) (node (lf 7047258149) (lf 1130517868833275972) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 1224988445433233416) (lf 95668115193886) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 565315) (lf 8265105220901695832128) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 9127264264) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195245)) (node (node (lf 15033958558) (lf 95668786282536) (lf 15033958558) (lf 15033958558)) (node (lf 130856783577230) (lf 698136016694919176) (lf 130856783577230) (lf 130856783577230)) (node (lf 9224480056519836713138) (lf 107762072190996) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 11275624488)) (node (node (lf 15637749897) (lf 9371846803936382615596) (lf 15637749897) (lf 15637749897)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 13153894456) (lf 66528440295481) (lf 66528440295481)) (lf 15033720928))) (node (node (node (lf 747680011046158471) (lf 13422362640) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 135801968320663) (lf 9298122882434240004148) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 138004547862598) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 14295408787) (lf 7379517371482252951582) (lf 14295408787) (lf 14295408787)) (node (lf 1026930679425286276) (lf 9298113886230101524552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994218402152620) (lf 7674512144379207122956) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3391869)) (node (node (lf 125905692598437) (lf 7822320299542938452008) (lf 125905692598437) (lf 125905692598437)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 134706483601589) (lf 107762206408726) (lf 134706483601589) (lf 134706483601589)) (lf 11678277678)) (node (node (lf 12684992677) (lf 8855446056262632734764) (lf 12684992677) (lf 12684992677)) (node (lf 15101305045) (lf 1062934734277804054) (lf 15101305045) (lf 15101305045)) (node (lf 68727329366109) (lf 1107993268392083524) (lf 68727329366109) (lf 68727329366109)) (lf 1080980471888609364))))) (node (node (node (node (node (lf 155655) (lf 1117010368419266646) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 6510338135) (lf 747687708499165220) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 129755526299716) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 40134926016521) (lf 14227767312) (lf 40134926016521) (lf 40134926016521)) (node (lf 1107986125593821334) (lf 9150666023434607001652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7986864231) (lf 2056262) (lf 7986864231) (lf 7986864231)) (lf 3211577)) (node (node (lf 117110136283269) (lf 9150404802561591132190) (lf 117110136283269) (lf 117110136283269)) (node (lf 12027736542807803314182) (lf 9372026963314640552008) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826572574827) (lf 6125057699778824273932) (lf 69826572574827) (lf 69826572574827)) (lf 3408255)) (node (node (lf 125905692565637) (lf 9298059825442386935848) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704818709) (lf 698136016963354636) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205941) (lf 1107967979624644630) (lf 136905641205941) (lf 136905641205941)) (lf 1008901984982138926))) (node (node (node (lf 1597579) (lf 1080950779503951888) (lf 1597579) (lf 1597579)) (node (lf 16174669993) (lf 9371765740242601426990) (lf 16174669993) (lf 16174669993)) (node (lf 843877) (lf 1130517866820010022) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 129756331606096) (lf 3260675) (lf 3260675))) (node (node (lf 13624270987) (lf 1135030259721961488) (lf 13624270987) (lf 13624270987)) (node (lf 2056381) (lf 8855392018564662329398) (lf 2056381) (lf 2056381)) (node (lf 66528037642281) (lf 1130537662727225452) (lf 66528037642281) (lf 66528037642281)) (lf 3293511)) (node (node (lf 14429708439) (lf 139648580960286) (lf 14429708439) (lf 14429708439)) (node (lf 7047028805) (lf 138554572243056) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 129751768203276) (lf 17114718383) (lf 17114718383)) (lf 136347495456784)) (node (node (lf 6715398561535624495238) (lf 9371954888128416448552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 135804116164759) (lf 1130484879860072462) (lf 135804116164759) (lf 135804116164759)) (node (lf 113038991888536552793096246) (lf 107763145932836) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 12214362166))) (node (node (node (lf 10000343173) (lf 810743593928343568) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 9298113871936450363438) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1892515) (lf 138004279394360) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 9961448974183116652550) (lf 9371702681051725103134) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1040449) (lf 123158187999296) (lf 1040449) (lf 1040449)) (node (lf 136904835670185) (lf 675614715594063880) (lf 136904835670185) (lf 136904835670185)) (lf 3490145)) (node (node (lf 1269899) (lf 9298239963929923944478) (lf 1269899) (lf 1269899)) (node (lf 1925323) (lf 8855446079352376918102) (lf 1925323) (lf 1925323)) (node (lf 16175177961) (lf 1098956382189174798) (lf 16175177961) (lf 16175177961)) (lf 1080971123556745246)) (node (node (lf 10920940888539839889416) (lf 8264961094718503436332) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8120967241) (lf 1130485979774369812) (lf 8120967241) (lf 8120967241)) (node (lf 135805189939383) (lf 1062940778772873254) (lf 135805189939383) (lf 135805189939383)) (lf 1144019869408149568))) (node (node (node (lf 2617368583) (lf 12214255632) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574676) (lf 8265006135112823734324) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6778560549) (lf 1071964473856475204) (lf 6778560549) (lf 6778560549)) (lf 3178789)) (node (node (lf 12013707411) (lf 9297942726354516951070) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 9150666030031676768320) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 1044909887320539144) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457393)) (node (node (lf 1400995) (lf 7379508369780556333096) (lf 1400995) (lf 1400995)) (node (lf 62127843385361) (lf 1130494775062216712) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528305913909) (lf 1107966880113016852) (lf 66528305913909) (lf 66528305913909)) (lf 1135014319756378152)) (node (node (lf 11745452171) (lf 136350985551916) (lf 11745452171) (lf 11745452171)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 135247849635896) (lf 136905775554793) (lf 136905775554793)) (lf 16643981379)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144046257687216240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 8264952088618760306734) (lf 11745452175) (lf 11745452175)) (node (lf 1843423) (lf 137999715713060) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 1044949469739221062) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9740205152083120300038) (lf 16643981328) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 35737953558569) (lf 9372080995515052818484) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986798631) (lf 1130534362313244752) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 30238650327047) (lf 109961766567966) (lf 30238650327047) (lf 30238650327047)) (node (lf 44535120453701) (lf 131955623329876) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 7674593209172499939340) (lf 16175194347) (lf 16175194347)) (lf 109955994902544)) (node (node (lf 8412490009117514285188) (lf 131952670539816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 134705007206597) (lf 1130494775330652172) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 129752439291926) (lf 139104664330421) (lf 139104664330421)) (lf 1144009973803499566))) (node (node (node (lf 1089541) (lf 819747494782369808) (lf 1089541) (lf 1089541)) (node (lf 16174817453) (lf 109962840309806) (lf 16174817453) (lf 16174817453)) (node (lf 942183) (lf 1130533259983028262) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 130857453863016) (lf 3482023) (lf 3482023))) (node (node (lf 1140957189) (lf 1144052852273938448) (lf 1140957189) (lf 1140957189)) (node (lf 1400987) (lf 9150593966940080570422) (lf 1400987) (lf 1400987)) (node (lf 108807751488355205487591464) (lf 1108016360619688046) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244369)) (node (node (lf 100615985488019) (lf 9150539910550412492830) (lf 100615985488019) (lf 100615985488019)) (node (lf 5436416009) (lf 139654889193596) (lf 5436416009) (lf 5436416009)) (node (lf 62129856946257) (lf 82472901722126) (lf 62129856946257) (lf 62129856946257)) (lf 878294296917508126)) (node (node (lf 8486322024707295297670) (lf 6715398563727063498796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135254360342678) (lf 137998239203342) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204444672231) (lf 1107975676206039076) (lf 140204444672231) (lf 140204444672231)) (lf 1080963977066709046))) (node (node (node (lf 11074117765) (lf 1008901980485435408) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 9150593962542034059310) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990851) (lf 138004682096696) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 11745222791) (lf 94568603549726) (lf 11745222791) (lf 11745222791)) (node (lf 385055) (lf 139650862661696) (lf 385055) (lf 385055)) (node (lf 9150666052579047833768) (lf 8560027915313891016712) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195235)) (node (node (lf 1288081172555022350) (lf 9372080983420424912926) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 16040845521) (lf 9372063005305799114848) (lf 16040845521) (lf 16040845521)) (node (lf 1990771) (lf 127552879132686) (lf 1990771) (lf 1990771)) (lf 774711505823563816)) (node (node (lf 128104447402149) (lf 7896071249239915102252) (lf 128104447402149) (lf 128104447402149)) (node (lf 1558297154291384394) (lf 85222083723284) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9150697582724241866934) (lf 114360350015526) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 954873085252239432))) (node (node (node (lf 4765048839) (lf 1116992771199516688) (lf 4765048839) (lf 4765048839)) (node (lf 3825655847) (lf 123157382692916) (lf 3825655847) (lf 3825655847)) (node (lf 15638241445) (lf 13154607172) (lf 15638241445) (lf 15638241445)) (lf 3326245)) (node (node (lf 14161436819) (lf 7896017198347805163550) (lf 14161436819) (lf 14161436819)) (node (lf 11953940559313576148996) (lf 131954818023496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127639725) (lf 127552476479496) (lf 139104127639725) (lf 139104127639725)) (lf 3277173)) (node (node (lf 29139809902597) (lf 100066832859176) (lf 29139809902597) (lf 29139809902597)) (node (lf 16174948553) (lf 1130511267736879112) (lf 16174948553) (lf 16174948553)) (node (lf 112434528969722038816768052) (lf 738672806958759958) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 11544059948)) (node (node (lf 59926403915789) (lf 8855392013067104190508) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525)) (node (lf 16712122600) (lf 15570108472) (lf 16712122600) (lf 16712122600)) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 1144052856904466556) (lf 1335429) (lf 1335429)) (node (lf 16040452239) (lf 7084369475098456277038) (lf 16040452239) (lf 16040452239)) (node (lf 2089183) (lf 11007123492) (lf 2089183) (lf 2089183)) (node (lf 140204511772910) (lf 1071984262045827142) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 11342520453) (lf 1080980466318344208) (lf 11342520453) (lf 11342520453)) (node (lf 66524816023605) (lf 7822320307239519846454) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 10256777044238822162438) (lf 9298059819944828796958) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5436416071) (lf 131955757547606) (lf 5436416071) (lf 5436416071)) (node (lf 132507192058031) (lf 76970512023564) (lf 132507192058031) (lf 132507192058031)) (lf 548880)) (node (node (lf 30239724216359) (lf 7896161319033439420456) (lf 30239724216359) (lf 30239724216359)) (node (lf 1098999269653364884) (lf 1044920335097200652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618382004) (lf 747687702794911780) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 900818892459933748))) (node (node (node (lf 4630585349) (lf 1116985074618007568) (lf 4630585349) (lf 4630585349)) (node (lf 131954281660588) (lf 117659421818926) (lf 131954281660588) (lf 131954281660588)) (node (lf 1892581) (lf 16845684774) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 134156257230956) (lf 3178761) (lf 3178761))) (node (node (lf 9463480452) (lf 7084306415907579953182) (lf 9463480452) (lf 9463480452)) (node (lf 12953559213) (lf 9372080996614564446262) (lf 12953559213) (lf 12953559213)) (node (lf 136904835915945) (lf 16846323828) (lf 136904835915945) (lf 136904835915945)) (lf 3293529)) (node (node (lf 7896026205551422750854) (lf 8855401012569777553438) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 114912455598217) (lf 9371909876321398472788) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657386792662171728) (lf 78070023651342) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 10940039198)) (node (node (lf 57727112241189) (lf 8855220876281263800364) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839167561) (lf 936833944174329870) (lf 5839167561) (lf 5839167561)) (node (lf 136905775440055) (lf 134151425392676) (lf 136905775440055) (lf 136905775440055)) (lf 12885450816))) (node (node (node (lf 13221798021) (lf 1144009971319816208) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 9372026949020989390894) (lf 99517816152213) (lf 99517816152213)) (node (lf 7315726437) (lf 1269816) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 44531361898509) (lf 9297933719155262193694) (lf 44531361898509) (lf 44531361898509)) (node (lf 21475369016) (lf 9150539929242110165056) (lf 21475369016) (lf 21475369016)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091)) (lf 3228009)) (node (node (lf 1581215) (lf 9150359772062875484200) (lf 1581215) (lf 1581215)) (node (lf 122059750981774) (lf 9372081032898448162936) (lf 122059750981774) (lf 122059750981774)) (node (lf 16443662515) (lf 81368558534676) (lf 16443662515) (lf 16443662515)) (lf 864783498371137576)) (node (node (lf 11342749833) (lf 109962706092076) (lf 11342749833) (lf 11342749833)) (node (lf 2056413) (lf 1044920335634071572) (lf 2056413) (lf 2056413)) (node (lf 8121147509) (lf 107756837699640) (lf 8121147509) (lf 8121147509)) (lf 14228676692))) (node (node (node (lf 10134610055) (lf 954868679756480528) (lf 10134610055) (lf 10134610055)) (node (lf 100617327796375) (lf 8855392017465150701620) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547845) (lf 127553751547974) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 5704687637) (lf 9297969747952281223198) (lf 5704687637) (lf 5704687637)) (node (lf 125907571875973) (lf 7896161336625625464904) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104127590573) (lf 6051198665889813790732) (lf 139104127590573) (lf 139104127590573)) (lf 3449251)) (node (node (lf 88255274414894044026257412) (lf 9371765736944066543656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320629) (lf 82468070162454) (lf 136905641320629) (lf 136905641320629)) (lf 1144021519279570988)) (node (node (lf 11611234469) (lf 8855401020266358947884) (lf 11611234469) (lf 11611234469)) (node (lf 8389369941) (lf 137998776188950) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 936856480001867844) (lf 2056435) (lf 2056435)) (lf 963886879429279828)))) (node (node (node (node (lf 1335431) (lf 819741997224149008) (lf 1335431) (lf 1335431)) (node (lf 11745468585) (lf 8264961095818015064110) (lf 11745468585) (lf 11745468585)) (node (lf 1585320401457348688) (lf 882796796832153638) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 1108016358136594502) (lf 3162371) (lf 3162371))) (node (node (lf 1138699) (lf 1117010363385823248) (lf 1138699) (lf 1138699)) (node (lf 11511308769138242404392) (lf 117659958689846) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108016365787996326) (lf 16846225512) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3162439)) (node (node (lf 12282159251) (lf 123155906297886) (lf 12282159251) (lf 12282159251)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 9395699724) (lf 17114718443) (lf 17114718443)) (lf 117660831105040)) (node (node (lf 100617059377319) (lf 9150548923247225389096) (lf 100617059377319) (lf 100617059377319)) (node (lf 7986667591) (lf 1071941932861472780) (lf 7986667591) (lf 7986667591)) (node (lf 2023543) (lf 1044925280483213348) (lf 2023543) (lf 2023543)) (lf 1008913530995081268))) (node (node (node (lf 2483200005) (lf 11543085072) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 138550143057966) (lf 12148170899) (lf 12148170899)) (node (lf 1876131) (lf 16844898360) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 11543879812) (lf 8264898036627138740254) (lf 11543879812) (lf 11543879812)) (node (lf 16980091053) (lf 8855337980866691924032) (lf 16980091053) (lf 16980091053)) (node (lf 128108474212521) (lf 76974940848136) (lf 128108474212521) (lf 128108474212521)) (lf 3318163)) (node (node (lf 1220745) (lf 9150593953745941037086) (lf 1220745) (lf 1220745)) (node (lf 114362699776136) (lf 9372026969911710318676) (lf 114362699776136) (lf 114362699776136)) (node (lf 16175194349) (lf 936826793187917838) (lf 16175194349) (lf 16175194349)) (lf 963877533244899358)) (node (node (lf 31338833158153) (lf 7822230229749414133804) (lf 31338833158153) (lf 31338833158153)) (node (lf 8120885321) (lf 1071941932995690510) (lf 8120885321) (lf 8120885321)) (node (lf 135805995245751) (lf 882796791127900198) (lf 135805995245751) (lf 135805995245751)) (lf 1008911880586788928))) (node (node (node (lf 1543577607) (lf 1116991671687872528) (lf 1543577607) (lf 1543577607)) (node (lf 134702859460757) (lf 7822239241346715402292) (lf 134702859460757) (lf 134702859460757)) (node (lf 7852630117) (lf 1044942876092203076) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 1225023080250851340) (lf 7822203200455068467230) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 581699) (lf 9150548936441364922432) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 882780298453483528) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 303139) (lf 7822203205952626606120) (lf 303139) (lf 303139)) (node (lf 130856783528078) (lf 1130484879457419272) (lf 130856783528078) (lf 130856783528078)) (node (lf 2007157) (lf 936830091722801172) (lf 2007157) (lf 2007157)) (lf 13087604776)) (node (node (lf 1044928033423917192) (lf 116559775957036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 8121147449) (lf 114354578571320) (lf 8121147449) (lf 8121147449)) (lf 15033172035))) (node (node (node (lf 1122313) (lf 954873077803057168) (lf 1122313) (lf 1122313)) (node (lf 100617260679318) (lf 8855446060660679245876) (lf 100617260679318) (lf 100617260679318)) (node (lf 7449944167) (lf 130852286480454) (lf 7449944167) (lf 7449944167)) (lf 3506477)) (node (node (lf 117110136283283) (lf 100066161770526) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412670170696942895236) (lf 9371900862525073948744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135039063399415980) (lf 8559955859918876213260) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3416479)) (node (node (lf 99517145063557) (lf 7896107275837910876200) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 936831191234428950) (lf 139104933028069) (lf 139104933028069)) (lf 11677491246)) (node (node (lf 11611185293) (lf 9150593961442522431532) (lf 11611185293) (lf 11611185293)) (node (lf 16980386013) (lf 1130533258909286422) (lf 16980386013) (lf 16980386013)) (node (lf 208915598835804) (lf 13153910852) (lf 208915598835804) (lf 208915598835804)) (lf 1117009268907638868))))))
set_option maxRecDepth 524288 in
private def p22963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204041806300b6054410c8d830426034c1a9834d06a2004c0118147027204dc13e82771a5a193470f8e171902378c2ee86e08c9b016c6968d5b190630fc5ea8c790bbe19326adc05b1a5a0acc3708d670bb6177c6f04d2d82ca125c0e981aa8c9b05947498e9f18b6303c23d81cb1b9206441c182490c991b86004800105660b646968daf1aca356c70f8e171b5a358c3708de29ab7359c70d8d5b1bd135960e581fd0465356e24385ef001200047338db108ba12b436a86250cd205d4124824d049635946ad84770aaa0e342cc4d679bce359c6cb8e189b5f152c0e982389b2f05947498e9f1bfa36bc23d81cb1335361e19a89669b070204041806304260d4c1ce8165027204b474d8dfa8433029410c80d29aff11ac2654d6f801600047474d558b1217b2699c23d050134b66cb83ec933707f40c746e189021b82366ce990d0d1ad631486b50791193600380010c9a0a72337c467001600041c3824b05e239fc14e461d8bea1872285c6e30d110e9e13680db0102020c02f806100c6017402d800900020e9c6bf8d2d1ae6084c0b281af034e10dc220847d093a125c0e58d871b0235bc6bb845d0bba12b436a86250cd205cc0f681ef1d4a360a1d3c26d01b60204041806100c6017402d83a71a7e370c1098165035e069c24d8497039604e47088e0f1b52377c74f8d5e874f19bc136806100c6017402d850b1b7e308c6998c2505ca054436680d3069a0d4409c80130046355409b83a70a960cd42368e951d4d0e9e1ce806100c636e402e8d3306a20d346128c23010201fc6e285e51b8e0fb41d383771b9211dc23d8dcb0bda077c1c4899a9b930b941804dc780c2018c6dc8dc50bca017469983531b920b94040807f1d3a3a2c17d83011b8e0dbc23b847b0a5a372c0ef838913313a76041806100c60e0c1c78e6d049e372a366c06100c6142c02e8d33041e05446128c2304da016c1a683510d9a04dc07580ed05660fb416c8d9788460572366c06100c601742858d330cde36fc0658351069a085c6e482e5184a308c040808300b604e40908d551b723aa46cb824b0d9a37142a5833508da3a5474e4ea985ca058c02b802c9d4f0bfc1bb83ec8a1719bc13680810106018c02e805b001200040b2850b035e069c21b844108fa127424b8dfb1a9235040e58d311a6e11742ee84ad0daa1894334817303da07bc6a18ea58a9213f26fdc16500b606bc24b849b093a069c0a880d306a204e40098023026e0ea41bb8ea51bf637e46ad8dd703963a7c6d24ea5888a10dc180450b80c601741038213042a142c6a24ea18102020c031805d00ae01546988e9f1a55142e0b2826d0102020c031805d00b604e46958d371d4606b421b8441093a125c6a48d410bbe142c6a1854909fa08047504ea38102020c031805d03a6072c6a08ea19a623a7e12586cc8c9b03e432686869d3b0fb41bb82f88d9b0024000847f0bca11743664e9788da0be2746c47305f13a2e23983009cdb001c0008e6c8c9b1bec3264bc1856a0572378c62b0de12efe5e08bbf07d91b8622e824b0d9b12b40ba86219d321b522d1c47b00ae0bf2285c4870016002422b852d09a612b436986210d9a1b8421a85a30a15361635f869a8cdf3a2c1368d8501b60204041806100c6016c6e18ddf02ca06bc24d84971c2219bc7074d859d1609b4040808300be0184031805b1d1a35cc0b281af093a126c24b8d871b0a360474b8d769d1b0204041806100c6016c09c8e8d02a2034c011802506a604dc1ce8dcd1d37016c0038001035e069c24e849703963a6c6f08d611c3236ac1c385df049639b607c8e6d07913a6e004800108b6399c70f8dad1ac6378c2ee824b070e0f240ba86b31d331bec3344e678cde379c2ed8e669d2f17747334e8d8102020c030806300ba016c6998d2b1a6e05940d783870936125c6a28e8d1a81039e07382b29d1709b402f806100c6017474b8e8a8cdf1794733462d8c5a19ba74bc1391d2e01840318dcc9d2f0204041806300ba016c0b28215042635146958d37070e3a346a0849703a606b274ac42306e902a60a380a89d270e1c7464e91841a0aca746c00b0002116c23f85e51d193a3e22d8e8d895a39941784e8b9a5a084c6b94e898dc61ad2360c24f14f119861fd83f5140118d633086350d82107a743c5f5035e126c24e861c9d0b12740d64e8382ca06ba081c0fd020600b273ace75083d3a062fa84170a4e186a73fc6950df61a1a733c47f1ccd39f622d84610a75193e371864e8dbf1bcc36f4e6d9cda193273dc5f30c1939e637d86949cef19243614e758dfa1b0a739c69b0d7e19b2738c3c91cdf1a54736c6fb0d6539ae34186f70cb139a60ab8ace8c2f17d430b4e678016000422d82ef095a399634a86fb0da928a616382d114511c0634186f70e01398e24a84c889a310dc2e544cf899e10dc2684e618cba1c0a373c4990b9518be31786e69cbf059c0b482b29cbb0fec72dc5650bfd195e34686498dfe195a318c6310c911c4e17382e907d91c463898711005939661fd84e50c01395e11e8e5583c20aec1594e5387f60522728c6fd0d19393e0bc82389c9b0fec2ff4e4b88ee0bfa347c6f90ce118ce319868e9c93188436684349c8f0ddc1cb46fd8dfe1bf232ec6310cb939160588e438296037c720c6570dfe191271fc9e70162223a71ec3f50291) (q (ReplayFast.packedGroup 6 0x3be6016844503553bde1bb83a89deb04740164c73864e31ca12dc25b05653bce03a816503a2084c0d54ef187aa0d6a777c07501393bb60e8809c9dd7384473783ca9dd314b42544de3864e378a773c0411bc53b9626a84f89dc711cc75a46778d1619da75bc1bb1d6d0bbe01e82ee9dc3104c30e4c73808219347328de28bbb06ec2ee808f18e612b2742c16504fa3a1276fc1fd0d413b761f183b29bc70b7422d8de29d730b7c75c40ed8aaa0fb4076838085e30b74178419b82c2066a75bc161090a3ada76dc2bd05653a560b08ea504123a5276cc0d5011506be03d816504fa06ba76bc483060d3b5622c85e11b053b4e019808c9da3032c0164e138906384a368c5270c3910d633b84350d161b426d7c06b1b5d1bee0ee854309991b7637d86dc86bb0b94236804b05f90d661ac83dd06b9194e0dc82730c56023a31dc6530dc618ea767c0e51d9b0e1c02080f89d97103c2124ebd9d7a3a92764c46909aa14f427e4ec7884e0c1a762c63f0d161aa4182469f80661a7a761c2bd04c53b061388e9c873716e4142439987320f4c1cd4eb380de3aca75fc5b9075d0bfe17282fe9d7b031c32186a29d771254265469587c60f741d440918d2a1bec03780909d730e84184442d885a109c75bc27103353ad6172805105f93ace7498e67011f058404746b38d2a0e1c37d86b307953ac607281169d5f084c6964e679cce1a9a756c06101193aae02f808c9d4f10441f643b18ca61b8c1d84e7f80c21a7e69f8e7f0d3d3a9624483069d4716a42294d4380c63a4a640c1d30a8e132a378c27905651b3e37d86cf086906b60b281ac8d371bc434d448f99020222048c6a11a7d023e2478d428003023c00080909d4307a41594c8199021a5274fc0371c213a760b0849103353a6e16f81610922066c184826d073a173a74ac6a71cce0662749c2df091a0e7c1844e8f842a34b26fecdfd011939fe37c86370119399e35f86749c9711242944e1f840602e270cc4570959385e2568e13860e1a243694e1185ba118c1c282f09bfb18fc34586a9060d0c1616f830487630b7c3528304875f0ebc1ed83b09bf70ddc1d64de3870e0bc26efc2e51c95372e0268d489b8f0b7c18481131b5a1a926e1cd8300c61b6c046863d8d7e18f2328c15f0ca136fe2c982410a05190e37986429b731144221821300f206aa6d7c16101ca09c40cd81170ce636b6371865284d705fc083826984d60a841344da988220ea26cbc127082a0eb230ac4170a3218526c3c3d707a218622cec5b30c2d165e0b1804f0315140e2ce843b0b2d13fe281843909fd19f6374867c814f0d741aa80a701a5360e24184ac9aff11ec0c94d678aa616526b2c437087214a26b1c0a301a5174605180b88b9b173422185d09abf05940d7c49d035d0c0617283fd0601356e2e585c904fa0eaa6a4c0a3016d351e0a380b686f30de42ae46ed8df61bb26a2c16703c600b25eac06317a9350e139819a9a83007c2294d3f89220c1e16f83069a770b7c03783089a6f19ac377c6e30ddd34c611e82b29a57059424d8452814b01c405246698cd2320637d863898e71a3c3694bd585be0c1c0458bb38d3e1be431b499b8926132a4bac15f1ce605da370c2dd05dd0c0e16f83028d131be434f467184e625b20b9c15f02e515562fb85548cdf0b7422d832305dd15562aa83ec8ca3092c22e803f02e9193622d8327095918d60b0806b04e20664315c29d0ce21be434240a583c2029406946298b1e182a30dc127082a055205fc41b0c3502ee05d8013017d18962fa84130b8a1862311c5f50b5218622bcc58b0af2114a306c5f50c3517661c48148890f17e420b851f0c350e9e2f9860b0c1a154c2388452871f015417d41fd801e1894311408388de073c26640098012017c0318d88804718ac328400981b60204041806100c6017402d8009000207f469f8dc302a2084c0b2821901a634b401183491c1e0e3c708849b035e06ac13e81cb1bbe384c6d484810bba117425686d50c4a19a40ba824b0272357a1c7c05b1a5a383c63a8c730a0a0d542088137027209dc6af8ddf05663a7c16c8d651b5107f6030806303fa37321c6c38d071e0fb21a8c41d02b90a7e31a814e83fb018c02e805b02ca0d440fe8d45042a126c69681af0356350413e8d371a9212042ee829e83fb018c02e83510c9a09f469b8d4903fa17542ee85d91a82351c2a5849703a635fa0fec35100c60174326827d1a92121c69b827702ca0e9c02d81fd1a5a0a7c6a081ab086e18a20fec05d00c634dc13b8bb5176605940cf81fd1d2119361a8866f06a2059402d864d035e069c23e829e8c9b018c02e8351074e34dc02e8063027234ac0b2805b0c9a3504751849703591936250806300ba2ed45d981650102020c02d81391a563a8c3268e9f035a25d47488d31088612742f680eb04b2091a337c16500c6017402d81391a5634dc2ef8ea31d0a3522314c06300ba2ed45d98081010604e46958e930c9a3a7c69d82b31a623a840fb818e853f018c02e805b1a5a35041d380810106002400081cb1a6234dc22e84ad0daa1b6431286290cd21a240b9829f03da07bc16a82370a92350a0fec2d900c601745da8bb30102020c09c8d2b0c9a35042a5823b1cae07f4698866f0496361c69d464d8102020c031805d1d263a7c69d8d311d4211ec4cd4351874e) (ReplayFast.packedGroup 6 0x3efe0dc808c9e873d0c6a14fbd888214027ddc39f17653ee64ba86e096db2db402b804b16c52db65b6804918153a4e0a28147031e058c21e802c8c53100415e86288d6b0e7c35a8e9291070f041e188829f6f026404b88309f6b0ba41d54fb388e611c41c94fb18bf2136e26d83ec820f041c2c48398832709840c94faf89e213ac2294fad8af616342294fab87ea3e927d4c3f51f4f3e9473bce77083d192e32586ca9dbb104476e835e9f4b02c40a54fa3864a0c8c6774fa19c06338c1988e049b7f36fc131419388f2064a7cfc5b10826186230ac5b10c293e762d886d09f37067c1424f998a361832341c5c50d053e5e24e81a881e30dfc0784f95857239ea7c9c079034d1a0e096828284a71a0c12940a9869202a27c8c475031d3dde0798f769c97110c7254f8f882e18327c6c47503193e2e0c6847908ea183a380c5690e013e2628d859c89e7160c30541a5834a09fa276c4f309da114a6b9c7051ae53e1e2b485fe9f0b356c142417982f2098a7c1c23d04cd3e061ff860a9eff04141cb47018e0217fa7bec47705f93dee24d81a88d9f1b3c350437b86f603c27bcc37707553dde2af82669eeb04ac1d74f7389ea39ea46dc2d105a6236a380c70104a935ce2b18e4c99ab11e40c64cc788de0632662cd73198e01bc0368cc4998f35cc66a806b198d35ce02f806100c635ca5d9c061063a12440468bb3061139c61c380411ce20bc27b8c46f1edf01240c74f6d9eaa09343664f6b80863d547398e1081d303a40164edb89220662763c5990b2608f476d421b80f2086a0cdc6370d1e066a004c0090119066e24280611d8e0b240cd45418a821332782c38b1e09356e03c8d5a9ed312142f2864c9ecf00cc1948f329ecb013c0c74f6381221b827acc47b1eb105d633481749ec300440c845578aae091a7afc05308f209840c84f5d88f6015c6e44f5b842608d276cc03100ba3b62004c00900013d6602b82fe9ccb399437040f981f205d205cc04f01713d5e2338f329d6b11b419a8eb49bbf01546ef4f55849a11940ba4f538496259a7a8c315060d3d3e23386e09e9712247a54f4d8a960cd42664f4b8062036c5ea4f25820a099a366c6cd053903e679280f89e933c1c31b4f4783da02ca7a2c05d1d4a3d0e5d980889e83010412581749e7f01ac138819a9e7b11e40c8462180860c4c0ba86211b053cee11e82829e7304147234f37824203c279ac46f031d3a9e1bb8ea68c5b010c2338f3304961a7431681749e670e1c1784f3187420c5c1844f2f88f60642796c54b09993cae025833701393ca623d818e801f039400781169e4f07fc0c74edf8d5a0e8435ac6b50d493b3e07280a100720b7c76f86ac9903010416e80e519023b3a792c64f0cd53b9e0258339013902e605181ff01713b1e24281bd03313a0e03081bd1da5227e44f88a5076a226210dc21b09363a0a6adc21b1ab53ae6773866e8d5b01b475c46ab807a0dac35686ab1cf21a247634f23847a098a790c49d03553c7e12283789e3b07a42294f1b8722372270bc48308b6385a78cce6509513c5e2f284a88deb16241c940c3892611a429e84ca80cf124416f806702c2039402081fd01861bd278ac54313353c4e1d08eb09e2311ac24a85e709953c3e1ff86069e1b115c29984a89d6f01ac75b46b38d661a42785c4af1e131b4c783c6891a7d39be73782ec8cdf00f43374f0588c60bc2781c41902a93c061388ed49dff08c40ae4eef83aa3bba77ec38715d512c60e880751b8512be2588427095d3bb603a8eec9bbf0e446ef48fd917223f414989149df711b417e4c0f88360552474cc0d181e0fb2007cdad001d0a6614c8293051623d214cc907053223a2763cec70dc13b9e732845b09553b5669f8e679cce3a72760c5f10aa617ba74dc3db07c60d5a74ac26d0ba53a1e3548dc78cee06626e1c2151ab7126c0d546fb87a21bea640c64f001d1bfe2f28c728df70f541ab46f980de3a6a2ecc3f50bb103b638980ec8def12746ad46f580da371a379c31f1b850bbe16e82ee8bbb12142ee46e989123a52329c0610ca51b8e0b28e868d930c6c76a46c789261bea216c06b08591afe2348c808d7b01bc76046298be618a20b8c15f02e105de0af817682eb057c0ba42ed85ba0bb2179c2dd05e506760b0819c86130b7c184419982c20662185c2df06151a461938ee68ccb1a44332465f8d22197a325c6910c951a2e36486c68c831a2c320463f8d1618fa35bc6bf0d6d1a9e35f86a68cab1afc32a46798dd219e2323c6e90c8d1a0e37b86828c4f1bfc31346bb8dc61bd2357c6f30d5d187e37c861e879f1af41e746278d760f3a007c627001d187e30f800e9d4b01a47524e9d80de3a726a1c31d1a8535fe0b18d7e86f317dc1bc46158bea185269fc06f1a7d186e0a1861a8ca30704328438f85ca0e3a746c2e51d193a2e1728e8a9d2f0b9474b4083892e020a10cc079043103c60a280f08abb17dc2ae41eb82ce07aa30cc5f50c3106ae0b281aa835305940d4419382c6064a0c8c163032106360b1818c831f058c0c741a782ca069a17dc2e505f513762fc84dc8c1717cc30546098be61822303c5f30c0d091e0b4824687030ba41c0418b82c6062a0aac14302a9183e2f9860e85fb0b9417e42f985ca0be2742c07b1d091b4620b86d09d5f01e475740bf8bea02fa2d1c2e50b45))) (q (ReplayFast.packedGroup 6 0x179c35a8e3881f3023c64a800f0116322c63d833b16f20c340418c63194a3a7c34986891a8632a434e863f0d323a241c28063006e31242f18fbf011a0f2461681b107420432047c1630106318c007814507c20f641f38147011e2de463d80f9194a0e4c1c281fd012a04ec0168bfd1f6a3f420fec00f011e2de407c8ca50bc2020c6318c7b0906116c0b1830d028a0a94155814717b601047998c730d2606c434486ad17fa01cc016843d04ce064207cc00f011e2de463d84830106318c22d830d1892179407c8bdb18e639c40d881bb073e0e846168ca9021b3a145fe40f981363d7a047c08300fe12841a0800e81071be40458c8b001e0cdc5bc8335192a19dc0458c8b001e0cdc5bc803118f6018c19a8c9509060c346fe40678bca3122007c62d0106003c5de807100cd0216232825101f1003e041862d001e2ff4039806796f20c7463d400f801e0434041806718c602145c38b79173600e4047410d821a31ec0858c2d07c20aac1f383ab189209fc1d0827110d5003e31681fd16f231ec16f810d185a05840338c6300b62e1c5cd80a1027e31245ed83a104e2003a37ccb87173507f6086810b0c5a030403f807c821b020c0338c630c5a022c645807518f62de418f8c9508da125c0e98f4c810718b43b68c7b05be01ec5fe8079177a1be45bc808300ce318c02d8143170e2e6c01880d51db20284410870f106218e40d181fd021a21923b6c6f916f2020c0338c630c5a30b43b68bbd00ee2e1c63d8bfd173600c46d7476d985a1be45bc808300ce318c63d8491170e2e6c01880d517a91be604181430c5a016c1f083e700e201d40398bbd185a31ec5fe83ab09220e84356891111021aa40628dc68107019c631862d00b6020c5bc807100ea01cc5de8c2d18f62ff45c3813f02c212445cd8ecf17b5020e33b8083192919de0e28c48810706c40338c630116322c2368f4d092e2e52033c6770c5a0f841f3808316f201c403a8073177a30b463d8bfd075612441d086ad11021a84033808f827e2f6a041cc49011e30b40458c8b0df207140df8c951826152c04146f98c5a023c61680370cee016c04686370d1218b403d8bfd18f60f841f383a10d5a0eac241897f03a63252047c0370cee18b402d8c4903723efc31c86370c7a39e434786890db631ec74f808f1ed232946548c95092a154c2f386f88e2311bc2a581d9099919de1888c7a8c5b19dc64a876d18c60c9c45c8b9b0cee32543b68c630c5a1c445de8bb716f2035443e4bb78c5a1db463183d907ce011c1ca8efd17b51c460458c8b028e050c1a980d31942084c63d847f185a0c4c0378bb7037a06dc5bc8049182518b63b68c630cee32540a381430c5a034c63d821309060c4c616806f176e06c40de809d16f118b63b68c630cee32545de862d062631ea316c76d18c622e45cd8145028e1c4406a8b79013a06c40eb813f1892304c3168bda8edb22e45cd8677192a0abc0a282a5028e0b9475482051a8e00b463d831b0e2202c43b64bb7828e050c5db4d47828e05147548c130cee32540258b79038622e45cd814318f6120c18f806310fa03545de8bb781a6081c10983071d0e30b245ccc7b0cee32542418b8718c6116c0a380b7017600bc022804f03da2de46098063038605cc45c8666970f01446a34b7380c61a4c45cc6891ea119de5b9867716f207740cd46778116322c5b98eb518c6050c01b8b87066230b40308bb718f60c542488d3f11722f5435486770332081c0628d6317792ede0da8c13009e07fc7494b8796e606c40458c8b1d6a318c01b81d9182631242338b870cda36147b38bdb009a351a5c3c467028e05cc7a081ed17b6013405a4b7398f62e6c0a38143066230b4037849116e634fc35086a91cf219dc31f8b870332081c0698bbd1db22de40ee809d1f6e031445c4b8783622e1c5bc809d1dce04fc017804918c62f6c7ab8c1296e70c745bc81dd1dce0c44631433187d60f847578e8f06bd066e022809c81170fac1f0836106ae022c6098361033601c45bc8079185a06d463d8361033601c45bc808b182600d403b8daf17f9066e1f583e1028e050c7f080d28117022c5cd81ff009e051c05e408b86c23f7c5de808b1fca066c61681cb1fd1066e5b98b79170e2eda045cb7316f200c406d8c131fce325419881c31fda30b4030819b01153fb67ef8bbd1fd7051c0a180790426034a7f4c07916bb370c5ae4fe79fbe2ef47f38eaf18593f9e6098fe516e62de40da8bb69fcb2dcc1978b78976f2dcc5bc80610062036c5db808a9fc706d40454b739fbe2ef41b083eb07c22dcc7f0c21706a93f7e1b083eb07c23f760608356976f18dc3448d3f18f52e566168b87837231225b9c147028601c40694b5d87d60f841aa4b5996ba2d6406a80d716e52d665ac80d917292d765ae8b8701b62eda7a5c14302b90c6618c8f4a9a5713541558469018634ac2d682829fb711a42664fd98b620ea26d7c3a1176528762488dae920324040628a1c9faf10f421f802c9fab11cc025833705f93f4e1f083d907ce04fc09e8395179e0eac5f88c39187a0e1c7e8c3a10ff13f3e0a2814705ca012c0164fcd8ae615727e5c2a50556331c749805304cd2e2e01a80311715064e02981929f931c7c1da871c801300c4004430980c60c227e3c4d51a553f1617283409f87018c7e0c1bf0119) (q (ReplayFast.packedGroup 6 0x1aaa31cc3130c7113fe19984fe976f01847df4bad863a3f0a5cfc0691d790c8e1918eb88d670c9c3594b9b8626385a1f5c47f07d52e5e0dd8f68972b0ccc7414b9188da3d325c6c06d1e612e2e0208f32970f014470f47ab857a1eaa2d7c4170b5d2de60218f4e811f074c0474b7580de3b6a1fbc3f71f0d2db61948e9e8d7f125c35f48ed883223b2247c477091d2da602b8f2896cb076c7b8435d86720d725b1c0571afd2d761fd86490dfa05247bb8e4c95ef0af4082858f04cd2a5e0cf827e94bf0fe47d248ed81a2055228dc51b017d23a609a8f02917308f415d8e571c9e098a440c28f05ad219620d861d024a3e14607485b88361862410c5891efd1fde092827e8f57160c304479b8a3202fa3b6c3fb029516be29185af0c391c3e23782048df3197c38286008dd30dc421246e180f2357a363c51f08a519de2d78ea28c7300dc22d8483011a1bcc31c86371cf21a2417883b90611188601a845d0de513fe22d8e9f0bc23c62247c0551e350fae22b8ee886631604305406788ce010c03341cf80de1ba2087c04308ce05ca07cc0211a81019e3708e7302e501762338f40804739d4300400f801e03e402e806700460cc2033c05d0362019c02981cf08d208042a3810f0557110427e410f88d208040c685470996160c27f405d80ba06c4363862108d2151c24b84cb0556179c2478067040200447e5405d8c4206c43638c7f011e043c1f58feb07b20f841f38bbf061a0aac33b8b8b00b91b1e24b8dc3042a008403d8d2b0351017602e8b9f195e03547a14677811e0c347f583eb07c20f641f3806700a6080c0088e8f177e31fc6578bdf18ce313402e838703f918867f583eb07c214141af448f982a06fc62642ab80462e0a101c05700cd073e01181b1054a0aac19882670402331a07cc0f9001d043e10180ba81f3008c0e7810f01f21882087cb69021e2dd20e7c023039e06c4033820100a6013c008802f00ae370c37c85491eb62e0c33b86c7091e2e5c62f832901aa3d1463b448f80ba0ccc0e28bcf172230e434880d5091d1be60e781b100222d720e7c1cf16ea2d940dd8b688d8f31340e28c988cef2ee40e28bac866319dc5b18b6503662da20e7c1cf066119de33b81bf0372301a33bcc1b036a3022310cc450386302207cc1c501f10cc662281bd1835073e0e281b91851043e0e081c516c503e65ba81bf1821023e2a384971fb5008e09e813f004603e40d8810f0cee0ce404780750661023e1f083e7075606c4155827f0c42073c13881b3011e0e8404a86c6811f0fac1f083d907ce023c47446c7828a051c3d587ad0059073e1f383d9072a05140a38bcb1846073c60f4677836203e423483eb07c20274038862d8d8e0d7a310c1b117da06cc0478bea821f1884777810f183518865e78bf1028a0f841ec83e7028e0ce41ca8c39075630f40e7c38707421fe43fb80950059043e5f8806b02c22f3c1f083e7013a01c45d683ab187a0e84248810f1faa3b8c6208b91062e3b3a087cbcf07b20f9c1ca8c39070e0c4457b40f98362012c2a3810f01f22fc45e78c39183601ac1c380991fb6133c61e84950baa0c4435a8c52821f151c23484970132133207cc3e707b2012c1ca8045054a0aac024826300fe0fac1f0827f01f22fac5e48c0716da0e1c1388099152e0c4447440f987ce0f641ca814302be06cc5f68bcb183e2e34125838714be216c476810f015a3202011c0f90092008c0e78c45182206cc61441cf839e07040dd8c06839f30240db8c1a80470114024804b005e008c0e78bf1179e12c4626847f009630e40178de3064e1a4c34486ad1879073e024807f03822fac5e48b6d08b617941938e7107423032011c2a50556098c5fc8bd7188a30445cb80e50496317c2338bd707b20f9c1ca8ecd070e008c42d866d016205da07cc1b1028a0a941ec82ab07ce051c07c8bd7188a023c1318c110366092c614816500ea3f3c0168c5f072a0e1c3cd410d867a027207cc1b1028a051c04780f9038206dc60d816500ea3f3c7e9802c81f30fac0a283e107b20f9c0a38beb179230240dd8c0702ca01d47e7802d072a302c7da83871fa223a2047c04900cd022e2a3846909f9020e0a281471fad019e1008f90801f022c645800f011e304c07c8b790676325403381c11891019e007808b191603e45bc8c7b067632540418c63011e304c233830d021a39e436a80671b050436007808b191603e45bc8c7b067632540418c63011e304c2338043061a05141788f3307062f6c0238109049231242f2862081f331ec0418c63011e304c021800f061a03e47e18c4881f3003c03f8083068231ec631808f1826119c021830d054a0f6431c86371cf21a2474f82f11a8632941c18ca908d6154c2f3862c811f31ec047804916f2018c0298bdb009e2e6c017808318c6003c18683d907ce0e1c1a0839503b2262407c808901aa2ef47578b9481f3022c645808f001e012404183410a9607642378c6300a62f6c1c38b7900c600bc18686390c6e39e43448f051a863294654810d1d75023e0418c63001e0c340458c8b011e325419d8b7918f600dc03180f90cee3d7c0d881cf011a3d246164677801e0c340478c950116322c63d833b16f2018c07c8bdb0106318c1c3810d07ce0f641ca846f054a31240fe8ca90aa618b673d859283fb177c35a410d8baa) (ReplayFast.packedGroup 6 0x3f0c0d182bd0b06182c7a080bb07de1eac26f86290baa17ec1248fe50eca3474611816b006a119413481011d1634541948e11070a1a643778570984707d433f865d1f491d967f28fc303460af42c1860b1e82308c11f816907de0f541e887ab09be1d0478d867d03ea05ac0df82690eca04040678e8306bd0d6e7e181a3057a160c3058f411fca0fbc1ea83d10f560d6c78dc65b1f490d6e32380e301ba0d840608e8306b5385e1148740955b3a84024826293eb01ec10e4941977e27d20d1caad0346055c5568941155a1d041698e16955b3c6c3a08c4d15593f3e0dd8cd89e3705743a082291f8624f47408fc314070b4c5014c239846099423785f0969b11bc2358268955b3c9c0ab8aad1e35280e5a68a02955b3f0c3a08229155a055c165893c9d37104474d4fcb89663f3a7b2c1e701513a9e1a38ea69d43098c0a9818e8a4b17e475041338a421494229412f826604bc0164bfd8bee2ff2026c04d009e09a24d2c95518ce2692279c2bd09e53d0605889e29deb0d8479944d18aa613442c941a383462b8a631c7dd0fc200b23e0c1531eca098a0a9c26308f2099a076c15301d91efe282860c8f0f099423a8c228e833f0c3c382bd0e8218a430484df13c602c43c4c78903e7318c0f946e382021b8a3c3cef50e823f0c3c38ae313a22f2c058865b0cfa07c40b58269020203ec3df87c11f9529362d982828f0f3f0c3c38a4d02ae0b3c49e4a4d949a29423c3ce1f0f0d3af626085f08f0f28e40ab8e588e833c9c0ab8ebd0f0e3d0416787410e863e427a0ce590f0d1e2652f8b0c8f0f1e1c3c48f411f233e447c74fe59f86278a7f0c49d0b951a0e11e86829d7b157c75e8c6716413af62af8fc30cc328043308e4d0e06197475e4c6798ce2f2a556caad138d180e32f8602927b24f44a04e59859e0b444a14cd786de3962669c0b11401332e6698ccb0382335a7efc3d107293f6e1f283d707293f5e1688ab29fa7196c058867d03e13f4669f8de89f9f12742f44f918a3e3e427e5cfcb02b9390672080e28daf1b7c36b4fcb82723d8a0d2c4190e2504a609481a49f873c9c7dfc2211f092d3e5a7829315653ede24d85289f0b055c7c24f918a463eb27c3cd830a513e1648f82cf14713dfe24b84ca8abb0df42d585770ab913b62768f779826114a7b8c52704393da611e827e8c071c143014f6398823c0a7adc3d107aa0d7a7abc3e906bd3cce2088354982310446084c4597862e0c06a8ba2926b316464f81c11831169624e8079035514267a08f571e66311406289431dba142449a85a51c753d5e6608d4f038a34e27a8c1971b793d3e265899b092a185a7a6c4950b9535ce729865f1ae53d16038809d0026034a7a1cf4305923cca7a1ca1f0d8f0b2c47145af882e16bc363860c9e83294c16988e29e670b3c481496192c20b244b8425784ae0aca798c13d05053ca66de8cd9037e366a793cef5158d3c7611e85b3050114ee250853a9e3725041658ab09e333dec7cb86169e0b01d40d64e879d0e337277ac2d503453ba62d9885a9dc70e146ee453b89be14ea76dc5b9026a0a0a74dce9b07553b467cb81a700f60eba10dc41b04353b3e0e5821c9d7b3e944f14ebb91a6297c4954eb989ea1eaa754c13911d93a8e2c48c0c9d271624747c10504d12ef615d8bbd04c53a1e5f58dbc9d073b242f84e75850604940ae4e5989820d0a6c3c5b31b0e182a72bc1e91825304660883aa9c9f34e47c98dbc8dc705fc134421b8dc6086c5ef4e1f8a323e3a0cfc19f0fed385e7408b509bfb0404131493d927a234a5a6cbbf169924f65df893c9bc730f40ae4dc7898e17c2556cbbf15593266082823f193136be28d815c83470b1c0d14c3d824e23b20d1c2490345307e2938c1e949b30f45264c2d81e6157c6164d838bf207941594d7f857606142c382649a8f048c77a4d4180e2027261cc5b3187131166228a4c9a5704fc1344caf8b0e12e42f84ca9830a161c1344ca5979626d2650cbcb138d326608e837a9883033462040cf819e3b4264ac145047e3952645c2631903157c0798c7f87f6319c0a44c7b86a60cf263bc183020209a2633ce611c99318e33e865a8347068c2e18b2298bf01ec0d54c538b26099a626c12511d9312634682d6981b09a45b48398834729bc5918c0d0346301a45cc12702b9068e2fa8237047a3d2c15d82b3047222e41618789058a238c3fb80fb0202068c6a24c45818a24f2620c0c900591b8e0d786e300f2303a10dc21b0dc601ec0aa4c3d977e26d261cc4170c3130b67278268981b3a0459142af85520a8c1578c0c8abb09042ae4c298482308e132826700a6063a60fcbdf03c20344476821f1d0a087260dc5b11dc13056728888098270d1c26e45c38a32170a37cc3fb0df22f2a2e1c0bf02b916f62e185bc98230f8c1aa4c0d9cbe3c741594c0b809e3cd2603c2c3180d302603c81ac8caf195c16b4c078582287a5fec24105652fe6172833c927f293c062893e97e30b9c1aa4bed8156038a5f5c075034d2f7e20d861c8b7b16f422946d18b661b425edce4d01e6157c1cc4bd783ca13725eac04f1e4d2f3e08283988a2316b42884bcb87f63e925e4c23d024a0a0a5dfce5907f639847d24bbd855208122dbc0f31ca514562d685b708a5143e287851508a5145e1b7854c8a23144428b845297730d9c7b146ab861e)))) (q (q (ReplayFast.packedGroup 6 0x6dc0e18cca99b7333c0e281bb1995333666681bd1b29333e6678cdb036606fc6654cdb9b7606d466d4ccf9b3e36640dc8cce9e9f05440a04adf82022b7a78dc36510652b7e07d8c4095a33c6c56f83c315a13d0e07d8101019d3d0609383aa9ca30fcc2ff4af386ca2bca44cce5105ad21fe4418899078e21fa797c3d506a92b5e03b807102812b064a583c312612aee55d8ad707822b0247dc29b051e241a45bc8b7121a0a4c47d4abb878e0f0c55d4f278c660b5a78dc3bd076a2b5a78cc91b1e070f0c4914ef187c60d7a763c2670aa6314e0a98c529d770d945784e87889e11142e74789803a004408445758aea1e2254bc44f087a1662541c401152d250e16382c51285003e1ec8a83001d39862b380b68de30474445421984321bc2527cd4f0bca34e2330cd1d0cc2114a4fec0d51a4509ee1ba835881d709ec075493d88de3d3a06ec0dd0c8a19240a5466181f2009c0694597848e0aca2acc4f70afe1822075c0eb0aaf1564123435b88020e4a08fc11f149d094e2c48f24823b165c4fe815d13fa3d2c3308ebb03c2094c2f982bf05660d6c62681a311da24f408e85571be90d6e4fe8e8706b5094e7308253189a3aee73089fd04713a1e14a8ac693fb3efc33049a1934205b44fe46618b2e398411d89e31cc219841ad816d03460ae474580b11d0d3a2e66a8f8d0c113a1e05d8d0a9cd70ae412a4e6183620d6a72cc5ab06fa0ea2727c41106bd385e2b48df49bfb0afc2b9860a936b0afc159435b936a3a041ad496192c2394a6fdc47509f102de05b83f89a3b009400f80d299a716cc30e4cc7824a0a121adc35b14720b0c563435b86b608ac4c64ca58b8a37ea650c55b06fe091a4dac9b51319308e122828094a30f4477849b5936a087c1ad49b594a226d208cce9902e5045608c80070229305632483f8980f0fe473083f694a3294451c4ba3824a3c0a5a7c3531e050cc62dc85ee84ab100419840b781ee0952022c045016d2ac621b8528923f0b041638ab286b72ac448f8ac7034629bc550828906b5247e558815d189a247a572c125181d2ac648f822513192a0e26f8f94923f28e448f8a8314712a5e2c0860695072a0c3cd8a5182ae2942541c157046d294616182d115c9293e1218a96941f1bf4726855f0be1280e0ec85f08c2714142cf861290cb16cc432466182ae1982500c46f03210de6122857506f119865908a011f0a08843304a0184523e124e8c0490321247e167891e938316e409683ae936b396451c49a78a8e17ba129caa104a60b0456349a59ca6368c4b0c2511c9924fe2c285f08e03150c05f425385b2094a1fcc3f901ee0522363c3fb01ee1c022cbc1a314dd142600d8011016d094e4c681a30b2e2d3c1ad81a30b2e2d3c0ae850904a61b1c6fa893d14c11b1e0ae81a31bea1b1c49ec0d111da34e409e813919ba356406a82511a3e07fc6d146c78582299a2cbc509034608843638a8315622804669828b02da347c2cb8da28d8f1424110822902ae19867408a03127914265508a39032e14240d18b4f1b7a2d3c0d481a7092e10dc00881911b463a1c301c1c31bdd159602b8f2e8a1334740d185090aca298430189c68acb142412982351c3e08d46fe8157046a385c6fa85650d8e065c72786611b791b1e2b281a3136a293c0b685f1198e368a284c5091541196632486fd1ca6093c726450982ae196411785091e323d4436345099472065c7438dbd00fe3e5c0d48f930a12069a330c93f1f9606a232cc1a30516055c50782cf11e1094e2af89a7134a269c0d1825314c2271c558860394a23282129c1a3134e335432c866102ba094c1608ae284a7068c5a7855f0c06094c4e88c151c99180e0d18c230a36180a330c55f0452180c145866112c22802330c55f045219824b0c16d1b451986301828b0cc2094e0b682531795180e0d18a8314fe270405884e50c0519664d389610466269c11a8e1f134e08d46fe81570cb129460b68fd28cb3269c0d18c071746385c32c8e5914a119662af8f51136a32940b6825384a6196270bc1a31cb2283a6fece1f0346301c14582c9141d301e7eb8a1e934f269c0ae8c071bfa25e416089709bfb068c5a781e102863164159855701d623b2603c9a7180d347652882c91561301e55082c9180e28b2611ca85058e299a5d1cf970352125c22184370bde16525a7cb4f14c20a545494b4f85160a3c53349a78442055c7a142559cd609523c4c58508a514267bd807b092e14223b2cc450565180e1fd86030ed91d0e04e81408ae3009400b80b68adb0ba41728392885315c4214856c8347068c793474184ce014c13245258f0e18221adc0bb1e82347a0d1c7411d021d0411281a2842305fc6fe41a39f861d040d185f3057a1d0c1ad823d1c2e08443c3858d1e8213f45d1852486b708f43e08101027202d413f8283028e079c378421183461d0c1ad8741057a08f457b85f30c123e542bd858d07a20f541ec8ec70422083c1af460f857a163c200860e8e870d6c0ab8fc301763d043a189a7169e347a3a1cfc31e8202ec0d186290eca1d0c26f87888e87068c7ca83d107aa0f647e18f41034618a461181a3057a17cc72f8609034616342bd87410e860d7c06080df06c20d523a1c13305a61d0a611c6450c920b4c75d49ff827e2ab24aac0451dd91d964e3895513fe0a4c68f435b86b6) (q (ReplayFast.packedGroup 6 0x21c25d8ab9097a12ec4bd85d50bce115425d846f08d211b403384bd0bfa0a546fa8ddd1be2368c44b804302da0bc434b86990dbe1bbc2b5843309d117f622a85d514d21eac34d8987051e22842fe469b9bea37746d18897008610a434d82f0914316cc3d582c7161517f654e87ab14b9019e0b78087097a11b4234846f097611542f384950bfa2ae44d0806712ce22841478a5c80cf268425d846f08d211b425e808702de2ae44ee896d051237746f88da309ca019a4eec9a102de12542f384bb08de11a423684bd010e2ae422a82951bba37d46f88da305ba1584270815f16f21a4c3448e4914e227746de4a7198123e5c69c8de9042a3a946f949dd892237a24d0c4bb0b662bd425d808713330b1c55c45fd8bfa2ae2450cddd1be2368c27280431f7117f674982c10bfa16e454a45fd8bfa16cc54a45fd8876174c11e8d7f058e277457f84e51c6d05be04384bd097212ec2fe816f13062afc1478a990b660b1c583416f8bce11bc236816f114234ac4cacce3063a37fa450c8a10bce11bc0b7826906520e1480848a182de12f425c846f06220ca44508e93133122862f384bb08de12f40b7826908da11bc8098ce900ea26822fec5e708da17f444bcee31be917f625c8b0f08de3a4c0b7c4b914e2179c25d846f097211a423684bd010e225c450899513062afc14a816f1c2e2be20b7c2951bea0a5453b8a7f0bfa40346d1816f168a0b1c6eb4b45873203cc5a284071cee38f25a2c5d51dd529fe14a8df0932b12e40438995159129de6ee824d1b4d26562368995052a27be6ee83111bd12686023809c932b12f425c898e914f11b42378f64912f1eac54185590c0e0ffc5648aef131e225c14a8a70912f265444b88a7078229da4cacda11b3a0e1458748a7934229fa44bc16d13420f044f74087810e225c2f384691cae228625c8b2691370ff41c940879136021c2f384bb097211a444b8e2b1cae056c4538363201d226e04385e7097611bc2348995112e38ac72b889b02b6229a44dc3c10776226c4508e930b7221841458870810f056c0434b35862237946ab838516892aae6e683111b81021e2f384bb08de12e42348995112e38ac1b38e57023a021c2d985b116960eec59a8aab1d260a2c53e4b4b897212ec8074b4584a229ea043c4bb08de12e423488970bce26547158367023a021c8078e5707820eec5a28b4b1d2616e4547828b156d403e1ba8dec810f179c25d846f08da11a444b84b9132a38ac0438367202a405c1ba900ea02b34ac80a8aa6a02f179c2348e57112e055c16988f69c57395c0ab891705a62c2c2d982cb153936160f789bc912f12e47158897202e0f046c25017897612e47158aee91472a9c1c28cf31b6e06fc6fa48979c56265423684b908de12ec2f38897114540361908aee954f403467148a3954e0e64079815b11460fcc6d281490c921b0c804841f0812101c6ebcb070b622c026d2d01706520c746eb81bf1b49405e6719015862233a2553caf902b6228c1dd8b310b7216c45534d8582b6228a44bce2b132a12f425c846f0976179c6959017202a29dc110889713de36140b680b11a15405e25c8157202a2914167892c87b70f6c2125009911a0d945774e37a01238da553cb3f059a2a9a451c11d1145405623685e7027e0e626c2cff3033519b633683851b0a0bca809cf651b9a06cc6f45011827e33ca4bac043070a09344ba500d9b4e06fc6ee4e2b88da12e423784bb08aa179c80684e502b60dd4378900b1b66380c715900f00860e144bac97505e5403e6d98e2b049a37b2806c4b9097640340ad8374a01b12ec23484b902b61bc4713900b86d20d8c43e4eeb870a3baa4cac4bd09762652739ce7305e526560ad897b131a0eec4c581570b6222ec1698994a0130e1470350079a6e10a27b2cdb10622369a72bc2b90c112eb61fe8e46942f08f479245378a6e18bc3624639896a0cf2310c0630c71070e0e186208deb00d45d64559857e1562065c0cb1ec914862908e5680470fcc0114107859a285a074c5890ada041c37a80e90731289e16382c30582289a751c1051d454016204840b118d2cd61dd83c116691f4680087d1076a1f3a801c18304c540061dd83c10ff13be60b28ef89b3f03ec6cf4fff8812102c203893a9ffb0f7c1ab4ffb88ee37227fcc409081620b27fbc40916ba1b0c20f4ff588220eaa778c3db1de13fce00d801101693fc64948a4b85a62d0a523ca47076a292a7bbc169055209047bb4fef9d0a0ea27f6cfed12fa0ed44bf4fed87820eec4cb44ed88a607942764fe987c60f541cb4fe795ea0d944494fcb80f23f2a7f2c3df07d20d524c9c3f3132503fe00a823f01fe3a827ebc1431a613f4e1fa8e44809b01342e84d9f86fe367a31dc63b02253f2e7c98f211e753f0e0968f689e373c6c4bd4fbf8b460be41c7847704d13ef6235846f04c92d2623682fe92730fcc1f88ad8925f3e9446c4929925e0ef41e18928925f24bc1da893896872d0c1de83c3166d2d0e5a483b516853cbe1e88f2e9f1b06bc1d44f8582c605940ef4f6f81621dba14fc40b053d3d460bf80589e6f0bf400b84529b7711d47b74d9f847e3cda6ccc4371f7909865b4839504c20e4a6cac0130022034a47dc3c707822c4245bc8b711f6230c14888b499b702c44114ccf80923502666c5f51a61332e6678cdb199a) (ReplayFast.packedGroup 6 0x11f4295866b189614b4627849918aa176c7098e188cd717e42f98dfa8cd317e42f9852b0a5a37ec5bd46438da61a24356431598e20c545c246418c822dbc18e8c5a8c830c441948b708c570c6c61f45fd8bb6179462a45d986360c9c62d45a7827a2fea2b7cc3f00de30722b5cc2700de31d22a7c5f90bee058c172847b08a514462418485184912f622d845918d5073603a8049039a0272246c477175910be1cf848d0b4d10b624284ac8853179c6b3417789ca008a033c4cf00ce125426641738c921bf42ec8e4c810f021c0bb8ce8816719a47aa4043808602cc0b981dd132905ce021832906220774674416f849a05ba059c0b302e60774021416f84e20a74342816f0d1e10b20b7c6870d0a1bb4347816e84df09c43c9419980aa05c602581408167010c0ee826f0baa179c01d8001008606c426181d3085202cc172830d092a3a5c17e85a3070600bc02a81711eda3d5403b8fe908ca09b4333866b0d1e1bbc2b7842f0a9e066479b4429863a37320ccc0610332081c1ba840f175a174c28f80bf1b2a0d7a137c5e701661754000804303a606c4186849519b233a43888171049a09bc1e4c62b1d3902ce679831d1c41010e02180b3009612545c8817382e60c741978e1482e733b418b8ce882e3334418e8db0821f3ca40dc81b319a102ce0598089811238541908dfe816700ec24a830d1e5901de125824d1ad9010e01d8495061a133402180770a9602cc063cce3064233b2059c32f0652380a043c311063a338a021c03b092a01dc043804301130c5c214408780ee00ec24a8dff0642010c214407780760c3417e40038eaa1d5c1448752800300ec24a80870002000c03b8cdd1bd20c5c0218dec80ef125419780c6800700040ee8cdd063a37a2000c00119ba000c09e8d7a801309b43478e9c8007021c0008cdd1bd200ec2f38df5067202cc17284950baa0024266807700ea000a03bc5d51dbe12442448dbd1be6059478285111e4100260ea80039b7a124476f4001810e125403b8d7b00be000468f80310006022400480db0362031e5c88dec800701dc6bd8de90742017c762400180ee35ec6f483a100be021c08781731a720c1435186a50d52190c6d6863f0112000400180050362031c08b8171040e09b47cb8dbc82e7043c0438eb51bda01dc6bd8de90742179c6fa803b0baa05cc05982f10d621ae4344863f08662e340008dbd091206c46ad8df282e7043c04380771af637a41d0805f098e05c47578dbc82e310cc354863f0ad605446d1410f810e3ad46f6805100ee35ec6f483a10bce37d401d85d501b234e475780a31b7a2e1c2198df10d421a9422f8e991d120f2405984c702a217446d181ed006a06d40b940b387060e2417f80551ab101de6f485e71bea01dc1c484bc80ef02cc6de80771e0e1baa059c1d31d0901de04385e71bea00ec24a85d51e9201dc3548d3e80ef018c32080771a7202cc6f680d9021e347c2b58da303b205c22b5c0351fc505460ff8b68821f03640188ed9014206c40da8da31e8e2da2059ceb51722347c0d88ed880ef01dc32082e502a2043c0d881b51b462e440b18b6900ae080c6f681ed03fe06446f88d1f0492117c06d80310ade02cc2a7809f08a61484069410f80c6043a25ec1391ab10bc61d083c8821f04e47698d58810f37742f38df5097a33745b6869d0c7e00dc04382f11bda043c6bd805f011a02240d880d901b634e468f8eaf1b7a06d46d1817183fe302a087cddd0bce37d425e8cdd16da1a4c34480871bd205c40e9810e85e337742f38df5097a33745b6869d0c7e00dc043803b092a152c17884cd0362074c7568dbc85e337742f38df5097a33745b686991d12021c44b85d5098e37a41e48cdd16da1a4c34482f0897b021c2f388971bba37d42ea84bc80870cec02144bd83ba118c25e8de9074235ec7428dbd1fa20bb435044bd8792118c73742ed9cf20bb2219c4911a750bc61d08d7b02e33a14087cd3f1b79021e6ee803b092a0c34194832119ba37b4021c1dd1e5900ee236806713de019401d8067010e12f423684b908de11542f384950baa3d9411c823b040e07b40b883110086043c3368e2082e337fc705824d02e2199c335868f0a162dd414e82f11b8110a670183111c290bc61368f0482df15bc2178f3e80cb00ec033816f08da11a423784550bce175403282f1085233cc6688cdd00860e1412690071ea910a6236899500cd01960328cf10652381a032c06505e30c740bbc3291bfd01962728cd119e6338c1c2810f008639ca01dc06708da11bc6d2842905e205bc25e846d08de12ec22a85e7086613942b58e0b1b4e29dc0d98dc11d5e25542588e851a7a34847048d7d00ca00ec0bb8dff0cce0e842448689061515ae178816f0866139421480670bce0c4422a88a712ea3882219c06708da11a470383111c3910a6033846d13dd0bc61788429010e2b32214c5e7097611bc236806705e210a4451889709d20a5414781b30866011c7778aaa8867019c5a68a630b720edc53e44298bce11bc2368067086611542ea84290bce12ec03382f108da11bc7b2856b008e3bbc8098aab062206cc6ee456b88de11b47b28b4d073229ec14a8b351bb910a6553832919a233746798043052a10a469b817689d3369c1c28db68867021c25e84b903da08ea178c087097a12e42ac823a80cf))) (q (ReplayFast.packedGroup 6 0x142fb83df0bea0f9400385d50bc2176c01e8b7f196a06f437b8c32807b11e42444007890600141438031000e2dbc0de8c210bb20e446348c6507d61b4c3448d430d5a31b47428bf4800f001c24180e9000a0d045b58391037a117c60e803d18a213fc295852d0a02313a01ec28700623d7c7ed8efd17a1001e24180e9000a0d041438031038a06ec2f28b6f16ce001c7af8fdb1dfa2d7a003cb6f06820f5c1f2839316fe0e1476f8afb16c23a142f6400581d20a1c0188049000a11e47af8489031e175408d842708b6001c5e881bb179a0e4425881ff17ba2f845c483eb007a3992213c031050e03a40028f5f08f2122408d84830baa30ec21681bb184212c463483eb0da61a243568bf51d0a0c0c6364007850e00c40748049000a3d7c23c84891e7a092408d86910d261a2434c864f1d9a001c76b411b8baa31845ec8387027a2fec1d08edf084e39c207cc39f1cda07f2002c0e9050e00146308c9b0b4e311c2f18463074239c409f8bd8800b0014143848301f21ab4601803118a206ec2f28c331d0a0e442588ca7023632b207cc2870d4e1b6c62881bb0bca30cc1c884b1194e0fac6564005800a03e4217828709061ab435386db07ca0f7c08583ab0bc217dc2fa82ad04fe174c24c84a90376313c1f58391189512a661083851dbd10be002813d074b2fbc0dd8bf281f3001425e828701f20e142888c6c81f3001407483df07ca0ea42f083d7072617b407c8b3303760e7c61a40058bc212f424183e507ae0e4c1438005074a1ab435286bb09520e146368551085e09d461d44a9850e3b7a1d2c3df07ca0f5c1c984bd000a0ea42f080e9050e17b41c884b109a60e9435386db07d612a207cc3df07ca0ea462a80f91875134e07485ed07be0f941d485e107ae0e4c1c884b1074a046c254ccb118d203e61cf80f8823712f4024828700620a9c15683eb0a5a3a9426986d50dba046c09d8267031607b4273411b855a0a0c5d4821317d5001624182870062127474280050d5a12c47798c011d4a2ea2002c031093a3c1413683e507be3a141d585e109060a1c2fa86a10d4a1a9c73c8dad0db612a42ee806d0c5610b41c28e11000a046a315c5e1090614b476f8385096231a22eec0311d0a177429684b11801046e1d08b3705a6046a2eec39117fd17662a2850089571a242fc85f70eb6114c24e8d3f1841129625284aa8baf261c4be856912cd150614081b90ce114466108c3b00de1772280c5f90bea08547db44a5970a06f461b445f989607145bd40f9870a2cca074c46f00620e442a580e90996125424480f9074b0f941eb839307be0ea46538c65094a38e207cc46f09120e941c880310a96266c265849501f211f47bf82df09a614046358c2118da117c0b08d430aa21b3a280c46f0a9600c4265847d196e2dcc5b64489806217dc2f98f5f1fb6164a07cc287006231a46518cb1006e11846a186a11cf238445c58cad1ebe2f82074c54b0a020e9423784a106c20a1c01885f90bee0a9c1eb85f3055a058c25a845301f2009c00c8a0101d21f9424487ef0a722d7437244898912018c18386a11cf214442f38c711d3e32da288c3df07ca0ea41b6802b0032009c3ed8c63076a1f5a280c2870a9617d41ba815b13322bd21d2cb8508de00c41f483df06760e94667835e894b0e142eb839f16650a1e18682870b4619021d2c4930a810a1e0188049050e28042b283a50bb231e21d2c031050e15940248a010622176463042878a0201c41ef83e906ae140403883df004217e41f485f702c60a1c1d28c7908de19a422943a58a0201cc5fb8075184a01c45da824900620fa41ef82ad0a2218ac0aa81bb04e209fc41788b5018a18d44ad835f094a14744b9428786361404038807300ea016c3168c2b17f60a1c1038c47092209c40ce86731b5a04fc7898bd8850f2fec6158bbb07be05542fc85f5055a0f9434385450a5212641438c9d0766311c1d28273120221aa343c3df1ead18b62808071061a0fa41ef846f0c5919a6249835e8a0300c402484af861a027222cc4d30a5a139a181c39f060500c60e58030863f17dc2fa849d0b910c4e2f08c6a83b318dc31e86890db610cc257839d0baa17320e7c0610d3e2f620c9c2010a0101362fb85f50b92172c1ce826d009900c601881d9193d01367338432806331640eb8031009a2d9c5b78b71172e0c4c0378e12809b00c40d8804d0326018c5cd831f090611640e784ae88b30c7c0318e12832700c40c98c5a885b31941c8c5490cd5073e70c852b0cd631920c9cc59009a06c4195845b006e309421686db0c7a1a1a026c5e518b100c662c85e518b2321c3348391039e0c7c0d8804d032600c434d845708b2329c34b8bb68d3700c43794391839e0e447ae41938326153c2f9845708b22e8465381ff1b31064e0d88c59190e19a40e7804d063e3c24216404d863e153c34d8031171e07fc5b1819318661b2436986891a8630d424c8c311d4a01345d5469b8d621bcc1008459032630ca0e7c31f00c606c40e78bcd0bca00cc76986b10d2f18f433586db0a5612ba0e7c1b1063e153c02b869b00661a5c0ff8eb30ba22f945d38499039e2f82358cc2f08ae1bca34dc31f1cfd1a5e0188033171119a664381d718b22d9c0eb854f03620c6c2f28eb3170212645be86691e151a1e1998bb68d0b0c7c0308e128cdb) (q (ReplayFast.packedGroup 6 0x3d6461f807307063b7c5f94009987e00145b5828700c6002462a86b501d30e0c7ae400980c600c40268f5f000a2f442a782870bea127460e8b95037a19b40044033806200142b2804d1ebe153c1438f5d070616242d18337066a0dcc335818f0066312c6238b6b187e018c35a80e918a900ce1c1841d049200cc0c98b5f16e22dec07c83cb17021adc24c86db07d62df20c9c1c5132100ce5ec8b7718f200cc03181fd0796327435c849d0c7e2edc615418f80620a1c002804d1ebe168c1b9866b066a0cdc2a7810d0bea2f446258c4716d630fc2fe8499093a313c60e852d172a06f4004415198b204362f28c9e809b00140268f5c81d3126424e8c4f183a1a141f5404d806200142b282a7055a3c9201ec0050a9e00f41b084991fc900f608680e909420014018856507be0f946aa8151007a17f41d4899e807b0d847f280e9007a00142a780310936080c0264151807a0014018820318fa0e7c71c410d9eba0012074c0e9007a0014018811b06720432074c0e9190d04361018c9681d300f41b080050a9e00c42d1815104062dec5ce8c4b01d2328c18c845f0372325c24b8c2e81d3124c1a140098c6e00240ec403d86c200142a7803d006200142b28f5d01d216242f840e9800a064c2a7810d01d212640c78b24832700c40028b6904460d842d1854f055a0d0c0c9849d1e622faa0c9c361000a168c1a18f5d0062159415382ad0326094c1ef85f5055a0f9409e827f075617320c9c0050a9e11ec17285f702c6143c24f418f8bfa327a08dc5a3000904362998c9e81d30d847f2404f87d61b5c22c4007987e0ab424a8497190615046124005990e001c0028c92800f00142fc83e907be17d413a80070926150c14e404d985e06ec625400784ea03a4002804d000e19ac64b8461050e1404615811b0172093c5cc4007809a00141438007067a2bba003c275009a1404002866b000e00c41f483df0a6630bc0de8b7b021a0d5a026c18f04ea001c002803107d20f7c026804f03260bb405c8b8f037a04345ad42ed975606ec5d7419387d20f7c7ee404f87d20f7c5cc804f03fe17441ab418f8a5609d40748005050e00c41f483df032601340c78c9718561184127c09105dd063e1ef83e90062001413a804d01d2063c3378e790daa03a422d8483000a0a1c0188bc5021a12920c7c06901ae1aaa074c0050bf217cc0748c6108de093c0c78c64849f03a4630800518ba17e41f483df0bea093c295852f18d2124c14ec529042e0d5a127c24f04eb00147f2424f81d2318423785f90bee058c24984530a861f9208dc3e91ff903a60028c5d050e00c4241811b176203a435186a70d5e1b6c0c98c650a663c341278b9317aa11e4189424f81ae0daa0c9c5f90be611d40c9411b8942001c0028031021a2dbc0de8c211ab63f92086c04900e20432074c0691dad01366ad8356807b124c7f2400798e2001c0798005050e00c42fc85f702c63f6c0748479007a0e1c4be8761009903a600380f31fb60014143803101d2128419e838712f903a600380f31fb600c44c4838b0236326a003c03107ae0f940038f5f072603a20c7c4f90a7a3f92074c03101d2262208dcc5100621d7c2fc85f7055a058c2378453092e12541408c33196a09cc4b740e9806200143af828712f617e42fb83df07ca058c19e846f08a612d424a899107520ee44c5400797a200141438031054e17cc15681631fb6001c23c846f02a62f8c19e85d6800f17e42fb83df07ca001c1d48be5073e177c3b1897f133e013631c8452800f01341d08007178e12447428bcc809b3f6c2fc85f707be0f9407483ab1d0a2f34026843317b21a9c36d8b96809b17e42fb849508a601343b085e7070a2f8a074c76312fe114c24a833c800f17dc2fa839d07422f1c7428bcd00de0c1c76a86a704da1b6c2e98b97092a2f62002c28700620014003848302363d7c01e85d501d2193463986d30d121ab45e3818f17ca3a1469f8bcc831f120c18140e9823611e42fb80311ebe001c2418005050e17e41ef83e502c62f4c61d80e907562fd403683a10d5a3c043b186a51842114c6d6849d1d6209d463640e9823611e40188f5f02c60a1c074800517a604f41a08b6f00c63b4c31b86890956350c636411b800e120c00280e9050e00c42fb83d70be617d41f28163072612f40c7831318d612b436986d90d12142c3568bf502360e245e9813b06822dbc2eb8d4306120924636839d187612ac14e84371d29046e63583e507ae0e4c1438031054e0ab44be834102762f4c08d8c3a831f001c002862109060a1c0c78385070e31445bf8be30bca04ec32686431805063e00384bd07ca0f5c1c98483000a03a4143803112fa0d040c7813b049e314437f8be2849f1b2417686d4831f120c1ef83e50756265c1d08bf30bca35bc5cd4007800a03a4143803107be0f5c1f28c61000e0e4c64d838512fa0d040c7813b07562fec1d08996831f311c64d82a7055a2f6408dc267049e25aa003c0e918c2001414380311ebe00f47ed8bd9070e25f408d8340800b03a41438031000a001c6308b7700c6063c1788f5f17b20e1c0a086b5188e32740dc8e8518550bc60c780e9000e31840028b77006e0a1c0188c9b070a2db434986990d3a1a24744863f1a860bc464e8bfb1d0a30ac5db8c46831f03a400385d5007a326c2f18c46800f) (ReplayFast.packedGroup 6 0x1efc29a40f9831e07641fa80f90d861b14324862f07221fe438f83f906d21e741cac5830f5614ec2f84391876a1b0c324873d0e3a0e1e7d582cf0eea08843c24303870a07641fa804d02aa0e1c3fc87cf0f76101c18180f90ec21b2c31988810f520b14774873c870f0e140ec81550fa20e140ec83f502aa0c0c1da87bd0ec60e1c324868d0d86220407c87ad1dd2063a1c3c2e507f238f43ce8389070e160c705438ba01640221c2c0c70fdd0a4614882d686e71d44167872e86d70afc27a860886b70afc7b94339847a160c15e8266863308f45264313882a3d02187c2e505d210041ca430986d2107a127c545017d03e620f87d105ca0d8407c824e831f1014204840b080e063a183c589179d03a6074815b0f7103a613882e501d20c1c26284c1087a113c18483ff07fa164c06388130ece200414d8896861303a413883731d9503a6207802105ce009c138836d06ae03a4740815901a503a6138836d081e10941ff82e706ae03a422584450a5203440ad80c70e960b143e2430785ca09c4177c36d067909c602687cc82e71d1c062878a81131d340628790810f10341d5404d810e0c340108019013a05cc17781b1010e0b9404483071bfe0c9c09e813f1c3636246b481db03aa0e1c7b28aab009a092c02e8271078e1b32183c1b105ca0c4418d8e05027a04fc0ea8d7d1aba287455542ef85ca27ba0b9c3bb077e0e74044817310160764063880c809b0b943fd804d10050bb60f78772853b0c7419983291bf109d6188831b19c107662c082e505d20d6a0b9d00110060edc3fd4155882e05ca043c2e5010d046e1938ce681f3130419e40e9881e2fc2063c11b018e022607480f901120c4464240f981d20c44643408985ce0b941748089084610841f640e985ca03e41b08088818f0b940aa81d901d2046c13a8321018e0cb40ee8df884eb031c1728df7064e077470740e98236031c172831706220c6c0ee8e00818f03a417280c683b3046c0ec8019004212ba0ecc15502360b940638155023603a619480e882f308f415d817882ab0aac0aa87d706c2046c1fd81d90d860f1c20f8405060e1fa20ecc2e503b1055608d83c10555046e0aa810d02361f5a0b9c2e91fb1046e08d81730555063e17482ee82e705cc1fd818f0327064c20f8405060d063e0aa82e50d86063c14e415582e603e41558275082205541da87da84eb05cc07c82ab05da0fec172830704ea1b0a183c2e9083e101c20487db1fb21fd2181c2e505e3131c04d834082ab0b94202817307f60f440aa841f0d860a760ec87d682ab05cc07c82e505d20a7460387fb02aa15b2177c73f1fb21d320c9c41f080a064c3f442ed82e603e417682ef07a20fec2fd82e508061fa40c981d90d85064e174841f077a102c0c987da85df1fa417780f31ae6394c3eb865f0e0a39342af856c85df0b9417483c3072a1f5a07cc2ef084603e2177c2e51c050bb640583fb0bf610f422782e50e460a740d18c071cb616543fd8703073219742db417382e61f32155c02b004200640138c62850f026c265417382e60a1a14ec72303461e7a143c36105ce1f840ad87b9058e0b0c20783550fea149c3c042758c921bf40ec8e531c9a0e243eb417382e60d84172833f080a09d409e8fb484eb1024203840506c20b9c40483550a3220141b4871e82e70d84172833d02e61304101424f84ea093c4024275876a1ff4127c3691f91080e3f283690e3105ce0b987e9077a1f6a0fec3b50786201a0e7c7f9077a1ffa0b9c173039e0ba43eb87f50786104c7ec87e8839f0b940ec866306c20b9c17484111fea0d5c08580c1029e104417481939e821cea0b9c36105ca18440b981cf0326076632486fd17b6394a0e7c36105ca0cf4173844f05d21c741b487fd098236a47998ff5039b04b4373417382e60d840c9c70705ce0ba46d486131e65063e32486fd1ca60e2c726411b85ca0ba41fe811b02ab32041ca411b85ca0ba444d410d870a0e1c63f40f985ca31bc63884210e2503a6172832f063a37da050c553035e09f474085d2812310dc155406380be00d47e0404f814203545cf404d86ee3f7c7bc403d8b1e285a019c4e507e61802018c3951efa0e5a004c30f01222de2003c4d5156213e2002c00501d2001c01e8c43000a153c14380091912125424b80308013001c01e8c43000a153c1438009191e126c24c803198ea15ac0fe8c90801300f40038031001200145b481ed050e080c6468457009d002601e8007000a153c62185df0bca324424a8c88800f00142d18c59000a0cd40868063000e00240198031000a15940268f5f007a153c23d8057050e03e46e441118b6a0ea207cc249054e17cc2fa82ad0706162407c89a3135626a44c98ff681f307140dd8b5f16e22d9c07c849d1701018e0038009006200142b28057050e0f7c1eb82ad07ca0cdc66781cd013a3d644108073130a3de413f83a502aa2c0c54d811111f9001e01880050aca015c14383df07ae0f940038337013a3d6441080731ef22c0c64383a11809001e01880050a9e0a1c0318b7118f20cd40034063800a3d740048031000a15940268f5f0a9e0924143838302360cd45ec8b7701f2327424e8c2b0372073a004c031000a153c143806316d600246238495092e0cd40038c550ade3d641c186b480c700c4002854f08fa015c1438337013a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1a063c0190a2902f600c8102813b00647d7408f80323eb2044c0191a8901ce00c857880d300641d340658032114a016c0190059017e02f80e50c7600d4755405b961629b46038afe808f016c64f806500d2011c5c280051832070c643405b80ca01a462c80051832011c5c282a7055a016c0398cb704ca17ac1268a6b063a321a039c01900b632ec0238b8518b2001460c81bf006a17e42fb846b00e6114c24b8c871f7630da039c05b1976011c5c28c5900ca01a40028c1902ca30dc13986530f4a092c1948be91bbe31c202dc01900ca31640028c190bf217dc15382ad092a016c01d85e70086114c65b8265049a1e5a034cc590baa054402d85df19750196643801900ca05942fc85f700e6327c24b845303a601a2039c065000a30640238b850bee0f7c2fa82ad07ca01cc14181c30baa1bda039c0051832011c5c2806504fa17f40e1406584da31640028c19008e2e140df8c37190e3a74032867480d331640028c19008e2e140df82a7055a11ac2368fbd196e0c54126896680cb18f437a405b8bee17d47a6404780ca011c0ee8c9f0636321a023c089186e01a462c804700b601cc6438c0509221af433a86a707420c2a023c06918b2001460c82a7055a011c04e408980d231640028c19054e0ab40e88eed008f011c5f48263049625a2034cc59000a306415882a7055a01a449a81b317d2098c61b824b12aa023c5d28cab040a3612032cc59000a30640328935036602f461b406598b2001460c82a7055a019461b81d11dda011c5f482631ea501960328c59032a022464f81dd0a96031c0338cba8113042462c406598b2001404480e9126a327c0328cbb090203e2032c019192617e42fb8109186e05944aa84b1093a114c5d28065196611cc23f8531064631c2084c0051832117424285e5095a1b543698e990d1e194475b8be90276301207cc005183211742f284ad0daa3a64328813f17d103a600c808918b2001460c85f90bee0a9c1eb85f3055a0f940ee80bd186e06cc3ac80c719761254229846b1f7a11b465b83930bad031e156859f050219c205ec955011e0192044cc9301120c84638408999260d741968c9e80d3001460c8c59126a06fc0d98b85186e011c77740659956001460c82b1054e2e9410281ef13ad013615482a304c500ae267849500ca1332013cac7058e2c8a010c55318450066074802100320572010c0c70fde00840a185f308020692010c021004e0b1c3fa402785d2106c7a081590556042407c40218f72006638c8157017a088407482ab003204240c781eb009a112c222843d089e1984013878b06d20fd4063878d083e39ac3618f5b0f0a192427983f90041009e07482ab0032042416782d10e99006600c874903260b4c40a40218ef20b443d04019840600642cf85d503d603a4155804d0896111421e8021089e009c26581ab02ae198430b83f506e605cc0c7804d05b60b941b484a7083e38bc7028e1b1a9e37446f786c5091601a4044816104120a4c317819d0b42141c73e8434804f08ac05e4019817a00ac0108019004e07f4101822b1df1080e11080bc83fb013405e822103fa17542258445087a0b9c22781570cc23e3c72785c882e71114225844f087a19840f58173149d07f62ea81eb017a111421e822b0442132c0fe87510f16129c71941fd888a10f405e8221009a112c22781570cc2354471d82091ba907ae11780bd81d20aac1fa871902ae03a415580bd06c207f40c981ea83fb03a41558409017a0d8420f86c30c923e943b941eb8eee1d342058fa683b307140e08cd0839f13042f74193809a3e3a05ec27105ca0cf40c981cf05ca0cfc5b28db3089610f427e8019004e389c05e82ed1a45073e0c98021039e2fe42628b651b6608a46968dcf1bda06cc3af41cf85ca0cfa0c9c0e9055601342258445087a0b9c227835506b2106410182290cc101360c9804d0a3a0b443c04193809a387c3fa40779f463e82026c44b088a01dc026852901d2057462687b9058e0b043d9404d81d201dc0268353055604240ae8ba310b6186c74340f983fa073a03bc38500ee03a415583f5009a0d8407482ab03261f5c361830f0c9203cc0a4407782ae03e4026834f0a4e1864074837506c21c6407482ab07ea04240ec86c30c9201dc7d5822b0ee5076620f83c308161d2203bc0e9055604241c18445087a00ac010801905ca0ba40138ef909963f1409e813f1fea3a1c7b48191152e13a444b80770ef20b3c39940f981d20aac1fa804d06c2112c222852902ae07643a6872d0816107c36186491f56088407c418f8812102c3a640f98eee0b4c398404d81f201343e682e5031d03e607482ab08961114084852903d603e4074815c81f303a415581eb0212013407c87d305a61cd207cc2e501f20cfa0f5c2e7083203441ab40f985d204f47fa88ed018e03e407482ab02122044169874681f3076407482ab021203e440b41d985a61cea0c7c18f067d05ce0b98724831f111421e82e5050e0cf20aac1eb0b2d042670f87e502120e140ec81551f9104261c88303070a055c0ec81090cb60ed41c3873c82130e441c2830302ae076408483b50e79042600c838503b200ac18183690c5e063c2c181090c8e055c0aa802b004230e47408137028201fc07080c505961dea1c8c1550fb5063e15c85f11cae182c25084df07a2) (q (ReplayFast.packedGroup 6 0xcac0ae44658fb20ef421f440588ca0b4c2024465858e1eda231c51f0405117e21f871b07861c9a22ec40100e6181a139c41704e605842198618848b09147e6445b8aba1eac2c1808f08b316d42f544578be61eac15e858309e213ac07c44518b6a16ac032444d8b0617aa223c2a318250a361468e60862b143418a443f86561f7a08fc097023e024c016442f8b620eba216c3b50fb110862898c1a8007105c001440582ae1ce21fdc2f91d1a11dc30343a59cba0a5c44c432b86560e921ebc23d1db50e960ac8738870b0f4c7fa434f8b8a0eba195c2c502b61eda191c4151ef10c0e15a8d3085b30af42c18d8682a708f40a980bd1e750b5e6f78cef03723742158caf316410abe17082e30c4d0aae20f8409081625341e18932854f0e8c1cf8d76852b014c500428783c20872138c3691f5109be6bb839f1af1099623884d700c9000e001826e8407000c15541c3800610ba0dbc003060506ce0018270834b000c153419f80060aba034c00300d1067600182028033000c00c41938006070a0c7c003034905ce001819c825f000c09741698006064a099c00302650596001818e82c3000c0b941518006058209dc00302a1033e00180ce8207000c09d40c78006040a05ec003018d027600180bc811f000c04e40858006023a039c00300e501960018064805b000c016403f871200fc042416387c2183203bcfa100ee38941958cec821f043c6de8da3036a337205aca5109e500960d98dd0801337bc6de81b71b45000e14a800304521ed40b482d68007002400187ea802f102c7d4400382d20994001872905a61c22001c265050e10740ae8287000605a4158819f06d200241f98295089a10fc0b2801702c60094110834f09f602d4191810f00fe1012158c26502d2203c169874484cb000c22b826502ae1f0a132c28702d2000c1b4819f02ae050c143816900060fcc0b287c70eae102420f86c304ca397c15882d9186d099611d816305760e6c3cc419f852a087c112876b0f8e10240bb41699d020a52001c28705aa107414a800902d20574001823b033e0b04385876907ae07ca001c287083a0b540ae829502c6087c62682650f32000c1cd8c48850f0e1414342d98366316214ac42105b20a521a7cc57069d0b661fd800905b20e92210c42107f608bc1c285c288431fc41fd82c7045e1ed21fdc42108a210fc22684470cc210b416c83fb17862f1472f442d885a108621081570f69115e0ab870c88430b5411b879b08410d3e16c834e82ef0da40bb43238e9e0c8c2728d268013002438a445396d2014c1cc411186ee1044088444f85a60b2c55b444b98ce245a222cf7b1f2e1872126c2770565066e12180f081670cec0cd406380c606fc059417588ca00d437a824d037e05d2042c0e5010910f603881dd1dcd10d62d68245050510ce01d893e808717ac02185f08853104c214442f8b3a16cc2868513033a17aa0fec5f703f90a3e0a18e54814312740504275863a09d2001c28f000510a60968ca48833001449a43a787fa0ab201ec2bd00790e0e23584288563001460c4019831e0062084c2b102110aae20982af0c3109be15c82aa84970d941b4898282cf0ddc7fa40df8be626d2004c3850be6002415f8e5f1e9608ac007875c8013005c01280b5001100a62048fa8803f2f9c60b824b18ad00262f9844d087e002400f82b9074e397c1ec8f9509fa15241148d1d16b1007e21683831ede106c014801f001205940b38f8504de106406f80c1085e3dc411b442f8a86183220cc41906ca13143e4442d870a05721c1c7b505af0b1c3f842958f6a0b0c3be4029803e0e142f9815d0286397c15e876f0eba1ed43cc829505ad007e1c28017003e00a40128c628013002403f83851ede09bc07187dd06ca026c3e4426f9ede0e1432286490fba0fd40a540099ede1d7409f842d027a17cc00482b9001e397a004c165003e05a40b1823b04fe0a3c6868d09036e346c2a58ee704de345c0048d14851f0e0c3ca828f0f2510b60b481631d85109e1ff839088430b1c161878e874f050c2f983a688330da43f144059ede39040a543fb8efa1cdc062871487d70b5411b4265857609921f4ce81046d0b5e16b868d0c923eaa1efc4e506c6008a132c16902c6322c13243d78f6213943d743cb8516368a137c16502c636cc6878d191a0633f4125826e874f0ae472f43a5889a10fc0b381630ae213e4102439b8c921bf432c89a48723103c374438787fa10921c2c1590e6e056c16287b487070a2c14a87a286e704b41cd434f98b2397a191c0b10e9d0c56275860d07a20f7473d82a309b90c3e1ea84dc8607040c30b42ed8b1e3ce2174c0e105cf192c20f42e584ea337a16dc3070b463a4a157c5c10b7601920f9c0b103e63eaa156c36d1d950aae30c80690c190a9e291851f00c90a1e08e872084e7105c31142718132025401640f98c160f441ec86191cbe03e2131c2bd0b061492104c6571f49080e15f8dfd0ab239ec277806480d3126473d84d500d107f615685f3054e0014131859a83df173c66685c88033006427641eb80323dda0e1c01915bd069600c8f42833b00642ba412f803204ba0c9c0191a8d04ce00c8132831f00642874173803216ba0b0c0191ec5054600c8f90819f0064067413b80323102084c019055d040e00c85bc81f3006433b40e98032) (ReplayFast.packedGroup 6 0x360c032422d86d228ea10dc4510aae360a0bdc1310112093208cc2cf022f0b44499410786d2263a02dc421062a0192006c107083a0574006879b00b605ec08b811883270f0c56a400d883a05740bd811700b6003455d417b8436064c0bd805a832710740ae8117045a064a147c1b31e9d08b6093823905e2026c2328dc68327064c55c421b883a378a0f6cadb07862ba20c9c3c11585046608c8aba82fb1004176417b995e15740bd85b5003105ee2f585ef0b0e12cc00c413585820b0c4244117883a057408b841d026a05720bac8dd02a30b44493413582ea088c0bd805b144e23a40c982bb047a04d4078900302a105ee3cd8175987a05d40bd841d00b600341638b2d078e2bd20bdc05b0d0605d416082c314360f0c511417580b605361eb8f9f144d04661b78c3d024e08b41898e9b18220ebc2d2837d1f861b9a006c2bb024e0c4c00683e5047a23a4147821109ad045615f83d306fa182c2528e7a80bf078406f405b883a057408b841d02ba016c02f835b07a60c4a02dc41d02ba016c08c81151585046602f879b00b604541638b12822b0f0c5958c0714e5016e02d811100be0ddc1a88d970b5610cc00c405b883a057402f805b044610441ad855906d60f4c2b9801902ca16d4259849f076601ec1168135034d016e02f805b1586049c08a83c11571016e02f82c70c2a2c4c093805b022b0dbc7fa8e9b19ae0dfc04c810280b70f0402d406d80da2272089ce250a5a389a02fc05f020f107408b815c80df301c455406d90c6301c457405f883a01bc02f815d025a3fd41bf837d1d7e0e740a68c3d02a208e404c826d061a06c40bd814100aa0d0425f8599020e044c08a806d0761044e6c98cc91ae205d46bd4107822637a202fc06f083a0464083815d001b3fd41be83af061a05340068fe10dce172c778849509ae032404c805e801b3fd41be83e3017e186c5a784d70132003208cc41d02ba30f4083806f083a13147fa83d3033a05f41d785b10822396408c417d829a3fd41d7830d073a304477886e109ae0324017809900be0e0c00083350282014c087817d02263c046e98d9b1ed63702089ce211b623dac6ff405f998a00bc208839d09023d7402a8ccb02fa017c18286a50d5236b431f8113011a0394661405f9ad236c402f8ce882fb36246ba8bb3199104666b2859b1b8e08e2083c41d117101be20e810702ba30f4037862511f613b2037c41d06ea0e2c0ae8c3d020e2aec11c8127144e06c40f6839d017e216c30d821b0a3e373c0cf8e15092201bc22a817d061636cc26b86a1005e0462144c2890d8d041e20e815d024e3afc20e815d024e10bc61e810709db28a457a41078782041c589400d9e660cfc0068342890330441d5837506fe1202274c3691649139e43783c310d1139645683c31139136e41283c3105107160e282d684af001412b44ab8a52001c2554107858e0b4408344d7820613561bf8ff4895b10741ba838b0959134e25a84bb00c913162da83ae897b0df41d644af8b5611fa256cced13fa3532255c1e5040912a67788ff4894f04b479d448582561212252c4f70b31126659f83c1160d123e48583c31219122e7bd8f971dc112262b4856311e91216090802c890306cc1a0443185c61204110843089033a04171848509020cac24484010005122649482cf14920f0c521448185c608842408430890b055c171443196360b4451b440586d20d9458042dd880a0b745a34255857e0952171cac505c63a04218428f847a0a3c5d181251f961fda241c0c117451206195818b882e062a23fc4f709de019223ec49d0ba50cae58c82df85be056c19543cb88ee36fa033c5eb0086019c2f8432b85be0cac7408ac502b20f2a171c2e3158911d6247834488cb123c0a0432b85be2b140ac832a85bf119416a82de88cb057456284650582313454f4471824a21942d98f9a88cb0b8c16f4431858e2c6a16fc431158a08a444482df168e08844a042df9112088416e815707e63a047ff841f0d86192416f445f86ca3ea20a9c2bb028608f40928ba31b06064c0a9443f9a6a34e421f81b9067633020e2c1c51f9d10fe69c8d350376353a21ec125063110c65628157146e10ae167891c880b0da458a43cf898617a21e5c2c7058a24ea17fc00b0ccd05860b082fe8017002c30f438180163922195c2c505862382171c2c3146d0b8636186cb0cb23c9a16fcbcb13c107be5fe81ee85bb0da458b42af82da0f2a0a7c417029d062e2ac814e82c300541c0414f8c3216a40b040d783163354229400b801610fc06b83bd0fb1002e0058117087e035c1e187d481af035c3f3411786ee0c4a06bc4050fe6002c06b8ee90f4e0b043db40d782ae002e0058738801b11b40d2400b887e0fd420582e105c60f3c32f800b0fda0b143db82cf0efe08843b88bcb0e2d002e195800b06ee10042388413001a3ecc06b860d00d20ea206bc413054a18347d88202801b104c1bb84010be6181c73d858b054a080c26d860c80170cac1ce8465061a117c21f840b07ea0abc361841f06d20b7c16e8dff05c20b8c1e7865f0cca003400584310856052c06b80db0596053c6a58ce9022e10f432a8e1b1bd21b6c78b445f880a117c7cf872a88cb10fc3e583c10fa910b623b82f886570cac21f842d0fa90cae19584650fcd0cae0a6832a88e310143f9432b9cd6))) (q (ReplayFast.packedGroup 6 0x126c62f40d587a63e52061c377022902ce06a84ce80c7097412b4035806a018a04cc007086102162d6824481070b0c16288dc80f30b0c163885680930b1c520400d810a1822003c00d0442001a012cf8d1fe9001e006822f000e00340ab802511260b4c41140259f3e001c012830b1066059c09e8048804b0c2c01280b3001a0adc768812d1da206742d283ae804b01e400684130c1a118c3128f9f0616001c15b887f0186012404a813d027e02640418ff5004a06145a6800880f300340ab800700f1030e41b83c3106901e603c82d3059e215a059c4130c4a1112054c04b1b9102962fc8ea680f3206c168882c80e30fe440e406780ea04f41824007800e088400640498c4a122c0de893d021d001e03380c100f201fc208804900e200340ab80a706c2038432386c51f1e001c09e816707ea0aaa03cc00d045e001c115807900ce3abc0ab80c100923e3c20882f1021e11bc265849503363dd408580a707ea0d8414f817480f300340ab806700923e3c11582b705e236540de84191f2601e47f5821902f60eba033c00d00923e3c208822f0456001c72783e300ce133c1ac833b1fea0ea40d78495099610ec23785cb11d2043c0a240678092393c1f18067027a3fd2033c00d02ae08bc024841d1c9e0d241f18f8f000e019c1ba8ff5068204b424282f501cd019e024835880b30764677404980920d4c003800d056e08ac0ab8d9500b2043403880a51ac6019c78a80c30e1d019e1178411067a019c6b28e4b1b920ddc0b381cd0751019e115846308f603c202cc00d045e001c115804906a604c4267838b02ae356c6e78e251bda06ec0754049801a055c117822b000e019c6b28f15009207fc2848dc3001a08ac0fc40498152001c006822b045e019c0ab8059056e0bc40028d651e2a392c02484b102321d92024c1bd027a01240c88fc30dce0eba054c007001a08ac11780671aca3c54725815700b2141415b820509be03a4006822f0456002408383f5200a0bb429b841e80cf104400680590456189430c848b0a3e067c05481ff0a1203c40e3810f0166019a078c62501e102a6006822f0456001c15b80a9127a11a410240a9815207140c3818508f211ec2428007001a055c312822b0916071c0de813f073206e40f2c3611d3506e61fa81b9112e0a6420582cf083e1b0c32483f9141907160068625045603c624580f082333b4413c827703890166006822f0456001c0f281f70232055c02c8d651e2a07e600482f080b3003411781e5045604640fb81f903c60aa402c40f18012071a02cc203001a08bc115800700b2071c0878009027e133c07881b2838f055c0a24059827204f4242805905ee12b208cced10c4a3eda073c1190786039a0e2ced11dba3cec6e18d651ec1067620883af075612a413c849d07ce3e1a08cc1190625039e07382cd033906e651a82cf1235067651182cf120d05160a288ba833712541d7413186860cfc236899a82430da459384e90ac62c3a075c5e501d504360ab8f4481d7259416788c281cf25341678a58811304c40cd406788220d5c1a48044804b0dfc04482b2800f003411080068043182425785ea800f001c006822f056e1074208802106ea396412680248043001c0068411045e08ac15b89c10042019c07584b507b20672033c0d500cd008620885590be60c3c2f785f100d211442c183d903ca086c0758015003a04840738742800f001c1bb800d045608bc01283b11b520354788803b08a20d1c0f285b91da204442508f9f056e0004178802106760cd4087839307320f640864021801a3e7c1be83f508220adc7998357018236546a484ab004205ac17481b906d208b40e38197154506e633d863101c20da411682cf1241043612b829481ab16d401d84cc80cf17ac6d4846b07c613342498f32804306e46e780db1a25001e006822b0762009403384b5004212ec2088e5900ca12841178f9f056e0bc406a800680433b4462f85b91e76008206ac00d1f3e08bc1d8837d004a019c25d84111cb212d4032834707ea01fc19d835701820ba411682cf02e9001e1be834703ca0fd4087800704023d741b08c1306d6107c28283530d861b1421f86490c5e14e41c180d519c604345934067804a0034117822b083a019c23585e7099a36a424983e306ea3cca012c00d045617bc2dc8ed10be20ec47cf80250866162417881bd13a20022012c00d045617bc2dc8ed11f3e0ec41d982f1001208040fb85b51d8217c423c8065182606f47ae8c7b05cd00260048025037607046cd41bd85ae071466e81bd1b790ece006822b0bde16e476883b1045e3e7c20e8375071637b46e782f103763892075ce5901d6093625a819d08fe0f4c30485e71b5103ae2ac85ef0be216e42da84510b06360c12680eb1fe9001e799833f000e37247ae8051040900960128db4861f15642f78ec10b6a114423f819d03ca0c3a1d8c15700190e0e29c876d164d0b9e04c809500fe0fd41be82e71fea3a6c1bf83610366022420f86c50c8e2fb405442e7882204842428089069202a41ab80ab06c20b9c071437d8812102c493436b823228d2189c8df0596286a178c2f1028b0b3c4ae40e7828a039a185c22b00190c166af83ae85e3231c16888b285db258c16788c0804316e42f585ef08d6166c221802118be10d2159c3e519420aca126c37d1942) (q (ReplayFast.packedGroup 6 0x1b8c0bf8f51014215dc2c48243098e3efa050c04f11da02ec06581690dc63aa409e8f51187a03440ab841d04ba095c17a822704f5013e0ab804f11da3aa409e80a10be217ac08a81a1047502860ab80b511da04f47548c3d01a210740278ea308060fd42c3857703fa04cc076834700ca028425a84b304f5028617184070bde02840de812306b106867a781411d0a150c10e412386c209d420f404f8176055c4768c3d1d52032c09e8169009e09a4229825c809f055c61e82e3080e173447681231d52034405d820704ba080c140804d043a06b424b835906c206841dd804e8503055c61e825d0406034413ccef11eb60982027c04f03b238cc1cf8e1a84ef3a440de42758d8619240ff8fab04cf256416689508487090c0ef4257987a055c101825c83430fd412b841e816b06842c180b50dc623b40b482658176032a0f5cacf059a2a4205ac1a10b060af40ab80d1047607ac28e80b4834306841138157187a0974082858f1819095e36586330d8619240ff8fab04ad09765a182c715a1095e4a989510522255a108c9cd0786274a0f5c5490c11068615e85f30c5230f412b80bb01a223b406581690dc608442c6857b055204cc10e81a103d6099430280ec84af055c11d424d925e20b2123c36906c62212102c40b02ee0b4c439417b91820814458411b82f60a7413a811a848b362c1d08e14809f337469c8de9009e347a121c47d0bdd013e0278df2843706f479a810e840716442be813281db050c07641ff905e0b3441d40338066080a09dc049020604ec21541e785a6224a0a8c3c713b104ee09d82cf020504ee0f38103009204ec7cf815083e725244168bbf11b104ee003813b1046233c78c862903fe249209dc2d1000e249c41188cf12422efc0f9892509be04ec72b421985a2253a102c0331189080e4a283c31259080610083c307822bc2100cb11078e2baa0fcc409124d07de42083c31085073646a83c311a104be097841e8297235c058882a801b0af4243800c8207283406fc04901be290416988dc81f33a4c0fc830681c30ed41e08a3081bf079c06f8049029608bc11580f9020603841658a1882070fcc04c84070206107c36186491ca603cc0e640f981be052c07c8f9f148e04140e6cca9029d052e0f380df00923e7c0a582df080e073470f8235059607dc2d98f1d03a617ba0fbc9af10922efc51041cd9192206c7d48e1f0205052e0a5840b1c3e073416581f710aa26e41388a5483ef39ac16c8a1a839b052c2058f9f076a107444489b305ba3ea20a5cf9f11ce2324470881b08ae052a0e3c3b51469037e51e80df038e079c0fb89b1039a212c0ffc10518ce157c747839903f308c45b441f78092071c0f388dd08160ad41f981f7136e20f41b4841f0d862d7411e82cb135d07de51d81771095071e0e380bf146d079e0248350838f28fc0be81c683c7171c1d741cd878628d20e3ca35078628f208cceb90231040e40d836911c90126081804902ae28aa0d2c55b048d02ae1de80aa8207055c081804914c9064e20482708207055c0f38049038e078c0c982e3077a07345658c99020a0aec20d82530b1232a463b82411fd2040c0d2835e839b064c17183bd1596064c171840701f224e41da887715aa073456c41e782ae08dc0f1c79b038d064e0938323000e055c3cd8f9f0c3603041fa81e3032607dc0f3815710e907de1e189cc83c721ec4e981e315cd079e1b48e4483c70da47e941cb81320ef456541c782ae01241688ace838b0ed456140ab876a29e2024c2c30156012404c80bf877a28f2024c04905aa02fa0dbc3c313bd06be4f883c113b505361de888e81bf0ef404c40bf8f3608da055c0bf01560b0c50680df01f2289a05fc0bf026b0b0c42540bf826a02ac1618a0d06d202fc163814c817f160c05f414d93763f4c2418a26817f02fc74187aa826b02ac16a813505862144423845b0c520b8c1da884c826b02ac16181b705aa05341718135136e052e7d586490d86101c1fa822d083d04d608c8457144d02ae0d78135038a026442c840706d20b0c50983f3058e008c20f8a150582137c3618a0b0c9216cc092886505060a1415082a9029602ac0e58204838b06bc09a81c50586211a0e2c1af026a0b0c5098bbf135904d60e28153038e04d41f98099080e14ac16a81cd86d2107c36186490dfa38f46168e50838f07140a982c3058228920e2c52b07d506e65048fab115d06be16181af036f2844163879b142906be0d782c70582295c21e8a20835f1e6c024419f8b5a0de200ac015002204da0cdcceb063633920b1c8d3033623c2034c3d907c201a40b140fd848603f41bd4131878a2af2039c315026201ca0cec23d1f7a132c7bf84951a65066e0b688be80d301a430c40c782da25c2039c31508ba01cc27880c7011d008622c8020832303ec080802c818f031c78f4183830600b20c3c16d1a1506161b6833e82f70a74172414590ce0da45514131886e144c0db412f86d2208a070c59d1e3a038418c4119857a160c3d5823d09e213ac3c380bd079d03e615d85f50b061eac2ac84ef01f104460f38d3081bf08f40a180df03c60aec6c18110822b0aa415182668223160c6bf8741017a04bc79d410d8bde0a0c14084c30966317a083c2c705822a92078c2c7058a249a075c2c1058a23fa074c11102e5039e2dc81ce81c3) (ReplayFast.packedGroup 6 0x1b14169862f140e21141b4839481a300d40db89e6806b00cc0768583009e03441fa87ab0176137c22680430be2000441180b11f4a34a432d867d03ea05ac1348139027e341401a8cbe81db013c78c80d1858a03440768229158503b601980d1045203b422d806281db03441e182291595035615e85f3028e0ce2068ce8101a20352071c4d30bd903561698b2881a33a04205827103cd022e1e1888e807b160c27987ab07a23a0c3064033807a00cc02788ce806700cc01e808b01430b4c422408b807a00cc03dc84103ee0ed47cf8888807b00f4019804f104a013c019803d076a0f0c03d8829105a222405082cd103d01ee48d8f19076a3e7448e403d81da00cc01e8e81112201ec169889c80f70ed444480a1111a0b2c1024063838a2b1201ec03d05a61392026c225009900f603186830596139a019c03d00f600cc045822501c5022e03d803d0816022c7d483691c3e034459e83c316a503460908c66811700f4162807b0066089416981ec80f700f41fa807b1d02022c19583b501a1022e04580a101aa0b2c4e540d5881627941b4841f0d86192437e8e531c9a0e24068c2d313e5022e162822905a6275203dce81007a01ec114840b1f520da4045832b076a0b4c59f408b807a01ec114840b1f520da42ae8d9f011602d61698b548117102c7d4836906c21be426f82d30a42126426980b5068501ee2058fa9058a022c70f836900f62b52045c2c500fb0b4c567403d809e233c01e80d10452013c06a894706d23ea4045807c81ab0344114804f177e2482050c5b9094d022e498807b876a3e74195403d809e3c62002c005009a00f4082860f0b1e36ec134403d800a107401e887f00f603ec44f407b807a001443f83bd01f6222201ec005009a17cc15e808b007a102c03d82290142367c07f80d51f520d941b480b5160903fe002804d0be60af4045803d00f608a40508d9f078603541e3840b1f520da405a8af881ab02d406a40a1881603fc050840b1f520da41658ab4814302844fc40ff877a0f0c4f68271166101ee01e807b1b3e001407f80b5157503fe162803c81c70b14108407b858a2b4201ec00500fe013c49481cd07ea367c01e80b11f56123c32d82290c8e038c1b28369016a244a026c04d000a03fc1958d9f00f622ac1e380b5110901ee002807b020a013407f832b181a157c02788230816367c1fa85ff0e061a2c20f80b508220b4c1c58f991fcd03fe026814c80f70134002887f01f6018e20e8063065501360198105000a1074026807b0816034415a80ff181a157c63380b505623ea203dc04d00660414002804f06a20ad407f8c0d0abe01ec1e380b5089501ee633894a809b00cc002804d01a20ad403d80ff016a275c1e382cb13910136019804d000a013c46588d5056a0f1c07f80b5119900ce002803302022d041da83c1065603ec5844101877a0f0c1e3832b01f62bf2019c00500660404205804f02ee042c6cf80b50401042e19583b5077a3fc470f8b3a8203028419580d501f7367c05a40d5835e0f0c0a840b584ca06ca050c3b5077a27c203dc2b500f60012019c04d009e123c56081cd1f56197c38282290065022e11e8147155901f6204894e80f708f44ff4063877a227a026c2d501a100f616a807d007a0b1c14d88b70d06253201ec48f039a082426d4005809e10745e080050be600f4026810102ba003c10d820d00c6028402c86bf0c1101360a080ed007a001420e804f17820574026800f00f604ac05a821b021e06f40c484cb092a11046d4808b01a902d62f981ad092e3a4402c825901221822026c5f3047a06740078276807b00142f9841d009e2f04740803d020a04e40a3807d1496063c0f2900503fe3ea4133403d800a3a04076804f007a01340be807d05960b4c4bb407d917a0f0c461404d809e18a47f8403d828210745e0803d1e4604b45b4819d02d1001620e804f17823a04002804d00fa04140808139043606847f8407d809a10740768005009e2f040a0807b00fa0ddc6068591016a043c0de82611e220f4477b40b586ee3fbc7bf83d104c2016203ec005083a3a04076804d0282013c5e0807b02160fd4103841102fe043c0de846f099e266c265833f092a0d8434a82ab06be1b0c0608649053e208c5608bcb039901ee00a8ea1043608fc03d8136809b10740278bc11d0203b4002804d01f6041408081391fe2033c0d0807d04ca0642026ce81009e40140a0810b016a03fc6068203024605fc0bd821d04f201320bdc0c1019e07640fe82f51e35048e00a81371d420aa409140b5a00a0fd410381fd083e1b0c32486fd016a05ec1e182d3133907f61b0833f099e07f2103cb69079609a20fec36100ee0d14125883083b30fd420f829f0d861bf40bd417f842a05fa0d0c3af09a23f8421d8c2880b3068402c8cdc834306843018da2834306fc0ec8db482ff10441098ef11fdd001620e804f178208f406880050272051c79d827f07ca3fd418f4005883a08f47c18f2302821f04002812d02fe3b1c6298d331b723a4465c8c4518ae177c44f417f800a080c0bf8303041e09e20bfc3e707b209820b4c3411fd9051e11e812902220642091cad713e902d605a89568223051c08840ed8452034620e815d009f3a0402740b59f5620da027cc4d009d028612f825a809f02ec02788ed187a3aa4065813d02d2)))) (q (q (ReplayFast.packedGroup 6 0xb4c4564029804a102c22f801701fa39ac014802507ea102c4548247083e1b0c32482d3037100d611880fc8053010c2c2814e804b013407e823101f203441fa80250052396c381865d1f56208a014c02901a22492012c02901a2248c06880fd002e0134012800501ae00d475e84c1039e157c72687030cba3eac40c800900b2127404a8229035500d60a5894b118a03fc2608d0b039e00247f982291e4100a602680fd046203f400b80d119b602ec0768401057200147c58d0b02da22ea012c0d1121e0f1c07e804d005208c401240299c3e0132012c0d1005220a448a8025129900a607e80d1009a08a401488db123100a600280d101fa005c73583f50086157c01487030cfe17fc0a580ff03e100a606883f50cba1a2c0148035083d0136068892101a201344118bbf1249013607e801701a239ac200804d128a000c4a482cd077a24140838936809b005c20080fd000603440fc8271104500a61e68409049900961b28028802f005c4ef83c3002e279c00b8025009a013e16989ea809b005c07e804d04520ed40688f9f085626ca026c04d004a005c02e805b08160fc40fb804f07f1017600b804d00b9016e1e18a04809b009420583f1002e03ec0268f9f00f60fe432483b50d860c244fb404d802e009420580a105a60fc40028a07009a013e1b48e76804b005c06888ce802f005c068891b004a387c1698b12804b005c01280d11236102c1388b0e804b221c00bc04f004a005c02d806d00de0fdc381865d1f5501be00b8025009e034403783c31c3e0b4c5ab406f8786252a036c0d1000a01b403783c31c3e0b4c546406f8912319a036c00507862a2a02dc017000a01b4027c0d5004a3af4002855f07e2016c2ff87030cba3eac1f88ebd0abe17fc381865d009d016e06a8025002e001406883b506563e7c073805b124a3e7c085405b91ee0b4c5474025802e0094205805b00de01c460383c304e22d4a038c00504e2022a037c017000a016c036c06f0786217a02dc017021e005c012805b00da102c6038271016901b6205800504e20ed41958f9f05a62a2202dc017021e001400b802505a601b2012c01701a2001401284db00b6301c560405b91ee2efc4794025802e0344002802501c2016c038810f9f3e0ed41954071980e0864473405b800a034400b802501c23a040688c07128e07e413840259056301c40e401781fa005c06a8071004a0f0c02d8e1f05a60b3c1148a5880b7102c02d80bb1d7a130405880f71f5234041b0813f08e900961e1807101aa005c1da8889111e03f415c8005039e3af426082291f3e154c2da808f1f2a0f4c1e8802504623a2c00482d3107501c606a801700e20f0c0688923076a03f405d80d10162073c75e84c10452347c2a98d25021e16d40478f9507a60f4401282311a2606ec45d410f81a210ac470407181a2208a02dc0d101da0f0c00283b514e603f40688005039e3af411485530afe040c215805b05a629d200bc071002e034408781150786102c2748fa8822b0f0c4a2410f80e2045406880171e05022e1e18a8680e3022c00bc0d500e2043c08b8017059e08b208bce81081602461698090821f035403880d1021e0ed449b8f9f129227041668904821f0344138840703f23e7c48e40e191e609c4204840711f23e7c4774071800a03440388859076a222420583f1021e107c1b080e1046a026c263834281c303f415c8005044a3a2c4e08145055e20ca038c82707e201c432486c3076a22247cf8ff9025d035607080d111060f041e18915081603547d440e181fa034408b83c1045221f40708f9f121e102c1698fe71f51038606883b50856038208bc3c1076a21f408b8f9f0246102c1698120824724640c98912824309c424c4117880a005c4884115881609c2087cc150d85042e603844e820f04b40b34105876a0ef459d4101876a24b207fc8f702da231202ec005137e0f0c4e140418082057c17f805c81fb03441a8406f878601ba07dc005137903e606880ed800a23aa068c15701a1035675d888e81a303443cd83e901a30344163815703d631341688a2a81a339a41618a41189a041a067c125174603f406480cd013a0a3a048cb2904e227aa027c3f910b101361fc886314be271201ec36f182100d61b28822800b0924002804906a200f40268249006a001409d8407073a0124048804f076a033c412893102ee387c49640918492001406f804d006a012404880d101f2086416881f281a30924002813b076a0134024811701bd00f6026803c819f16247518a031d2502461248035000a04ec1ce804f89e60f641e887ab0b0617cc2f585f100763b243068547012213f422484d90606174a01ac04d049200140248035124501361248005059e037a01ec249000a01244674035849200141de813a80670ef44914005883a013c01980051d4605747498181020a162408a826b056a094c120823f00690016002804f083a01340ae40058066013c20e80051cd60572002c0330b1e0414002826b15ee3a3c08a8241047e060401ac133019e3b3a019c04f006a233c01980d1007a00cc068803501aa116c16980fe81ab00cc068803501da035416280fa81ff27cc1da89fa81f727341da89ce81ab03543d58091044a113413182410ba503b61fa803301a200d42c1840b0f5613cc1ea85f11d9203b477a841e81db) (q (ReplayFast.packedGroup 6 0x244160809480df02ac161806e8217042c197832d062e339a085c19b06660c747074105854e379a081c5eb005617c206bce351c5e14cc714404f809e056449080d7058a2b2206bc15b009d028606b828b014103fe02c822901fd03e6012810101f20132080c00b01cd03e614b8048804f179407c40038006009a07fc0030de103f6001894281f7000c48f40f980061aca07ac00310d903ce001884e81df000c47140ed80062c82074c00310f1039e001888a81c7000c50f40e18006298206fc003154103760018a9281af000c55740d580062252068c0031619033e001892a818f000c56940bf80062b7205ac003120502be00188f0815b000c57140ab80062af2053c00315c10296001885c8147000c53340a180062a0204cc00313c5025600189708123000c4bc408d80062602045c003114902060018a2c80ff000c591407b8006294a038c00315d901be0018a328087010c723404581460112036c4691dc9018e1ff842480bb12ec0a7405b80062d445598a8505122ce202cc0031471013e0018b1c809b000c58f4049800629ba021c0a501d100f60018ae102622b4a01ac519007900ce0018ae114ce159c56940298006058a012c003158d005e001811c801b000c4c6400b8006068a003c30d0119001600180c7138d000e01282c70016001402481e1000e003400b8221000607aa012c0250582002c002804903c2001c006801700b9009600580050052012200bc2bb02a63f5c0928bc9063e3da2006c00b000a012411083508017002c00b800d004a0b34019402580920b4c626802480670b1c52d4025801a23aa00bc00314ea003600b804904420034163804900060b4c03781ea801b005c0068049009e010c01280298442016a012c025080e005c024800300b2088c594400d801a002e0058048801b00a400682c7002e0954019400d80520b1c0064029804a01c41da83bd00f6012400b8063009a00d4014806d08021604754839680db000c03682c115b501ee0388049189a0132038c2c500b501be62682c7121101b600183b5155101760018aa480930094037806d00ba01241668a190776033c517406f804a01740e3406d8006290402ec2d100b9018e0018b2c80bb0b0c024815700b7000c567404f80062cba024c003009205d2026c003124d012616782d300062902021c0031125008e15d8111028e08f479181290305000e74080030092010a001c0430f36010c0018017183e008c1618a3a8047008c00b8c1f0132101c02c81348047005c011818b183e0b0c51f40038086000c00b8099076a008c60f8ac3145601341648a90809b005c0018007009a013a02cc3f306d20b8420f40338066018a021c00306a100ce0038016804700cc0018017000e0b8c1de8023058a307c49140338046000c00b800705c60ef41618a3c8047000c006c1cb002d000e001800b8442005a001c0330046002c00b8099000e000c20080ab082e18647c7852300860ae400681fb03dd00ce019800a8047002c01180338316005a011c1570046009604c80168047101c1fa800b0046000c200805b059e04bc361864907f2246a011c00b1c3e000c20081048017055c00b806f0066001c195805d02060ed401283f3080e08ac02c8369083e008c36186c509c2138c32486fd0cb20e6c33c876d1ca639344b08565015e02b407980f50abe15846ee839905e6257c3c186930702002c2518081039101660368e1f04e60162036c007017e0caa02ec3b5077a214c139884c8067017420b806f07e6005c003832b080e387c019814f04e6186401d82cf02020da420f8a0f0d8500ce167803280bb005c003832b00ba0ed403682731049017600b800706560ed40a6827300b901be51f82cf124901b61de882880d3125c142405f817a17ba02ec2cf1099016e51e83b9146901660818c071489013620b804c809f2ae41dd8ac4809b16cc669851f0a4605cc78f80e280870a9403440358286017a014c0ef0349009612480de80430afc0104017804a034446780fd002e0b3c11489b0802f009406880170052233c20583f5000a20fc4f289e9137a0da420f86c30c921bf40a48e4d01e6157c1cc8b63073500a601280fd002e03442008003009e233a012c01701fa009420580350052010c13882cf009a0ef419582d302ce04b41658aa31c3e2a92026cb25045228f2021c02500860b4c70f88928087005c0148025006a223c1de832b008610a402c402981fa005c05d802507ea00d401480d1000a1004001804306de3e5411482310a8e14fc06b835901820d0c03f8095014e104402680b101b90136002804d077a2222021c40b0122079a01ac0170052009401a8ebd0abe010c63382d31126070c02cc2cb10cd010e01a8e1f01fa005c735802505a62cba01ac01704e60094205809103ce0092014c029004a102c07e887d1f520e2c1678229145d00a60128029078e102c22f888e805300a401280fd006a08c401485fb004a005c00283bb06563e7c205845f01ae2704169886310760abc439403588160f7c22f888c805300a401a80250816117c4488043004a102c22f80fd002e001415c84011f1602ec1e3804d90be20dc71f8186808700a407e8231004a102c22f8005002e03f473588611072035c1578871077627041954029804a102c22f80291122005c07e8401000600941e3840b08be) (ReplayFast.packedGroup 6 0xb403680bc805b00b403b80531bf100b60608e008033031403880911c35002e0498097003200b4061800a803304f426a400b8136006403381dd012e04fc0058093036204f40eb84d5005a027c0628071012237846c08d611b8a36ac072806b008103166ff80791c09030e10f8264818301c470740bd80f202446fb4059817a016204ec0a3075d000e04e80028093012400140318062000a01ac0350005003e00780028017002c00140bf870e000a031c063000502f60c2800281770e9c00140b78722000a05ac301000502c62068002815f103c00140a987fa000a053c15b0005023e0ac8002810f0dc40014081884a000a03fc423000501ce1ff800280df0bbc001406986da000a02dc08f014100961568002802f35ec1d08de8801b133c04084c8800b00ec23585ea8007039c00b807f000a009400b8003058a0b0c160800d0a363e2405a400381fa000c07d402388e602a200cc12d0032056c08381e300de0dc40438069014e02bc11b823900b6008c09f81790a0601cc05640af82b60dc42118411046e0afc7c08e7b08fe154c25e40a7825a00640378371010e01a40ad8423020e029c1fd80af0176032c11d811f004502be053801900de021c0238423025a078c208801d057e030c73d83ad0b7e11fa053c12d003201bc1b8808700d2041c0ad80a70176032c11d811f00b6008a053c047003a01bc00c810706e2021c09680690a0602b4026813f00e5021e00c806f06e204b40f183730b720cc42f5846b03a61332037c019001e006409680868033039c037801880d3133c040806880e701cc2f080791bd2029c6b440739bde01cc6b540ad9c4201e471840ab9c4201c47054069814601a426440a787121b02051c4cf0102398a050c0a3104602841628874814b36241d18e2281470564073400d81de038c001c00302ae0032001c1570005023e047804e810312fc0ee846d0037020403d801b1bfd0206674807119c5016602c8e030116338a02cc053003633b2006c005001a01640568f9f017e16cc08080a302ba11c45728bdf024a331c04080c10a0a065410586810cb2029202cc6d105860162006c00d01cd01be03f8016809b029c03d8ce900de386a002c025000a0132053ccef00f233a2039c3890bc61b02024c00f010d001600283a502020122002c0e7002e03b4295800505aa000c039862505c60ee406840998132056416288ce814b09bc1d081048143056c073407f8142056c70f82d100fd02860ad80fe813b012c005403180960bec1fe8030812b388c0388e0c80370ca400d4091864e006a047c36700350236192801a81170cbc00d4089877e006a042c3b7003501ee18e801a80f30c6c00d4077862e006a038c311003501be199801a80db0cb400d405f8a7a01b2029c321003500360068016807b0b8c7ca832a806b0db437d82ac806701dc1a2801a80530d0c085801a8047046c00dc02300362ae2011c15b00e1006e162801a803b3254011401b921e0564038400f87a60f6a006c5fb0a5600342138004801b003427884eb017a269a006c00d001e156400d835b07aa2f5c03284b300bd003e007801d005215fc02f4029801a003c2a683611e1e181c1e883d507de039c048835f0182390a00ec00d001e00741ff8029150610e417c83d509ba07a41548033046601c40ae87f703a2046a019ca83087200a417c800d003a0f5426e81e905520ffc073809107de1104007854d06c202ec08c80ff046206340ab803500661e2409c81ab04fd00d601a80f71c8603140674035859e02ba019ccff19f233dc67d81c1064e0232014c00d001e145a00ec00d088e39ea007c01b001a12e42a584b30986019400e8233001e04241ff84dd07ba109200ec4b90966006c032800d1f2a395c11483d50bce043415484dc803715cc04283d30c0d003e11981e909ba0f543038e7b0bce0a8473a400d8a8617c4760857f02c9002e17e848d05f5001607680e7009e00cc002822f01be0b040124005801a00141198daf01f60092002c00b0be60ae411480ff1d16003c0ab8005034e06a400d801d088611040aa4005812202ec0028d07032e037a002c029018a00140cb8d0d19ea06fc0e082931b2a32f468880a109823502002c00501c100ce0198eff009d00ce02781570f36000a00cc01902b9008606b81130a5e14c4716401982b2186c019813f02ae006401081010c3600cc0648127082a3de404a8089036600f2019c1270282055c00c810101f20324066809d0042028c01980b7018d00860108c3d058e0b0c03d4021987a055c012802100160b0c07940218042049c00c8c0f069e055c61e808b006a025c0b38f4f00a6023c3808016806b049c26b8c0e804300d461e8157003201e407c80a50472093c010806e814b1c042674035824e00641a7808b006a005a045c08b01ea0294146816701a9025605180dd018e0a340534079824e066426b861a8033056403c80171382049c0b38018812302c404c408f82821e2418281df1996024202dc38f02e20bea010c0211bb20cb46ed4021864e0c846f5401982b201e47cf815700b630f40ab808f098600640108232803330f40ab84c30972049c2628573003208ca047c07902b2049c2628f9f02ae3b042f8805b011e15fc032816518260a8c1c28e7a80b7002c01282c700b501e60ac8c3d1f3e055c03c80e88123))) (q (ReplayFast.packedGroup 5 0x1c0498f5d001a0b5400985f11d82008423b8ffb0b3604cc0288bbd001d004e01d801180ba03c2003c049001a11cc0038f2e8013000409e8058800f01dc7724005977e0282000c00b00d2000c09e813900220004004801a800301a400d80af00ee01a400c800b05aa000c023807f0b46001c0028efb005e00540cf8001012e0d2c1a3834d00ca125c25b8052800309b400185eb0026000413e81b1003e01ec66c8cc319a233cc12883c8803f36c47b68e2080332e0c03d8c84802301a4001813d002204e400c80090b460b6c021801f058e29d200cc0690035004603480031f3e30e400a8011000f001c0264017867a00b2005c0a70015004e03b8102801f01dc11b400d815e018a005c08f121201f474082cf1455002674b806a800f04f4001c00700060062003c009010e000c009800b0062003c00681d500060024009800b0062003c04380a30bce02ac00681db0362001a007c003012a0e7c05240098006004c03b800b0062016c12240038026003c009800303623cac03a85a306ba0022001c0131faa01fc001803d00963bec2d182fd08ee02b47768007800e021404483a1002e37340b78db0802700ec02680130036001c1d0803102ce06645a44013810e001c008801b00aa015c6b48db10046029c17180a50146004c0154023800e02741d780b30027179c0d8803f1c41004677d801a800f001c6c580690022363403c8d888023001c6c5801106760d746be80711b1100460038d8b00d2332403d8d88800f001c6be803500ee001c6be801106c200a46c680bb0046022c6c74011802201b46c64007800e004603b8011009d001e0038d8d1af6009c09f8d52800f332401b808d05d60d840098d050142036469780b91b9635c46a9846700663d9c757869d1aea18fc03081b5000d00d61b080af01020d7423680b519920144682801381b60282008c52b00be363c2978d9100b602ec01c8d7d08da372401a80130022085c02040398a56016c02f8d8f0a5e364417584610142019c2588d89006a04fc6ba80451aa62ee401c8d0480cf0d8402c405f86c202bc04083d500e6017c03340978aaa11dc1f6838d02c1010e0548042812702bc05f409180ee013a045c533009d003619d8495001a133203bce1f011e01be053806f121201bc053807c80df0b1404782c7124d00c605382e2801f04fc007803080d710b42f84067815e0d52029c23b050e08e201dc03b19d201dc676403b811601ec70a400d886e00ec0064049815e0202020c08f01a5000e005813f000604f400583370091002e005806f027a002c7fa83d301620cec040400b827a3fd41e983af0016006405b80b2805b) (q (ReplayFast.packedGroup 2 0xc00080a700de17d400382e30122002c0048005074a02644758083003a03aa005c00100e60094044400980062492003c06f0c4a03aa000c08f0002248c001c2c50015000600080070012005c00580070022000a004c0030092002425d81990169002604981991ff617c2003c0010016024409e81390012) (ReplayFast.packedGroup 0 0x23c00180a71212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22963 : (runProg 6 (evenMask 217) (s22963,get4 s22963 0) p22963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h44 h64 h72 h76 h80 h88 h92 h99 h102 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1134 88),Z5501,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2361 109),Z6280,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z7742,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z147,(R Z4862 u72 72),Z147,Z147⟩,⟨(R (R Z1408 u92 92) u95 95),Z5644,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u49 Z2577 49),(R Z6588 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3538⟩,⟨⟨(R u76 Z499 76),Z5252,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1763 u102 102),Z5775,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2785 u102 102),(R (R Z6916 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3876⟩,⟨⟨Z924,Z5377,Z924,Z924⟩,⟨Z2133,Z6024,Z2133,Z2133⟩,⟨Z2984,(R Z7364 u99 99),Z2984,Z2984⟩,(R (R Z4388 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4774 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1229 88),Z5528,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u80 Z2470 80),Z6412,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3318,(R (R (R Z7795 u64 64) u99 99) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z195 1),(R Z4892 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),(R (R Z5675 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2628,Z6674,Z2628,Z2628⟩,Z3644⟩,⟨⟨(R u76 Z542 76),(R (R Z5281 u38 38) u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u44 Z1829 44),(R (R Z5809 u38 38) u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u103 Z2829 103),(R (R Z7000 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4030 u72 72)⟩,⟨⟨Z969,Z5408,Z969,Z969⟩,⟨(R u44 Z2198 44),Z6092,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3000,(R Z7519 u92 92),Z3000,Z3000⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4806 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),(R (R Z5558 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2511 113),(R Z6502 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3380⟩,⟨⟨Z300,Z5204,Z300,Z300⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5714,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨Z2671,(R (R Z6747 u64 64) u128 128),Z2671,Z2671⟩,Z3758⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5305,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5850,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2872,(R Z7139 u99 99),Z2872,Z2872⟩,Z4234⟩,⟨⟨Z1004,Z5438,Z1004,Z1004⟩,⟨(R u44 Z2253 44),Z6156,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3042,(R (R Z7596 u64 64) u128 128),Z3042,Z3042⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4836 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,Z5593,Z1353,Z1353⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5229,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5744,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2736,Z6842,Z2736,Z2736⟩,Z3818⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5335,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨Z2953,(R Z7259 u99 99),Z2953,Z2953⟩,Z4288⟩,⟨⟨(R u93 Z1070 93),(R (R Z5475 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3066 44),(R (R Z7699 u92 92) u99 99),(R u44 Z3066 44),(R u44 Z3066 44)⟩,(R (R Z4604 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4692,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1167,Z5508,Z1167,Z1167⟩,⟨(R u45 Z2385 45),(R Z6358 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3206 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z4870 u38 38) u72 72) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1414,Z5649,Z1414,Z1414⟩,⟨(R u49 Z2587 49),Z6608,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3585⟩,⟨⟨(R Z510 u78 78),(R (R Z5259 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1789,Z5786,Z1789,Z1789⟩,⟨Z2796,(R Z6948 u92 92),Z2796,Z2796⟩,(R Z3982 u72 72)⟩,⟨⟨Z929,(R (R Z5383 u38 38) u102 102),Z929,Z929⟩,⟨(R u44 Z2152 44),Z6036,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2988,(R (R (R Z7369 u64 64) u99 99) u128 128),Z2988,Z2988⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4781 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1236 88),Z5532,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3324,(R (R Z7814 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z244,(R Z4899 u72 72),Z244,Z244⟩,⟨(R u93 Z1493 93),Z5692,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,Z3651⟩,⟨⟨(R u76 Z546 76),Z5292,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u44 Z1833 44),(R (R Z5813 u38 38) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2835,(R (R Z7035 u64 64) u128 128),Z2835,Z2835⟩,(R Z4046 u72 72)⟩,⟨⟨Z984,Z5415,Z984,Z984⟩,⟨(R (R Z2236 u99 99) u108 108),Z6108,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3026,(R Z7531 u99 99),Z3026,Z3026⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4814 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,Z5574,Z1307,Z1307⟩,⟨(R u113 Z2515 113),(R Z6514 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3397⟩,⟨⟨(R u103 Z341 103),Z5208,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u31 (R u29 Z1564 29) 31),(R (R Z5721 u38 38) u102 102),(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨Z2675,(R (R Z6778 u64 64) u128 128),Z2675,Z2675⟩,Z3763⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z5309,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5861,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u88 Z2882 88),(R Z7143 u99 99),(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4244⟩,⟨⟨(R Z1015 u24 24),Z5451,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6178,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3046,(R Z7601 u99 99),Z3046,Z3046⟩,(R (R Z4554 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4842 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1357 u92 92),(R (R Z5608 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩,⟨⟨(R u65 Z441 65),Z5235,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2759 u38 38),(R (R (R Z6855 u64 64) u99 99) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5343 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2050,(R Z5986 u92 92),Z2050,Z2050⟩,⟨Z2965,(R (R (R Z7264 u64 64) u99 99) u128 128),Z2965,Z2965⟩,Z4322⟩,⟨⟨(R u93 Z1083 93),(R (R Z5479 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2325 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R (R Z7704 u64 64) u92 92) u99 99) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,(R (R Z4612 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4720,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1178 88),Z5517,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6378,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,(R Z7772 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R Z167 u12 12),(R (R (R Z4874 u38 38) u72 72) u102 102),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1420,(R (R Z5654 u38 38) u102 102),Z1420,Z1420⟩,⟨(R u49 Z2591 49),Z6624,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨Z531,Z5271,Z531,Z531⟩,⟨(R u44 Z1820 44),(R (R Z5799 u38 38) u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2817,Z6965,Z2817,Z2817⟩,(R Z4010 u72 72)⟩,⟨⟨Z933,(R (R Z5387 u38 38) u102 102),Z933,Z933⟩,⟨Z2182,(R Z6058 u92 92),Z2182,Z2182⟩,⟨Z2992,(R (R Z7394 u64 64) u128 128),Z2992,Z2992⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4789 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1245 88),Z5545,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u49 Z2497 49),Z6436,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,(R (R Z7841 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z261 14),Z5193,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1497 93),Z5700,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2654,Z6696,Z2654,Z2654⟩,Z3725⟩,⟨⟨Z554,Z5296,Z554,Z554⟩,⟨Z1837,Z5839,Z1837,Z1837⟩,⟨Z2846,(R Z7086 u99 99),Z2846,Z2846⟩,Z4196⟩,⟨⟨Z989,(R (R Z5422 u38 38) u102 102),Z989,Z989⟩,⟨(R (R Z2240 u99 99) u108 108),Z6132,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3031,(R (R (R Z7538 u64 64) u99 99) u128 128),Z3031,Z3031⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4822 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z5579,Z1327,Z1327⟩,⟨(R u113 Z2519 113),(R Z6524 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3418⟩,⟨⟨(R u103 Z346 103),Z5215,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u31 (R u29 Z1568 29) 31),Z5732,(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨Z2680,(R (R Z6805 u64 64) u128 128),Z2680,Z2680⟩,Z3774⟩,⟨⟨(R u80 Z755 80),Z5315,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u103 Z2012 103),Z5868,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2895 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4260⟩,⟨⟨(R u88 Z1021 88),Z5459,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z2313 109),(R Z6192 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3050,(R (R Z7622 u64 64) u128 128),Z3050,Z3050⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4847 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,(R (R Z5621 u38 38) u102 102),Z1368,Z1368⟩,⟨(R u113 Z2553 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩,⟨⟨Z455,Z5242,Z455,Z455⟩,⟨Z1736,(R (R Z5758 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2771,(R (R Z6877 u64 64) u128 128),Z2771,Z2771⟩,Z3848⟩,⟨⟨Z905,Z5358,Z905,Z905⟩,⟨(R u103 Z2064 103),(R Z5996 u99 99),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2972,(R (R Z7319 u64 64) u128 128),Z2972,Z2972⟩,(R (R Z4335 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z5491,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨(R u45 Z2330 45),(R Z6250 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z7726 u64 64) u92 92) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,(R (R Z4618 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4768 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,(R (R Z5523 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6400 u64 64) u128 128),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7785 u99 99),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4886 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1428,Z5668,Z1428,Z1428⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3637⟩,⟨⟨(R Z537 u12 12),Z5276,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1825,(R (R Z5805 u38 38) u102 102),Z1825,Z1825⟩,⟨(R u103 Z2821 103),(R Z6984 u92 92),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R (R Z4016 u38 38) u72 72) u102 102)⟩,⟨⟨Z959,Z5399,Z959,Z959⟩,⟨(R Z2186 u108 108),Z6080,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2996,Z7495,Z2996,Z2996⟩,(R (R Z4434 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4797 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R Z5554 u38 38) u102 102),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u113 Z2507 113),(R Z6494 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R (R Z7848 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5198,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1530 93),(R (R Z5708 u38 38) u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2665,(R (R Z6710 u64 64) u128 128),Z2665,Z2665⟩,Z3732⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5300,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1860,Z5846,Z1860,Z1860⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7127 u64 64) u92 92) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R (R Z4219 u38 38) u102 102)⟩,⟨⟨Z997,Z5429,Z997,Z997⟩,⟨(R u44 Z2245 44),Z6146,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3035,(R (R Z7579 u92 92) u99 99),Z3035,Z3035⟩,(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4829 u38 38) u72 72) u102 102),Z87,Z87⟩,⟨Z1342,Z5585,Z1342,Z1342⟩,⟨(R u49 Z2524 49),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3454⟩,⟨⟨Z360,Z5221,Z360,Z360⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5736,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2714 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3797⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5326,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5954,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2934 113),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4274⟩,⟨⟨(R u88 Z1028 88),Z5466,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z2317 109),Z6212,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,(R Z7689 u92 92),Z3056,Z3056⟩,(R (R Z4599 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4854 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z5635,Z1401,Z1401⟩,⟨(R u113 Z2557 113),(R Z6580 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3512⟩,⟨⟨(R Z483 u12 12),Z5246,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1759 u102 102),Z5770,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2781 u102 102),(R Z6906 u92 92),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3866⟩,⟨⟨Z920,Z5368,Z920,Z920⟩,⟨(R u109 Z2115 109),Z6010,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2978,(R Z7351 u92 92),Z2978,Z2978⟩,Z4372⟩,⟨⟨(R u88 Z1124 88),Z5496,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6270,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7735 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4676,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1137 88),Z5502,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6284,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3183 u30 30) u61 61),(R (R Z7747 u64 64) u128 128),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z148,(R Z4865 u72 72),Z148,Z148⟩,⟨(R (R Z1409 u92 92) u95 95),Z5645,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u49 Z2578 49),(R Z6596 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3566⟩,⟨⟨(R u76 Z500 76),Z5253,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1786 u39 39),Z5776,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2786 u102 102),Z6924,(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3878⟩,⟨⟨Z926,Z5378,Z926,Z926⟩,⟨Z2136,(R (R Z6026 u64 64) u128 128),Z2136,Z2136⟩,⟨Z2985,(R Z7365 u99 99),Z2985,Z2985⟩,Z4393⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1231 88),Z5529,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u80 Z2476 80),(R Z6414 u99 99),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3319,(R (R (R Z7796 u64 64) u99 99) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z221 65),(R Z4894 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1486 93),(R (R Z5676 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2635,Z6676,Z2635,Z2635⟩,Z3645⟩,⟨⟨(R u76 Z543 76),(R (R Z5282 u38 38) u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1830,(R (R Z5810 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u103 Z2830 103),(R (R Z7015 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4032 u72 72)⟩,⟨⟨Z970,Z5409,Z970,Z970⟩,⟨(R u44 Z2199 44),(R (R Z6098 u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3012,(R (R (R Z7521 u64 64) u92 92) u128 128),Z3012,Z3012⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4810 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z5566,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2512 113),(R Z6504 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩,⟨⟨Z302,Z5205,Z302,Z302⟩,⟨(R u31 (R u29 Z1555 29) 31),(R (R Z5718 u38 38) u102 102),(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨Z2672,(R (R Z6763 u64 64) u128 128),Z2672,Z2672⟩,Z3759⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5306,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5851,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u88 Z2873 88),(R Z7140 u99 99),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4236⟩,⟨⟨Z1005,Z5440,Z1005,Z1005⟩,⟨(R u44 Z2254 44),(R (R Z6166 u64 64) u128 128),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3043,(R Z7597 u99 99),Z3043,Z3043⟩,Z4538⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4837 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1354 u92 92),Z5596,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2530 49),Z6550,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3462⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5230,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5745,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2745,(R (R Z6847 u64 64) u128 128),Z2745,Z2745⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5336,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2047,Z5974,Z2047,Z2047⟩,⟨Z2958,(R Z7261 u99 99),Z2958,Z2958⟩,Z4292⟩,⟨⟨(R u93 Z1076 93),(R (R Z5476 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3068 44),(R (R Z7701 u92 92) u99 99),(R u44 Z3068 44),(R u44 Z3068 44)⟩,(R (R Z4606 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4700,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1171 u21 21) u24 24),Z5509,(R (R Z1171 u21 21) u24 24),(R (R Z1171 u21 21) u24 24)⟩,⟨(R u45 Z2386 45),Z6362,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3207 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z164,(R (R (R Z4871 u38 38) u72 72) u102 102),Z164,Z164⟩,⟨Z1415,Z5650,Z1415,Z1415⟩,⟨(R u49 Z2588 49),Z6610,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨Z512,Z5261,Z512,Z512⟩,⟨(R Z1791 u39 39),Z5788,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2809,(R (R Z6958 u64 64) u128 128),Z2809,Z2809⟩,(R Z4002 u72 72)⟩,⟨⟨Z930,(R (R Z5384 u38 38) u102 102),Z930,Z930⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨Z2989,(R (R Z7376 u64 64) u128 128),Z2989,Z2989⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4782 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1238 88),(R (R Z5533 u38 38) u102 102),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3326,(R (R Z7816 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z247,(R Z4901 u72 72),Z247,Z247⟩,⟨(R u93 Z1494 93),Z5696,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2651,(R (R Z6688 u64 64) u128 128),Z2651,Z2651⟩,Z3689⟩,⟨⟨(R u76 Z547 76),Z5293,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1834,(R (R Z5814 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2840,(R Z7044 u99 99),Z2840,Z2840⟩,(R Z4047 u72 72)⟩,⟨⟨Z985,Z5416,Z985,Z985⟩,⟨(R (R Z2237 u99 99) u108 108),Z6120,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3028,(R Z7533 u99 99),Z3028,Z3028⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4817 u38 38) u72 72) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,Z5575,Z1321,Z1321⟩,⟨(R u113 Z2516 113),(R Z6516 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3399⟩,⟨⟨(R u103 Z342 103),Z5211,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u31 (R u29 Z1565 29) 31),(R (R Z5722 u38 38) u102 102),(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨Z2676,Z6793,Z2676,Z2676⟩,Z3764⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z5310,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u103 Z2006 103),Z5862,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u88 Z2885 88),(R (R (R Z7144 u64 64) u99 99) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z4248⟩,⟨⟨(R u88 Z1016 88),Z5452,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6182,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3047,(R Z7602 u99 99),Z3047,Z3047⟩,(R (R Z4555 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4843 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1359 u92 92),Z5614,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩,⟨⟨(R u65 Z446 65),(R (R Z5238 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,(R (R Z5754 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2762,Z6857,Z2762,Z2762⟩,Z3842⟩,⟨⟨Z883,Z5345,Z883,Z883⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5988 u92 92),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2967,(R (R Z7282 u64 64) u128 128),Z2967,Z2967⟩,Z4326⟩,⟨⟨Z1091,(R (R Z5480 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7706 u92 92),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,(R (R Z4614 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1180 88),Z5519,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2420 109),Z6382,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7774 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1422,Z5658,Z1422,Z1422⟩,⟨(R u113 Z2602 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩,⟨⟨(R Z534 u12 12),Z5273,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1821,(R (R Z5801 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2818,(R (R Z6970 u64 64) u128 128),Z2818,Z2818⟩,(R Z4012 u72 72)⟩,⟨⟨Z934,(R (R Z5388 u38 38) u102 102),Z934,Z934⟩,⟨(R Z2183 u108 108),Z6064,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2993,(R (R Z7396 u64 64) u128 128),Z2993,Z2993⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5546,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u49 Z2499 49),Z6440,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3339,(R (R Z7842 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z270 u38 38),Z5194,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u93 Z1499 93) u95 95),Z5701,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨Z2659,(R (R Z6700 u64 64) u128 128),Z2659,Z2659⟩,Z3726⟩,⟨⟨Z555,Z5297,Z555,Z555⟩,⟨(R u44 Z1838 44),Z5840,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2852,(R Z7098 u99 99),Z2852,Z2852⟩,Z4204⟩,⟨⟨Z991,Z5425,Z991,Z991⟩,⟨(R Z2241 u99 99),(R Z6134 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3032,(R (R Z7545 u64 64) u128 128),Z3032,Z3032⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4823 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1329 u25 25) u30 30),Z5580,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u113 Z2521 113),(R Z6526 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3427⟩,⟨⟨(R Z347 u72 72),Z5217,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u31 (R u29 Z1569 29) 31),Z5733,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u49 Z2682 49),(R Z6807 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨(R u80 Z757 80),Z5316,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u103 Z2013 103),Z5869,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4262⟩,⟨⟨(R u88 Z1022 88),Z5461,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R (R Z7631 u64 64) u128 128),Z3051,Z3051⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4848 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,(R (R Z5622 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2554 113),(R Z6570 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨Z459,Z5243,Z459,Z459⟩,⟨(R Z1737 u38 38),(R (R Z5759 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2773,(R (R Z6882 u64 64) u128 128),Z2773,Z2773⟩,Z3854⟩,⟨⟨Z906,Z5359,Z906,Z906⟩,⟨Z2073,Z5998,Z2073,Z2073⟩,⟨Z2973,(R Z7323 u99 99),Z2973,Z2973⟩,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z5493,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨(R u45 Z2332 45),(R Z6252 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R Z4619 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4770 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,Z5525,Z1193,Z1193⟩,⟨(R u109 Z2424 109),(R Z6406 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R Z7786 u64 64) u99 99) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4887 u72 72),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1431,Z5669,Z1431,Z1431⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨Z538,(R (R Z5278 u38 38) u102 102),Z538,Z538⟩,⟨(R u44 Z1826 44),(R (R Z5806 u38 38) u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2822,(R Z6986 u92 92),Z2822,Z2822⟩,(R Z4023 u72 72)⟩,⟨⟨Z960,Z5400,Z960,Z960⟩,⟨(R Z2188 u108 108),Z6082,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,(R (R Z7500 u64 64) u128 128),Z2997,Z2997⟩,Z4444⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4798 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z5555 u38 38) u102 102),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u113 Z2508 113),(R Z6496 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3355,(R (R Z7851 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z5199 u38 38) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1531 93),Z5710,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2668,(R (R Z6712 u64 64) u128 128),Z2668,Z2668⟩,Z3735⟩,⟨⟨(R u76 Z593 76),Z5302,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1863,Z5847,Z1863,Z1863⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7128 u99 99),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R (R Z4220 u38 38) u102 102)⟩,⟨⟨Z998,Z5430,Z998,Z998⟩,⟨(R u44 Z2247 44),Z6148,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3037,(R Z7582 u92 92),Z3037,Z3037⟩,Z4528⟩⟩,⟨⟨⟨Z88,(R Z4831 u72 72),Z88,Z88⟩,⟨Z1343,Z5587,Z1343,Z1343⟩,⟨(R u49 Z2525 49),(R Z6536 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3455⟩,⟨⟨Z366,Z5225,Z366,Z366⟩,⟨Z1659,Z5737,Z1659,Z1659⟩,⟨(R u113 Z2719 113),(R Z6833 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5328,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 Z2027 103),Z5956,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2939 113),(R Z7248 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4276⟩,⟨⟨Z1031,Z5470,Z1031,Z1031⟩,⟨(R u109 Z2318 109),Z6214,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3060 44),(R Z7691 u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4856 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1402,Z5636,Z1402,Z1402⟩,⟨(R u113 Z2558 113),(R Z6582 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3514⟩,⟨⟨(R u76 Z488 76),Z5247,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1760 u102 102),Z5771,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2782,Z6907,Z2782,Z2782⟩,Z3868⟩,⟨⟨Z921,(R (R Z5373 u38 38) u102 102),Z921,Z921⟩,⟨(R u109 Z2116 109),Z6012,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2979,Z2979⟩,Z4376⟩,⟨⟨(R u88 Z1125 88),Z5498,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6272,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3158,(R Z7737 u99 99),Z3158,Z3158⟩,Z4656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1146,Z5503,Z1146,Z1146⟩,⟨Z2382,(R (R Z6292 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3201,(R (R Z7758 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z154,(R Z4866 u72 72),Z154,Z154⟩,⟨(R (R Z1411 u92 92) u95 95),Z5646,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u49 Z2579 49),(R (R (R Z6598 u64 64) u99 99) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3581⟩,⟨⟨(R u76 Z501 76),Z5254,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1787 u39 39),Z5783,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2787,(R (R Z6931 u64 64) u128 128),Z2787,Z2787⟩,Z3879⟩,⟨⟨Z927,Z5379,Z927,Z927⟩,⟨(R u44 Z2150 44),(R (R Z6028 u64 64) u128 128),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2986,(R Z7366 u99 99),Z2986,Z2986⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4777 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1232 88),Z5530,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6416 u99 99),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3320,(R (R Z7807 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z232 65),(R Z4895 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1487 93),(R (R Z5679 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2645,Z6678,Z2645,Z2645⟩,Z3647⟩,⟨⟨(R u76 Z544 76),(R (R Z5283 u38 38) u102 102),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1831,(R (R Z5811 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u103 Z2832 103),(R (R Z7026 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4036 u72 72)⟩,⟨⟨Z979,Z5410,Z979,Z979⟩,⟨Z2209,(R (R Z6100 u64 64) u128 128),Z2209,Z2209⟩,⟨Z3018,(R Z7522 u99 99),Z3018,Z3018⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4812 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),Z5568,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2513 113),(R Z6510 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3393⟩,⟨⟨Z308,Z5206,Z308,Z308⟩,⟨(R u31 (R u29 Z1556 29) 31),(R (R Z5719 u38 38) u102 102),(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨Z2673,Z6766,Z2673,Z2673⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5307,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1870 u108 108),Z5852,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u88 Z2876 88),(R Z7141 u99 99),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z4238⟩,⟨⟨Z1009,Z5442,Z1009,Z1009⟩,⟨(R u44 Z2256 44),(R (R Z6168 u64 64) u128 128),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3044,(R Z7599 u99 99),Z3044,Z3044⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4839 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1355 u92 92),(R (R Z5599 u38 38) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3467⟩,⟨⟨(R u1 Z408 1),Z5231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2749,(R Z6848 u99 99),Z2749,Z2749⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5337,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨Z2959,(R Z7262 u99 99),Z2959,Z2959⟩,Z4296⟩,⟨⟨(R u93 Z1077 93),(R (R Z5477 u38 38) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3072 44),(R (R Z7702 u92 92) u99 99),(R u44 Z3072 44),(R u44 Z3072 44)⟩,(R (R Z4608 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4704,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1175 88),(R (R Z5512 u38 38) u102 102),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2409 109),(R Z6366 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3208 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z165 u12 12),(R (R (R Z4872 u38 38) u72 72) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1417,Z5651,Z1417,Z1417⟩,⟨(R u49 Z2589 49),Z6612,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩,⟨⟨Z524,Z5265,Z524,Z524⟩,⟨Z1818,(R (R Z5797 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2815,(R Z6960 u92 92),Z2815,Z2815⟩,(R Z4006 u72 72)⟩,⟨⟨Z931,(R (R Z5385 u38 38) u102 102),Z931,Z931⟩,⟨Z2170,Z6050,Z2170,Z2170⟩,⟨Z2990,(R (R Z7387 u64 64) u128 128),Z2990,Z2990⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4783 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1240 88),Z5537,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3328,(R (R Z7836 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z249 14),(R Z4902 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1495 93),Z5698,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2652,Z6692,Z2652,Z2652⟩,Z3690⟩,⟨⟨(R u76 Z548 76),Z5294,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u44 Z1835 44),(R (R Z5815 u38 38) u102 102),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2841,(R Z7059 u99 99),Z2841,Z2841⟩,(R Z4048 u72 72)⟩,⟨⟨Z986,Z5418,Z986,Z986⟩,⟨(R Z2238 u108 108),(R Z6126 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3029,(R Z7535 u99 99),Z3029,Z3029⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4819 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z5577,Z1322,Z1322⟩,⟨(R u113 Z2517 113),(R Z6518 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3413⟩,⟨⟨(R u103 Z344 103),Z5212,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u31 (R u29 Z1566 29) 31),(R (R Z5723 u38 38) u102 102),(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨Z2677,(R Z6795 u92 92),Z2677,Z2677⟩,Z3765⟩,⟨⟨Z724,Z5311,Z724,Z724⟩,⟨(R u103 Z2007 103),Z5865,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2887 u128 128),(R (R Z7151 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4252⟩,⟨⟨Z1018,Z5457,Z1018,Z1018⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3048,(R (R (R Z7604 u64 64) u99 99) u128 128),Z3048,Z3048⟩,(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4844 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,Z5616,Z1360,Z1360⟩,⟨(R u113 Z2551 113),Z6564,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩,⟨⟨(R u65 Z447 65),Z5240,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1733 u38 38),(R (R Z5756 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2764,(R (R Z6862 u64 64) u128 128),Z2764,Z2764⟩,Z3843⟩,⟨⟨Z894,Z5353,Z894,Z894⟩,⟨(R u103 Z2061 103),Z5990,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2969,(R (R Z7291 u64 64) u128 128),Z2969,Z2969⟩,Z4330⟩,⟨⟨Z1095,Z5488,Z1095,Z1095⟩,⟨(R u109 Z2328 109),Z6242,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R Z7711 u64 64) u92 92) u128 128),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩,(R (R Z4615 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4728,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1181 88),Z5520,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2421 109),Z6386,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z7775 u64 64) u99 99) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4884 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1424,(R (R Z5663 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u113 Z2603 113),Z6654,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨(R Z535 u12 12),Z5274,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1822,(R (R Z5802 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u103 Z2819 103),(R Z6982 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R (R Z4014 u38 38) u72 72) u102 102)⟩,⟨⟨Z936,(R (R Z5389 u38 38) u102 102),Z936,Z936⟩,⟨(R Z2184 u108 108),Z6070,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,(R Z7490 u92 92),Z2994,Z2994⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4792 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5552 u38 38) u102 102),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R (R Z7845 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5196,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1527 93),Z5702,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2662,Z6704,Z2662,Z2662⟩,Z3729⟩,⟨⟨Z557,Z5298,Z557,Z557⟩,⟨Z1856,Z5841,Z1856,Z1856⟩,⟨(R Z2863 u24 24),(R (R Z7106 u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z4216⟩,⟨⟨Z992,Z5426,Z992,Z992⟩,⟨(R u44 Z2243 44),(R Z6136 u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3033,(R (R Z7556 u64 64) u128 128),Z3033,Z3033⟩,(R (R Z4518 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4824 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5582,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2522,(R Z6528 u92 92),Z2522,Z2522⟩,Z3428⟩,⟨⟨Z354,Z5219,Z354,Z354⟩,⟨Z1606,Z5734,Z1606,Z1606⟩,⟨(R u113 Z2708 113),(R Z6809 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩,⟨⟨(R Z776 u95 95),Z5322,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5871,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2927 113),(R Z7218 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4266⟩,⟨⟨Z1025,Z5463,Z1025,Z1025⟩,⟨(R u109 Z2315 109),(R Z6200 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R (R Z7632 u64 64) u128 128),Z3052,Z3052⟩,(R (R Z4595 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4850 u38 38) u72 72) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,(R (R Z5624 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2555 113),(R Z6572 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨(R u14 Z465 14),Z5244,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1753,(R (R Z5760 u38 38) u102 102),Z1753,Z1753⟩,⟨Z2775,Z6888,Z2775,Z2775⟩,Z3855⟩,⟨⟨Z907,Z5360,Z907,Z907⟩,⟨(R (R Z2082 u72 72) u102 102),Z6006,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2975,(R (R Z7331 u64 64) u128 128),Z2975,Z2975⟩,Z4344⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z5494,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6256,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z4620 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4771 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1200 u95 95),Z5526,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2435,(R Z6408 u92 92),Z2435,Z2435⟩,⟨(R Z3263 u95 95),(R (R (R Z7790 u64 64) u99 99) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4888 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1437 u12 12),Z5670,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2616 113),Z6668,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩,⟨⟨(R u76 Z539 76),(R (R Z5279 u38 38) u102 102),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u44 Z1827 44),(R (R Z5807 u38 38) u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u103 Z2823 103),(R Z6989 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4024 u72 72)⟩,⟨⟨Z962,Z5402,Z962,Z962⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨Z2998,(R Z7512 u92 92),Z2998,Z2998⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4799 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R (R Z5556 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2509 113),(R (R Z6498 u92 92) u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5201,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1533 93),Z5712,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2669,Z6718,Z2669,Z2669⟩,Z3741⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5303,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5848,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2867,(R (R Z7136 u64 64) u128 128),Z2867,Z2867⟩,Z4228⟩,⟨⟨Z999,(R (R Z5434 u38 38) u102 102),Z999,Z999⟩,⟨(R u44 Z2248 44),Z6150,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3038,(R (R (R Z7587 u64 64) u92 92) u128 128),Z3038,Z3038⟩,Z4532⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4833 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1350,Z5588,Z1350,Z1350⟩,⟨(R u49 Z2526 49),Z6540,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3456⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5226 u38 38) u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2731,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2731,Z2731⟩,Z3811⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z5331 u38 38) u102 102),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5958,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2942,(R (R Z7256 u64 64) u128 128),Z2942,Z2942⟩,(R (R Z4278 u38 38) u102 102)⟩,⟨⟨(R u88 Z1034 88),Z5472,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3061,Z3061⟩,(R (R Z4602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R (R Z4859 u38 38) u72 72) u102 102),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1406,Z5641,Z1406,Z1406⟩,⟨Z2575,(R Z6584 u99 99),Z2575,Z2575⟩,Z3531⟩,⟨⟨(R u76 Z489 76),Z5248,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1761 u102 102),Z5772,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2783 u102 102),Z6909,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3874⟩,⟨⟨Z922,Z5375,Z922,Z922⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2982,(R (R Z7361 u64 64) u128 128),Z2982,Z2982⟩,(R (R Z4386 u38 38) u102 102)⟩,⟨⟨(R u88 Z1132 88),Z5499,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2356 109),Z6274,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3175,(R Z7739 u99 99),Z3175,Z3175⟩,Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z5505,Z1148,Z1148⟩,⟨(R u45 Z2383 45),Z6350,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3205 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z160,(R (R (R Z4869 u38 38) u72 72) u102 102),Z160,Z160⟩,⟨(R Z1412 u95 95),Z5647,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u49 Z2586 49),(R (R (R Z6600 u64 64) u99 99) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3582⟩,⟨⟨Z505,Z5255,Z505,Z505⟩,⟨(R Z1788 u39 39),Z5785,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2789,Z6946,Z2789,Z2789⟩,Z3882⟩,⟨⟨Z928,Z5380,Z928,Z928⟩,⟨(R u44 Z2151 44),Z6030,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2987,(R Z7368 u99 99),Z2987,Z2987⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4780 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1234 88),Z5531,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u49 Z2490 49),Z6420,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R (R Z7811 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z233 65),(R Z4896 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1488 93),Z5689,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2646,Z6680,Z2646,Z2646⟩,Z3649⟩,⟨⟨(R u76 Z545 76),(R (R Z5284 u38 38) u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u44 Z1832 44),(R (R Z5812 u38 38) u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u103 Z2833 103),(R (R Z7030 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4039 u72 72)⟩,⟨⟨Z983,Z5411,Z983,Z983⟩,⟨Z2231,Z6104,Z2231,Z2231⟩,⟨Z3023,(R (R Z7530 u64 64) u128 128),Z3023,Z3023⟩,(R (R Z4479 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4813 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,Z5570,Z1304,Z1304⟩,⟨(R u113 Z2514 113),(R Z6512 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3395⟩,⟨⟨(R Z323 u39 39),Z5207,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u31 (R u29 Z1557 29) 31),(R (R Z5720 u38 38) u102 102),(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨Z2674,(R Z6770 u99 99),Z2674,Z2674⟩,Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5308,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5853,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u88 Z2879 88),(R Z7142 u99 99),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4240⟩,⟨⟨(R Z1012 u24 24),Z5449,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u44 Z2259 44),Z6172,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3045,(R Z7600 u99 99),Z3045,Z3045⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1356 u92 92),Z5603,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩,⟨⟨(R u65 Z440 65),Z5233,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2757 u38 38),(R Z6850 u99 99),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2049,Z5980,Z2049,Z2049⟩,⟨Z2962,(R Z7263 u99 99),Z2962,Z2962⟩,Z4308⟩,⟨⟨(R u93 Z1082 93),(R (R Z5478 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2324 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,(R (R Z7703 u92 92) u99 99),Z3080,Z3080⟩,(R (R Z4611 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1177 88),Z5516,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6368 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3209,(R Z7770 u99 99),Z3209,Z3209⟩⟩,⟨⟨(R Z166 u12 12),(R (R (R Z4873 u38 38) u72 72) u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1418,Z5652,Z1418,Z1418⟩,⟨(R u49 Z2590 49),Z6616,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩,⟨⟨Z529,(R (R Z5268 u38 38) u102 102),Z529,Z529⟩,⟨Z1819,(R (R Z5798 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u103 Z2816 103),Z6963,(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4009 u72 72)⟩,⟨⟨Z932,(R (R Z5386 u38 38) u102 102),Z932,Z932⟩,⟨Z2179,Z6052,Z2179,Z2179⟩,⟨Z2991,(R (R Z7391 u64 64) u128 128),Z2991,Z2991⟩,Z4418⟩⟩,⟨⟨⟨Z35,(R Z4787 u72 72),Z35,Z35⟩,⟨(R u88 Z1242 88),(R (R Z5542 u38 38) u102 102),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u49 Z2496 49),Z6432,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,(R (R Z7839 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u14 Z258 14),(R Z4903 u72 72),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1496 93),Z5699,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2653,Z6694,Z2653,Z2653⟩,Z3691⟩,⟨⟨Z550,Z5295,Z550,Z550⟩,⟨(R u44 Z1836 44),(R (R Z5816 u38 38) u102 102),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2843,(R (R Z7067 u64 64) u128 128),Z2843,Z2843⟩,Z4192⟩,⟨⟨Z988,Z5419,Z988,Z988⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6128 u92 92),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3030,(R Z7537 u99 99),Z3030,Z3030⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4821 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z5578,Z1323,Z1323⟩,⟨(R u113 Z2518 113),(R Z6520 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨(R u103 Z345 103),(R (R Z5213 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u31 (R u29 Z1567 29) 31),(R (R Z5724 u38 38) u102 102),(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨Z2679,Z6800,Z2679,Z2679⟩,Z3767⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5312,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u103 Z2011 103),Z5867,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2893,(R (R Z7162 u64 64) u128 128),Z2893,Z2893⟩,Z4254⟩,⟨⟨Z1019,Z5458,Z1019,Z1019⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6190 u92 92),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3049,(R (R Z7611 u64 64) u128 128),Z3049,Z3049⟩,Z4564⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4846 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u31 Z1365 31),(R (R Z5620 u38 38) u102 102),(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u113 Z2552 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩,⟨⟨(R u65 Z452 65),Z5241,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1735 u38 38),(R (R Z5757 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2769,(R (R Z6873 u64 64) u128 128),Z2769,Z2769⟩,Z3847⟩,⟨⟨Z897,(R (R Z5354 u38 38) u102 102),Z897,Z897⟩,⟨(R u103 Z2062 103),Z5992,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2970,(R Z7311 u99 99),Z2970,Z2970⟩,(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z1114,Z5490,Z1114,Z1114⟩,⟨Z2329,Z6244,Z2329,Z2329⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z7722 u64 64) u92 92) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,(R (R Z4616 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1184 88),Z5521,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7783 u99 99),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4885 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1426,Z5665,Z1426,Z1426⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨(R Z536 u12 12),Z5275,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u44 Z1823 44),(R (R Z5803 u38 38) u102 102),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2820,(R (R Z6983 u92 92) u99 99),Z2820,Z2820⟩,(R (R (R Z4015 u38 38) u72 72) u102 102)⟩,⟨⟨Z941,Z5397,Z941,Z941⟩,⟨(R Z2185 u108 108),Z6078,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2995,(R Z7492 u99 99),Z2995,Z2995⟩,Z4430⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4796 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5553 u38 38) u102 102),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u113 Z2506 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R (R Z7847 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5197,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1528 93),Z5707,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2663,(R (R Z6708 u64 64) u128 128),Z2663,Z2663⟩,Z3730⟩,⟨⟨Z564,Z5299,Z564,Z564⟩,⟨Z1857,Z5842,Z1857,Z1857⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7119 u92 92) u99 99),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R (R Z4218 u38 38) u102 102)⟩,⟨⟨Z993,Z5427,Z993,Z993⟩,⟨(R u44 Z2244 44),Z6138,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3034,(R (R Z7565 u64 64) u128 128),Z3034,Z3034⟩,(R (R Z4519 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4825 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5583,Z1341,Z1341⟩,⟨(R u49 Z2523 49),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3452⟩,⟨⟨Z357,Z5220,Z357,Z357⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5735,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2713 113),Z6812,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5324,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5872,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2928 113),(R (R Z7239 u92 92) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4270⟩,⟨⟨(R u88 Z1027 88),(R (R Z5464 u38 38) u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z2316 109),Z6210,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3055 44),(R (R Z7688 u92 92) u99 99),(R u44 Z3055 44),(R u44 Z3055 44)⟩,(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4852 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1400,Z5634,Z1400,Z1400⟩,⟨(R u113 Z2556 113),(R Z6578 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨(R u14 Z478 14),Z5245,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1754,Z5768,Z1754,Z1754⟩,⟨Z2778,Z6903,Z2778,Z2778⟩,Z3861⟩,⟨⟨Z908,Z5362,Z908,Z908⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2976,(R (R Z7344 u92 92) u99 99),Z2976,Z2976⟩,Z4368⟩,⟨⟨(R u88 Z1122 88),Z5495,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z2335 45),(R Z6260 u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7733 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4772 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1228 88),Z5527,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6410,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,(R Z7792 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z194,(R Z4891 u72 72),Z194,Z194⟩,⟨(R Z1438 u12 12),(R (R Z5674 u38 38) u102 102),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2626 u99 99),(R (R Z6672 u64 64) u128 128),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3642⟩,⟨⟨(R u76 Z541 76),(R (R Z5280 u38 38) u102 102),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1828,(R (R Z5808 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u103 Z2827 103),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4028 u72 72)⟩,⟨⟨Z967,Z5405,Z967,Z967⟩,⟨(R u44 Z2197 44),Z6086,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2999,(R Z7516 u92 92),Z2999,Z2999⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),(R (R Z5557 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2510 113),(R (R Z6500 u92 92) u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z5203,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1535 93),Z5713,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2670,(R (R Z6730 u64 64) u128 128),Z2670,Z2670⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5304,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5849,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u88 Z2870 88),(R Z7137 u99 99),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4232⟩,⟨⟨Z1003,Z5436,Z1003,Z1003⟩,⟨(R u44 Z2250 44),Z6154,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3041,(R Z7588 u99 99),Z3041,Z3041⟩,Z4534⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4835 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1352,Z5591,Z1352,Z1352⟩,⟨(R u49 Z2527 49),Z6546,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3458⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5228,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5740,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2734,(R Z6839 u99 99),Z2734,Z2734⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5333,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5964,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2946,(R Z7257 u99 99),Z2946,Z2946⟩,(R (R Z4280 u38 38) u102 102)⟩,⟨⟨(R Z1039 u92 92),(R (R Z5474 u38 38) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3062 44),(R (R Z7697 u92 92) u99 99),(R u44 Z3062 44),(R u44 Z3062 44)⟩,(R (R Z4603 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4861 u72 72),Z141,Z141⟩,⟨(R (R Z1407 u92 92) u95 95),Z5643,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u49 Z2576 49),(R Z6586 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3533⟩,⟨⟨Z495,(R (R Z5249 u38 38) u102 102),Z495,Z495⟩,⟨Z1762,Z5773,Z1762,Z1762⟩,⟨(R Z2784 u102 102),Z6911,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3875⟩,⟨⟨Z923,Z5376,Z923,Z923⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2983,(R Z7362 u99 99),Z2983,Z2983⟩,(R (R Z4387 u38 38) u102 102)⟩,⟨⟨(R u88 Z1133 88),Z5500,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2358 109),Z6276,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z7740 u64 64) u99 99) u128 128),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩,Z4664⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22963 ok22963)
