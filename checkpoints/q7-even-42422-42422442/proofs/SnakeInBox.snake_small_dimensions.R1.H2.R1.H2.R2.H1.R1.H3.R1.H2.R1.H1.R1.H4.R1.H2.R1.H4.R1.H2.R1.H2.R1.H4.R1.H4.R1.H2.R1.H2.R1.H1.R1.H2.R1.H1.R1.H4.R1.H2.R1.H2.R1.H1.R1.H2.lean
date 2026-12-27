import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s26171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85766403637276) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 7379508363183486566428) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1135006070466281524) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1153011673687425032) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205152083657170950) (lf 138549404860460) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716973625493) (lf 7527082316872943042590) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 698140414741495816) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913337) (lf 1044936278552281108) (lf 7986913337) (lf 7986913337))) (node (node (lf 117108257235091) (lf 1008922877850550356) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564843) (lf 963880277192015912) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1130517865746268182) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 1071984265803972646) (lf 3326245) (lf 3326245))) (node (node (lf 5973155865) (lf 100065759117336) (lf 5973155865) (lf 5973155865)) (node (lf 98531217821732469624815622) (lf 1135030259721961516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1130533262130511942) (lf 1925351) (lf 1925351)) (node (lf 3359067) (lf 140753327947884) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 89620801191966) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 900805694897848348) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513262256791060552) (lf 963870383332311094) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040935654) (lf 8781532959386884407304) (lf 16040935654) (lf 16040935654))) (node (node (lf 1155085) (lf 963869282075697204) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 900806794409476126) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 1130534357481406472) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088509751603462204) (lf 8781713111068560949270) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7822230220957683957892) (lf 7526974227183351070744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2072765) (lf 116555749425192) (lf 2072765) (lf 2072765)) (node (lf 8389369885) (lf 140748495478820) (lf 8389369885) (lf 8389369885)) (node (lf 3375413) (lf 1099005864776204344) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 963880277192015918) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 138004280311896) (lf 15906709733) (lf 15906709733)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 1008893184392585246) (lf 13221601413) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 9298122869240100470812) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972254741) (lf 1135017065582559304) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 1153051256106614792) (lf 8389566579) (lf 8389566579))) (node (node (lf 1215997189164187654) (lf 963880284506996808) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653869361651925142) (lf 9298122870339612098590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 1130533258238197772) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 9002839860469435924516) (lf 3219847) (lf 3219847))) (node (node (lf 87421443301511) (lf 819738698689347608) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548473) (lf 954862082686615596) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 1130517868027969592) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 9002983993249698086980) (lf 3178821) (lf 3178821))) (node (node (lf 8117414155484147122316) (lf 8264852999531353325596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455598217) (lf 1135023662652096558) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 138005219967094) (lf 6912794663) (lf 6912794663)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 13087146024) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 954849988058644510) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 14227996756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974963) (lf 1044925283033186318) (lf 974963) (lf 974963))) (node (node (lf 10134659219) (lf 112161125695564) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 819754091852234792) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 936833944576983060) (lf 761939) (lf 761939)) (node (lf 3162383) (lf 9003074047650059616292) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 819738698689396760) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115943860034904130) (lf 13690830892) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345441489) (lf 1130522266879852612) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391821) (lf 1071984268622544976) (lf 3391821) (lf 3391821))) (node (node (lf 158336117080088) (lf 918820090991181852) (lf 158336117080088) (lf 158336117080088)) (node (lf 13758980235) (lf 7896125296833490157620) (lf 13758980235) (lf 13758980235)) (node (lf 15638249672) (lf 140754334695542) (lf 15638249672) (lf 15638249672)) (lf 900803493190197272)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 810733702350274588) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 112162400469046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 138554371817700) (lf 1044926382142177288) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 110511187370119) (lf 109955995164718) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702322458773) (lf 810734801861902366) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 882780298318929928) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105818168) (lf 1044949472692011028) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 99516339658901) (lf 1135024762163740739) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056371) (lf 13690830888) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1071941933532561430) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 1153051258119880742) (lf 3309863) (lf 3309863))) (node (node (lf 119307280507029) (lf 109961363914776) (lf 119307280507029) (lf 119307280507029)) (node (lf 963880284776317062) (lf 963869282075574318) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 140750777180230) (lf 1990891) (lf 1990891)) (node (lf 3490139) (lf 140753999036534) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 86865915265054) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 8265060165114212745244) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 918844282663174216) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 1153030365385375752) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797121270128132100) (lf 918834384642531382) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 8265060166213724373022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 1130538755527983112) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345000124) (lf 1153052356557783062) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 47830836387863) (lf 711652306692849688) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 1135030259721961512) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130512369261789222) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 9076861034940148318264) (lf 3522869) (lf 3522869))) (node (node (lf 1302683) (lf 9298113859841822457880) (lf 1302683) (lf 1302683)) (node (lf 12101460469257547055112) (lf 13690830894) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443613413) (lf 1130537661385048152) (lf 16443613413) (lf 16443613413)) (lf 3506545))) (node (node (node (lf 7231862348606289805445) (lf 86868935335966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 819741997224230942) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 138552156323916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 9076464693983683182604) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1171597) (lf 109964249923656) (lf 1171597) (lf 1171597)) (node (lf 31339772813337) (lf 109955994976296) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509769) (lf 1130511268139532302) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 7969930278730879074340) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879239) (lf 1008889885857480728) (lf 118207768879239) (lf 118207768879239)) (node (lf 565315) (lf 1135006070465789996) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1062950677531951160) (lf 14967038111) (lf 14967038111)) (node (lf 3293509) (lf 9076861041537218084932) (lf 3293509) (lf 3293509))) (node (node (lf 855771350710796430) (lf 85764994301980) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107668971721) (lf 7527091336166825705524) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 1130534364192292972) (lf 15638257831) (lf 15638257831)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 109964249595948) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 1134993975837818910) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 138552827412566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 1071984264193359886) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499739) (lf 1008905279020367912) (lf 499739) (lf 499739)) (node (lf 778315) (lf 138004279754772) (lf 778315) (lf 778315)) (node (lf 3162391) (lf 1153052357497307172) (lf 3162391) (lf 3162391))) (node (node (lf 1677910025) (lf 963853888912736280) (lf 1677910025) (lf 1677910025)) (node (lf 117111747322053) (lf 1135019264605519916) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564909264) (lf 1130533261996294212) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178833) (lf 1153051260938453072) (lf 3178833) (lf 3178833))) (node (node (lf 417827) (lf 1008892084880769052) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 116560312827956) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 6789068426640514777096) (lf 15906726091) (lf 15906726091)) (lf 13087473688)))) (node (node (node (node (lf 1138823) (lf 954870333855924252) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 918834387058524214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554371768524) (lf 7674674271766769500168) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13490135177) (lf 123156241842222) (lf 13490135177) (lf 13490135177)) (node (lf 9002839869819446395028) (lf 7822239229252087496734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1130517864806744072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 7674584207470803320854) (lf 2072827) (lf 2072827))) (node (node (lf 117110136316053) (lf 1135030259721961539) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 112157702848552) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 828752501791981604) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 7969876246530466807864) (lf 3375405) (lf 3375405))) (node (node (lf 119307280490633) (lf 7822338305145354944536) (lf 119307280490633) (lf 119307280490633)) (node (lf 1646665) (lf 12214255662) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 138004280246352) (lf 1990819) (lf 1990819)) (node (lf 3440993) (lf 1153055660864077932) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 918821190502998046) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 117658213859356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839167571) (lf 138551887888456) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713616) (lf 8781623031379431981064) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 13758472325) (lf 1008906378532118582) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957911) (lf 117658348077086) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 738675560435449868) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640652350) (lf 1044926384021225508) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47830836371463) (lf 6715326495137909162008) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228243487) (lf 376876) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 138004279902246) (lf 16980353229) (lf 16980353229)) (node (lf 3506487) (lf 1044943978355015748) (lf 3506487) (lf 3506487))) (node (node (lf 1946329101) (lf 711654505716105244) (lf 1946329101) (lf 1946329101)) (node (lf 119311039013063) (lf 1135019264605519918) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 140754334449752) (lf 16443547813) (lf 16443547813)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 10939121704) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 963857187447570462) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 9298113888429124780108) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 8781478918390379118604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155209) (lf 13691543628) (lf 1155209) (lf 1155209)) (node (lf 3825655833) (lf 123151745122344) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493337) (lf 138004279705614) (lf 123709622493337) (lf 123709622493337)) (node (lf 3383707) (lf 9002947946860493013028) (lf 3383707) (lf 3383707))) (node (node (lf 100615985488007) (lf 819738698689380376) (lf 100615985488007) (lf 100615985488007)) (node (lf 1614019) (lf 1008906378532012076) (lf 1614019) (lf 1614019)) (node (lf 6510321745) (lf 1130534360702631992) (lf 6510321745) (lf 6510321745)) (node (lf 3227975) (lf 1044953874094030918) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140077751713934) (lf 954848888546983964) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769540) (lf 7527172400960118521908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 140753327317100) (lf 16577781959) (lf 16577781959)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 548908) (lf 13356032135) (lf 13356032135)) (node (lf 93091568007182266614972436) (lf 918821190502826014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 963886876006727764) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1153056754067488782) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 1335408) (lf 46731190542357) (lf 46731190542357)) (node (lf 417835) (lf 954863182198259752) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 1130534358286712852) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845))) (node (node (lf 48929945346057) (lf 6715425574329711493144) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670172896167502018) (lf 917548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 140750642962500) (lf 843843) (lf 843843)) (node (lf 3391829) (lf 8781713147352444665944) (lf 3391829) (lf 3391829))) (node (node (lf 1466531) (lf 900805692213280796) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 138550545711156) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 7969669054559328321544) (lf 1941613) (lf 1941613)) (lf 1008913529116033048)))) (node (node (node (node (lf 1204363) (lf 89620667564060) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 9297978754052024352796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843418185) (lf 123157516910646) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 8781478916191355863048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 9297978755151535980574) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 127553751810056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585663037532) (lf 9076770944255903072278) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 6641530511650192507012) (lf 702645107438092312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389107757) (lf 15033172008) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 138004279885860) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 1044949475107930168) (lf 3506477) (lf 3506477))) (node (node (lf 972861642219094152) (lf 9298077831044803428376) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933703852103) (lf 1135007169977434158) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1130537660848177232) (lf 7315693637) (lf 7315693637)) (lf 3162467))) (node (node (node (lf 11074084997) (lf 954849988058832926) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 7896161312436369653788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8929188018558074372242) (lf 8265105225299742343240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 140753058725896) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 13422362691) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 7896161313535881281566) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 1130517865075179532) (lf 5973385241) (lf 5973385241)) (node (lf 17249050849) (lf 7969822192339821985828) (lf 17249050849) (lf 17249050849))) (node (node (lf 84023517546404981246148614) (lf 8264852997332330070040) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564831) (lf 138546786975788) (lf 1564831) (lf 1564831)) (node (lf 6510338135) (lf 1130537658029604902) (lf 6510338135) (lf 6510338135)) (node (lf 3473723) (lf 8707800059272789360708) (lf 3473723) (lf 3473723))) (node (node (lf 846763051944411276) (lf 7526983236581629083676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119310502125705) (lf 917550) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 138004683096174) (lf 7449927751) (lf 7449927751)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 1335336) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 86864505962526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 1008918474234003532) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 1071984264059142156) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114358739894408) (lf 954875276826345539) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825541145) (lf 117653515911208) (lf 3825541145) (lf 3825541145)) (node (lf 8265118743802991411352) (lf 882790749048438804) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3293449) (lf 1153040262869221412) (lf 3293449) (lf 3293449))) (node (node (lf 7895918115861830975622) (lf 963853888912719896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 954873077803057196) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 1130512371275055172) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424585) (lf 8781713137456840015942) (lf 3424585) (lf 3424585))) (node (node (lf 6509797401) (lf 85764994334748) (lf 6509797401) (lf 6509797401)) (node (lf 8560262142083443769480) (lf 900818889037381684) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 1130538762373087342) (lf 128108541542600) (lf 128108541542600)) (lf 711652308504789016))) (node (node (node (lf 9740061028098481635332) (lf 123151745310764) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 99517816152213) (lf 1008893184392413214) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 1135030259722092640) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1112522164304265398) (lf 7674584206371291693076) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 83418980732527781374738436) (lf 16913031292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548459) (lf 1135007169977434152) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 140754333892628) (lf 1827027) (lf 1827027)) (node (lf 3277089) (lf 1153035864956862502) (lf 3277089) (lf 3277089))) (node (node (lf 31337759285257) (lf 7896017195049270280216) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172895966150788) (lf 1008923970718318636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1130522267014070342) (lf 1925349) (lf 1925349)) (node (lf 3359063) (lf 1153055659521900632) (lf 3359063) (lf 3359063))) (node (node (lf 88255274378863047984037892) (lf 963856087935991836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827885064449117683724) (lf 8265105214304626065460) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 7969732104954111623176) (lf 68727060930637) (lf 68727060930637)) (lf 878288799225069596))))) (node (node (node (node (node (lf 90117) (lf 900805692213452828) (lf 90117) (lf 90117)) (node (lf 1026919682161262724) (lf 98966515908636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323589) (lf 7527172402059630149686) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 6789149491433807593480) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205152083657170948) (lf 138546787147820) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134702591025317) (lf 98966650126366) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 738675560167014408) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 1044942875622146068) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516339626131) (lf 116555749425219) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 1008916274136809512) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 127553751924758) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 140753058971686) (lf 3162407) (lf 3162407))) (node (node (lf 48932092846089) (lf 7896026202248525037592) (lf 48932092846089) (lf 48932092846089)) (node (lf 12027736550504384708614) (lf 900818886352863278) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 1130534361642156102) (lf 1990887) (lf 1990887)) (node (lf 3391835) (lf 1108016365787070574) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 89620801224734) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 112160655638556) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513271052884082760) (lf 9298122883533751631926) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16040935654) (lf 1153029265873731592) (lf 16040935654) (lf 16040935654))) (node (node (lf 42333143932939) (lf 963877534721294388) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424633159703) (lf 112160789856286) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 1098963530357309448) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 9076861016248450646038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7822230220957885309060) (lf 85772107743256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058205) (lf 1135023662652096552) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 140754334023716) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 140753059119160) (lf 3391797) (lf 3391797))) (node (node (lf 237595) (lf 7896161310237346398232) (lf 237595) (lf 237595)) (node (lf 48933166948361) (lf 1008916274136809518) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1062968269717995608) (lf 16443580645) (lf 16443580645)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 1008913529518686238) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 1134992876326748188) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 116561923440716) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 9076870015751124008968) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671480971) (lf 1008916280780783688) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 1008893185466564638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 1130534357749841932) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 1153022670682914852) (lf 3293443) (lf 3293443))) (node (node (lf 100615985504407) (lf 918817891967893528) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105533) (lf 963869282075574316) (lf 2105533) (lf 2105533)) (node (lf 778271) (lf 1130522266074546232) (lf 778271) (lf 778271)) (node (lf 3195205) (lf 1153040265016705092) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 711654510547943452) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 117655261069358) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 17181769883) (lf 16040927463) (lf 16040927463)) (lf 3441021))) (node (node (node (lf 11208302727) (lf 138551552344104) (lf 11208302727) (lf 11208302727)) (node (lf 31339638464533) (lf 963857187447603230) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 138552693194836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896983) (lf 1044926382544830478) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 112163273179212) (lf 12013707411) (lf 12013707411)) (node (lf 101717040857240) (lf 900818886352863272) (lf 101717040857240) (lf 101717040857240)) (node (lf 761931) (lf 1130517865612050452) (lf 761931) (lf 761931)) (node (lf 3244303) (lf 9076861023945032040484) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 918817891967942680) (lf 1253401) (lf 1253401)) (node (lf 97926090784102505085681668) (lf 963882476215304236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764496) (lf 127556503429188) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440973) (lf 1108013065641574480) (lf 3440973) (lf 3440973))) (node (node (lf 303139) (lf 10469343260) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 15638233288) (lf 1044912088490803208) (lf 15638233288) (lf 15638233288)) (lf 900827138058944536)))) (node (node (node (node (lf 1138821) (lf 10469531676) (lf 1138821) (lf 1138821)) (node (lf 25841275035655) (lf 9297969746852769595420) (lf 25841275035655) (lf 25841275035655)) (node (lf 8117504253868195217548) (lf 7822338321638029361206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307833233612) (lf 8707610875103090622472) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268778629) (lf 1335342) (lf 10268778629) (lf 10268778629)) (node (lf 6936804533563976614036) (lf 9297969747952281223198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 891787497707888648) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 1071984264596013076) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 117108525703317) (lf 1135024766928781398) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056363) (lf 954875276826345512) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 140747891458070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326247) (lf 9076870032243798425638) (lf 3326247) (lf 3326247))) (node (node (lf 101715094462601) (lf 8265042148516679974936) (lf 101715094462601) (lf 101715094462601)) (node (lf 1035937878814244998) (lf 1008905279020367918) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 140754334302278) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 9076870070726705397868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 810734798842003486) (lf 1409392645) (lf 1409392645)) (node (lf 128654337392778) (lf 918820093407363100) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206729) (lf 9298077857433082495048) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662171728) (lf 1044949471886704648) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10537246859) (lf 12214362166) (lf 10537246859) (lf 10537246859)) (node (lf 93696104703966975552176150) (lf 918821192918990878) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 140747891343368) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513899808129212) (lf 1153056754604359702) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47832447000599) (lf 711652306961285144) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 138546787516456) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1130517866820010022) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 9076870042139403075640) (lf 3359031) (lf 3359031))) (node (node (lf 1269907) (lf 963853890657894424) (lf 1269907) (lf 1269907)) (node (lf 119310502125765) (lf 954875276826345518) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 1108004263508508699) (lf 15906676933) (lf 15906676933)) (lf 3252619))) (node (node (node (lf 1105927) (lf 1134996726899245086) (lf 1105927) (lf 1105927)) (node (lf 3691405331) (lf 918821190502776862) (lf 3691405331) (lf 3691405331)) (node (lf 102762974708232082422267924) (lf 7896161338824648720460) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 7674584201973245181964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171593) (lf 1135017065582231619) (lf 1171593) (lf 1171593)) (node (lf 3825655861) (lf 360488) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509721) (lf 936833944174329870) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 1044949473765752868) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 83570400231448) (lf 118209782161559) (lf 118209782161559)) (node (lf 581699) (lf 918834384642424876) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1130533261190987832) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 1153051260133146692) (lf 3342661) (lf 3342661))) (node (node (lf 999886538786652302) (lf 819740897712603164) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 119311039013001) (lf 100067638165556) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 1099008061853302892) (lf 16577847527) (lf 16577847527)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 112161125400620) (lf 13355835527) (lf 13355835527)) (node (lf 93089501971846011145191444) (lf 810734797835321374) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 15033303136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986896983) (lf 140753058775054) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 900819985864507432) (lf 516147) (lf 516147)) (node (lf 680011) (lf 1062934734143586324) (lf 680011) (lf 680011)) (node (lf 3277079) (lf 7674674288259443916838) (lf 3277079) (lf 3277079))) (node (node (lf 3825410071) (lf 1008889885857529880) (lf 3825410071) (lf 3825410071)) (node (lf 112713432342661) (lf 14227767340) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430691536) (lf 1130534361507938372) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211601) (lf 1071984269159415896) (lf 3211601) (lf 3211601))) (node (node (lf 1351843) (lf 85769423519772) (lf 1351843) (lf 1351843)) (node (lf 51132727140421) (lf 117659824472116) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 7969660047360073564168) (lf 15906726059) (lf 15906726059)) (lf 954846689523949592)))) (node (node (node (node (lf 1204359) (lf 963856087936163868) (lf 1204359) (lf 1204359)) (node (lf 100066766635142) (lf 7822239228152575868956) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854109071898083468) (lf 9298077847537477845046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211051) (lf 7969822176946659196936) (lf 7584211051) (lf 7584211051))) (node (node (lf 900803497552822404) (lf 138546787147822) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857884217955877012) (lf 7896026205547059920926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 972852292208517128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 8781478923887937257494) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626117) (lf 138549404860528) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 1135019264605519912) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 936838892849070116) (lf 8389402717) (lf 8389402717)) (node (lf 3391789) (lf 1044942878038065208) (lf 3391789) (lf 3391789))) (node (node (lf 119309428007061) (lf 7896125281440327368728) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535120453701) (lf 963870381587218478) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 1062963871671484496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473761) (lf 1153056760375722092) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 123155772080156) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430150867) (lf 8265096218100487585864) (lf 14430150867) (lf 14430150867)) (node (lf 202317723697232) (lf 1153040260990173192) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 13758603405) (lf 1135007169977540662) (lf 13758603405) (lf 13758603405)) (node (lf 105015777091751) (lf 123155906297886) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 828747552983023628) (lf 6510288981) (lf 6510288981)) (node (lf 210014640521278) (lf 8707610890496253411364) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 47832447049751) (lf 7526983234382605828120) (lf 47832447049751) (lf 47832447049751)) (node (lf 516143) (lf 117653515911212) (lf 516143) (lf 516143)) (node (lf 14832738461) (lf 1062940781927301158) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 9076689904751377694788) (lf 3522871) (lf 3522871))) (node (node (lf 6241361941) (lf 711654505984540700) (lf 6241361941) (lf 6241361941)) (node (lf 128107132035271) (lf 14227767342) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 129757942603884) (lf 15369543845) (lf 15369543845)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 13086605352) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 1008893184392364062) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 8265105227498765598796) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664330421) (lf 9076689873965052117004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026907785) (lf 13690830915) (lf 14026907785) (lf 14026907785)) (node (lf 31339638497305) (lf 7516553256) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311307448473) (lf 1062934733740933134) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178761) (lf 9076734923155465437220) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532423) (lf 918817891967926296) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630403) (lf 100063074762796) (lf 1630403) (lf 1630403)) (node (lf 6510288977) (lf 1130537659237564472) (lf 6510288977) (lf 6510288977)) (node (lf 3260743) (lf 1153040265150922822) (lf 3260743) (lf 3260743))) (node (node (lf 2080612377) (lf 963856087935942684) (lf 2080612377) (lf 2080612377)) (node (lf 7969930299079227113608) (lf 109963242962996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 140754334613612) (lf 16577781927) (lf 16577781927)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 1597484) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593222676) (lf 10603577374) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 9298122900026426048596) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 6789077440436839301140) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 46732801155093) (lf 917571) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834534455200006170) (lf 963870381587218472) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810635) (lf 1130537656821645332) (lf 1810635) (lf 1810635)) (node (lf 3178785) (lf 8781478932684030279718) (lf 3178785) (lf 3178785))) (node (node (lf 1677893641) (lf 7379508360984463310872) (lf 1677893641) (lf 1677893641)) (node (lf 7822338331541218279556) (lf 16912449580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843811) (lf 140754334285892) (lf 843811) (lf 843811)) (node (lf 3424597) (lf 9076861052532334362712) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 918820090991198236) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 7896161325630509187124) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 1044917586049024008) (lf 68727060930667) (lf 68727060930667)) (lf 83570400452632)))) (node (node (node (node (lf 1597579) (lf 85769423708188) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 109961632350236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192781) (lf 12214730806) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 1153022668803866632) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 7527172388865490616350) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 138004279656456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037500) (lf 1071984264730230806) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7822122132367603810436) (lf 702645107706527768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107741) (lf 917544) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1062939682415673380) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 8781623057767711047736) (lf 3359023) (lf 3359023))) (node (node (lf 972878684850667668) (lf 117657945423896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 44535120453641) (lf 918844280247222318) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 1130538760359821392) (lf 7852564549) (lf 7852564549)) (lf 3195235))) (node (node (node (lf 13221568645) (lf 954870333990141982) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 954848890426392604) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1744981) (lf 963880278936961096) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 8781713103371979554824) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603750411) (lf 13423370312) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 954849989938020382) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 127553751842828) (lf 6510288969) (lf 6510288969)) (node (lf 17249042656) (lf 1044936279626022948) (lf 17249042656) (lf 17249042656))) (node (node (lf 87421443301523) (lf 711652311524687896) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292319) (lf 900818886352863276) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 140748629696550) (lf 794719) (lf 794719)) (node (lf 3522875) (lf 1153035866970128452) (lf 3522875) (lf 3522875))) (node (node (lf 990878240020267148) (lf 86871887822876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595147913) (lf 16912449582) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 134155989114996) (lf 7449927719) (lf 7449927719)) (lf 3219847))) (node (node (node (lf 4764917767) (lf 1597480) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 819741997224263710) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 9298167931624653324364) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 9076861010750892507148) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 123151745138728) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905638552) (lf 1130511268542185492) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326217) (lf 1062977066414997540) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551489900690) (lf 1008889885857513496) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 46734412161093) (lf 1008916274136809516) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 936856480001851419) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457353) (lf 9076861042636729712710) (lf 3457353) (lf 3457353))) (node (node (lf 158331687895064) (lf 810733698323677212) (lf 158331687895064) (lf 158331687895064)) (node (lf 8560262142083443753096) (lf 9298059832039456702516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638249700) (lf 1130538762775740532) (lf 15638249700) (lf 15638249700)) (lf 878288798956634136))) (node (node (node (lf 9740205143286557491204) (lf 10939662380) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702322573477) (lf 86868935163934) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 698136016694919176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805122822326) (lf 8781388850795878055956) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 83418980840616371656237060) (lf 963886874261880899) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1548443) (lf 918844280247222312) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 3178789) (lf 1044953871946547238) (lf 3178789) (lf 3178789))) (node (node (lf 48929945329673) (lf 8264952076524132401176) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 117655261069356) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 127556637646918) (lf 1990885) (lf 1990885)) (node (lf 3408215) (lf 1153056759033544792) (lf 3408215) (lf 3408215))) (node (node (lf 88255274414891845003001860) (lf 1008892084880785436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947084) (lf 963869283820683316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1044925282630533128) (lf 68727060930605) (lf 68727060930605)) (lf 89620666974236))))) (node (node (node (node (node (lf 155659) (lf 900827138327379996) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 7896017197248293535772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323533) (lf 109963377180726) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 7674593206973476683784) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268778631) (lf 100066497314862) (lf 10268778631) (lf 10268778631)) (node (lf 134702591025301) (lf 7896017198347805163550) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 747682759421771784) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852466233) (lf 9076680871163843870740) (lf 7852466233) (lf 7852466233))) (node (node (lf 117108525670547) (lf 1135023662652096579) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 109958679560232) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 138004279771158) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 8781713119864653971494) (lf 3211559) (lf 3211559))) (node (node (lf 84122774184073) (lf 8264961083723387158552) (lf 84122774184073) (lf 84122774184073)) (node (lf 118210990497927) (lf 918833285130780718) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1130537660177088582) (lf 1892547) (lf 1892547)) (node (lf 3440987) (lf 140753462165614) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 86865915248670) (lf 1409359877) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 7822338307344378200092) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 123709085556937) (lf 112163608428616) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958122) (lf 7969885227341442498568) (lf 1958122) (lf 1958122))) (node (node (lf 42334217805837) (lf 1008905279020490804) (lf 42334217805837) (lf 42334217805837)) (node (lf 93694038668630720082395158) (lf 7822338308443889827870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 1130537656016338952) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513900345131228) (lf 1153051257046138902) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 702645112269930520) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1008923970718318632) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 828753601303609382) (lf 15101305037) (lf 15101305037)) (node (lf 3424565) (lf 8781713129760258621496) (lf 3424565) (lf 3424565))) (node (node (lf 253979) (lf 8265096191712208519192) (lf 253979) (lf 253979)) (node (lf 48933703852041) (lf 109958679560238) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 1130533263338471512) (lf 15638241477) (lf 15638241477)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 86868935073822) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 86864371712030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632900) (lf 117661435084876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 1153052355618258952) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671480967) (lf 109962102440008) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 9298167906335885885470) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 698140415144149006) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935))) (node (node (lf 118208171548823) (lf 10200875032) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105529) (lf 1008905279020367916) (lf 2105529) (lf 2105529)) (node (lf 15101321431) (lf 127555698122808) (lf 15101321431) (lf 15101321431)) (node (lf 3227973) (lf 1071984267817238596) (lf 3227973) (lf 3227973))) (node (node (lf 2080563215) (lf 9297870667660967264284) (lf 2080563215) (lf 2080563215)) (node (lf 119310502109321) (lf 1135024762163740718) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 17181925608) (lf 16577798375) (lf 16577798375)) (lf 3473789))) (node (node (node (lf 13355786375) (lf 98960543219756) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 1008893184392396830) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 123159664394326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974935) (lf 1044936278149627918) (lf 974935) (lf 974935))) (node (node (lf 12013723795) (lf 1135019267223158860) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 918833285130780712) (lf 499763) (lf 499763)) (node (lf 761883) (lf 972862741596012564) (lf 761883) (lf 761883)) (node (lf 3195157) (lf 1153051257985663012) (lf 3195157) (lf 3195157))) (node (node (lf 1677910037) (lf 10200924184) (lf 1677910037) (lf 1677910037)) (node (lf 97926681079912863791333380) (lf 1008918473160097836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 138004280148036) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457357) (lf 140753059315792) (lf 3457357) (lf 3457357))) (node (node (lf 319523) (lf 954848888547016732) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 918833287546896436) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 1044913188002447368) (lf 7449976939) (lf 7449976939)) (lf 918817891968114712)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 7379517370382741323804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 7896125297933001785398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 138554371817676) (lf 8781397851398063046664) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13490004101) (lf 1597486) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 7527091324072197799966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 891797947497889800) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716105588792) (lf 9076861015148939018260) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 99516071190661) (lf 123156241973344) (lf 99516071190661) (lf 99516071190661)) (node (lf 9224227824150015983770) (lf 963882476215304232) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 140754333909014) (lf 1810525) (lf 1810525)) (node (lf 3375401) (lf 1153052357631524902) (lf 3375401) (lf 3375401))) (node (node (lf 119307280507017) (lf 900803495874592792) (lf 119307280507017) (lf 119307280507017)) (node (lf 8486466154191170060422) (lf 98963563118638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 1130522267685158992) (lf 1925283) (lf 1925283)) (node (lf 3375457) (lf 1153052362329145452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 819741998096760862) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 9298077833243826683932) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329734856) (lf 123158724870216) (lf 123159329734856) (lf 123159329734856)) (node (lf 202317723713644) (lf 1153035862943596552) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 13758472331) (lf 954863182198366262) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 9298077834343338311710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 140754333794312) (lf 5973401673) (lf 5973401673)) (node (lf 9335178535360133824700) (lf 7674593222366639472676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 47830836371475) (lf 711652307095502872) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309023) (lf 109955994992684) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1130522264866586662) (lf 16980353237) (lf 16980353237)) (node (lf 3408183) (lf 1153052358839484472) (lf 3408183) (lf 3408183))) (node (node (lf 1269899) (lf 9298122867041077215256) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 1008918473160097838) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1130538760896692312) (lf 15906676901) (lf 15906676901)) (lf 3375481))) (node (node (node (lf 1006706695) (lf 1134993975838007326) (lf 1006706695) (lf 1006706695)) (node (lf 7717969971) (lf 10603528222) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 8265096220299510841420) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576181) (lf 1044926382410612748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026924169) (lf 1135017070347386952) (lf 14026924169) (lf 14026924169)) (node (lf 31339772715033) (lf 116553870049320) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441666201) (lf 1130517865209397262) (lf 119311441666201) (lf 119311441666201)) (node (lf 3514795) (lf 8707800041680603316260) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 83565971079192) (lf 100615985488019) (lf 100615985488019)) (node (lf 614467) (lf 12214255660) (lf 614467) (lf 614467)) (node (lf 6510338129) (lf 1071957873766367259) (lf 6510338129) (lf 6510338129)) (node (lf 3162439) (lf 1153056757691367492) (lf 3162439) (lf 3162439))) (node (node (lf 999903581552459926) (lf 918820090991149084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035209) (lf 8264961099116549947444) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 112163272884268) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 819741997224280094) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 138553498501216) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 9076861011850404134926) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801122323) (lf 15033172035) (lf 46732801122323) (lf 46732801122323)) (node (lf 516139) (lf 918834384642424872) (lf 516139) (lf 516139)) (node (lf 12765570287955020955674) (lf 1130533258775068692) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3391773) (lf 7969822193439333613606) (lf 3391773) (lf 3391773))) (node (node (lf 5972893719) (lf 83570400280600) (lf 5972893719) (lf 5972893719)) (node (lf 117111747289221) (lf 14362001452) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 3260753) (lf 1108013066178445400) (lf 3260753) (lf 3260753))) (node (node (lf 1368227) (lf 1134992876326191132) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 123157382692916) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1044916486537379848) (lf 16040943787) (lf 16040943787)) (lf 954870333587488792)))) (node (node (node (node (lf 1335431) (lf 963877533110681628) (lf 1335431) (lf 1335431)) (node (lf 126456052375714) (lf 7896026204447548293148) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712209) (lf 116560447045686) (lf 1712209) (lf 1712209)) (node (lf 62129856929839) (lf 1044936277746974728) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1006739467) (lf 900827139937992756) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 972862740790706184) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 9076626829067826954262) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670533) (lf 138546787516483) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107765) (lf 14227767336) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 1130517866685792292) (lf 6510321693) (lf 6510321693)) (node (lf 3440941) (lf 1044943977549709368) (lf 3440941) (lf 3440941))) (node (node (lf 119309428007049) (lf 8265060162915189489688) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933166964805) (lf 1008906378532012078) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1130533262801600592) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 1153056760509939822) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 10469900316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 954873079682203720) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 1062977064535949320) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 918844280247222339) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 10604118046) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1130511268005314572) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014103650366) (lf 1153012775078117412) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 47832446984199) (lf 86871619387416) (lf 47832446984199) (lf 47832446984199)) (node (lf 516127) (lf 123151745138732) (lf 516127) (lf 516127)) (node (lf 16980353181) (lf 1130533259983028262) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 1153030369411907652) (lf 3359035) (lf 3359035))) (node (node (lf 6241361933) (lf 711654506118758428) (lf 6241361933) (lf 6241361933)) (node (lf 114912455614601) (lf 14362001454) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 138004548878444) (lf 1892455) (lf 1892455)) (lf 3506553))) (node (node (node (lf 1543626759) (lf 112155286634531) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 86868935114782) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 963882477960216652) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 1044949472155140108) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1712269) (lf 13691805772) (lf 1712269) (lf 1712269)) (node (lf 3825639465) (lf 112155286683688) (lf 3825639465) (lf 3825639465)) (node (lf 123709622395033) (lf 1130534357884059662) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211529) (lf 1153035864822644772) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 10200907800) (lf 118209782210711) (lf 118209782210711)) (node (lf 1663171) (lf 1135007169977434156) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 140754334187576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293511) (lf 1071984267951456326) (lf 3293511) (lf 3293511))) (node (node (lf 6509813789) (lf 1008892084880736284) (lf 6509813789) (lf 6509813789)) (node (lf 8560226109437932765320) (lf 7822320306140008218676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1130537662861443182) (lf 15503777959) (lf 15503777959)) (lf 3539327))) (node (node (node (lf 1122313) (lf 116553870237740) (lf 1122313) (lf 1122313)) (node (lf 101716973740181) (lf 954849988058660894) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 1135023662652325972) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 7969669061156398088212) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 46732801187861) (lf 1597552) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 1008906378532012072) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130538756333289492) (lf 2056413) (lf 2056413)) (node (lf 3211553) (lf 9076626837863919976486) (lf 3211553) (lf 3211553))) (node (node (lf 3825410069) (lf 7527082313574408159256) (lf 3825410069) (lf 3825410069)) (node (lf 8412634141899923931268) (lf 963886874261880876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1130517868967493702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473749) (lf 1153051261475323992) (lf 3473749) (lf 3473749))) (node (node (lf 29140078370853) (lf 10469359644) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947140) (lf 954862084565925940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712109) (lf 8781325793804024987656) (lf 62129722712109) (lf 62129722712109)) (lf 1134990677303123992)))) (node (node (node (node (lf 1597587) (lf 1134996726765027356) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 7822320292945868685340) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192777) (lf 138550679928886) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449960495) (lf 7305793433487435923464) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476787339) (lf 954862082686738484) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1062934733338279944) (lf 1777753) (lf 1777753)) (node (lf 1711436585662906428) (lf 1108013061749260310) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7822230220957885309074) (lf 702645107840745496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548469) (lf 16912449576) (lf 1548469) (lf 1548469)) (node (lf 8389369933) (lf 1130533259848810532) (lf 8389369933) (lf 8389369933)) (node (lf 3408175) (lf 1062977067757174840) (lf 3408175) (lf 3408175))) (node (node (lf 972878684850667656) (lf 123155503644696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933166964745) (lf 13422362670) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 140754334384208) (lf 7852564517) (lf 7852564517)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 963857187447791646) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 9298113862040845713436) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 1008916275210747976) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 9003074032256896827400) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750407) (lf 954873077803057219) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 9298113863140357341214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 138004279689228) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 8707691955289546227748) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 9297870665461944008728) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564857) (lf 918833285130780716) (lf 1564857) (lf 1564857)) (node (lf 6510338079) (lf 140754334040102) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 1044953873959813188) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 7822131141761518780444) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119311039013061) (lf 963886874261880878) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798663) (lf 138005085749364) (lf 7986798663) (lf 7986798663)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 117653516083240) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864371) (lf 918821190502809630) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 117661971955796) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041811574325428) (lf 1153051256375050252) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1543675923) (lf 963882476215304259) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974297) (lf 7516569640) (lf 101717107974297) (lf 101717107974297)) (node (lf 977398781112287384) (lf 891797948303196180) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 1071984265669754916) (lf 3244301) (lf 3244301))) (node (node (lf 7896026202252887867526) (lf 83570400264216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 55531042086981) (lf 109958679560236) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345474265) (lf 1130517868833275972) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490121) (lf 1044953874765119568) (lf 3490121) (lf 3490121))) (node (node (lf 1297089471254331416) (lf 819740897712635932) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1663051) (lf 112162266251316) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 140753864188020) (lf 128108541542600) (lf 128108541542600)) (lf 83567380365336))) (node (node (node (lf 9740205152082650513412) (lf 7516741676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322573461) (lf 1134993975837835294) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038389123694614) (lf 698139315229851656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1112522164304265398) (lf 1044926382947483668) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321931657363) (lf 963886881576763476) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056381) (lf 13422362664) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 828747553654112278) (lf 2056415) (lf 2056415)) (node (lf 3195173) (lf 1153040263003439142) (lf 3195173) (lf 3195173))) (node (node (lf 3825410057) (lf 810731503327019032) (lf 3825410057) (lf 3825410057)) (node (lf 12027664485213765386246) (lf 1135024762163740716) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876163) (lf 138004280164422) (lf 1876163) (lf 1876163)) (node (lf 3424599) (lf 1071986469256413292) (lf 3424599) (lf 3424599))) (node (node (lf 98967120789636) (lf 85769423536156) (lf 98967120789636) (lf 98967120789636)) (node (lf 100344827939107644646129676) (lf 1008905280094470196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 8707601867903835865096) (lf 62129722466349) (lf 62129722466349)) (lf 89620667007004))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918820090991370268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 900819988549009462) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 7969741112153366380552) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13490004103) (lf 109955994992675) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 8264952079822667284510) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 828747552714588168) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818200) (lf 1044943975133790228) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 86321931657349) (lf 1135023667417153620) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 1135017065582231592) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1062934734277804054) (lf 2056395) (lf 2056395)) (node (lf 3227943) (lf 9076861025044543668262) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462613) (lf 819738702581776408) (lf 101715094462613) (lf 101715094462613)) (node (lf 1035945575462789314) (lf 12080021550) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 1130538759688732742) (lf 1892515) (lf 1892515)) (node (lf 3473755) (lf 140753864818804) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 89620801241118) (lf 2483101701) (lf 2483101701)) (node (lf 1333096278779002888) (lf 7896125283639350624284) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 14027432137) (lf 8265060189303468556360) (lf 14027432137) (lf 14027432137)) (node (lf 1958118) (lf 1044943974328483848) (lf 1958118) (lf 1958118))) (node (node (lf 9887797112474035109892) (lf 900819985864613942) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407855654) (lf 7896125284738862252062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1107970729612066824) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131196) (lf 9076870023447705403414) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30238650343447) (lf 9297861658262689251352) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 117655261069352) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 1130511269750145062) (lf 16980386013) (lf 16980386013)) (node (lf 3473717) (lf 9003074058645175894072) (lf 3473717) (lf 3473717))) (node (node (lf 1286299) (lf 954846691403137048) (lf 1286299) (lf 1286299)) (node (lf 12101460473106039095364) (lf 1135017065582231598) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638241445) (lf 1130534362850115672) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 89620801781790) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 86864505929758) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 13691125836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 1044916486805815308) (lf 7852433461) (lf 7852433461))) (node (node (lf 86871016292486) (lf 109958679560259) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772813353) (lf 1134993975838375966) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764505) (lf 828747553117241358) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 7674737337554715590692) (lf 3416479) (lf 3416479))) (node (node (lf 100615582834823) (lf 963853888912687128) (lf 100615582834823) (lf 100615582834823)) (node (lf 140750240579768) (lf 98963563118636) (lf 140750240579768) (lf 140750240579768)) (node (lf 15101321375) (lf 138004280049720) (lf 15101321375) (lf 15101321375)) (node (lf 3260741) (lf 140753059217476) (lf 3260741) (lf 3260741))) (node (node (lf 4228112399) (lf 85764860084252) (lf 4228112399) (lf 4228112399)) (node (lf 128106595131529) (lf 138546787516462) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 1071986464089030764) (lf 15638257863) (lf 15638257863)) (lf 3506557))) (node (node (node (lf 10134610055) (lf 100060054863916) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 86868935147550) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 14362214486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974903) (lf 1044953870335934478) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 1135019264605519939) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 12080021544) (lf 499755) (lf 499755)) (node (lf 778323) (lf 127553751908372) (lf 778323) (lf 778323)) (node (lf 3277077) (lf 9076870031144286797860) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 954846689523777560) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 112157702848556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 1062957274601717828) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490125) (lf 9076861048134287851600) (lf 3490125) (lf 3490125))) (node (node (lf 352291) (lf 963856087935975452) (lf 352291) (lf 352291)) (node (lf 44535388921869) (lf 9298077846437966217268) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 5534689829625983565832) (lf 16040960235) (lf 16040960235)) (lf 10201096216)))) (node (node (node (node (lf 1597573) (lf 954848888547205148) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 7527091322972686172188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 8265060179407863906358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 1153012773199069192) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 110511187370117) (lf 116553870237742) (lf 110511187370117) (lf 110511187370117)) (node (lf 9002857885867424759956) (lf 100066161770526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1130512367248523272) (lf 135804116066455) (lf 135804116066455)) (node (lf 206715971371064) (lf 1153051256911921172) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 117108257235077) (lf 1135030262339436640) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548349) (lf 1008918473160097832) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 747687708499165220) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 1153056755678101542) (lf 3457321) (lf 3457321))) (node (node (lf 119309428007063) (lf 112160387203096) (lf 119309428007063) (lf 119309428007063)) (node (lf 1035945575395639430) (lf 918834384642424878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 127557308735568) (lf 1990851) (lf 1990851)) (node (lf 3408225) (lf 9076897092324469669996) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 900806791725080606) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 116558702215196) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 13422690376) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 1044953869933281288) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10537246853) (lf 963877534855512118) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 116558836432926) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 1130484879725854732) (lf 5973401625) (lf 5973401625)) (node (lf 210014640652382) (lf 7969741127546529169444) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 47832446984211) (lf 6641539518842936737816) (lf 47832446984211) (lf 47832446984211)) (node (lf 516151) (lf 112155286683692) (lf 516151) (lf 516151)) (node (lf 14832803997) (lf 127554490163238) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 1153056756886061112) (lf 3424567) (lf 3424567))) (node (node (lf 1286173) (lf 1134990677303492632) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 112157702848558) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 140751985139800) (lf 16443547845) (lf 16443547845)) (lf 3408249))) (node (node (node (lf 1543577607) (lf 13086588968) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 954849988058611742) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 954875278705459276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461525) (lf 1044936278015410188) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1712271) (lf 13690830883) (lf 1712271) (lf 1712271)) (node (lf 3825655849) (lf 117653515894824) (lf 3825655849) (lf 3825655849)) (node (lf 123709622493385) (lf 127553751859214) (lf 123709622493385) (lf 123709622493385)) (node (lf 3547567) (lf 8781587017975575740452) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 810731499300421656) (lf 118208171532435) (lf 118208171532435)) (node (lf 680003) (lf 963870381587218476) (lf 680003) (lf 680003)) (node (lf 6510321753) (lf 1071957876786708536) (lf 6510321753) (lf 6510321753)) (node (lf 3211591) (lf 1044949476047454278) (lf 3211591) (lf 3211591))) (node (node (lf 999903581552459918) (lf 10469310492) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128107668906121) (lf 819754095744565300) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 1108015261108060268) (lf 16040911015) (lf 16040911015)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 1335340) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 900806791724908574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 16912449648) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 1153051256509267982) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (node (lf 516123) (lf 12214255656) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 1071941933398343700) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 1044936279760240678) (lf 3490077) (lf 3490077))) (node (node (lf 31337759301641) (lf 1134990677302951960) (lf 31337759301641) (lf 31337759301641)) (node (lf 125907840311429) (lf 15033172012) (lf 125907840311429) (lf 125907840311429)) (node (lf 827459) (lf 1130538759554515012) (lf 827459) (lf 827459)) (node (lf 3375445) (lf 140753059381336) (lf 3375445) (lf 3375445))) (node (node (lf 1400995) (lf 819740897712652316) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 12080513076) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 6789077433839769534472) (lf 15772246187) (lf 15772246187)) (lf 963853888912908312)))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 1597575) (lf 1597575)) (node (lf 126455045701766) (lf 8264961085922410414108) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750395977) (lf 117659958689846) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211047) (lf 8707691939896383438856) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 918833285130903604) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 819742001116659742) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1130522262853320712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 8781623039076013375510) (lf 2072701) (lf 2072701))) (node (node (lf 117110136348821) (lf 5829873772398985314328) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 14362001448) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 127554355945508) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 8781541992974418231352) (lf 3457325) (lf 3457325))) (node (node (lf 828746454143238280) (lf 918817894384107544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 40136939708425) (lf 100063074762798) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1130534362313244752) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 138548935098396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 9298113886230101524552) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1071984263790706696) (lf 7986913395) (lf 7986913395))) (node (node (lf 918820095354028164) (lf 918844288233209928) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 138549069316126) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 936833944040112140) (lf 5973385289) (lf 5973385289)) (node (lf 1720439936224313406) (lf 7674674287159932289060) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 84022336846697872777953286) (lf 7822131139562495524888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564855) (lf 7516569644) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 1044949475913236548) (lf 3391803) (lf 3391803))) (node (node (lf 85837127663780156267462668) (lf 6715326497336932417564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128107668906183) (lf 15033172014) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 130857454231662) (lf 7986864231) (lf 7986864231)) (lf 3539321))) (node (node (node (lf 4764852231) (lf 112163272884264) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 1134993975837786142) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 9298122895628379537484) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980596) (lf 1062977064804384780) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1712265) (lf 954875276826345507) (lf 1712265) (lf 1712265)) (node (lf 3825639449) (lf 376872) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905638600) (lf 698140415546802196) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227913) (lf 1044953871812329508) (lf 3227913) (lf 3227913))) (node (node (lf 6715326495144419672198) (lf 954846689523761176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1728707) (lf 918844280247222316) (lf 1728707) (lf 1728707)) (node (lf 123710025179345) (lf 891820483057057819) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342663) (lf 140753059233862) (lf 3342663) (lf 3342663))) (node (node (lf 6509813785) (lf 85769423487004) (lf 6509813785) (lf 6509813785)) (node (lf 8560262138234951729288) (lf 8265042163909842763828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1108016358136594459) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 878287699444989976))) (node (node (node (lf 40134926082057) (lf 123156241842220) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025331) (lf 963857187447619614) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151174) (lf 1135024762163953750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928128694) (lf 1153003977911222292) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 46732801122309) (lf 16912449603) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548467) (lf 100063074762792) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 140747891441684) (lf 1810587) (lf 1810587)) (node (lf 3244321) (lf 1153022670817132582) (lf 3244321) (lf 3244321))) (node (node (lf 5972893717) (lf 98966247473176) (lf 5972893717) (lf 5972893717)) (node (lf 8412670170696942895236) (lf 116555749425196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 972886377069330459) (lf 1892581) (lf 1892581)) (node (lf 3539285) (lf 9076870059731589120088) (lf 3539285) (lf 3539285))) (node (node (lf 55528357437477) (lf 954848888547033116) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344237589254090412032012) (lf 9298113875234985246772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662957) (lf 7674584199774221926408) (lf 62129722662957) (lf 62129722662957)) (lf 711654507528044572)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134992876326379548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 8265042150715703230492) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473473078755400) (lf 8265105215404137693238) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040935654) (lf 1044942874816839688) (lf 16040935654) (lf 16040935654))) (node (node (lf 7453250302387237781643) (lf 954870335466537012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 7822320294045380313118) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 1071941932593037320) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585126035516) (lf 140753058840598) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 7822230218758660702340) (lf 6641530511643681980440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548445) (lf 1008922871206674472) (lf 1548445) (lf 1548445)) (node (lf 6241755165) (lf 1071946878649925659) (lf 6241755165) (lf 6241755165)) (node (lf 3457327) (lf 1071984267011932216) (lf 3457327) (lf 3457327))) (node (node (lf 972878684850651272) (lf 10201464856) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 48933703852101) (lf 954873077803057198) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 127557845606488) (lf 6778560549) (lf 6778560549)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1008895937332641822) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 963856089681149980) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 9298167929425630068808) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 9076861008551869251592) (lf 2007157) (lf 2007157))) (node (node (lf 1215988393071165446) (lf 963880277192015939) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9076653869361651925158) (lf 963857189192777758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 1062934733606715404) (lf 6510288921) (lf 6510288921)) (node (lf 3195139) (lf 8781478931584518651940) (lf 3195139) (lf 3195139))) (node (node (lf 118207768879251) (lf 83565836828696) (lf 118207768879251) (lf 118207768879251)) (node (lf 2105535) (lf 12080021548) (lf 2105535) (lf 2105535)) (node (lf 778327) (lf 1130512370469748792) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 8707836088069808390212) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873420) (lf 7895918118056491204636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107132035269) (lf 116555749425198) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 135255500742774) (lf 7986798631) (lf 7986798631)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 123156241842216) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 10603560990) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7674584203072756809742) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1008918473160097859) (lf 3422740499) (lf 3422740499)) (node (lf 12416639129) (lf 138546786975784) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 1130512368053829652) (lf 778333) (lf 778333)) (node (lf 3260685) (lf 140753058955300) (lf 3260685) (lf 3260685))) (node (node (lf 7896026205551489900678) (lf 1134990677302935576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 46734412128261) (lf 1135017065582231596) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345474257) (lf 972885277557686299) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375437) (lf 1062977069367787600) (lf 3375437) (lf 3375437))) (node (node (lf 158336117096472) (lf 900805692213264412) (lf 158336117096472) (lf 158336117096472)) (node (lf 15772262603) (lf 7822338320538517733428) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 140754334679156) (lf 128108541542600) (lf 128108541542600)) (lf 819738699561877528))) (node (node (node (lf 79791760605869319544422404) (lf 13087146028) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103916265447573) (lf 6715425577628246376478) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 1130484879457419272) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913369) (lf 7969822183543728963604) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190675) (lf 1008922871206674499) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 954873077803057192) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1130511268676403222) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 1062977066549215270) (lf 3309861) (lf 3309861))) (node (node (lf 5972893705) (lf 7527091320773662916632) (lf 5972893705) (lf 5972893705)) (node (lf 12027736542807803314182) (lf 123152819290156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876131) (lf 1062958374113345606) (lf 1876131) (lf 1876131)) (node (lf 3490135) (lf 1108015266275442796) (lf 3490135) (lf 3490135))) (node (node (lf 125356406513826) (lf 1134992876326207516) (lf 125356406513826) (lf 125356406513826)) (node (lf 100344827939109294114897932) (lf 9298167918430513791028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429613) (lf 8781388844198808289288) (lf 68726792429613) (lf 68726792429613)) (lf 89620667023388))))))
set_option maxRecDepth 524288 in
private def p26171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11482c50ab8b92176a3dfc1e50b82083a381c05320d601f436d873d0eae0d2c3818e9121323b4c3df8ead0b8242aa381c6d30f721c0a851c5c920491c0e8518ed30b7a1c0c75681ed0b9208627eac43b08ae0d9c76247bf8b921efc85c85b91faa3b3a85cc34b215742ac1c050a3891619da835c0210052009473c8ec508ae0d442d2905987860dda825c1e502de0a6c82c80808c6b3b1c0298ecd1d9242dc75b86351d5a07b42e4902504323a4415b81711da6020482590ac8c6b3b24763805306961704858906b216e3adc02982b92146171431a50b78d061a147698ed1216b171480e47bf869619e43df846d1d9e16e41c050b3869607942e0820f07020a5c2368678a0d73a44238817120d60e0231ac5c103ca0d2c36a86db0f761cf43cd8757070211b431a50b19d8e3b240298ed3215a1d343dc86d3214542be3aa906d041918d633c85890c6a188c2ba85e51d9d42b61a585bd08de0e02855c46d0ced42a600480170b5e11541bb50a788ae046a76ac3451da941b63c58708890b17041ce817f20d9120624284810a15429615c8ed2a14705fc040503f8692166c21f836689330d4c1d7903e892f125c27c8498a14301c4802509f898e10cc24a509d8b5e11548204faf86a23eba84dc0270046392a84cc5bd08ea0e0284bc07f212b1e2c36c5093831a42460308092a11f1744032838c8dc71eac371508d89120e32845c00d0012055a844c00902b1421e0f28221041a415c03f438786a60e1a14ac06b07150a4614a82f70521421629190838a8a158a7f8c0711fe142060a28549092941fe085852f08c941f6212865882bf16942ec415b82be004c0ad507b83d600fc0fe465d81c2046232cc523099e158a308c65d0af61962306c6110af2183283cc7c50e2f1e9c38b42058b660812838c6390cad3e7e2fd8f9e8e2703840ac46ab8d561c4a81cc0e1023d19ee31c865a8cef19dc2c1867a8fab0bcc81c87bc8d571f043e64105820a41c22b5c61b0d5515a62b584ef0ad11cee3ea82f30e7e1cea83bc2a920eb1f3c397c7b30e5d41ce1a885af06f214bc22f8f96a0e314bc7cb41bf834e06fa837c5470ac541b61bf906ba0960202651cca30cfe3252826c053209941a62e1861ea0cf0a7410750658b820dfa831c5cf0c450dfe1a5837ea0c3173430f505f869601741c0505d849e0c3282dc1ed0b9e164a82cc20f20af189c369505581ce120421c505380fa1bf637e90518f761b52824c703209201f2827d0330ed141361a5837f00fa412e3a690498f721b4a3e4c7c90f961dba823c64319e5411622290438f861dce3d98772a0830d441e2903f80760dda381c34b03ca1c0c3a6820f0cd20e0281ec3c30bb140ee2e185daa0731f2c39a47b18f861a2c364c6c90f6140de2898698a06b0d241b250338f721d32818c4f70a12102a0fcc1e303f139ce0b9816902fa39ca66bcce702e6059464c80611a0531f666b8c8102ca31f266bc17302d2335a31dc6930c7540be13b830c8c7718ec285502d8ca61aa2815c0e102353ece19d8fb2a053199435743ff8632180434f41cd835207321fcc3f909c60ffa355c51d0bf23e7a091c5310d55047608e800d02451b0602283728d7f001c36086be871f01bc1c750278dde1e321c7c353091e17441c7502583da4092808c3532021409615a8218a047116426d50218766178280fc1ed0b92085a80ec5a30bb5095e12b830c9ec7093c15f4f199e323d743418f6287130d4c1c4501b86a207ac023801ea03316cc02383748e931e2c3a450178f761bf21c4c48907620e2280ac3b32027171c804501189120ec41c6500f81c60c32380c4870cf11b163628700a01b007c04fc1ad013d402e1a98388a0130d4c1c5500586a64012803c5e70c3d40162ea838aa007174c10c421b83da086a800c4250ac53ffe08a8105003d043e080810f003d3ff62c48656837b14bc0de4ffb86a60e3a7fcc3530baa0e3a7f4c1a71fd11b763d586dc9fef069c7f346e78f3e1b9a394c52508151b3e36787289feb1a443554ff38f761d0a7f8c5d504311de63e587789fdf1f043894fed8ef21f2c3de477f8f2e1dfa7f5c6c90ef91cc63bf87970e613f7e0d38fde9fd314cc7f3c31f037d3f963a4878b0dfd3f8e29884109fbf14d47ef4fe1868a3c6a7efc327037d3f7632283150d393f6e3d2862e9fb31f243e587209faf17142ec45e3897230d22f0c5e10aee178a7eac5831fa7162430f4fd18aee15e430f4fcf8d9a1f1a3dfc5cb0ce91b1e3df85fb0d8e1e8c31947a58f921f2c3d046d18f7a0cbc36887c90d691b2e36587a49f770c5c7dd4fcd8d663f2e37787bc9f931f347cd8fc586263f127e3c1ef03e20c32395c6d10e560aa27e2c5210c8a1a72376c7c10dd91c8e3e087229f870d541ab850a9f83128c21884489f7f10c423d4f9d9f3a18ca7dec5fb046d3eee29085fb0d3d3ee619181091f2d3ede290869c9f6b04440cf4fb38352050c0e64fb18b4617627d7c5af06ed189e3dc87028c4b18942c086268f33186c33386b08d7b1af43cc85749f5b1ad47d5c2451f531f4438fc7a70e3d3e9e30d8fa58a861ad238dc7cb0e353e8e070801e839f06a40e74fa1886611927cfc62f0d3e3e763d18f9b8f821efa377c7cb0f911b3636686ee9f3316242bc83270a6a3e5c0de86ad0212196a0dec1a7021606f27cbc1a70379) (q (ReplayFast.packedGroup 6 0x7bc370497980d2407a4a3c35120311eee00f8585042d1ee609d801e8efb0ee480447718b9a40223a9c3b906a6121c847474d8b5641223a1c0630ad91c2e39e870a8e6b0f8420742af855e0c32393c1b1014d1c3e01d83c521251bae0f682b70ba60852374c74d0f721b4c03d456d83da15b231dc7c10ee1039e31d850b01ce10e2372cfd30ce50d9e1a483668dc317ac85846d9864a0c3233dc1e506ca08fc85742bb80da07b415d90028ae307b42b8463989da1df43d987848ae30ad47f8456d8ba619ea247c6390ba619ca242d05100fd11ae037908c88cf0d4c037848f07191176295846487171ee4370437d8032031a138c191006e024a06dc5a501b500167658005026f0e442f040db88ae15c2025c7cb0e6a0bca002cecb01b600140328df700de3a442e390bb1d9209c42ed40059d96001406d40158b02176a002ced5216e3adc7638df7000a005409b8ead04423b1c7648df70096121209bcec71bee001400a8ec9217e3ada00aceb70096005403680671d5a397c835817d0b8208841a5908700fe08fc36d86d91d9e1cf43c585c30eae1c241c080830f7e11b476982970c46162433c4015a0d63adc0258e91026e0054756413782de0e2a00aceb71d2205bc835834b0096002400980691cbe071403d86d50dae00543dd87ab0e861bdc09b811b035e076a040c5a1010104de7668fd4802b17241a5804b0daa1b6c3dd873d0e861d5c84c8ed3002a0f0c762813708da117421d836704cf15b41bf41378db61cf43ab80df86960df200ac5c91f62037a002cec7009600140368ead1d6e37dc110816320ce0002002cec7033a012c75b8df71d22099c75680691cbe17240b1801520d601ec36987b90dc21ba40e2821500d2397c0258297026e001405f445d9cf21174768859b08860d9a22ec5a30c72196c32a8679049e0c94145438b844201fc82b822484e316942d18ec521823b42133c2210b82412a112c29b0f7d083e31c867481b7083c6fb8ecb01b608661a985c707760e2a09cc1ed1fe103e623384f108d5037e73c8eb71da20a44133897281b73b1c1078df71d9642dc06d80f91d22428c75685e1079e0f1c7648ec50b8201740b1834b1a2602340bb8e7901c2037c1c0874f0f761d0c0688e4b005e40fc76882850cba047c2978fe681f303e41e7816d1d9103e60b18093006e059473c40df88da11bc852815c81b73b2c1078df71d8e42dc06d90a31d5a17048668ecf01bb170c85e40db9d96083c6fb8ec7216e17841e38ec501a2392c017808d01220f3c764834b1a263a4402d847101be17041c0874f0ea61eec3cf87430dca1bac81f8ed101ba39e414282e3052e04e406d811f023211747f340dd805e037422081b101f1037e7638ec91d2211c402d8ecb041e0b141a58ead03da172410c8297056e3b4c24b9099128e1d4c112867f0f3e1c3c76886eb0f4e04e439380df01ba09c473c828512f10dde1a88376a19b017406880cb1c96397c04a823f06fe0304865c6e30ea142de85b8eb6a19314bc0dd50b78bc20f3c85b8ec8a0930d4402090489d9b115c22c8ecd1d89431614284590cb509fe13f82750619020e0f28082a1770edc2f0508d8b8e0d4c1db908ca16716142c3801ea0db41b43aa5049880e0dd21b2c5b906fd083e765820f06ca412485d50b1813a08aa824c59521553b362cd8ed08adf014c856445b8c7a0c321b2c3651a2a15b4763805308b616542ed43659d9a1664762835106ca171c86243658ada3b1c029836508b717242e28ead1da642c4835904886cb014c76685991d8a165c7688595207a3b2422d86db0e7a1d5c8568ed30c720d9222dc17f00010d962b7856d0db61b6439e878b0eae1c241c090b308da11c41b28eac841f3b2c22d820ea18305c402790c0a18f171c2ed50bb9d5a088485d479b8f761e6c2ba415f8b8e0eb40af50c1805240fc828807a88b7116c85dced51d6d426e1e185e0a0b3416433a50678db61cf43ab9064a0b315ec2ed445b8442407c756420f9d96083c22d8d158b8e1c0e2d085da8bcf079402880838b7e419a040c5e70c1500060408001010519ee15b82188c6b0d24014836688b73b2c22d820e8ae30d4482c445b9d8e16842008ead08b641ac858848d8b8a176a22dc5c1209910062d090aa86cb19e415d8e90841f3b2c76686350e063b2485d8ead00a2430475b84010daa1eec3a1820f20260eb4762834900520d9c1b2903f0882116c21d83f31da239e47698e4b050a0a8c01e8e91030e40e222dc3490cf510062e383531a2a344c040807d02e205ec010802921363a4473c8ec5075a16941bb8375071a10cc22d8401091a142a107c05103ca1b5436c87bb0f161d0c384820f0ae216fc7699013075a3b1433dc02906ce40fc220867b1da20a1473c50c18e063b24028818301021b543dd87430db21e2c38480510d063b4c86082970536431c2478e90a183079410785bb0c4a3b3a85dc7031d92171c0f690c11d6e086415b8ed30cfe42ea863c5c706a60e3433c83ad0c723b148618ed0a18b0eb41c55051a0a21d0a861c029207d19ee0148367207e10ec76885a30cf543063818ec9217f1a1485dced10b4642aa381c5c706a60edc1c546359d963b1c31a8ecb00a641ac03e86d90f161c2438182970f7e3ab42e490bb0b723b3c85ecfd10bb542ee765906b209942e631c8672a0b3) (ReplayFast.packedGroup 6 0x1d1c1c8802b1c7e000c72d8023018211ac7c5807d0daa3fcc38386e71e911c1e2cf87ca8dc704dc37187068e8f3d9c09b83b31eb63e2c2dc802b1c7e000c72d802308d64132383c5a70bb51b9e1d68f5b06cb16e41b246e38006396c235802b1c7e16d42e38f5b06cb008c82640db849e0b02060c02b1c7e01440268f0712f239b2001c0d5000501e684a807880073d9c2358f8b005638fc3738f2900063c1c4bc8e6d0182036c7b9818300021b4c819836521463d6a06dc02b1c7e25e4736804d0b9211ac7c580db1e9200a403e86d320660d9485d8f5a81b7169481e40c180563e3c71f40039e5211ac7c5802b1c7e01442dd80c91cda08fc10687070e121b8c84a80c100061d1c03c83a1074a05e47a48f7301b63a327c7c39b20423d6a751c5c7075a3ec23a3c5bb00a208fc03e9057041911ae7c5802b1c7e1d1c0108f7f026e11ac72d8041007e00f47a48ee31d1a087c111859f1e0e3ca42e489791a2639b4751804d211a01ec84286d51eb63fcc1b3847108863dcc7c783b71f6111ae7bf8021001200ac71f901f1e0e087c771804700863d24746846b1eb605cc374501387921782235c46b005638fc028901300f5421e2e383b70bbd11ae0158e3f02ce05ec751846b1ee5404e36a8ff3202a404c7b383b707de1dac7b947479f16421c72d8747211d40860158e3f02be40847a483a11ecd423e0158e3f211e3dfc3938ee3043e088c7838f291a2605a4751508fa11e3d6c7bf802b1c7e1c9c771821f1e0e428e038901ea133175410b508f805638fc374c5b900a6008c374837ea10b01348425087805638fc8438ee3043e3c1c7bf82231e52009c7c58d131d4600ac71f816912f2407c0388f5b1cda00ac71f804d01aa3d9c1cd9084a11b00ac0b48e3ea10f1c9c7bf50858dd20d92836c03104c607ea816c4891d913f963b984ec9f4316c41014f938aee4022768c1111f411d4609f80e88e4f169c10046df89f2158a238c44106cd086623883990701029e2cf81f91fca0d9a02bc73b0d6100ae0158f0700c63b4202ac5b3040100ae3a380d71ece034472d80571ee6015474681770362154c3a88f5b043200ac36f86f903c100ae02a8e8d01a2396c01580cb1cda02540d880d71ece1c9c0538f4907c6400c7bf47519cf21d4437b81e08dcf0d147c940578dce015a814c03903f91d1e1c880578bc23dfa02ac03700aa3dcc0c880571eb601941dc809280af01547b98037019639b402b80d701a23d9c72d9029205a3c1c766874706ca3e2a816c0551ee6035c7b39029019639b40688e5b00ae00dc3a38e78a0530e4c7bf80db1e911d1e04a87510dc602fc0e28ea321261b9e1e78f7e80ab00dc02a8ea3030a1b9c7ad806101ae03447b38e5b0aa642443a38f071da3407c7bf4747873240b41f78f49078e3dfa373c061012608661dd8f7e80ab015406b8f6680ab3dfc0658e6d038a034472d809500aa3d6c032821880ab01541cc84711da2037a07dc7470dce06c407d441382120c8c2998f96881b103427984128ed700c481447698bd6026a211c02f07de099e211876b0ed23fcc8198266a0d712fc254899aa0cf174c10b50658cca266a22fc45f06f141562f6809b813608aa827c3e50f01412e25f84a9135541262e19006a05b39e48278420a05311041b14727806202541f7872685f30be40df50258562057280cc28508c104b609686bea0231494204500d8b360d9a801c03b0b4a0dd27f8c23f14e53ede49a8fb713013f9e27d85669fab018c0494fd3863e3e5a7dec33903913ede19d81c89f3309440744ed5976a04cc5c84ed38b8a42e2760c6451d813b4686580be9d9f13ec2b14ecd80c61e7a763c1cb09f23b1a765c45f1f5d3b26032900a8f2f01943cb4ec78392072c17f830109f603a480647cb87de40d2133c26720691f0683687be8f6716ac1ba47ab8156007a3d3c547039d1e7e2e782168f3b17541c647978b8e0e32073cfc301cd1b962e586e48cf716e433d47958d2a3e623c5c3191f791e262e185dc8f0f0d2c84c422580ba08923c2c69120591cfe29f902883f7078c0fd41b7834606da1b0c34906c10d8e1a4836284230794108438186960e02106c1e504190e0e1a583828e671cfc39946f18e7e1bc239cc7970e711d9e3cb87948ebb1e5c3b3473d8f2e1d7236dc73d0db5001e3c580068eab1e2c3aa47658f4e1d923adc7a70eb51d663d987588e4b1ecc39247378f821cda361c7c10d851d863e087608f031f2c3c046f98f3e1be237bc7ab0ded15d63ce857489db1e1427647838f0e13b23c0c78109d91ce63c484ec8e6f1e0c27642f38e720bca361c73705e5001e36180069d8b16243044eb7834e43221b2c05706c93ab626190848f7f01743df456f873a15ba14ac353052908160f582049d230d5c82a4e7980ba4192091c69102451b061a886c0871301bc1c44e5f80da4092725c06f202103a60d580e8845707bc115421783da085a10ac1ed042906e60d381b88377069c0dd41c1834e0702101c1eb040507fe0f581fe840307ac100421383da084a1b9c35106e50de61a883788d531a4435446a78d221a9a352c6910d490e361a9838c84b307c412c443986ae10e20fec1eb03f9072e0d481ca83a306a40e841c983520722356c6910d5937de18d8fb686eb0d441ba437186a20dc2233c5d108cd344e03690a28dc3))) (q (q (ReplayFast.packedGroup 6 0xd7435e86fb04761a3c16b82d903f5455e54e88c522a3150c19a9150a2ab147434f4ea1a1923fa44628a9d1312075c613831f0a52415c7cb91170d72183401e915502da05fc86986251d42424471d5155a1a618947b85117a1a618947c6860d0d52035488b4c2796b63fa461385fd0a860cd45d191538c36454635a9137a26e1f428a7c66704921cec359514d9fd2309a864ca9d1312074c50d4a218cca11ea462ca9d118a28844c64c3d8f6237da603c68b21a21aca462c989153a30f418f85291f2e231435c86a90abe445a462d05701563fa45ae855f18523104300851d18820c6446288c920ae0c7c2948f97007a03ac19a85430d3e1ef43e186ef0e4a43243598c070cbe199419b8c3b1d5a453416d824f02060b0415f806d003d45366208c350c860c645ec82d704e607d4582514b8cce3aaa61ecc3d03ae263289ec0a1227945262f885fb0bfa3fd40598c2aa28f01b410947158622092416381f504d61c5411d51458b5a07fa8a1c20904813f3e8928fcf036d42de29190b6a2830fec2748554a27f07d411982f104d944f607581b8a2770c7c1a351398f8a44de365862ca26b143c899c4b30aa944c675d912f83fe44b62d885ad0d593fa60598fe8a25718947c2512989661122893c229046d4496300851d0d41448e1938ff4a24314741ff511f864e06f238ac7250e2944760758446a23710c4251847aa23315142b351178ace15a42a2845909b9445636787b6a2271dcc22450ed8a7e43b2372c2bd057e052c37251118efe11ea887c53b21914436333868aa217032c04f51098862128c33284490f921aca883c5410dde441619a90ec9f9b150419a86651f9a3dba881c4290a4a158a880c6df08c943fe30d86b4a1fb13ec20750fb881643e62d583768e731ce43e350f78d9e1dda87ac5190d1642bc34e50f3a1460fd2875c31521d543c63cd874e886b10d407450ef8eee1b3c13946f18de21dda876c6650d6543ae13787250f861a72874cf9d0d310a9e10482a6a1cf09243338209054e1cbc3e790c8a1cb157c2b450e39d9e103a870c111051d436630d8f4ca1a7186c5ce50218f8e1d9c2aa4fdb8a323f727a6cfdb0d693d062a38fb29e7f17ec7dd8f11a0f208ca179c24904120bcc38f82429bc719c412490d29b571f347cd8fdc8bc702840db455f9bc610a421584151b563d342b086b90abe183463785e3188d2d4e28c86430d39178e18e851d0bc6437c5b8860107fe1ef43e286ef0eca306c81090c909d20fea2f1d0d91f2e1b0408485e31e7e2d4c5ae8b7712ba0d6c32182d11e820a147884f3f8c023cfc617835b18c143665b88c612042180418c90d89edf190c6fb4f4d9b560c742148f4d0a461e1486f8c471ede31ba86fc1171f2d436e19c80cf0f4d3dbe2148f4d0a4636ac18e878521b53d362158f4d0ab617846178f6f096e318286ec60114853d362148c471b560c747a680d5037d3d362158de3085236ac7a68c6f21b718345b880d50c02408472e50d98a3a190c35087c50eca0fe41ad8c2ea1af3f2c34e50d58d16434636487ce9e9b0c743548ff50c9a194430583710b0219d460d8c2f188e3184333835b1e9936ae6f18dab183542963b984449b57429435c83210852149c3548ff50b52182c2c4865b214a1ae429390b718ce429419086b90a4e1aa431f8dab0e424342869c73b0d6d43465b88bef06220924165826d219f07d458d4dab9bc6429419086b90a4e1aa47fa85a90852182c2c085890cea10ac2f48691185e2ee4338832f16e22fbc1148311049212b402581a11b56155c2b2845188a2142a852c429214a311a866c5291fa5432e33886b2a1930cbc33386b2a18313e423050a59bc631bc5f78c1b0596191485250b78a8a42da2cec59d07e942fe1888517014a42f607a81b6a17713442918564a16f130c2b250b18b920852852c667214a1a24857c6c90f85429628e83ff1fba2d1a3bfc77f0fa5428e3ae87c6a12b16c40ff508f8f861b243474fa3808a1eca2f1c5e3131a12dc4d345e38982178a7d0c04303f93e3e53380a51385378e19b84290856033c06b80d50f4e3e845508a550bc2299c82b89c3155602947d18aab14ce378c03b893b1ece0c847c74fa39556299c35c8f8f8c1a3e3c5634fa181aa415c214842b1f461ae42f08fa09f4703542148fa308561782846c5a703fd415e2948ff6a0432dc462380a514693e8e7d18f671efe403651a81d3133d3e8e18f83211f4318345b88c47146a31bc0528f8f8c02395a7c5c1ff03fa15dc00482169443074c5104f7f8a5206fa7b9c06f20153d9e19b82df068d3d6e2d38f49807208023cbc3bb0f2d1bf60bc906d0dfa0002794c0671f4508362e0820c8db3196c32a824f0db111363c0876f08993c1e071825886fb019c1be81609dc715240e6471d84920cac361871d04893b2e0358770890b00a40c18485207d3a36221900c9cdb162432d4e5b80961c4411b4025804a0e8c23845b38b66011c1004e3f807e0802241c5b3090511ae021846a8c7b15240e745738c7a0962096c77b08ed037e0208372817f0dfc06f80bf0ae604b2001c62500051f2e2c485790cb51d1e011807c8dcf010c1448fa08907011c1bb447f890611fc285400380063dfa371c0451d9516763b2878288d7169c14082028057099401540c18b3e40d2015c59d03f5000e2f086e31dc6) (ReplayFast.packedGroup 6 0x33ac2d3886f193a008c0d581ad2036359c0b9807b0daa3fcc74691751b95028e10c81eb10de32744048cd3082a142427b80a1081e06ac0d381ad0146406c6b383ef10ae273400f80430715028e011805100fa1b4c81986270daa079428484f70142103c0d381a900d6019c6bf8d07069617043df8381026604bc52589b101461afa10ccdb31012334c10c89791a65086668d88d11ace0eb44378c9d043e08621d6c86f2356327210cc86f193a0144011880919a606a403e86d30c4e40cc0f081a9075a0f0c6bf8da30b821efc10c8381052e341c236837c91a321bc64e80231012334c1d087070e9625e436d8d3300a2087c03e486f9012032c6694809a34a327420a850909ee0284207880900ca35fc4378d67010e400c6d9486f87de0e4c0438c249013469464e84150a1213dc050840f0356069c0d688091ace0fbc46891ac9013069c421880911a2029443751ad91aa288c00f8037071706c467540bf809a1e7c84c806d1afe341c1a5816f00f61b543699033071602fa1dbcd130b9213fc28280710ada40247fd83b7092946ae1cd83a11afe46a66d9815f1acd469e0d889cea34b01d405c91a38142105406c51a1a076371a8cfc4d509960e1a8cec009018d466e0d681a9233301a406351978a420c6c34f51959a5e08fc6db509980e24262853c1ab034e429a1b2c39b06c9464e2d085dca323358c8c88d7aa30315f42bf801e878316ac01d83c1230146461ca8d9e908706ac0d683510076007a40bc3931ac51fc63f8881703a6210a8c7c17904c625ca8c6cfd709290ef61de918c9ffb3ff43044cb1804e008c658477187220e5c3b88d7aa31b11541b8518b86a20d4c1eb50198356069c27b85050236406408c5189856e19d28c3c1c5122d46160d581a9091205628c1c5ab077a46062018374a2ff08840c1807ea16706ac0d690b2a2fb08fc5d4517b8b420f242ec5179835207828bbc48705811e1629683250f0945d614181fea2e73f7c01e8fa482a7053c0a9801ea2e314ec0d185150e6d45be1a883550811193632686510b2545b619d854902aa07328b5c5830aee196a8b4c3db07a6171c7fd51678676050c0e451658a9205140e543778a9205140e642e7867605440e4423b8b5e1b8c1bb80b5038108d611d82e704694536263914ca2c73cdc71583971e9d45861d08e38a2bf19147c8515d864e1aa2891c53522453e9629a8fa4a19314d4864515b89d60f94223515982163ada750c3231d410ffe288902107fd454e0e2847aa20b1504882514d8216118a8a4c149033944ce332911aa2271dec7cd8f6ea20314a47dc50d38f9e1aca864c1091f493fd60598fde9f4b0c9c7cb4405864e3f7c20281229e9b191418c85fb0d361f0c3e287250e2e44fa61fc0b3037530de2a284cb0ac530c63228647186d07860f08c2e8c2f149c30b4c038ba608525cfc5131fb9277e0fa82d5068a3aea3cac3210d723d9a1afc3211fe907861af8a9d0f2a07844ef4b2d863a0b841a349df973e2d7c596861b13e21f343e88f9b0d9618c431684150bf22d5c2928fe913be37dc7e28f6f0c7e2cec5ac84d1022244025cfc6b9173d2f5e034821283c307845cf4ba7845217f45d1c0a5046d2e7e869862516052e6e114820904852c0e2f08f848843191434541e18f2a2c0c35c854b18621f4436587cd1f36058c2fd83191f761a7c0f0851d0df21db421086329707119c3ce82be9607434c4f84a1fa2261f0a4f8c3351f4926262fd8fbb1113186c89c47958f2a0c7c4c4831f063a2e0c190830f13e230fc2fd8f4d0c8a1f0c3e287250e2e2c0c16a913e8f2b1e545ad8989037a3fa45ac8b570a2e106c89987930d962cb430d86308f2b30b444485fd0bf617c40d2853d13e2069c7f48b9b18560cc411486910a6a3f7c3ca8f97015608ac084861b17a21ad4188914f0f9a1b0c6018247066e0c324f8c1d5143522264448b9f143e14f45d38ba313e12e9e29e8fe917362e8e1989152943f453450f4b9f835e27c4462c3310a86454a444c8c513e2222418b80a5229122264f883311112287a5c1ca0103aa2f5a462c3e321922e7c29a8f97021223145c14b9f837a45640508b9f187e14f420d8ba7066243625cfc3190a3a0ffc3e287c70e2e1d9c8938ba3173e44ce29e841b226545660de81b9037e04242868bdb17aa2f5c18c8b530a7a106c2599020a19306f418890c91fbe06e40759159186e191489287c30e4a445c57f515984b618441f1860d22b5432612d81bd07c6028486480eb1f2e14d4306861122b2456e3239156a2b3096c3088c370c8a455e35d8f90a1930c448649149a24e1c443778fa786623e9a88bc31103ea0b5413950c997462e7c29e841b0a2212cc32385550f1e1d8431d83fb09d644a27a6c5fb0d3e3eec2898a1e93e32e8c0ea89f09d4304240dc4e6d88363d32613c5ad040126265ad81d513bd23161988bd717a2222629e841b21b1221e35c86a91fea184e2d48e6d0c150d7e54e88c5219226240eb831f184e14a482b835f0be23fa43098b570bf22d7c30bc6b91fe9184e294831f0bf617f48a486b918550d7e750849d153a2314864898903ae309c18f852920ae3e5c7f491170d7203ac0508543066a455c30d86130c2e2cb44438889174e2e6c18c851d0d3e1ef43e187c50dde1dcc36487170d6619943308ba109862e7c321844f06be)) (q (ReplayFast.packedGroup 6 0x8641bf84030b560ef402282931a2e32ec6738dbb036209a4501437f835207840c58d6321420e5c6bd4219831607b40d581ad003e460c1a9815e83f3071c0048c27230607e480981a9031601c40af81e083f3071c06a8009184e32c4067839107920ec40c5806d1af6340c0b481e31b6e421466741e38b9e401a0e3c03520263262097c12f1a8906860d082230442343a0d0cd25043e34420c5cd2f043e345a0b3c303060e0b141108d2f0baa04e40388e4b22ee0e320afcd7b072e358a097c2211a5d020664c82231a2d00d60d4812f03c202040f680631086057c01a85d5038d00d601a808100c604bc0d481e102be059c0f688430436071c0318303060e06847fc416783da018c42190052321057e2e49192810304bc04080a30bc2057a097c0810146062c0af83cd078e142427b80d1010e04ba040c0350102059c6a241a1891245da0c5c063011a42cc10b416780c6407a040c0350102032c6634081806a35140b380611a4a14240d384f701ae034465980811a9e08fc4458b3113ea210c052840b1751059e01a8d4519fa07140408d2503523fc46a7408181a2035c2d0878901020f1c818415f9a2e08746974035806a062c0ca84ff0a0a059c0af85a1077646343cb415f82ce00d40ca8d9f02be358c0d4809101ae07841cf8d8e82bf057c01a818b032a13fc27b81a90782210c1d7856303c2032c0d484bb1a06333c0e2883e82cf057c01a81670b42178404790b30bb5059e01a8091006a06540d481e123220f046bd8d9f0732363a0afc0850069025e11f8ed514e500d604b8035034e06a402f806300c2331467d8d032092342411f8a7312ca055e0e989f4812f00d428484ff09ee1414068809702be055c68182b90342124438781e3079604be205808d025e059c30541e3835207840e3c0d71b1e205c6bd41a1806a025c68180d1035246146cf81a10126078406b803b1b1e0e7c6b141a19976367c28481a709fe13dc0d483b5075e102c2b18d8f1ac60fbc2a98a291552074c4ca4157835606a40ab8d0282bf06ac0d481591a05025e0d581a90b42123404b8159068a342a051c039184d025e2f084ff0a0a0eec1e78490806b028c04b85810af2035c0048035006e00ec0d4815f011a07842ee80cb034240248c840978146025c06b815f89fe13dc1a28566812f00d401b803b0a1213dc0d4808d03c2035c065840b0342057c0ee81c7012e33820eec5a10c15068628484f7081606a40f081a102ca025c2f081c6812f05940d381a9196e025c66541c78352333c0e28939082e24ca0d0ccd919c20e4c66e8ce70b42421a0afc16d02ca3392051c0d70196028c06890b3025e057a0b3c1ab035a46020afc1a9068a1c0c0af90311086333c0e2883282bf0bec27b860d0c1616a4354412f835606b42c5858d003d028e03280cb01ae021c2f080a30352363c0f08ccf038a35ec1c989351ac6429c66b40a389fe13dc0d485631b1e333c0e28d9f02da154c49c40978362461a02ac09700aa364c0518c9d079a36ca051c09700aa364c0af80a31ace025c1c8812f0daa3fcc369903302ce35fc03a8da307ae430c2b78dcb216a373a097c1671afe014c0518d67025e346c0198097072201546c9807b1b66404c0bf8da282cf025c02a81671b2504be04b80551b2604bc6bf8167876636ca097c09700aa364c0978da302bf0f246d9412f825e00e464e8053008633ac0108097072205ec03d812f012e00e41bd80a3093a0f5c2d38c9d02be1b4a097c0971b6601546c983c91b46059c2d3820305063524341812e82cf01546c980971b660f3464e83b31afe028c6b383c91b46169c1c88dcb21861d040afd0330ade04be2468dce814701546c98097077e36ca04bc0551b26028c8bc812f19a601ac02f8096825f45e405180551b2604bc683806100de025e64e8d7f073a025a097c0551b2604bc06b8c9c825f057c09280a3017201d4039812f2351057e8bc812f1ace028c03880631afe32741ce8db31b4616942e4903c825f06a40f080551b2604bc64e83a3012f025c6d9412f814601946bf83951b66368c02a90131b25028e0518db281db16bc1de40c1872e0dfa05fc4550cb5028e02a8d9301ae327480a8d7f035207841ce8097a026368a02ac0a3197e034404b805502be36ca02ac12f19a6327402680551a36009c04b8d7f073602fc6a480c1209a0dfc10f87571a6636cc36d85c91cbe169481e807b1a0e05c46d140c18b8216f469986eb1b9d02fe64e8d7f073604bc66980551a36009c0d48223209a16e42e08dc71a66293456b80bb017d025e0518cbf01a2327404b80c11a91025e6b380971afe0e4c02a8d1b0b3e105427b85090812028c65f81a7035a088c37e8ceb007a02da060c3451ba1025e02a8d1b1ace167c0198349082a13dc2848409025e334c0f180a3197e06840d381ad01a232741d0804d03f201f40b386d50dae3fcc80b86f7016e03041b381fb007a0fac1f2831119d610f412f80f301ea03b435f80971cb608dc0e3871103ba15343c041f980aa346c10f82231a6636cc1db8d4882cf167c019905303f104be05180c9197d01560518cbf082a00fc28481a709ee06b405b80550811028e4048cd3075a028c8cd8d32814721bc64e80510432202466980a3044236cc6a485a708d633ac097806b00ce35fc68381670dd24682097c21908d6) (ReplayFast.packedGroup 6 0x1294218812b2221339e6708e3f051533963de8b5299c30a2c2d8828e99bb0c6411b86a1a0f21a822dec24f0b79336614685ad0ea9334e18c8b5299971bf41864cb7996e1a7a663c2290461331630d83331f561252122c3330c36091265fc339039d32ee2958408996f137c35a4cb38a9205540e84cb18ba219d2653c6690862128c099847a99471b343e94c9f98f60b02231c50309ea118a64ec4e70c761122142c2851f491e6619587988c3f16142c5861e99330ce41a34c95859e0b644c24c8d8022084a643c5c520b1307e3328c1e990b093c15e4067839a019c0e74c838f7a1bbc1c54c81848e1b0a02bc29900ad31ee2e98069042d09e619990ec847b09e4186405786560a7411e805698073bdc70782231d692d9610482cd1c0527de030815c939b17c42074995894a3efa468c1270551224628e83f10d3d21be004821290a3091c1454843980604e4109806d092d20fe0958671043120ce12880e10515209e08882908b7f194c2df4817831e0732383c1f10e0d202627790fc8f7305043dc47ff8bf608a411947a7827610d23cec4c7086641fa3cbc4cd03391e1e32184b921e9090617882408f07040c089801e8b9f14ac2e7477182a607323b5c0ff003d1d56146828f0e1f010c10047098bf62d92383c251003d140629583690a02118237ec3df07c208aa374c03f0e4d1b4e02083788d7f00640ae467b80c6084a30bc2f10485173e1b48408813b027411545bf86d2134c07c43b58a5e0ed22dec33b06190f1e19183c68a03140420445a58bf245522b9c3231f2d15c619990d88adb0c6c79f44238726108a271c4e322b51536028917e8a0b143c894423b8b5e08ea24ac33321fd0e0e29c83828183014c060448d8866453223ac2d51e9911ce0168706814f00cc0534471806211c222fc0e520490ece2a183b287170cbc1c5443d8b6245d2200c3a321850fae0188e8c87970c6489243c78a5e437a02dc05b0f0d0f0619c87a684fb0c7c0de40e384fa038a0fcc5af03f10efe1908616877b14d48ae420580e21e72023c04704090eee19c8376876f151c2688564876b3e5c0df80991ffd0ece19a86b2875b0c940888653051d0e2e29f90ca84770dc4299823a8707127c7df42e982860cec15e42ad839e0782155c533037d086615682eb05550846174878281c7038c2b941f9808a117a0f1c0330b3e0d9a0e3c5610d7506b612d86108343326402a90490342171438180548343078c0e381a1035a06a40fc820d80ce031a0fccca7190a323427f8303060e141464082c309360a8c23a8c1683c7327c0d08c8d038e32142e0805d00aa16840108c7b047e19ec10683910e121d541c185d90b8a199465341c7880201520d0cd1500a9061e1f78b0882e3224441381d50ffd059e0d581ad10a2214c00f40fb806a05e484b86fe806b167c8364025807e309a010c055006a0084012840101f606841a281f881f71684613804d007e1c0c2c0860b2062109c2f040258b4242ac01a80251902321400a8c950b4213fc18183070a0a123424a82c3194e0a8c2398c16804b00d4642802501f60684097c043184d03ee00a85a1035613fc28281a9091a061c07d901900120564863849081f700d42d080fa804b00d464280150b42009407dc48d194e328c01a85a1091a329c2df8c9509fe141475185e1209232342488391193e017423790ad0eae319c30d870b0cce0842026c047184d009600a84f70a0a118c01280350b42176c2c186550d4632aa012c035002a16842468ca3194d008602a8015006a013409785ad184e010c01f91750042011c0ff825b1932367c6738cbb1b76358c0bd84410b3603ec012412f806a326400a804d006a062c0978d031b3e059c0388d7b073a01a46678d17004e05c484281e31b6d059e00a804d006a062c0978d031a2e009c6cf8171009e13fc282856d1b7e12540b386d300f60e441ce879d1af5059e819856f1ff235ea097c1ab09fe14140d4806d05760ad42b8849102c1013601a804d010302046a2404d806a00542d68c27008600fc010804703fe04bc0678c99199e01346cf8d451ac6339c1d1818300f61b6c3a5876b07c6183417d8307051e1a8c6e1412f825e466c06c4015806a142427b8167038e08642d68c27007e011c2058015025e466c1c5412f825e32621c5c1670432309c01f803501b1086601a81c7034208642008d44843300d40e381a1080202020d0c1a11906321410e8c86838f071c1a28dc2838f071c0048c27006a16842ed85c9068a32ac0fccd21043e34ea0eec5a10029071e0b381ab05f613dc0d68219038e309c80d917503f20e2c3064015802a07720e3c21902ce071c2f085db0786160485981f90c150dfe06380d8838f059c01a818b042e426485980350316466c06c81c700820f520e3c0350e9a071a10cc0350aee16842d682170317062c64c41f98a1213dc058840a838f0dfc64c4167838e07e40b383c90432062c1d68577042d0eb60fc81670792071c10c818b084e182c2c082168433059c21383c903f2071c17d84f70b5a182c3068581043245d41c5c3450d51086610b812e82cf07e40e380cf01aa08642d68c270086404c0d481e1035a06ac80d81a709ee14146b18cbb19ce333c3b88397036235ec0b38d4522ea42842348dbb232a110c4fb421983f2071c06a82fb034e0c1c0d4901303c2)))) (q (q (ReplayFast.packedGroup 6 0xc246c689411f620c2e6be82719aca0e4c6c840cd872200e4049830b0a0e0bf41848947019a09c484f8d8f008d09c6283830b072200e44a380cd01260a8c17e83091b1a09c40ca8f9319ce07f27c9c5070616442c4a340cd81a6033404f494780720e44184850303d6007c7c98946a13f0e4415185e11b4236441cc8d7c928f0a8c1c8850709ea028c06b80d1081e251c6c6d09f224a35e41c98d8ca24b0e7c1ca8d74a13f35646ae83991ac13e4e849827101d1363e84e894085470a8c1c485b31ac9071e34881c71b8925061388195051d0a8e1c483910546326c0328f9307120a8c7a48c9a871307ac2d38d8e85470e8c1d083911b2236848848dc1071234144a081391a620a8c83080cf19a234c46dc823f1721250688483050612428416147019a8e1a4c27e83050d220c24682816f224a34c415e8221053625043808dc10d0219946de8af30b62427c32a47018d2617443805125827245dc102500987b6402284bc6950d260d4c84b51118d063682884c693221132c63498cb0a213174424386729e9b1a4c34882831e9943fe3328de08f831f042e04d8f8d2a1a4c1a98d8ea1fb1a4c3488654a1eb0fcc81a50eb8d2a1a4468550618d2a4182873c665172543866b98397195922be33288aea1b3116432a505f89123dca816c3b920593d4e2bb867286c3165c21f83ed06c13cfe6be8d65072e326a79ac32121b13bc608d8b2d02413ace18f81b89c5307340f04e238a8e0ce40e64e019c463acc7144c039806088410e8e009d673cd41d18f529c47388c71983971e85388e1ca839d1c45008e011807a8b83170482f4e178f9a3e6c8cb4e05843a3812705c31f1e7d2dde5bb8601189d37f67598dfd1c2e08747054eb39de2088c1108eb29de33af410f8ef0a1bf018c10b5075863a41d41a3477186721dc286cc6b90d51434629481c09b3f09246cf50cb859e1a3a732c24f05ba4382327c6050c9e1ab239dc2290e76125250fcfdb0c96287a69dcd3b1cc9329e2a08ca68b7f04442df4db38a7636ca863c31f19311e9e08087a6876f148c1db42f386560bca443c527110d430e29f9108a17b0cbc8a750b3862244fa133c39304cd2e0e0378b82a15b0c342c0809c8fb742b43fc81d90fb542b60ea81d70fad246648c892903b226c2498c93103b226da853c4bf125524660ea81d71231428e14686e305151eee0f687ba84a303fc128471380da1c4a84bc5d50b25421e5e0849f17891b4e20386d29e2b14442878b0a9e273c4c1cb8f14a10b40f4717507f8aee0e3283ac2ff05ea0a32836c109033d416629a86ac8b7b06a42de505386ae163c2c28675092141363c18f96a07b3cf41cb8f5084a310dc1284c8582963212639c5a30b4e0a324d4d03d135212ac639503d896a127c4d64e998cd23a62818c5150a22143c51250258cce285255cc4a909662ae280fc6c90d191936192864d0d59406e29884089df74344347475185761242229c0b1003d0946128875088a3114c2284eef8c7611123b5c03d0ed53ac62d583708da716ac3694e09897e12a425989a29bf737ec758821d04463822758ceef043e38526fdcebb1d6208846fd4ed79dae38bc10f8efaa03312cc55e42ab81660aaa66ec6430c023372153c32b054d405628985110a1e314235fc53908ed004600886bea00f004c00481209d03163c2be865a8d57449c35584949c9f393c0d88e808f6f1edc7ee500593e217f489b50039fde08ca62dc32f0622316a7fec61b17353fe611482429fe316cc8a2907b0819364e27b8d9300413f6653281d312b53efe24a8fcb0b490aa615490750f313eae7e5869e970309245c04f7ba0f63e840dc4f4d8b62195a246c52f091903ee01480fa9e7f14bc0df4d3b9a76379276ac2d51d753ad67f782309d470c4c28d90bc8c2f08241678617054d3a36109867b00da065a72dc1a3034a270205ac533020e02d2725c6651c05383e3cc8e03a1a21a326b3c2291acd320e6418fba9bc70b1c19990e68ee315243b846b7865e1ada6e8d095228a1a9a63cc0a11fbd316e30d822905e502d605a81ba98b319947bd48d18e5e23425c0c22906221b0a468c66704920b244684b7f9f4a45cc08f42619fde1b0c13082328e131c2462d8b810bfa31e2384cb7f0bf21c225bfcc5916fd373e2d6860686db0db4024426b81d609aa136c24904d9372e19786b70ce204ac83b4dc786ee19da6dfc64b0a3203cc8754dbb9fb209aa6d9c53f18c91ade29f86b69ac70bc41238d629b472edc30d8c6a9b3f04ac6a74d938be20d7a137c0f50c8e09ba6c7c5c70b2535fe21884469af71bbc24a4cb3867632ca6b3c32b0c3614fc6f14d63857e081c1214d4f865e19c483b838a993f16a47fe42e9a2ce050c64f82e89a933f146a2cfcb21d9160e2d185db0b06195a69dc2231cc1307e3338c1e9a670d141424d25864a33643564d21a056343a68dc3250ca614b435649a586462692619cd0f00720a2a4d2c10919ce3a824c5c98b098212e4619498b934a12dc4c54d119a222d4a68ac3f921464482688c4b90c86423a62cc60118b11ede270847a8cf316242c086788e671ccc3db469ba0f21a6a687c28b19c20802685c5ad0c111ade33886b69a1310cc262852b06d21182683c5810c1105460a8814d003d0a1614283bc9a071dfc23b4cfd886e142a67dc6c90d0d33ae29f86710716) (q (ReplayFast.packedGroup 6 0xec4380848908ce2c045c18dc10ce22baa04ac02f012a43ac6c04095871243ac6da407b805e35d41c48d90805f03040178d91018209c42d387890b4e00bc0bc80c1019a1a5434981eb1b2a01ec6cb85b90bca02542c985c50b92366c69580a90dd232e2054c1e50b320d2c1e6874120661af433185c0812b00bc0608d9502f2169c1388e3f19720fcc46a407b8d2a41a2017c695005e41a40178179018209c41b28db5038e34c42cc80cd1fa239e471f874f197a3fcc1e6403184e20d92017c17b018205e401882711b72169c1b28dc907da166406686911c7e330c01783cd0e8a1d2c36e86db1eb63284029807b012a33544bc8d3704423544235817319e1025604a8c47189217ec054417b818205e4138818702f60a061b28db4830f1a5434981eb0b4e061c2c988d507da0fbc34a86910c0e15ba0c3c5a7019a1a5434986910b92181c0bd8d351cf21d3c7f98e3f198200bc1f78363206a10ec2cd86551b9905ee1f68629188d05e606082710d2a1a446b285a702f2181c6b441799aca03046ae869502f218a48348d6a82f335942d380c11aba09c40bd8c46806300c40bc8cb5004a174c6b44179806205e466d8043018235741388c271ad20fc4584417980620bf427a80eb02f235a40128cb50382469a0bcc03102f235920bdc3f11c7e32d20bcc031018209c434a86930d2207ac2d381791ade17142c9886310ae17e44304179819a00c42d390ab0cce19943e08d2680630304138834b019a1a54349869103d605ec01881870b320a042d3817907da2c4c42b8855206a164c3a085b50b86171458886290be6376433086bc82f30a042d381870b3205ec01880eb018209c406682b721fa10ec23183671e9a1d043a58d4120661b6c0bc8c9100720f3c8498fd71a02016c6cd417980a605e215bc0eb09ea1a4428184691b32110c2d68b230bf22c82140c18702f603ac060827109ea140c14085b108d236446de83ed08862c2a140c1870b3205ec01880c104e20d2c06686950d261a440f58d9107da2c4c42b8855206a2c442f985930e8218a42da86271b721af482d85cb1a62370433687be830f030413886950d22061c6e78d94830f0304138818706ca165c6da417b818209c42f381870bce05ec373850309ea0a0423080c104e20dec06683c9056e0fb457d83d50e0b034465e42b7856e0f2602183c90b4e033434a86930d2207ac1f68afb10ae13142678593161a171433286bb1bc1179e0bd86e70a0613d41408461018209c40668d910b4e251c6ca85e707e638fc65c45e78d222bec26786bb1b39174e0688704850305ec37380c104e20dec0668691050236642f387571972174c1ea870a8ba71b9c6cc8691128e174c6ca49478b4e1e2634a86910c0d1d5e06080250e0a3652385caff0c862c1a382c0c104e20dec06686911c7e169c1ea8b0715f6180456445e7850203042f380d11971179e14080c104e205ec1b28d950dce366434885d387e616b6589864316150f3601790f486cb1a543488dce850305ec14083ed07de0f341b245978b4e15be71f8cc0879b010c1e4c5a71c7e309c660436587de0fb415bccbd004a36d2140c17b018209c458582b705023e8215bc0c104e21a44589864302f6030413886e71b7a354c42b86950d260c1418481eb0b4e164c2e485c5057e34e46ed829d15d905ee060827119c60d9415b817b16161a445898f4d208d0ade0608ce306ca09c406684f50a0611a423182b719d10d961f683ef19da009465742b795f613145868ed30cca33d20bdc0c104e2338c0bd86930d2219540608ce306f6033434a869305fa1a4418481eb19e60a3c1e68203001e00e401f859318fe0f5465783650b8633c20bdc2fd09ea1a4418485030b5a16c46708ced19e611a41f68b0b1626192c57240c1818235940bd849d06f6035c1eb80cd09ea1a4428183c908c236f46188685087e19fc5ea8d471b820a0415b449181a606fa237c0d7193505e60bc807e88831a4c2e99188856f359467483eb0e8240cc15b85d31cf234c215bc6930ce619d423682b70b8234c21e6cb0715fe192c57143c98b621e220e3c69520c505ee06081c71b4103064a383c90b4e43ac2ed85c50f1203046e68da50cfe000a060c9470792140c27a85a70f1211841e690eb2076176c2e28c970b6a42ac1a585e5018235b46b08d271ade165c0f2856f0c6e43c2060c5e50b4e176c2e285b521560d2c2cc80c11b5236b46d88d2d0c6e07943cd83450e0a10046a140c18b4e176c2e285b5215603046ed8d3902f615bc23587571aa61c2c200c2210bcd03062008741206603020bdc4fd06f6140c24880751bb6377c679846f088205ec4d18345033d1e2634986910dce1e2264bc0cd1ad6369c6e48dd9005216642b7874f1fe640fc2388dd50dce33c24a3c0cf019a250627e830505590f364a083cd0bc125062d38941194a17842ed83c90b8a325c33f8ca89283169c34986910dce404c3c4c4630ca904de1518d8a819b04dc06642a38ac21a4435d42718a0e13d420580250811033606682a30b663cfa066c305019a017c27e806103a2018c15183910612140c06b89410b6609c42d38fd70f120b0c24d8947072633346958d01012e365a4a3c30509fa07446938cc919fe025c6b5494185460e442f08d7c819b00e41518391012603341a8857d0b0a080c06b839105fa) (ReplayFast.packedGroup 6 0x118628d84438c8e3f02220cf131c2910fe64087cc87f307d476a43cd845215b21bdc5850afa005c00782170bb608046fd43578672032c0e443078c16448a0e0c3270381045e18e811685f714cc61f42938b4a17e43e2876507f10a3e16782091de90a0e3328fc9076509c618e82e1165a0bfc68741938122067a08bc24f05b60a3a038c24f05b60cdc15e405b80b63f0c08b8071032509a63eb881502521fe20c9c1a7035216142be83cd0326133c2ec8dc283270d446b881a703520074007811b19ee110c41d881103a61fb208bc3511ae2069c0d4835707a211846d7843f107620440ea890080e3016c7e182fb060601c408b8193068d045e17d830705c20a3a038c05b1f860bec35483511ae20d5c0388cf708d2110c4838645113d01c61a88d7106a636240d38303003a003c0c88189024232ac26983971c51016e18482fd005209c402d8071022e00a469183511ae60d5c67c846906f5045e0148d2306a6362c1828351032206240c990e11aaa099471484cd090d01c614981930519016e34885850b1e016c03886731bc2190c332890a80e3016c138807105fa00a4184843b003a003c1a88d73088633e408f828d0b0a163c321811705b619d208bc69105fa00a4184828d1a460d4c1ab849b1b8a344c1e78d3d195a087c43140718876007400783511ae6110c67c811b0d220a0c32188cc80b709c41a88d730b3600a417e8309003a003c02d8269113e0a4c146811b022e0a0c23683511ae600a469183531b1616141ab80710e8240cc2e08d3d0882397c24d41178b0a163c47e867321fd016e1a88d730052348c019859b06a6362c17e83090b0a007400b858f06ae11a4238825b051a045c2488391098a01c433987410e96378481986c500b607ec6868dc502ba0ad41e78d3d043e32b2248c5850b1e140c24884c30ce643fc460450386a6362c1a88017001e024c87044918fc620140ec88c288e30074007811908e2121c26282831129121e2c2858f0ce643fc45144718052348c1a88d730b360d4c6c58585003a005c2c782651aaa11c41c884c500e219cc3a08de12066016c686815d056a39e469e44718d220a0c32288cc85070d4c6c583511ae60bf41c990e109223672134c0291a460074007825b04d2047c67c427186a235cc1ab83d108c236c421f890104e236c41e8890106a60d5c2388282890b0d541ab8ddd1bbe142a238c4930296414a237d0270aa911ae45b88c90b1615f41aa8357119a181c2fc80551ba6142a231c4ff0ac90fae293869106aa0d5c1f5417982f207821e8c3d107db15f42c285da87d706a41f643d186a60d441f5842b07a1100630d888c87e323e41f888e30c0221fa1f8c5f90bf621b21f5c36711750f2619c863c86cf0fac1b3839107920d841f8436787920e7c1ca836707220d4c1b080d71e9d0fc61a983511e620e6479b43ed8a8e142a1f5c0d706cd0f363ed87f087930d9c1a9835107923d4406b8f5d07263cf21b3c35106a60d9c1d883c987220d821d8d03d073a0e8c7984389872a387a1b3c3910b0a15f41b385d91c5d0dee2218269113d0d9e2be858507220d4c1bd839506cd0dee2be858507220d442ec8e1e86cf176471343658d2e1aea1b1c52522dd0d862c2857d0bb10ade16e8c84856714848799196855f190c46d4283895223f2140c8d5083623d2138c4bf0fd9071e0eb81d51249061e15982ae82f715dc2c0860a82f3151c2b241378ca63992066c3190bf6144c34f40c1863e0ed2054cf411b8d025620d8c2480fb105c20e8c4680f7148c2b1407180660d9a028c5271e6900c62f08dc4805f152c35d40298b6603340f5807b082a09c40548075005e0e2404a80310baa01c484b85950b621e7c8508ffb07b6121c6b28dbd1b7237041a4802907da40d42f285b70c6e1d244678574806302540178389015201d403d841504e203340f58d651a6200a42cc83ed03ca014481a87410e961b6c03e82211a8e3d346de81371b7203042dd8030826f0d4c34a86930b9a3f442c940c199a234c48be8db8806335942cc8349082a01ac8308db90bca1af431b8dc10ba24424804402f805e35f40178d5900f600c46c083ed015200a40668599206a1d0431385a706921a5434981eb211a1c9c00785930b8a172409b8d871a52361420082831a7d02a6054802f07123d6c64740a9805e02a46be403180f6105401840a9815201ec20a8271050102a61a9807b082a09c406686950d2613d428181eb0152326c6b28db907da17342c985b11b7a03046d08461087e368420a84fd09ea158c2a98c4c818313f418283b91d960ab2054cc9b0072080403285770b621df46de807b1aca0fb42cc83490bca105413880cd09ea140c6d08461087e0d8446b874101521af42dd85b70d0a34c46e087431a8d02a621f86910c82314203dc02f00f602a4237838901ae323a054c07b012a00bc06680a91ab235f41a485990b4e03042358f4d19be36141f587410bb604de2da85c30b8a17246c18d871a52179431b81e50d7903060178d3f026e35e406085c50d06361a060c1eb0d261a542d38593001e1c9a054c389015203046a38221213234c2060c389018102a61c48d6500f6025405480c1868a3712054c0290b320e240668d47213234c402880a91b42153424286d51b7a3fcc2d886e7079a11c471f8e4681530e2406683050612))) (q (q (ReplayFast.packedGroup 6 0x351c698821d2122003401b803b19d2359401a86fb0c4e40cc02c89f700c63704041805d0d0635f48168da080c711b4233848b1afa36841ca85c080b3351c0148d191a6208741828309052e0afc3df84671af900ce0c280291a320fb46a382fd060a0c24682806304b60a3414586e3006e35947ea859f00660af4698821d00b207ec37d8627010608946e08cb11af9018e6828185005234641f68d470a0e13f418284f50612018c13282631b7a33a437180371aca3f5415e8d310536035c06580d11b2233440e88cbd081607141f78a8c80c706141f6829f00c6035c850809300760c2c5e9429f9a0a351c1828309057a34c414d816b12e106161f680d71b2200a468c8d4705fa13f427a8309053e06140c6828b19d23e5c6d0856304c6154c50381b10e090a7e18284fd1c52073468283ed01ae36440148d191a8e0bf427a8309053e35941cf8da10ac6066c2a986e3051a36f413283f3150d0e7e1f684fd060a073468280291a32351c17e830903220a2c6748263019633440e28a82853f34146c880291a32351c17e830506120d641cf830b1b421d4c0c88dc105820a2c674829f04c629fc1f9c1c5019633421f8c27f1fb227a21f6c34500610fae6c88c9b073635f20d6c1fb087606b21e8cbb50c36319a1bdc31b014a3f3a11ac1f504690d9e00780ad08a50d8e00780af0f550d867398de902ca37ba1abc00d211101f603e809518510d561f18417012a30ba13fc27f13660764495427f83aa075c48d421ba23a3e92100c7730ec5036e20e80b788de125204bc4f509fa159a02dc8171931005e19b801680ab0b6c7b1401d8a76125200dc46f221d003e007880d012e015447781d90fd1005e16d80da801f02dc00780d51fbd003e02a88ef06aa069c04b80b7082a016c2c585850afa007400b800f00363fa406780d701aa086c10085db04561eec759918b023e127426d83c9090e16646fd833d04fd0d5605b852f01aa3fda1a9ce39043e3c0a1a8c45f06190abe813913485030c5c13ac3330e7509a62fd8570812f02dc20a805511de0d541a880d701aa025c1a2826906f6218442788530a7615c42f885fd1fc6215a134c097068a005c00e800f00361eec05b80d70afa080420a805511de162c2c2860904d237ec6fe85dd084e0fc204bc017003a003c00d87bb016e035c2be8201082a016c02a88ef0b0a176c04b8861109e214c134853b0ae20c842f885fd0246215a04bc01d0b1e37ec0c582df05c2096404b426990c2213c43188530bf614ec2b8421b80aa10b205bc0b7043609d42c2857d06a60d4406885db07a9086e45d826906c2086c24d4269816e3fa41b3800f212609a213ac35506a2102c2a6840c84d30154477880d03aa0d5c41b421b80aa23bc20e88f4816f015447780b70b6e02dc2c2857d0bbe162c2be860b1ebe086c05b8360843702dc10d849b10d222dc2fe88c884370d4479b821b000a09d443683f304d1086e2be800f040102de2be800f016e086c100800484370d4c1a883ed07aa02dc10d887304eb08bc134c0d11ca9086e2c5857d0c1602dc1f68f5e82bf17f42b841599c5a087c77c40b780aa0a04477405b80aa23bc05b84f50d22162c2be860922de016a05bc0b706ce13f418283ed019e0ab406b918a82331aec7b340b7816e105424e869100aa23bc47c88730a76144c2aa878f1f36033447a40b78d22162c2be84f506a20d5405b8609081102de02a88ef00b7162c348857d0c1e13d428183f11b29015630f858b0afa0f4402d86b90aba15642b0860906c60fc402a8fc31b92100447a405b80b6149c291857d0b1e19541e885290a4a162c00783510036183c05b83f10b3639747a58f9107de0abc47c4097867a0d04262405b82b2151408c8595003a016c1f5801702c216142c78673012d04661e8811900b6014419083eb0b0a005c0078795066e0d1c16d8e81099e07847d880930add05662b3811980b60efc2f883eb0d220f442ab8fc307a210ac80981e101ae0d4c1a8815f0341016e2c283d10232155c02d857d0b1e19542678fb104ea0d4c00b800f06a210a423580931e7e370c7e1411984ea046410d858b0afa007400b800f0036159c2a2854702b215b430380b707e239747478ea5036209a22b6c58b0afa18241b1427587a216142be858f0996134426a86730caa176402d85570a8e15b40f0411984360f442c585850afa0074007858f0c12046426584d10ce63bc41818305066e3f0c2ca855700060d8c1f841198b1615f4304821b04ea0f442c2801d001e163c08d8119098619cc100907505b6165400183f108520d8a13ac3d10afa163c86c421b863e3e5c82b81a70b1615f400d8fe90c1608ac1df80d50ace13f42a2821b066e0c3489d827510b623d447c889b08ea21ca10dc57d1fd2162c30583bf07e216142c7867d0b2a000a04bc0170b0a086c00d80c70c3e3e547558e71012e3c3a2b7c3510add12167e5912080b7016c242456d86a23d942b681950b5916de46a8417117516c67d589f08b5b3e1c7c486811e4515362c5857d0a9a182a2cdc58b0afa1824292855b07e23da22ccc84f10ae0ffc4314597877a11647d245958cce22ba2b7c49b0adb45847a3454d8a621822281c35506a210542048280898b162c00d822b0619126e1a9835122c512463b28792890f14f441b447185b60d1a183c2ab060d) (ReplayFast.packedGroup 6 0x121e2898dab221d117e0a19167032e030c062807888b7390c79582211e150fae1f58e13043e3ae21f5c21d044237e21caceaf04463bb21b3cff502f6448a04cc7a10f461bbc7cd8cb68043008404c408980420222102c02104090a8e01082a2853f008414f436380420d8a156c02106cd003e010800e8183008406041ad804206b20c2c0210309060e010818282a700840a9415180420542087c021021d03ee01080fa81070084041407f804201fa03cc02100f1018e010806280bb008402e40598042016200fc021003d0aae22d86a884c306e40dd82f503db13bc0e641eb86663eb20b8cedb1dfe087c71a415986460aaa010c58d0b0e15fc0f681eb0c4623c4010826110b205c41a985bb0c1217742e484870c52109c0ac800484c300842c685870c4615fc06581710c1209840f68f8d1cde0e5478442618afe16340b8860901a2035c010848704c2103c27d8567055a0ce41f542ad81ae09840108171090e03442bf858d0c12103c27d85670196073c1f5426182e2121c06584ef0a4a32fc1f540218b1a15fc1a28343067e05c427b860910b20ab406b80d104c200847e342618afe163430481ed0a0e117c13042ad8afe161c0f681eb05590086284802108bf103c243424584520912229cc031dee3b0c10f8e1a87d7114c1f5888110f6208c2fc81d510d63fa43fe43eb88a6117c1f5884703aa3fa440c43eb8bf6212c0ea8fe907d5114e229890c8b9307b40f58f091dca087c72045c3843a3c0a2e0cefd1db2087c71945bb83da07ac7868ee9043e39122dcc31922421804788435386a63b7a27bc4f509ee3f1a2dbc51320423f6a2d6d0d7220909861308d35043a352a07cc5b3008603e22cfc5310d59166e26490828b33199487684af1c0516562c4860a8b27180468a45918a2619143d88fdc8b1f109465d458b864e416214dc1cb039213bc14d4001874200022c2c00d001205721aac0910339098e24f826286a3131c1a8407d86aa01f21bdc51f06f5118607a8460812b107404a446b8592367a02ac33700a904de192813688cf14c432742618052347211fc31104c1015e11f8056885b0cac30b42eb85d6358a1cfc321110d0c1e1888d66830b0c8c0c241f186563ff20f7c3190ffd062e21584d50ad105c6183833f0b0e0c1c2bf84670bb61ae421683210d2216340f681ef03e207ac1cf830d0316032c3108db7199e34bc11f817088cf0c1c35c833f085a0e7c2354307885a0c84348858d0afe07bc0f883070b0a0c3427b84ff1b260d7c30588210ff60894233458591e20cdc2c685870c4215fc2c886750bb616143338f888b0b22142bec61b1f090c1e2c6857f060d10b60d4869108590e261c48e2688c713dc231456f81ae15a22b6c4c90ad1157603d8523218115661248dbe8a9b049423c45039f362e7a275c53b0d69070629a81c0898b092413a449b84521f52243c45f110221ec2fc886a88e710ac32c446b8ff62084233c1d510bd117e22f89130bfa239222fc6010bf62382229c90f0bf621da216c33906423f1a0bac1751bcd0606216817702fe06046f4442d885a384c0ba8dea885b05f40b98e7e88131024216816902e639d2216c4091bd605946f8440982ee05fc0b68de6880307d477243f38a4a438a1f6c1251a9d0fae40e85fb0ff90ed62128568873f069c34883271f8d0e5611f888a86a3194c768430b933e106c4c743098672151c0338e23078206a43488321077e1ae41a386e106a10c1628c873685fb0fdc27584468583151c11242bf8c8e430a156c5db1bf50a7e18f85291efe0a7c7cb42a3839e019c041429f9c4602641e0408f885615a2044c08f0112007a04cc099007a003a14ec1cf05370bd40df426580d6402a131c4310a7211e2112c5250852159a102c13d028e0d9a0fdc0410da60de42d786ac801f003c79440c1801e03020d6c00f0ee10616007904c8307003c326416f801e1c1a0a9c00f0ed505460078782821f003c0a840fb801e1ee2041c00f076901fe007815280f3003c0874063801e3ffa02ec00f1d8d01660078592803f003c00f404f886200d628c8a1e8067419c1608212806300c40198b3d0bf22d1a019c6010bf62f92018cbe7169217f460040278bc2009a015caad06322972013c0291a320fb46a38031060a0c240198c9b0446009c698802b00c600d46e082bf053a2bba01ac693060a0c2423385d1057a19d2015c3ed1a8e00cc0148d191936088c57e402789fa0c1401a8e29193600d403180271aca0e841d1805d1b21009e0f690971a8e34140b7804f0052346401382230b5e36f401580790dfd00d66a3803508ce081424491111b8100d603681ed0052346464d80271a8e088c3488d7d00a6018c01a816300fe1b547f99017005636f402c8d650b3e06b431a405980521a4c17e869106121b8c2d7828b0cad00d66a380631936016401a40639afa326c1ce83eb00bb0a8c6d04059805234646a382fd0612017402c86e3051a36f41328973008a047c0c184571b4101660148d191a8e0bf4184828b00b101760148d191a8e0bf441980e100b3463c6744035801e326c6be80530052346411184fd060a359479f80fb19d2038401a8cbd007a007c04c82ac806b00a468c8223128200d40678d90806b11cc828874680670fb427e8305030a00cc01a80cb1faa035c850803b06160ab201ac0291a32)) (q (ReplayFast.packedGroup 6 0x13440c4890511b239247428407077d13062a384c08c1f10a4837451f8346147c159818f069e0d3429f84c30b761cdc25681250f9a388c2f2d105105d16ee1a7834d0a7e18e423e44c3869e0d2c1a6853f0b750e9e29f8656856723ac108c18f06920d2c15984c3042218841f1860f1c4645b4244848b074e22b443a8667014a3ccc06f8e52874f0acc108849d0bca0e9a307c2110566132c24e864d0caa1794078860e8cab084415984cb09861952326c2110566132c261864d0cab1fac0e988388c9b0844310851f056612741a4834f088e1dbc2f2864d0c6a2132307c6350fe9179630786210a8a149c2f284150acd193610886210a3e068c1a7864c8c431514310822511a519361a6867e8c430acc26188e90c1f084415986b9093a0e9e31a88f68423202c1d38211082a0acc261849d0a8a14a414f8fe90ace20c446c86b9034a150c2ef88e6874f084420a82b3098612742a2818f101614a482b8fd30ace028407586b9074e22f420c8902874f0d241a7834d0a2e111c3ba87730eca1f0c1fe83a70bf219521d3c915224221f2108c2b3098612740c786830422203c40185e50c421dd43ad83a684030fdc10084468423415c050818f07c60c7c15984c30d820a7c24e83490db6158435c8d5b0c1a3ce41088903122a183c42442118422193236dd0570a52151406a8566874f0d241a583a68d070acc24e818f06920d2c34187750eb61b6c7f483a711691b6e34187750eb60acc24e818f06920d2c1d388028d070acc261849d0a8a1a0c403880f0c421ae411246838566130c3418fe911b11a0e2948fd301d60acc24e8349069e111c22585190c7e0144331cfe911cd18862ce881e8bcb145c159849d06920d3c1a683bf00a217c431f86628b3b0d241a785e48ac70d241a7834d0a3a1672260c56511ed113646c827d0fc90ace2a2818f06920d2c36d82b30a52158c20a8fd3053e159407581e10c42239c41881a50a86113446c83c704fa225c3f282d70c8a130434783a70d031cf43da4621a0ae028418f829f082a0d241a7834d11ee14741fb875f04221a044244211869a0d2428e83f70eca1d8c3ac818f03c20d3c1a5829304220e9c2a1862085670acc0c7855f21ca3ab435c8903122a206c34186348c4f12dc31a42b38a8a1b6c31386dd0db615140c78349069e0d3446988b908321ba41fa875f0f02150c15985658a4e1ae42b246e98be217e41df88f68b3b17e42ce46dd8346202a313c50d0aca1ae4313881f0a3e239a36dc5452205195e1a7834b0cad1b562148eac8d831b0406f90d08d8b12b42f946bda24221c2352c4ad09821fba14ac4930ba20a5234ac349069e3f6c342c64b20891a0e25b88c6825b172c0964681834a19fe2a187808cfb0dc475885af0d4919d67f284468cdb17c431f858a8cc70fd410084448cab063c465841906920d341fa864d8bfa220a310c4c1096e1f640de88388be70d3c1a5866521da14fc68144258e6e17ca0c7c6210a8e10ac32c8655031e14fc47488eb09720eec3f3418f884a18840c785470caa1274320842b11ee0c6c32646558c42063c47b84250c42151c21586590cd9193632c8663035e068c1a7834d0f0219543de864c8cdb18d447446638a42146c48246578b961dec23c4425884a188414f818f103d10962128349069a181c3fb85291fee3fa441280a110621474327d1210c021f143b283fc8c6f1dec31d84468c6b14841a4834f1ede190c8224621884a20d2303c29f1015173e3bc876e831f1ae419085270672388c2a383470aca063c264830885670d241a688f711a623cc41a85f9053e0acc4054425884a1ae4327447d869e0d2c332847c860b15040d2834f069a129418285ce8bbb0d3c1a5867108f9109621286070a5218842ee88ea8c4310ac2cd460783a6202a2eec34b095e179c2ee45f38f9a43b22eec1a5069e0d342a084af0e6e173e3bd85dc8abb14a42b1442591ee181c2f981a50c6a149421286410b3614dc31b81af219a03ac2ae85cf0c4211361a4834f069a1464321844c8b9f1fbc25187ea8abb190427d8425078e0da42e78c9f0ab918de0d2834f069a18da31ac5430cae13bc2a281a5069e0d3431a8637901614843c087370f7a1f3431b8df68c6b3fdc86680a10cc61f9446e84a30c69198e1a4834f069a14743c0875f0f7a0ff489085f910f9195e21585430be606941a7834d0ac6196428685290f021cdc32a87bd0f9a193418d881b092a2002326c64d0b4a240a32ac8d9100e0c6c326464f8be6023a326c34f069a14643c08ce48c831494800463d8122066231bc67f076518d6059810b11b1188e481810b10351886474810b1015181e47b86070c4210ac31146278a42147440346239d5a23aa310c1a50c1e23a230fc5f9232d185e0d288fb0c1f150c2ef45e78bce1722304c1a50a820d3c1a5834d0b771cdc2dd45f3893a132426a85f30c0e1fba2efc5190bbd181e2a0834f069619942f384768be71324475849d0a8217742f3cfeb0f9e44122f2c6430a3211122efc349069e0d3432184eda14a13b22eec34f069604a423c45bb8ef616ea2eac31d20b9112e22584e1089d174e7918e3904423c0a2e6cf47072e3d5a2e5c34d069e1cda2e4c4e109be16ee33284768b1b18c43d289f08b0f149c35642f986c60be404f457f81fa0d8a27bc547021e0732201c4031d61) (ReplayFast.packedGroup 6 0x18ec7cd84450c96225c890886487530284469887106920d34327437986920d34182c8250c9e20c20bcc0fb02f104b602f81ed025a0ea447b8305074e0d241a78fa501d6111c1bc876e875307b402f8305074e04b40b18349069a24142268fdf1f4a02841bc875f07ee106c31143a78a1e144446c43798a8206941a7834d0f010c160968541034a02a41a4834f069a244447f88df1f4a145c0758674825b15040d2834f069a0c147dc850d0f0204b432b87bd0cbe049409980171152448443343058d2e15040d2834f069a086480a87810ede1ef42ce82f982c6227422683150b4a2ddc34f4219815223fc10c88a4836b06fc17a82e703920a740a081b501f50b9e06282e685df459c08a82e78186007a151c34f107200d441541ed80be07b447b82a30a261082159c23b11310a8e05489110152104c452823b04fa23fa11dc5190d2908661a4834f069a146432584ec83db07b402f421186920d3c1a6850f0ce907b613e85331f723e9407581ed084217cc2878333111d07b60548349069623fc452864708fa17242e7844a80bf017c3f3411f822a0cec29781c9039e053427d836305f207ea08ac0c505cd0306062808280bf017c40540658a720d3c1a586bf025a3fac17790d280bf08440c48065063e04a4092805f1f2e14bc0bc883880bf04a402f883480d301a42aa405f824a04a408a8fe902563ef402f80c10476236208ac31f022a00f441c81bf067207b2034c49107ed017e092801300d601a402f8219023e01c4456421982d20d241a58e1d08ae3892108c0650312202c0eb834b069e14e423c8feb0f22084410c423b8a221082108cfe906960d3c29c84791fd61f3c11d88d910623f7c7d280ab00c60314173821084773f7c05091731f4a0c9c29a834b069e14e423c877b0ec211b40548349069a14441fe85f10d5a41cc8118d5f0cad086629c823b0432155211dc5110a26198a10cc551084108461c588a883f7018c75b41b589f60be20d9c31f06720a8a0c7c3270a6a07ec0e0804503f20de42d5858a80cb01940c4c0a911d9019621d846d01520d241a5818900ca357c6ab84d9077206cc6444065831210ec23680a90696063c26c8d7700ca06cc649418f83120d2c0c781b38a1e0d241a7834b02d205cc31b8262831f063c6bb83c51915063e1d583af1925062628784c280cb019483f849882f30ce40f68fd2822f082410c40a981520d241a782b30a7e05e40d1851b03661dbc0c4818f09420e9c0968447088a049433880eb01ea18fc711882d022e20aa0c7c53f0b961dec054818f105e388c09283a70bba12944538f410fc106260c781c303c205e415980a90a36068c25084c282f3202c7f48211056614fc0da81890152063c0bc823b075222d440384a10a520a7c2038831060a1f921d4c211056614fc054818f06920d3c20281a507521d7c3b187790ee60fd4294829f1fa620bc07584a1088d0fd6054818f069e0d2c40187f70942153471143a983120d241a683f507ee17e41d4440584220acc29f818906920d340d985630ebe0fdc1d4c0a120ae206a11dc349069a239c40f9057053e028442683f7034a06cc3af4179856606d40c480a9031e149c11d849d094205e211dc0510c7e0efc2f8853f01520d241a7834b069a11143b787750ef206cc3b28479034a0fd40928e231061084605485190a2e06d40c4843b031e0d2447b88d310160c84028840504763cea0dac0a90422063c35c81b509820ea445f44c1836a1ae4054818f0982200c40f84a10a321082260c0a90a3611f20dac29f098206d4054843b0422063c45f883d096e185a260c0a9036a146423e41b58d7208440c784c1121106260548211031e062428d8519036a1ae440f8909053e13020dac0a90312146447b81890152146c40580510c7e10540c4850d0ad21274054851704220d241a58fd301d6112c3b787791fea172446e4189836a1ae4054843b0422063c28f88bf121212dc31386170311147e054847d8946108626182ef0be506d620a8211031e15a424e81b5117e10842b385470c1220ba210c18f0ad2127405485270a52232c31a8802836b10540da85670a8e14dc2b4849d015210ec108818f0566137420384210346130a210c6090fed101e0548349069e0d2c7e9831f01d63d9c223876f0ef206cc23b81a50ce220b20dac0a90422149c29481b50753204c3138908836b10542b4849d0a521b7426141b3869e0d3429f8780825b0d3c1a5812c815308440c7834908fa02a445f88fb04fa0f1c3f786a511420b5c0d989090c8a21741a4834b00ee0ea4340868e8367415c35c83bf0b2e1d347a140a988fa06d405481b3031e108445e8407107110860c7827d078e147c0f084ad069e0d2c33286c508ee0cd43bc87d910561eb416b84208a3f415c0c7834909821ae41df85970e9a3d0c25681e08983232c203884c88fb06d40548211031e200c40987f7080f0cd436241b58152181a0d9c2110a7e150c0c4c813053e20f2054c18f056602a40da81b3031106d629f81a3069e0d3429084c30e6e12b43e685e4836702a415986650a7e063c1a7834b00a218fc0f084ad08ee1de43d6868683130acc0d1818f0696232c42684ad0bce130a054c2b30cca14fc28f81a30422388c09285bb08fa14847f587cf098202a41848279112502a629083391c460d2405481b50366))))) (q (q (q (ReplayFast.packedGroup 6 0x12fe19d84f686030da42c7429d817207aa14dcc1b18de2fbc1fa8c60842724744b7861f12d9052619286510d4d051e25a85b68227084c6fd407f8a92051c08980af01560b9c03f81ca822715240a38113053601fc173814882270c8c08981b8840712fc00d4149839e0c040a4829c807f080c021803f0381017e5eb805e88e30cdc238405f9966323402f413982721d4212bc33704ad017e659886f00bd130e16882d715c1083e2e8820e89431ecc37186ac87d700141f58e11043e3baa1f5c2231c090e5625083eb0729130679185c31dbd06ae0d5900e894b144c288899889430fac70343518a5a0d4224cd08b2055125e2878a2e830714c40c14491896628ba14ac1450a920a54840448d835633f201dc03b008a066223ec5ed20c511263e5858a847b190c2244029805208f223cc5cd1c71113630d8c46829313cc04f413f829204fa225c50f0a222a9221bc66708590a9e16782a6854b082415244218296005a1b2c54b06c90fee25983fa827f04fc00f43fb8836144432185f9206e1f0c3e287c70ee61d943b3855509d2139c1fd913d0a09101e25f846e880b191c1fed10f0cce0b2c86a42af855e0072044c4cd003e02248a44381860a1d3c1c043f7803a267a1fac2c90ab10f5e3339077221d038e0718f070b1615ec2ca43cb9c1231921dcc4b70c8e1a3a1d7c64701e614121d5c66718410ea665186b2803714ec00d43a78bfa18ba1c2c57b1d890de626a864086ef186c2c6407b89a201ea1a7d0790f1500f62438c16800f001c01e434d8cce2d3a1a5c9f9142a08244e943498cce439a187c5f90bf62d8a184c2d11d29095e3498256807b00f42ba4305807a1e6a003c03d000d0bee07780f117e50be61ee840e85eb18fc88b42b386b21112151cb1703ea2faa131c0771c29098625c8643211e3dba11dc64321d1086612782e884232f5c109806d1f7907e61a28e9483a3005c3898054837b42bc865418996a63f2c8874179883a18c202dc54706720c8435c830900b61592085c1fd212a03e201ec03d03120d3c1a6810b22e205e43e6833b221e22aa0bcc10b02f206f41bb88ea837b05e40c4834f069a00f48b887cd221e042c0ec87df22da1fba0bcc03d031214542548420821700f40c481d5069e0d348b887cd1052007442440b5845207d475a87cc815302844e6403d815200f447640218672152401083c880bf152403f81d0807b202c05a88f7021600f424e853500be05e47fb8fd3096612ec7f4857f117a063c04281b582920e141eb84970b8a06d42ed41bb86c63f7a0dac5a30b42162a085c0b5007a042c25f827d0fe9042e88f810a80bf12fc02f4041808241ca0bcc4a9037502d601e8179016904b60de915905ee0bd405780ab025902d625488ea81670bec0598533016a03f40da41bb896623ea0bcc10b0a76144c1a7834d02f206f43ce82f5061e18fc1bb869d0f7a1e040d2883482f300f4259810b0a76144c01e849d069e0d3425d88bd077620e40d287810f7a02447ee889d05c241b2085c03d097e1f9a034c0b900cb08a40f5405f89661faa01ec05f1016062403288eb00d200f43f3831f021605e4289834d069e14ec0d287810f7a0bec0de86bd0bbe23620bcc2fb0a2606ec0bc81b883770bec19181bb105608ec41c410b828a0ddc8b2826105fe0bd4131403d81d6144c29d834f069a3fa401e81a50f0208643de844d2242042c0fc87eb02120be20fcc48d0fb9042e7f481f910ea1e743ee406991d6075c01ec51306920d347f4803d1d660284057810a807b3fa42898349069a01a4050803d021702ac0d6830480d33fdc41a852f09de0ce41e480670186054415988e880cb017c47580650312202c47b81ed0a760d241a7834d1fbe028403481a503ae3fa43f285110f021d7c3f9841b07ed01a67ef80a10a760d241a68fe910621444424841b00d101960c4880b00be23ac03282a3021603ac29d81a5042223a2151cfa511ed019629d8349043621347d2911f1fea03ac41c818f106208446af8065082e13340f0421b828a0ddc8b282ff05ea086c13082639f2e02bc27880e905cd086e08380fd05cd08661a7834d0a323f941a4834f0a32111a0f6c54907920ce47ef8fa5004300840e641bb8a5e144c0dd817981420de20a3c437029e040c7cc40658a220d241a6806518f20fda032c349069e1d8c3b9821a80bf202c02f827d00c904f609e814706c504b63d382e701f60722032c05f03da04b40bc8fa522e603f410c826300ca3e940758349069e0d2c223876f0ef21afc41a8fa501fa45cc17786711155098e7d280fd01d645cc0548349069e0d2c47f8841088e0bbc3b788b10ef214fc3388476843302a41d388ff0a2e237a0bcc0a902f2143426f84e5202a3ee410c891082f302a41a4834f069605e4075810701fa098c4268911120a0bbc22388b30ede1de433886be84c705e407e810701d60d241a783ab088e1dbc3bc83a9021202a4131823b1149098e08480fd020e03ac1a58263024a0a8c14dc2e705350eae05488ff00cb20e417788ad0ce201920bcc0a9069e0d2c0bc88ff120a20e446c853907520984092887508f23fb4890417981520eac48888df10820ebc05780ab02f10ebe0548349069e3a84452864b10f2111482183ca875723dc29c834f06960ea475083ab0ef611e40928261047620aa1d5c349069e) (q (ReplayFast.packedGroup 6 0x1ef4377815481a7034c4c740df81d6178a069c99d00820e3c27b860d030a18944d082a70426415c06f82350142034c20a842b0ac2164c71d81e107463dc21c7c5450a4e0efc35c8565030a18940bd856722f63e1206fcead0a52415c2cd80df03c2106479c835b126e259c2a1857086cf151429386b909ca159a15dc31b1245084e49a81850a8627c43e68f9b0aea084a153c4f7030a3e32020c99d0082070c711805b03be18343799033131e189415389ab12ba26bc4b6833309090a9e27b899b030a199439f80030fa20aec1c786cb1e0a3d642e48e78808326744c78041054e24d44cd85d113410a9e1df80510d7205ec2d4860b0b1219cc312899f030a41947ca4041a19a03ac02082a7078e26842e787bd0dde24d4882899a854f26844cd82a71269010618f905700a21ae41b380410baa165c2b4842b01a607841c38e008bab433402886e720ae0efc3b485a90d720d9c1cf8595050a08542ed80d11bf625122e8c335220a12143e6895d12363e6c30f42a78a3a0cd488284850f9a255c31d82a6847b10c411e4485890a43b21f3c89107ce1ce22e7c51d22423f744a745cd8c761182175d0ed0f920baa2e4c4190c55026630d80990c590a9e3218fc084830b3c1048117054e071412044378fa21c7c3e7872f086d15ce4c0867113350c8e191857302060d8c0df442588621092203c6650a7e09e43bf911a87eb0c4c85e42eb894635fa152c33d205e0b8a14dc3db0b8e0f4a11ac5f90a3a24ac4a685431f4e3efc3e683151f36253c34c83c70c86255a0c2c61b12c9055649a899b1c4605543cc8980825717ec06690790469030632f82ea812b0fd414d80370b92173462282a5067212ac190853b053600dc20385050f9e3fac04a84e10a1e2884092812b039203046054095853614143e987671fbe02ac29a84ab0a7600dc2a585cf078e061426d818f018a3ef4030806f0aaa10541e980948b9f30242358bdc8b9b17241fa829b00c60a92224c52d0ca63492031c5351fbe018c08a80ab0b2a1da404d8185089117262e4829b03ae292c16c85990b970ccc53845c9853600dc0eb8aa68a0b0e2c604440798aa30441c5846b025619c43e78be51fd60f1c4ca8c4e87eb0a6c62483f50536101c00e8ba8880f1f347cd80cd16c10fd614d8c46854b076451141fb806e311208fc12b0ce22652041c22904920c440fa82a520061cb2031c115023e030c04181fb00c60bdc0578363021e10d217dc0c91fbd03ce17d8a0501e628e2152c32b05490f2e20d8c66859b141459942a5859a0a921d7c279148d0bc61fa879283830c4416981f5046a08cc05082f103810a6e29d85cb0a2200dc14d83af08360f2c25585550f1a1bbc00e838b17210f2e01b85cb05360ebc20d853b0a22101c2e443af9836319c1c5867108d604ac3e78feb070631841e38bee8537075c2e5853b0a2200dc2e68115020a0ebc20d83cb095615543c687930dde1b2c00e829b16610f2e01b85cb03ae173408a810507960eba282d12117890f2e20d853b0a22152c1e585550f1a1bbc00e8bb4875f319c5dc84ab16363184218866504f20b643e687cf0c763e6c36483af0a0a1a2c5f785350c7e0b6c1278d248b9b14ec2888ab50836173425585550f1a1bbc00e841b0a2215543c986cb053629622e6c41b0a76298c2fe857114ed172e2e584ab03b214e42888a35083615543c686ef003a27d22e5c03703b228c22c7c38b0b1d17268878c168b8708a425e45bb871609e44f745aba2e640e47d2458f84f229b225ec1f5046509ae5b985f916e1070613581c0896b318c8908b6a87eb1b2c31943a788360a6e2fe8632820b0c7c705810506c5080e3918fef047e42ca0d9c53b028f106c1ff4139862e0294053c5fd0836167438c912680cf0cac5cd4037806e019c4b181d903ae27cc53881ed00fe15248b68bb1170a06cc5c783f51755019e01b8067079202e40538997003a1f4438f824512a5029e0ec8067006e029c0f68a22814f0764033916d006e152c511807f0d760b8c863406780ce00dc4c74067806e075c5514037806e019c05389650a92106c29d81d913ea06cc03f81ed17762ecc0a38b86814f029c01b8964814f00dc0eb8a7280cf25b40ec81d713fa29ec2a481ed22da06cc03f8bc7172e2efc1fa8b8c806f00dc033841b003a186c3e886cb074e2552033c99f006f080c2c783c9017214ec19c8549039a053c0d9916d00ce07b4288807f06c60b9c312829b1d663fdc01b8043008a106c00e861b09e21f443e9871f0ece09142aa849d02fe12f425a81391c4238346ff8c150412029a2cec5110ece1d748a045959f4a1a4418f81a7066e13640d58b7e8b1f14ec0eb85110b1e106c00e861b0fa21f4c3658767074e429c2aa458f83ae2ad2101c58f04060f2405c899f003a1f4438f824512a9163e101858f0ab2245a2c7c1d50a96080c49d861b083600743e886cb074e0fc22bac99f1342248c18d8fbe840707640eb857522da144451a8a110836080a2bac5111386106c00e853b080d08e611c80a11d65158e0ea89268ab3075449145518a7611bc357454d8bfa43722a0c41b146914be16681168a3f0ccc5c0450598de44845b844f78bf217f44af44ed8bf217f453444e5819e0f22261caab083a2a6a250c04509410f5e19783d6850f0b642614029850e00a226cc3370ba9) (ReplayFast.packedGroup 6 0x8a418881f51a3e0bcc60c407580ea084c0a08b8b15b6020c0fa8102828301d410982290666104431280110642052419c83bb0cee36cc60f849503d6375c79587d101721c7c7de81cf0486050409d84ef037644bc3178ee7062e087402b8af4829301d410982290822082c72d862f062e05245438a9505e6294a0a4c5431f4e09d40a484371831082e03a82130822082c0084213966a2b442e88b5082932ba41248af480eb2dbc03a8b8b02922b6a03ac4110c4a0044190833704520a7410980750a6244bc58c8bed03ea0b5475f4213802208a4208829d04173fd401f8b190462084c10542319f4e45443e685f10bfa0bd2058c0910161084e54382d514a5082e5438a5303ea193a03ac2290c360ccc72d820b062e030438687110f4218845f18aa9161e150c0fa863103d608c420a80b90142036416a8074841717944e0414983ea0b54081c62508223c7c8468ebe8163134c0cf408397160b2c5ca40118106084c08180b1029214c419c81a906421a44105834506be1aa43018277061a1b8411583c900223ef2105c4110c4a0ce41908347163232542ea8bb70646079618b8f1f0bc20e446a68229066607b4792859f0bee17d432890b50bb642ac79585b50b8e3bcc33286611e2e0794105838083db17c42d2862d048e1b0c3d141498162084c2088625010607b422481dd068a0ce40d483210d220d7c353814909de09dc2ed90ad039d11261a28f8483db104431281ed163232540ee8f2507e308fc2fe8b350647173c5a8423f975a173c60741ed8822189458c8c951e3d02c6081821308221894041833906421a4412785bd22da0b6c116844909b60d1c11f85a503da14c437e80b1084e103a0f6c4110c4a26741548ad10be62b6a081c2130822189404185351fea07b41e38fa51fbe018c1918103031e136c0628fbd00de27dc11f83d381aa0f4a11fc5e113163daa0e0c1c11291084e11f84c507e224e44b589851292084c7d343f183820fc42e88656898b020c6998fdf01a2267429a8083064608fc312841116320b2464a806d1de6182460c43f1952a074c50b42c9859205f40b58df4859338640b48e92847f020c190824f05b61124116823f12b62cd41f88ad10c363f7c2ca9055055108fe1908083045a0b6c11f8fe90c4a10444ce82a9038102c67f482db049e0cdc0588ce71a42046c0388013006508fe1908083045a0b6c1278337068e1694224899d047e3f7c2ca905508222c64154c2d91e3d08fe31a81c10bfa0b6478e422d85b6093c63985db2156171402a408381063fa4116895b168a2cd41f8833908220ccc30b8b5104920b246e58b790a9207340928667055108b62628607010614c4190912f082218947f482e3047e19541e480b9019208b45c58ae90bcf173c5e6422d845a0b242f3422d8622353475f8e5103ea08b456d871d15e913160418fe90c6e396c30384c5082218e455944c5862224e44b589850a861312303c0831fd214c4190912f0cea45b411fc4110c4a195430384111b660c8416b866d05ae2b6c59289d504520ccc24a84af03461f342ee863f047e17c42cf465592f6252432a81f5068a3ba233acfe90cea18de31b897a8ceb3fa43128411133a070416b866d83ea198e77483451d7d195e4fd81d314f119564a4896b03ea0b5430d864f9d76037475f463983a60cd44f88a1711a21f3a31bca8703a6281a31acaa903a628a20e0ca5303a62752041cb6f0382267431b863901062e2c4fd8b95175a2b6c07780a50c69020e31b808317c628a46078b0f0346316a041c637010519360fa8e7a810717f419c85f30a92073460c812517da020c58c463983820ce40d483210d223e947ef803f01c60c3404d82e30af216042ed821501a237ec58c4637a2da018c5db85f39b660ccc24a87cd1fde18dc58785f318a518de3108a32838307045328a8714f22aa418882290bfa186c52981f50c5608ca0e0c1c116dd18d62fe87148c5f27ec4ea8a0718b6285a0e0c99d03a617942088fa51fbe03ac05089f10f9a1f4436587231fde18bc5c58adb06220b5c0e0462f8c5e2f8c2fe862c8c5f1c8c7f7831105ae070489385fd161d18ae7f787a30c59189e11481eb017215c48d186aa8c4703d432390ef08c1188618b8ba68c2f45b45bc85f315a118265db82091631181e5c58bf915d2181619985f385b21662060c6ef0e36012c06086b08bcf0b5c5e645e593f628a42f1c61b2009104630d8bb685cb0b943954327808e451420842738122109c06c426f85ba0862113c46121ee09ba03ac075044d07060e081f504e5060e302818284e719b4139403f864e14d4896803e8bbf02443cb4295852a45922eec66521aa09e2161c21705850d9e1b38196853b3ecc8b3853705390bd63918fa52192162c07582f517c504f609e81968b93294c2e48ae88bab27ec50b85d18c36173e21b87988b930cec10c45a58d4633622bac669059e04cc6538731022d09be189826e8ac33a8c378846089ef45ac80e44e5885e127423d43bd81aa00121d1c085003d0e3e12789a486cf03fc086801e83d314d47dc911f2246184c1de41e783ce07a402542bb8a7e199488d8fed16a50a9e32283150b5908d629f86652226446a109c61b086d055623086f1217d0106020899e81a7149c35c8566808301044ce80d3131e0d9c14f81c308da268415d85a512ca))) (q (q (ReplayFast.packedGroup 6 0x18fc36484911422432c4e7428d8826075419387d10e3e28d411484130662186c1218207067e0adc4e782091421045e0ea811684a308244e3413f89762d6208bc491022d042612881091d4202ac0578363027e02140cb410d809a075401b8fe903ae248a05bca1313ba306c1f88a0c809b10dc010851b009a2a8a044c4c702220fda033c33300ce13aa026c41305c20c742a5804d0d762cb47b382ff0652152c35d86250a2626ec7968089015a2a641678a56815b144c2ca8df6811318fc14687550b4e3e12026c5130a76104c1a8847d0a6201340f08ab50a76112425d80b6809b0b8412883b9084e1334048810d033a02240a58843015a0f84139840f081602e402680650729125e36380cc872b125c1ca8a448b2b3f2c27543a381160e8a28dc0210a35163649e81d91389146e28d80371fd226ea2a0c93b03b2270a299c9bb0a37076449a434f84520d3c06645138c362ad2283c0cd14ad13961149142898b144c28a89c4892f12cc530447d8a2a143c4de446f8116007a234c5150a1e28ea224c41d153910de14c8b8687e312c42164381893e12c45d04299853200841f88380886b105c00d442d8a26033420e902087e329cc0ea83f113e9104607583b887ef30cc7da43f18d2e00ba1dcc4cd03250e0614c8021070229f40ea89ff005f042475980af005e09c21c0ca73219207544fa4367849e052c041429d883609be23791048043008414e8b8704de0eec17082a1069b12a433282f597222b5c88782cf1c050a86312867715b20f445c98349059e3caa14ec02105332e1c159896502b207644fa40e9968e2f948908c00804303a40108bef167e186c00e82290fa20a7438f8bcb03e22b9a010c0e905323fa418f8021012a25d4185825f12fa057c4a7429992ee076450142818af208aa0dec453211a174a08bca35145e278c51b8a11139e190c0de80cc81f319a416781170e661a32074c2f506ce049419c826f04220b8418e8347077603a42a5853b06661aec14086650d661f3c7f5838301f2305419986b30fa21c7c1bf40f98222194c2968d1b0522309c02680f909ca11a2140c677066614ec31283d10d6a1f4438f834b05423cac7858c1703460a641048acf05022c9a150c1a3066614ec35a87d10e3e0d341d58317045209d412182a1182d0d9e1708fbd01860314065836686ff318458a81f116d50d2e1a589e685f33bbc3bd42f585ea0be449182f9066628d44e782d90c36007421b8599142245b4518434b86963fe217ccfe9012a0be403f825f1fd20f1c2528e09061611bc1fb435f85a24432010c021006d0cee33b8c58864f007451a40218a663f4c01081be80d301a41e443238a0e332a17ac2f503b20be6192854b133e189430d801d128a1f4436584370c5a26042f8916d045a346c26d906b1ed50bd60ec89a1133e26244aa42f38a76186c2fe8e6c856702544b242898a82288a137c33b04dd09de3338665182d097e29c899a848328c424f8a2e847f16ec51840e99f723a8405780ab01d108e631f85dc8467145424b42318ce20e2c3bf8382843b0c44075825f04710866322868b0f5a1ebc3bc8f9b0f6d084e10280810559082e18f8f7a83cb1a8411941bb802206ec7f481e517fe2ff45a28a0713122e2a0f6d07b064d07960dd8c6b1fd200445198b6f18da2edc58c831304523eec0fa85fb1e21073e34d823283772c645b780110c1a1c240dd81cf17fe2f8c5c58bfd111244820e7c0110e1218340fa86bb1dc906ee0ff8fd11b4606ea0e5cee5068a3af20ddd08d1ef90586006800902c1066e76d8f1d044638d2005c00b00120dfa046c00b2339021e0468087003d054e5eb867b01b1052605e877f0d6d05060db80eb0247066c0cb809109ad047e3e8871f0f9e1cbc2164103a22a0ee2074c0fb09e213bc0e681cb05fe0314173815301d10406251843121da10943e683dd0c760acc80d40bd8a7e047a05dc7d10e3e1f3c397832d0481020e619819680cf3ea4033408184aa040421a4007817a02ec00340758a361584230843101421dbc17c878080230044635405783e23ea47d3401186420204109801115b62e541678667065e104435887cf0fa21b2436586890c5a18fc2f8859f07e100462088081002201d4170833321920c8402b85d503460c5c04186250206048c0f282cf1831040e11482e1064217c40f6915119322aca041c23f07e218ac310405784520204008807505c20ccc8648af513aa199c3cc81a3062e1f343e787d11fde1b0c364871f0c42091c1228243161e015c2988d250c7e1a22040c41101062b6c03a801105c20cdc10c8a79166a0c847b3824f0b4a08b434880810b1a454408184150bfa16cc5d6859f02921032041cb6f002201d417084110c4a08a419b813706423d9c041824f0b4a0864116869101023df46db81030bfa13642d981410dfa167c7f181498512339a0a0c61b155231342a18fa703d61f3c0e28feb22663a6c0a58c528207093c19b82e11dba345c372847d09b10206127833705c207cc08186e520c63b342f6808109b1040e78f8f7d044608bc71b80d11cb1020e199825b15a2172458f82290c36150c7d381eb0f9e1f440e28feb0e3e44cc1218b25040e0ada03ac01100ea0b7c109832100ea0d146e8808317162b6c0fa862508223ba2041c32100ea0d146e8801105be18942088b190bce) (ReplayFast.packedGroup 6 0xb2c2ee4227864e1f347cd8227147627940668a3c844f0c9c3e8871f0f9a3e6c010822722ce02e47ed89ed048a290a113c23f0f9a3e6c7ed8a36826f0eec2a5813703d714c41dd83391f66459c16f814309f6033c06580c905d20674205825509ae0dac1774137826e00845088de3139d074624f804e8307127c2db414184920b2c11341378a7228c207cc1f5139d02ee4ec81f51391022619389f4802f096c00b8088809b04cc07c401784b6008400b850d1f72013409b80bb098904de17081d0809b096c02680210532005c2868fb90a9e143c28a84e109be11f44f2822904f211a433287cf0c363fac8a981ea826b14e4178412384b60222038cac708362ab200bc25b01120c741708071002e0d9464c411f9f963dba08bca490312293a00bc01705c2096c02680710d2e0c742a5811714aa11b435d8f670cca19dc54b82cf1e5d045e00b8071022e096c0268539053203346bd87bc822f096c026853905320c742a58a670d2e1aec7b384950c36199452d811f1489040618c8f9e80e30b842a580712192040435d90c6820301c420990c9002e096c5348aad05ba0a6454c8ac706560bca038c25b0042005c170825b009a040414c8383063a01c4033410188da12742538ab91f6a02440f0407184b60a64114804d05c2005c038810113862aec0d18317066609e421f83ac820301c412d8299002e045c12d804d0a720a64170831d002e040412781371ece2a942d28665092a167c3e7863f19f5040612d8299045204041c741178272045a080c25b009a14e414c8333092a186c06d87d103c21c7c2df82431522082452740678a961aec5638f670c362a640338a5680e3005c55a810104b6013429c829904520ccc24a861b0f9e1f447f5871f2266090c092820700e1040612d804d086210ec29c846d05320b8400b854b0202270c54b83170cca163c199801b0f9a1f3c3768feb22361afc092813502460504075842305d5040612d8299002e04044db861b00ce26c2080c25b0532013429c82e1063a005c0d1831702720e3c0c186650666186c06d82750aa20784123841501221d54313863f0be204021c7ca8d0c36019c525438384b6008400b8a5e805f26bc4af82f11331005e00b838304b600bc044438384b6022400b80bb84b6152c026846d05320b8418e81d503861aec7b38b2d05fe0e0c05d811104e2058404140bb83aa284c05d89d087070e0c19882311a8a0e3a1c1c9dd046304cc1184291866a109488282eb0fa60f941f4859c802f096c04481c305c2005c0e8c6531a3604dc1488826802f43240ea8a2f04b60a641d8846d05c243241d483250a7a0f840c182790f9e1f447f5871f03a244cc65381251836093c0388017091e1d520e8c2290662075429e861b03d607141218383040e197c338805503a10f860ea84a904b60a64198846d0a7a06942a583e11456109488287cd0f9e1f4c31d8feb0ece44cc2aa812509c603ac09143e1845214f413c861b0f9e07ac7f581c522650ec612d804c85e317f420d82f10aa90ea612d8089064a075429e81c304b6152c86482e1053201344f5827908da12a4332861b0f9e15447f5841d083607844f08091030616fc4f2911b194e04940e289dd0246005c038870f045a271c63d8d3a8523028c14843238a120c8a091c2e102450e3e50c80cd183505be042816f18650b7616e838e872b12cc4f2413f896604fa1c4c4b315e10d462598a4e844738e479182231dbd0a461a881111a36194c0cb829102c2309a16dc45505b50d9e14d83db0bb6168c2d08500830715dc2bc8182869f29542838a4486771454288892085b716cc22b8290855f42141d8838884770e6c7a84239a2c610744cf41d1a266284a044c04d086e00840e880890ab208e2044c46d078e38242a584db01121aec0db833a8113074411c855908da0f1c704854b09b608e419881d11fd202240ad8677047625fc4a882f3130d08ee0998e98847324d40e8c095063a12ac2a581d1066e093c16d83470d7614c47f489191a4a0b6411c41d183ae02540ec8fe9138626dc19990ed0cca186c08f891881131a4416d824f034e14d426c8fdf1f4a349404d808903a106de18e847082132aec0668a608113160485c404d809a008455881d703aa266c044802f1461022655881d703aa266c8648a30809b10dc010804d07c600dc1708109036e075451a81b7055e0f8c01b82e102120c742a586bb04760d1c17f8088855f06dc0ea83e3006e0b840848351047628d205dd10f0cce02ea11dc1d50a7a106c11d82af13c908ee19882f2836f06dc1f1803705c2042418e854b0d760d1c17f80890a220d3c5338a6914c2106c276823a869f14441148367014a0d3c5638cdd15750d3e0528139069e40621b3c9c3138a0ca620d8496836f0f8c01b83510a7606dc5338a6108360aba0dbc3e3006e0d441708109022e0ccc29d8511063a0bcc0528317157612cc1948a9702960d9c00b80eb0cbe0ea40db432987c600dc288910f00361f3420b86ed03c20ade20881b6851b1c5c31041179366270c086c33305e5013621b804d021a075429e8117051a28ac7d387cd0fa63e6c3b382b7145a03344f042b786a228941449134851b0b840844117863a0b842a5828d0d762cb417f80891ece104c08b428d882607544f1853106a2104c0ea831d051a0c9c7b386a90f9e)) (q (ReplayFast.packedGroup 6 0x3fa400b802b0112313c6288475161502262a5831f1fd21aec7b38088805714f47f4901517ca2f9c5ef80cd085a1ef43e18bd10ef21dcc048823d194e03ac5e48eb305be04f2000c0f701823fa43069015035e00d40b18017150200ac5558aa5155a2a9c3258431021207442fd85390f8603ac0ed85b70ee63acc37b84c3088a028436b8091025600043088e3c81ef03047d280eb1fd200d407b8141188a3fa411991050cca1f3c36481cf161508ce287821b8886441c3b741419fd2112c5528aa70c8e172c86140f7802e3fa45ee40c1802e030401a807d028207545178a31006a030400b807d01ee05060a08abd157611d452741418282086c5608abf08ea294210dc64701ea074423087770d9e445c52b41419386271423a89b0818303040ea80c10436050451c89d105aa392c88241418c8e03dc51f89d313f204c616a8efb003903de19a86470a1e14f421891050cca430c3e687cf0fa21f4c07b863b1fd61b2438f8767088a44cc23b868b226a0714098826705aa09144e440c184360c8401a801708fa08cc0a082df066e030455d8aa5149e29d429882d503ea186c897864e8183068c18880f50c8e08fc55f8a5114ee445c11483330c360304390423f8c8e03d4230876f0eee1bbc3679117075d050601a8aaf006a191c29d814107fa2a4a0a0c14108622a3429882430b1d08ce4df89bd0c8e26c44da822785aa177210dc035002e01f20f6c61b0c4d02de29e81a5016e0cb40f68a3b085a28720f6c24906223f6c32587bd0f86012c392822903da2722081c64705aa040c88b41ed862207d40f64213802e2d041008b3a84231a1489041b59f4a3f7c2bf8085223e063c26681b48403144420b835b096208443c7855509d2139c10042118ec218ec17e420f890e2a320f6c2c704d907ae3258fdb2086113a084c017019a1a74084864b151104b601a812c839f0b5434641438a2a14444dc412d802e2a0a059c03514bd020600b84b317d101f6541803d83aa280a01ac03d006a01e403e80b3010230345a78b9306660bcc61040b380fa00f401a80b3010230242548b91169a04e460d40b380fa00f401a812d010227bc4ee8a0f06660bcc60d4081a2ce04540a182df01860204237845e80fb00f401a8079025a01f429d80b3034600841fa8b6d04522ed2059c32f13ce289c4fc82f3147d01e68b280c5018601e40594145824a013a059c145098e18f40e7407d807a00d41c587cf0d9202cc28a802104920ce416584a91a9e443400d81250c7e3ef40e680c5018613e4277807908ca134c03e40b3806a04b4010829708da19dc3128211043627d2027c2cb04920f5a01ec035002e0084059804f041e00f401a80170166013c01081eb02ab055413c41eb890e2e42059c52b1f66459c08a814309f6030c109808103da007c03c808b06d9013e01a8021016607ac5dd8227041e14ec0278a40841f15240a284c70866124c84081cf041e3422113c0b3004207ac5dd846d0cee1894108821b183907ae0f580210166089c19983bb07a213ac3e687d10e3e0d2c0d1825a844f005c01a8625004202cc23686770642119c10881ff0436089c28a8c1b0a72186c33284a901b63ddc2698c04844f306c33289dd1396186c0fa8ee6843714e41c587cd0436068c28f82271bc62b4a113c38b0f9a147c338861b1e160824565421b8436378c4eb421b8ce2186c6eb8f0b060e09420f5c625069a0eec1e8867706923e541a282a0839f10cc14a41558a061f3209bc0b9198902260448fdb0f7a1bbc2824089976208fc6094035806a086c0598021026e2ecc0448c5d02aa09e43e68f9b096905566288b0b0cca12a40aa4137806a008410d80b3002e04dc0f58227188a191c5b68c69062208a430082a3039d089e01a813703d6008424f864704f217743e682d51f363f6c58e41eb84362ed4010849f1776199456b815585aa164209bc03501133e948b98fdf01fa02ac17380fb1f7900d601a8089026e0eec6258b75177a0ccc1798c70826f04dc0448035188612a45b58bb30272318209bca2f011300d481880890a7604dc0aa84b3077631141e585550f1e1bb485f8b6c82ab0eec00b8bea826f14ec010813703d6106c0aa8b7083d703d45d48333057d04de24f8226811300d481883bb051228c429d849f0aaa1e343778088806b08cc09b81eb0069013e0d18c2316fa08a41fa4035809e00d429d824f22ce02e463084950fa21c7c1228b6a849f14ec14c4035809e00841dd8339049e3ecc8b382df028613bc01a849d033a0ba4045825505cd00d6199853b006a10c41e886b50f9a3e6c7ed8c68806b03d401a8243092a31ba127c53b03460ccc127849f07a21ad43e68f9b1fb6308c28f8b7c849f14ec0d1824f18ce03d4218803518dd093e24a87cd1f363f6c6348b73060e30720f5c3bb0a76013c010854b0a6207ac127829998c212543e8871f06fe3052127c4b30a76068c199824f07a21ad43e6825b96da147c60b424f8862090c24a838b1835090e07a87cd0fa61bb431d91710ece3a8c22383dd0aaa02841ac84150815089e2aa85cd0f1d013e5d98227004203d41dd804f05be050c121849d06aa0e02121cbb5004210c401a8bba809f14ec027849f210e2e4c1e886d11fb5013e07a8bbb009e2ed2113c3bb0a9607ac5d984b306920bd209bc9f5077604dc113423f8c8e) (ReplayFast.packedGroup 6 0xb7c8978a5503ea0b54053809109a6067475c814b09522afa053c5e11d7501c6000852d064204b401a8017225e01c425d81e100fa029c523810d1495029e0fa82d501120374019866280e30c8413e80a709a601f40a1801b05be01c44d88a470272292a038c1f505aa3ae200dc53b00e2006c20d838f14e1029e2f080891362291c28a8108811307d44ef8ede80fb0244269846706d2109c14d85db07b501c61788a8c800300045b5800116e202247f48071014e0c7c000854b0966191c1fe86bb1ece2d541fd8b4a80e3029c0448fe900fa143c0008fa51fbe03ac050807116ce0cd4323820121862d740da8b7a80e3000404480b3093a01c409f40b380fa0cd40448fdf01423e9407580a71fd2143c00080350c8e430c05981b516d902ce287810903c2080459740a781123fa418f807d0a7a000400b8b47167a106c1fd913516921e347d28fdf0dde03ac0508213220a06d45a14089800201f404480a703aa00041ca8647138e04c44ec40a783aa27aa044c01703aa276a040cfcb003901f600080b2807b14f4254826e8067144c539403183ea0b54761402b83ea3b62000c001093a005c0158fe9006601c4308860d041600c42598c7517ea2ddc04440318056005c018820b058a3fa4000849d006601c43068611096600f41a2807d164617ec8af407d83ea11d40e585fd18a100f65ef832917ed00c60158fe9002e000424e803300e218343088091033a00c42598c7517ea2ddc32284a91e4e31c4165814b183500c601e8001093a00cc048819d024a00ac18f801700e23fa42a586bb0a7600c47b3820b228e013c229838880e33fa40f483451f4a03f47ef8363031e02440ce806f07a500ce000803509760782018c01700622f7c21b841b0ae100ae01581d509220002015c0330056000401a803d09762a7c0488311093a01c42ef8199058a0b7c0758a9106a2092488781f51b7501c6092814b009e2a4201ec4b3000100ce000803303aa0902019c001006a2ae2015c081000300f40008035002e152c0198fe9063e405430686bb1ece082c015853d00e2029c03e81f51db213342f080b680fb01f42438af6814f0c442a586bb017602442668f7510863b642e0822f16262cac0538ade8177152c35d85e1016e2c4c57c8435160d02de0fa8ede80e3152c35d860d006a005c0188f75099a07840388319085a2fd40c48bce80e330040608be68057152c35d80bb005601c418886010802045a03ec0cd028e1ef46bd8ad480e32ab429d8070806700f400080170a961aec03e82df02960cdc7b382f7057a00cc0429007032d01f600b8035000200f4074807d03aa152c35d80170c22036c07a80b7099a3de207ac64501b728f42028a1881772a2c54481b3150100f607a8001006a005c01e8fe9007e3e947ef80eb014206d40f480bb0bc2036c28880f7020630d4590841703ea0b5400d8ebb05be306a081c20103c103de288853d05e1036e7f480db189e2c440818c2881b73fa44ef8f1502123fa456a40bb9fd214f419a80bb17ea2f941008bd8817702ec179843681773fa45ef8bd10a1e036c21b403d81ea00f405d81d50002005c51d864707fa306c16f814b0bbe275c2f081f505aa3aec84a8f20817703d429e80c1000203d401e8321002e075405d8a250a6203dc50982df0296177c4e8912f0bc20fe207bc2cb221e199c70140bb83aa0c8401a80170a1e03dc16f814b0bbe04242f089f30176272429882d5226103de32383fd03aa284201ec0f5002e00f207ac001006a005c0748fe91f4a3f7c54180eb014206d407a812b040203dc550412b957603de29d80c081eb2a9454d8103149503a601a8001002e2a0c074847d05be052c2ef80f51576042453a40f581ee04244e18a5501ea2a82084c53b01b6078207bc9b5148e29bc07ac0f5020503a600b803515062abc2028a8e81132c8432281f51dc10006084853d01d202240008511026a03dc1ff812b054e31c2095d1210f8a1c5c3de8601034a0c44095843117860cd4114804b043a07ac1f7912681ef04d42a580f70112042418f8c7718ea08c408c8c1a826b152c07b8089021214f418f80010a2217f420d81470aaa1e3c7cd86bb1ece15c45e082cd04622e62084c0e9011203dc0008035035e14440b1853b00e244840a387bd157e211455d8a7b0dde10c40ed83330d6613ac10886f50cd619bc30e835d060903a600b8035000203dc0848437066203a41798bf481d314f40d2801707c600c4288833105e630040748bfb06320ffc3e2843107ce1c5c893412ba2421ef4827821080e30f8c0388ac702be29f2084ca850a722a2c0a38a8881ef000401a8017011200fc7d28fdf0a7603ac05080f7021203040958b2701aa07d41e5800482573e94075851104363182084c1a50a2203045fd829117e903de7d280eb0a76144407b80c1157e2aec32384430eee1b3c88b8a5481ef14441788a88811300042888017011214f40ea810901ee0bc451f40f783aa03dc51d864713ae089c4fe410983aa282450280f78a7a144414e4089800200d400b808901ee26fc55f80a50bfa106c2ce87a9074d03de28880350a7203dc1788aba81ef00d407b8f8f0ac2270a07bc5390183144417840898a222a2409a8a848057083c556400181823fa407b80170a961834000802b17c2312c62a8c57061e192c30891568057)))) (q (q (ReplayFast.packedGroup 6 0x3ec07a8cbf09de3f4c070815d00da00443128001020618347828109003503d6064800f86720c7c0dc81bf09de32fc0e680c3001e041c2c240e5853e0c7c08a80e5037206fc2778cbf0186054401e40e5822a0ce405783630156043c0728255045616242c086730585039619c831f034e03d465f81cd01ca003c18684f51fa503d619c831f09de13f40d58fd280fb01f407c80f50c3e03da085c3250d5218fc085849d00b60434020879509aa318455a8c47185e319c60d851706b610c417c8ca6821b016c0b18ab518ce199409481d3036e28d460d815b0cee0a14184410b8a8a157c2b340018002368a084c0010c11004600080108083000402041058002396a081c0010e1104060008c3881fb00040ef40f98002270207bc001155103d60008ac281d3000453240e380022dba06fc00115a1036e0008af4819b000459440c18002275205dc001083d02de0008c6a816b000451940ad8002317a054c001176d0256000899c80fb0004562407180022d6a035c4d5033901a63338e0e80cf13242a2864080c70c8c207404f88ba037c1f940478a4a183a01ec001037500de0008b18805f0004616402b9d360714734402180022aca00ec4d50769006e0008c18802f000463640058c3631ba000c017000a000400d81d9003a00aa00bc001003606bc0ea8532800b000400d81d9035e00bc00281d5002e05544964005803600040ec8005004200ae0ec802b006e261a015c1d9002e0614015803783b2005c0d7802f0346443c02787cd024a018c4b4851f12b100ae29d896112a201a44c14021802e00768b6899a800b07640d7802f062600140ea81a30a9600dc49680ad064214c4199853b0c3600743e687d11fde1b2c13f822904ea147c0bc82471262078419b84270646025402382d5040602a4663401b8036019c01e802100d600ac60d8071147d00ae033803d00d61894010802b13de27e4038c14500c500ae00e87cd0c3600ac50a8677204a279c6eb851e805700743e8871f0792018c05c8125048a00aa035c021002e11ac5084067807a45b451889f5002e008419989cf05a6166201ec03d03ae26ea031c3391dc500de01b85630b19011e05b892b03ea24a201fd00b1ee601ac0e4403b82c200ea00bc021002e006e7f48004802f00f400d8001002e259200dc0050002006c01e8313095200044d08665064214e40028001007e061435789450f9e0b5480f403f92960b544b682790bba1f3431f8fef0b3e25742f885c2807b0004491403783ae1632017c123016e075448f401b9fea268200bc3331a91001600b80050a7a000401b8047003607ec4d689ab0bf2106c2b889688037005c000804700ce0014091803d005e006c4be402f800a000400b804700ce14f425482a7005d00f60338975054e266200bc005000200dc023801712d207ec4d5841b06ed005e0008123000a011c00b8fdf014200f44b189751286254c13c8311016900f600080050a22011c03e803c802f075402381c700e2006c4904005808e000400b80b7017606bc0ed86f51fe60014499892d127624ac494841b045207d401f85b9127900160008047006e005c031806700fa25940028997089a254c0808998800b0004023807d006e005c031896504be001406680e9062a03d2002c001008e00dc00b806300fa097c105843b1c16041405080d5019203444b280db000a3ef41ac81e300de0e442f0823880c701f419c831f034e1a447ef8fa500c60bec06a80e31f7a0c342d5809b0ed215e42c086790b160b8c2ed84591e3102ee000804700fa00dc05d89630182264a05dc001008e01f40388037056602ec060810d12b100fe7ef803f077903d62b580f5135503a6023803704be01f407489a081eb00dc4d48315008e03d424f89a71f7e259a07ac0471322060c4cc40e98b6e0ffc4ab40db819a0c542c9829312b903364af815f135d030603880c08177011c03e8037209602ea060c4a901770ccc01b804704be15543c686ef20ca1aca05bc123004224ba059c0fb041902b60e38540814f0c4c311409592320702044c31d0459020619584e480fb0c2c0204071808e0cea033c4a50081011e0b18094806b1a4c155401b883600f2000c01b006a00040ea8a5e8003006c000827d13c500ae02789dc8037006c0ea802a806302442698046805700c434b854b0d76000401584d304fa005c048810b008e18340338a091456275c2a6840080cf17ec77280f91405011e213836906cd00c6000827d146e00040158031000209f451a801b066a000413e8a2305e627d2018c32100f900ae00d81d5000209f450d89cf0056000400b854b0062011c0fe908d03fe40a408580090aee131c1c686bb08f100c600b800104fa00ac01885e1011100c65048a0b1402107424b402b8036000400b83210a5a44bc0ea827d1406178413e8089139d006e00d803500e22b1c096800104fa270c53d83330c8a02b200dc01b00e204b41888035002e152c29d86bb00560d04018834f0102291a015d0291f1602cc1a081bc803701c409680350a9614ec35d8f670036154c05b847500ce29f200dc035000209f429d84c50622005c00d80a70122134c21380b31fe200aa05bca5704d2291a059ca57148e17ec0f640a78a760784084842d14f901c6096800104fa00d400b83210a5a01c44e18a7b034614ec11483f5152e) (q (ReplayFast.packedGroup 6 0x1a000c011002e000405b408ba13242c433d802e807b0024045811280030084029803d015200042fd80e913c6047c7d34001807a025401085190d3e000489c403d82b200f201cc1010c65008605680a9007a004418e8021023200f401082e1022202c42f0831d078e02dc029810500223a3406086bb0071030606f80cd01b603040a1832b03e62144093403985c209c426080390ba5050e06f80cd079a030205ac03d0022050a010c03d078e008204ac31b0632278a010c0b700a6008405a81d3012904f60ca813d068a15ba05dc3910175009e25b802682fb0e840134179895a009a0bac39d004d05be1cd802682db0e5c013415d801e00820a6c311097903ee1dd80fa8047008c0294075834601d20a5c191032a05ba09ac3570cb9049e18d849b1f75046e04680130235013e09a804e81270a5c33b800f02c6056c093914b052e19dc007816302b6049c33382d103f1018603080928273067c0c080408263009c2ec8387055d04a60a68e44822f045c0bf816d1be9045e74b81691c61031e267909d08b2009c764815c803300cc09483d08027006400980c6821b004435c808e8203106401340c58f66045c1ba409d8b6600ba03bc547102e41ba038c5b32145016e03b802680870f6409c8026805f0f540628027805e01c40f0805b02f2286c2a38e230782048c0928043004e06244c68c41174a14fc25782350cca017413c8c3517de1f3c291831d0e5e3fac582847b0a5e10bc04e8c0480e300bc0f08549024601c488186d5093a078419c85491c5204948b68c0500b6010c0988c35021a3102038c07100b601040f0812322da30140bc8a1b008630d46208ba501e2190c25c832b02e901c60f08ead0086157a02dc05b0776078202dc02f02fa016c6028249059600bc0f08e2307da062202dc1e1005e01c40bc8a1b0672016c71183b7165a06240928bd5046a2f6a038c0710d7200ba038c1e100e2010c620407183c20eec0c48183180a05e450d80710a8e388c092832f21da08d40c287cd1f36465c5ae8b590202052a0c4c043187506160bc8a1b21da08d424287cd1f363eec6148c35020310a403d407182f2286c1dd8183180a02dc0388c830201060e017817d9e8207820bcc00f03c105de16c8d108297052c2fc85fb16ad05d6168866706be301c3d784df193905ae2048040815f0d840b580ae82bf04a40938af282bb3a2474383931d0505560fb86490bfe079205ec0bd0e6220fa09ec2e1007904ee32184a3187904e609c813b027905462bd8f52829f2fbc52a81f514cd024e1ab8092829b05cc0b48e76829730ac2fe8b5e828f3e147b286291f0105162ad848080a7004402941438d7606da0a0c185133d04fe6f28e63043e398209ece2f027204ec1cc8e2682770e9411d41399c563d741ce8f4e826b13c436f412b82563b5a098c043131904b673e81b11c9904ae0bb817f1bd9045e2d78586821f186c5d440c5a2c603141d083931c4d031670f839b1e61011e06b804720dd021e87c83731f5e167a042c4f31fcd01e62928225101213ec87d406d89e63b3a034d10102b2010202ec2d7021d01662a284cb0ac9014e00780a901c602d44c48016808f0214045818d03220344065805c808b17847c14043805e008e03c861b1c460f040438047067200fc02c85471f66030c25f8043029a18942f080c503863d540658e3700a6011402080fd08520ab437b8f611cb21b5c1cd8022808b05f478f82b900d1010e31285e107a23d544cd8043019638da021c17302fa3a2c78f804500860ad47a28edd1e020e5c10f8b0080d319947c14059810e011c31280790c3619dc2f082771f05011e04386250bc201e42be90db1d5a0ce48b6805f0782030c0d68e23029e0eec04386250bc2031409180790352009c0368525008e0ab424e848b091212042eb83df0bc2032c1a28343064601642068d0b1bf6251457e8aef05a2110202cc5e109060dbc6fd805904a62514577828700d101b686d8ead22da0eec04386250bc20f04091800f1c4601e402080cb068a045c245861b00da0aa43338aee810f04ac312811508560f040618123001e388c03c83bb029e166c264856d010e14940208117822e12e430d8e3102fa3f82095c1151c460494091800f00f2045c203812a81f710ac1e080c3018a388c09d80fb074613548b4808f008a0d140c9412b98d22db44c48a30822f2dac6318989145d01e60958117022a0f0403c8345019617844b28b9d15ae0b64131412b822e148c1e08547019e159a08bc07902620104095800f176627d408b84b9025904c65d98047093a04ac007807912ca27d408b812d9ede190c5da87c322da1b241af8b9082572eec091c3c10a8e033c0694117801e27d45d9846d00b6388c0928235177504562a38472821b0b44086407980f2388c1dd805b001e04945da8bbb046a27d203cc115022e2ecc7a084d100f219dc5c88bb50cce12b42f08f6c822f2e7408ac547085619645d9410f8a7e19942578218813b06a42de850b0bde0272086c667065e190c1af878705ca1eb2084c0a51cad041e7ce919681eb0c0427d907c8137162404d825681cb15dc68340e181c22cdc3008bae81c317ec2fc8b2e815f0d84739817480ff13b452e85fb1559003e007829f00fe00f2036ce4302fa3caa007c0e5001e03d47de400f801e02ac0578fe9053e) (ReplayFast.packedGroup 6 0x6746338ab5183612740264027800214942af8015186e151c1e08e2301f60ce403b80c31f66011c05985e1007e2c6c04e803c802b00544cf80270006181458d4027800600041e082c116360d1406583390a4a157c633859b22da017c02d8b65183500567f480010abe005435c8039133e009c55f89c3158e01147568261155d00e64cf800300023fa400a80390c4a0d1435c84af004e270c2898ac7008a199478d813b099e2aba01cc015068a3fa401c85e10c4a3c7c806804592760b6452a40399fd2403401940159fd20004292855f0006439404291190022189400a84cf0bc200dc0db867702b6306c01c8669008a00cc0998e9c807319dc2f0862507a20eac7c140378c4a40342f08513029e3b72013c1d31469005600a81b716e22fbc08e8625004e2c9c4d583d101e61932013cc6117de00dc58d82d5004d00de8678bee804f029c51a40159836003c49d8abf1576144c0a4400f9636319c2ba8c60801705ec8c98387005d000e00080030d720d140058add166e2f1c0078037177e190c6698015004e1f0c5e186c90d0e1a3c32f866705b20b545cb896d08422fba01bc00100061ae40058bc7166e0c642af8ead178600e453d8335090a311c7f480368073002c000855f1d5a2f0c2918003068a2cdc35c8bc7001e178419f85470782388c837803f00f6032c092896d005e017416d8bee806f27f42908ead1786199453d807d076616b42f887cd0c7e1bb402781d309a225b2007c00f1fd2019c5e18015177e045407a85f100f9005618c8cd31f960052007c3190abe311c89087bd0dde003c5df8643002a2f0c2a284c90aba27f41bd80eb01e20ee40204015a20a0aec53d81251c45003e08a8ead14f644145e1400b8002000c35c8bbb00460004005800f148e296423a831914d60f1c0348177155d003e00080030686002c7bf80d51fd203842948335166245440879121090a1f141e886cb0b3600e2005c00b01c202540118003068a2cc4539833522a2043c4fa851d2242121405287c707a2074c08386cd12ca0adc080400b9662008c2fd800b136a3eec3e286cb006618b2005c00b0a4227d2005c0950bf61a7c3de86ef0b6200042928429066a43b41e88c3713ea074c0a040038096002c01b8001001e10a416085251fd202143128011000617c4808840f213603440a38add178629ec4fe828304462fbc0db82e10029000e025800b0d2e000c1c280e50e0619cc7c486250cca0f447c2407d978629ec4fe8e172209000e00780010852021400886250a4a012c01b9011081e034484d814715ba2f0c0cd81710cca1bac001400f801e002c07086970c1a012c03e80030cca2b64599834908ea06dc5c4407d8096002c34b860d01c219dc0a881b720e23e443228b86801f002c070804b166e2f0c623848522420bb419a87c514f61c5c00780071469012e0058697006e00042a284c9044a1784025400b8002002c1df8bba801700dc000800b0bc241240ee8703085615b426a83cf0786133c1608fe9044a039404280970e5213fc19080510ed245ac03a805502b625941648157006500564b6801514f5002e0058bb8802b2e5c0e9809313f9002e01b800100462eec1908051001610ac2b684d5099e034c27f912b009201d44b28019002901d600080850b5206dc32d809b04ae1ca4370904101b10126020839f003206dc00ac15b1d3d002e0008015012e021401180370a4e014406991190b5213fc56b800b01a2032c7a4909d0e52182c2f5809f00921344039c0c700820184038c1651d3d0126000805106420e7c26e81b700aa00f40a5400b8046000400a8ad700a200dc0249099005e1d3422a800b1f5d0126024914506a501262939119064202143c284dd05c22cb417f8071005e467c0bd80111bf62b5a00ac0370002035c21485570ab618340bd8691064201442d4860b0b1217ac2f48049036e1e1410a8ad7002a142c74880551bf604bc13d80af0106010202ac33d205d014e2ad8cd7028a11fc0394049800210a430680510b52182c2f4803701da1a442ab80d701aa451430990bb08b2114402080491b26335c0b34037800243942b4808f08c6035406b84290bc2014c01b860d02f61a4419080510aca16a42a2860b026216242f587b31f460dc400681390f0a0cf418682591ece0ac40b54037a0ae0efc01b40538d2e012e070860d1f0100de4ff8b39176217f4084402d8c362c6c000802d0112306c10490b10abe178433382cf190e0a3c17083450282023c2b684cf18ce02f4630402d8c362dc458d8333000242345f781f505aa00b435c834518de160c760402d96360b542f0855f011e15b426a8c670b320502010ca4d14be00cc5398229066618b43d087a30dde1c6c7f786b103e23fe40a6865f151e081c02a8a82803717c40008543092a1f347cd801b0bf617e45b08fe9012a178407a8b5316d5006e2a180010be20efc011801b16e6015c2fe8c1d189214947f48a370bc2022403380f517e231a403a8c6280372934565861b22a217c42fd83bf1639005e02d8e38802316cc80880250e51001e18b8ba2800302d40008011015202dc0298007016e057403e80f701f203a414687c4800f038c01080110002040c00b8037015208a405b851906321a7c3e287170f1607bc01681a506621ef4025871b03ce055489c86150c32006c040824b049a))) (q (q (ReplayFast.packedGroup 6 0x3dfc00780c901a2004403f8fa70fa21c7c0098dfb0bc20374164806b0081004e1038ff904d62da2008cdfd033642c42f080dd052e231403582c91f6d0036003861b0005002e00380030c3618940048001001626840c58b028017000400480070016035c0688569010a2c0c1e783c50e5218340a3400b9d5205a4722400980021a44293832100a20efc35c86250b5200246c9800b0022005400b810d0026133c3b4801905920cf400640198002005c21586b90ada004400580070046000c00c802d1d3d005e00a80110016002400086250d72149c00380230bc2016c71b8df3006600640e29119019e379200ac0110016000435c80091b260efc02885a90642149c34880d701a2028c88c8569010a427439481dd02f6182c86f85eb0982015400e839e8023002c0b180010d72014429380070046004406b80d1223215a4042815b00c242740db84cf0e520e7a008c00b02c6000435c80091b260efc02885a90c4a0c84348800700460054008842b0ada043400984cf02b61da419b809b0db10056005816300021ae40048d93077e014419080070046000c0168015085615b408684cf02b601d402440158012000c000802d00161ae400b401180a2178471b80110aca3dac2a281751ee63d52008d05f1eaa05bc0b68f611e8a10a4076400b8022001c001861b0015004600480010d720efc02880d701a2028c2b48085213a1ca40ee817b0082437c09e84c08017000435c80091b2618941df80510642149c348800b223215a4008801309aa133c3b486d3008201d404586770ae60a9422d40118bc238dc7b0817d02de3d147aa90a92015002e00086250d7210ac581400980020efc2f880510b52189435c8321000e008c00180090856035406b842920ae05ec30585e90c36002c85b8785002201043ca84d1026200ec3d940118d22004408b801508b231f2008c1630d2204d41ab80c5026200540d0817319dd002e00180070002186c1df80510b520024214860b0bd2033c06a85eb013e16240bd90570856178406b86250d720c84293869100460e7c0db821500160104008815b211612642a2848d003e014c2b24011822e0b248628c7d00a9002e0008429073e0efc215840300a216a430585e90b1205ec06b86b90642149c3488059165a0b8409882ff0606155c28580e7087203fc041400980020efc02885a90c4a1ae419085270d22001c011800301a644642b484ff001207740bd860b217217ac005839f036e01541a3801105fe010426a8025233e19f40418191005d002e00083bf0012077435c85690a4e446402880070046133c22a84d100e6002a00ec071018d002600086b9010a15a429391190c4a014400380030012133c22a845909a2178439480d1005e402c03789450c3604a2004c0090002034c27f86b90ad2149c88c80030c4a0efc0288321000e008c03a86770022251400e85e1004a29342f0861b005500960c6905f02c2021c017401182c6056c30d8011155e29446758a488023057c13b8ea6801300040698537000600241148137000d00265658001077e01442d486b90642149c3488d930022415c4f1800901ae028c88c8569010a427439481dd02f6182c86f85eb098204f402a8041073e031c0778b3e8013000431286b9077e014419080070046000c0048347066e004c2f08025085205ec10a8dfb0dce393c09682210c3638da012c0d902a602346138dfa80270c8400086b900120d1c19b82ff20ae0efc0288007004610ac08680d902a61354267808d0236309c14584f71bf5002600086b91b260efc02885a90642149c348833d001210ac08680d9099e1b84006c055006a196a004c00100a210f419e86b91b260efc2d483210a4e1a442f08013085205ec30585890bd617a402a830d073e42dc00a81310f661284006800904b2085c3ca812b008100562ab84508027178419e8001077e01442d486b90642149c34891190ad20364370826500aa00d405f802e8023000435c8d93077e01442d483210a4e1a4400380230192034406a8769004a15a4008833d00aa00d4186865b099e13442f082e3030e0ac409f8e9f038a297a008c025068e0cdc00885e10e9a022c6fd4011804a133c369808b08a5003e0558001219a069c1058e3f050200a2003c00718de003c00080030d72048c00890e4800f2dc40078c47000608a430091210f8a1c5c0038001063208dc05090571469004600884d1064200442cb84cf0f0a374401b40118a4e042c1cf400f804e0004292855f002a30dc7f480031636003c1998b7118ce2ad451a822902f243b433281a5062e1f343e7804d0d861b2460d86870d1a1e5431f825d18de2fbc7e6831d1cca3182007c013163602e400085250abe005461b816307c6000c00e84d5012209cc1a2806d033a08140188011228e0fac05d876d0df203f40078c1a8027009c00085250abe005461b8fe900062c6c0098039007a1354048837900da14dc0088b711a7600b4032403d8bc239ac35c86251cd200cc1e88a35000a05e47e68e6709a2318201cc345003a17847354013804e0054000855f01920234009834521ca007426880788027009c009808d0192032c0018001163614942af8015186e3fa401c803d006213540c9837907e6048427e84ff0dc2136201ec08d0a4a1784132802f008616cc2688dfb21f21cd48cc403986fa) (ReplayFast.packedGroup 3 0x2d347cd8f8512aa37dc7e28f6f068618fc59f8e6516d500160048b7300122c740008003000e0024005800d001e06947f485250852001451b8625062e150c2e88275118a307412385f100360cdc0e98f8513420d0c1028062801b0024624800d0012001c2fe826a801b0034007c009000e008c55b400d80062314003400b80122c74004800700462adc0048b730016001c0018fa70fa21c7c3e68333001e068c0068345067e00241148057062e3fe43618207048e0af460e400f8012003c7f48a36801f002458e8009000e008c001800f13c627142f18a2c801f000c19980090c1a002c0068001068a0cfc1a180070046)) (q (ReplayFast.packedGroup 2 0xc00084291fd20254004800d13c62914290861b1f4e16c43e681d30be21bb47cd893f1bee3dbc31f8acd09a2013a006c0051fd2025400380030bf60ccc04c4009800a001c004800b8bf6008c00188c5004100260008625000a3fa404a8429000e008c00189e30a42297c30d8fa70b6217443e6801b03a6) (ReplayFast.packedGroup 0 0x14003800b00022d8400380050046000c2fc88c514bd000600280070046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26171 : (runProg 6 (evenMask 217) (s26171,get4 s26171 0) p26171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h52 h60 h63 h64 h72 h80 h84 h88 h96 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4135 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z5117,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1957,(R Z5648 u120 120),Z1957,Z1957⟩,⟨Z2754,(R Z6805 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z166 u8 8),(R Z4362 u86 86),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1347,Z5238,Z1347,Z1347⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨(R u60 Z3056 60),(R Z7242 u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z489,Z4656,Z489,Z489⟩,⟨(R u93 Z1490 93),(R Z5376 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,(R Z7619 u52 52),Z3496,Z3496⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4994 u39 39) u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1789,(R Z5501 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3733,(R (R Z7836 u52 52) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4190 u84 84),Z35,Z35⟩,⟨Z997,(R Z5153 u120 120),Z997,Z997⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5694 u120 120),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6844,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨Z1375,(R Z5273 u120 120),Z1375,Z1375⟩,⟨Z2244,Z6016,Z2244,Z2244⟩,⟨(R Z3183 u61 61),Z7388,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z510,Z4912,Z510,Z510⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5399 u84 84) u120 120),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2339 45),(R Z6398 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3563,(R Z7720 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z618,(R (R Z5034 u39 39) u103 103),Z618,Z618⟩,⟨Z1831,(R Z5545 u87 87),Z1831,Z1831⟩,⟨(R u113 Z2549 113),(R Z6632 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4235,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),Z5181,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2151,(R Z5784 u120 120),Z2151,Z2151⟩,⟨(R u60 Z2947 60),(R Z6877 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4568,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1409,Z5301,Z1409,Z1409⟩,⟨(R u60 Z2262 60),Z6084,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3320,Z7519,Z3320,Z3320⟩⟩,⟨⟨Z543,(R Z4940 u84 84),Z543,Z543⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5436 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u45 Z2395 45),Z6504,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,Z7751,Z3632,Z3632⟩⟩,⟨⟨Z722,Z5068,Z722,Z722⟩,⟨Z1857,(R Z5570 u87 87),Z1857,Z1857⟩,⟨(R u49 Z2591 49),(R Z6668 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4300 u84 84) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,(R Z5215 u86 86),Z1316,Z1316⟩,⟨Z2183,(R (R (R Z5819 u39 39) u103 103) u120 120),Z2183,Z2183⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7089 u52 52),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4606 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1451 96),(R Z5340 u84 84),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2298 45),Z6202,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3382,Z7558,Z3382,Z3382⟩⟩,⟨⟨Z564,(R Z4967 u87 87),Z564,Z564⟩,⟨Z1733,(R (R (R Z5473 u39 39) u86 86) u103 103),Z1733,Z1733⟩,⟨Z2478,Z6544,Z2478,Z2478⟩,⟨Z3672,(R Z7804 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u32 32),(R Z5093 u86 86),(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,⟨(R u109 Z1906 109),Z5619,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6712 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4158 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5123 u120 120),Z941,Z941⟩,⟨Z1971,(R (R Z5672 u39 39) u103 103),Z1971,Z1971⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z6812 u52 52),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z176,(R Z4383 u87 87),Z176,Z176⟩,⟨Z1353,(R Z5243 u120 120),Z1353,Z1353⟩,⟨Z2224,Z5989,Z2224,Z2224⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7266 u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z497,Z4687,Z497,Z497⟩,⟨(R u93 Z1495 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6278,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,(R Z7626 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z595,(R (R Z5013 u39 39) u103 103),Z595,Z595⟩,⟨(R Z1813 u103 103),(R Z5515 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),(R Z6598 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3739,(R (R Z7842 u52 52) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4199 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z5160,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u72 Z2071 72),(R Z5757 u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2843,(R Z6855 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z270 u8 8),Z4479,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1383,Z5280,Z1383,Z1383⟩,⟨(R u60 Z2248 60),Z6024,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3207,(R Z7394 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z519,(R Z4921 u84 84),Z519,Z519⟩,⟨Z1553,(R Z5410 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6416,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3570,Z7725,Z3570,Z3570⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5040,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1842 u52 52),(R (R (R Z5551 u39 39) u87 87) u103 103),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u113 Z2553 113),Z6644,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3831⟩⟩,⟨⟨⟨Z87,(R Z4239 u120 120),Z87,Z87⟩,⟨(R u29 Z1255 29),(R Z5196 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,(R (R Z5794 u39 39) u103 103),Z2159,Z2159⟩,⟨Z2963,Z6915,Z2963,Z2963⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4576 u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1416,(R (R Z5317 u84 84) u86 86),Z1416,Z1416⟩,⟨Z2273,Z6132,Z2273,Z2273⟩,⟨Z3333,Z7539,Z3333,Z3333⟩⟩,⟨⟨Z547,(R Z4947 u84 84),Z547,Z547⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5441 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6514,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3639,Z7761,Z3639,Z3639⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5074 u84 84) u87 87),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1861,Z5589,Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6676,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4332 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R Z5220 u86 86),Z1327,Z1327⟩,⟨Z2187,(R (R Z5826 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u60 Z3009 60),(R Z7159 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z455,(R (R Z4623 u39 39) u103 103),Z455,Z455⟩,⟨(R u29 Z1471 29),(R Z5347 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),(R Z6212 u52 52),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3422,(R Z7563 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z570 16),(R Z4973 u87 87),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1749,(R Z5479 u86 86),Z1749,Z1749⟩,⟨(R Z2486 u80 80),Z6552,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3689,(R Z7811 u64 64),Z3689,Z3689⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5097 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1930,(R (R Z5625 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6753,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4092 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z962,(R (R Z5130 u39 39) u103 103),Z962,Z962⟩,⟨Z1975,(R Z5676 u120 120),Z1975,Z1975⟩,⟨(R (R Z2786 u86 86) u120 120),Z6831,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4402 u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1357,Z5251,Z1357,Z1357⟩,⟨Z2236,Z6000,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7312,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z501,Z4703,Z501,Z501⟩,⟨(R u29 Z1505 29),(R (R Z5386 u84 84) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6358,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,Z7690,Z3527,Z3527⟩⟩,⟨⟨Z606,Z5022,Z606,Z606⟩,⟨Z1818,(R (R (R Z5524 u39 39) u87 87) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R Z6608 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3760,(R Z7847 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4219,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R (R Z5166 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z5766 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2865 u24 24) u52 52) u64 64),Z6865,(R (R (R Z2865 u24 24) u52 52) u64 64),(R (R (R Z2865 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4495,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1389,(R (R Z5286 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2253,Z6046,Z2253,Z2253⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7495 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z530,Z4925,Z530,Z530⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),(R Z6428 u52 52),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3578,(R Z7735 u52 52),Z3578,Z3578⟩⟩,⟨⟨(R u16 Z682 16),(R Z5057 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1849,(R Z5557 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6652 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4258 u84 84) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z5202 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,Z5800,Z2165,Z2165⟩,⟨Z2990,Z6988,Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4590 u39 39) u103 103),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u60 Z1423 60),(R (R Z5322 u84 84) u86 86),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2281,(R Z6148 u52 52),Z2281,Z2281⟩,⟨Z3341,Z7543,Z3341,Z3341⟩⟩,⟨⟨Z555,(R Z4954 u86 86),Z555,Z555⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5449 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2450 16),Z6520,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3645,(R Z7776 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z776,(R Z5081 u84 84),Z776,Z776⟩,⟨Z1865,Z5608,Z1865,Z1865⟩,⟨(R u113 Z2615 113),(R Z6686 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4339 u39 39) u86 86) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1331,(R Z5226 u87 87),Z1331,Z1331⟩,⟨Z2198,(R Z5839 u120 120),Z2198,Z2198⟩,⟨(R u63 Z3018 63),(R Z7172 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z472,(R (R (R Z4634 u39 39) u103 103) u120 120),Z472,Z472⟩,⟨(R u29 Z1477 29),(R Z5356 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6220,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨Z574,Z4979,Z574,Z574⟩,⟨Z1759,(R (R (R (R Z5484 u39 39) u86 86) u103 103) u120 120),Z1759,Z1759⟩,⟨(R u49 Z2497 49),(R Z6566 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3708,Z7823,Z3708,Z3708⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5105 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1940,(R (R Z5630 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2734,Z6772,Z2734,Z2734⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4174 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z986 u84 84),Z5136,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2042,(R (R Z5682 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2794,Z6835,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4439 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,Z5256,Z1362,Z1362⟩,⟨Z2240,(R Z6006 u52 52),Z2240,Z2240⟩,⟨(R (R Z3179 u61 61) u64 64),Z7381,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z506,(R Z4905 u84 84),Z506,Z506⟩,⟨(R u29 Z1509 29),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),(R Z6380 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3533,(R Z7706 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R Z613 u80 80),Z5027,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1823,(R Z5530 u87 87),Z1823,Z1823⟩,⟨(R u49 Z2528 49),Z6620,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4227,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,Z5172,Z1120,Z1120⟩,⟨Z2133,Z5774,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R (R Z6873 u52 52) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,(R (R Z4559 u39 39) u103 103),Z300,Z300⟩,⟨Z1396,Z5292,Z1396,Z1396⟩,⟨(R u60 Z2258 60),Z6072,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u96 Z3306 96),Z7515,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z536,Z4932,Z536,Z536⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5429 u86 86) u87 87),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2383 45),Z6440,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3594,Z7743,Z3594,Z3594⟩⟩,⟨⟨(R Z718 u80 80),Z5064,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1853,(R (R (R (R Z5562 u39 39) u87 87) u103 103) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2587 49),(R Z6660 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,(R (R Z5208 u86 86) u87 87),Z1304,Z1304⟩,⟨Z2178,(R Z5807 u120 120),Z2178,Z2178⟩,⟨(R Z2995 u124 124),(R Z7023 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4595,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u60 Z1433 60),(R (R Z5334 u84 84) u87 87),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2290,Z6194,Z2290,Z2290⟩,⟨Z3357,(R Z7551 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z560,(R Z4960 u86 86),Z560,Z560⟩,⟨Z1712,(R Z5466 u86 86),Z1712,Z1712⟩,⟨Z2467,Z6536,Z2467,Z2467⟩,⟨Z3654,Z7787,Z3654,Z3654⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z5088 u86 86) u87 87),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1869,(R Z5613 u120 120),Z1869,Z1869⟩,⟨(R (R Z2675 u120 120) u124 124),Z6696,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4055⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4351 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1341,(R Z5230 u87 87),Z1341,Z1341⟩,⟨Z2211,(R Z5864 u120 120),Z2211,Z2211⟩,⟨(R Z3049 u124 124),Z7207,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z481,(R (R Z4644 u39 39) u103 103),Z481,Z481⟩,⟨(R u93 Z1486 93),(R Z5361 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R Z6232 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3472,(R Z7611 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z579,Z4985,Z579,Z579⟩,⟨Z1763,(R Z5494 u86 86),Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z6576,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3716,(R Z7831 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z906,(R Z5109 u87 87),Z906,Z906⟩,⟨Z1947,Z5638,Z1947,Z1947⟩,⟨Z2748,Z6799,Z2748,Z2748⟩,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4151,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z933 u84 84),(R (R Z5119 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1962,Z5663,Z1962,Z1962⟩,⟨Z2768,Z6807,Z2768,Z2768⟩⟩,⟨⟨(R Z167 u8 8),(R Z4363 u86 86),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1348,(R (R Z5239 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨(R u60 Z3062 60),(R Z7251 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z491,(R Z4659 u120 120),Z491,Z491⟩,⟨(R u93 Z1491 93),(R Z5377 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z6270 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,(R (R Z7622 u52 52) u64 64),Z3498,Z3498⟩⟩,⟨⟨Z585,Z4996,Z585,Z585⟩,⟨(R Z1791 u39 39),(R Z5511 u87 87),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2512 113),Z6588,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3735,(R Z7838 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4194 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,(R (R Z5157 u39 39) u103 103),Z1003,Z1003⟩,⟨(R (R Z2053 u8 8) u39 39),Z5696,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z6847 u64 64),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z256,Z4448,Z256,Z256⟩,⟨Z1380,(R (R Z5277 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u60 Z2245 60),Z6018,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3195,Z7390,Z3195,Z3195⟩⟩,⟨⟨Z511,(R (R Z4913 u39 39) u103 103),Z511,Z511⟩,⟨(R u93 Z1532 93),(R Z5401 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),(R Z6400 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3564,(R (R Z7722 u52 52) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5036,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1833,(R Z5546 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6634,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),(R Z5188 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2156,(R (R Z5789 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u60 Z2958 60),Z6879,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u72 Z328 72),Z4572,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1412,(R Z5303 u120 120),Z1412,Z1412⟩,⟨Z2269,Z6088,Z2269,Z2269⟩,⟨Z3325,(R Z7521 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z544,(R Z4943 u84 84),Z544,Z544⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5437 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6508,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3633,(R Z7753 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z724,(R Z5069 u120 120),Z724,Z724⟩,⟨Z1858,(R (R Z5573 u87 87) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R (R Z6670 u52 52) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4308 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1321,(R Z5216 u86 86),Z1321,Z1321⟩,⟨Z2184,(R (R Z5821 u39 39) u103 103),Z2184,Z2184⟩,⟨(R u60 Z3002 60),(R Z7101 u52 52),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4608 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5342 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),Z6204,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩,⟨⟨Z565,(R Z4970 u87 87),Z565,Z565⟩,⟨Z1734,(R Z5475 u86 86),Z1734,Z1734⟩,⟨(R Z2483 u80 80),(R Z6546 u52 52),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3674,(R Z7806 u52 52),Z3674,Z3674⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5094 u39 39) u86 86) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,Z5620,Z1924,Z1924⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6725 u52 52),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4159 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,Z5125,Z942,Z942⟩,⟨Z1972,Z5673,Z1972,Z1972⟩,⟨(R (R Z2783 u86 86) u120 120),Z6813,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z178 72),(R (R (R Z4390 u39 39) u87 87) u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1354,Z5245,Z1354,Z1354⟩,⟨Z2225,Z5993,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7279 u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z498,Z4688,Z498,Z498⟩,⟨(R u93 Z1497 93),(R Z5383 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z6290 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3506,Z7628,Z3506,Z3506⟩⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨(R Z1814 u103 103),(R Z5516 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6600 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3756,Z7844,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5161 u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u72 Z2074 72),Z5759,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z6857 u52 52),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4483 u39 39) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1384,(R Z5281 u120 120),Z1384,Z1384⟩,⟨Z2249,(R Z6026 u64 64),Z2249,Z2249⟩,⟨Z3208,(R Z7397 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z522,(R Z4922 u86 86),Z522,Z522⟩,⟨(R u29 Z1564 29),(R (R Z5413 u84 84) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6420,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3572,Z7728,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5043 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1846,(R Z5552 u87 87),Z1846,Z1846⟩,⟨(R u113 Z2554 113),Z6645,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4246,Z88,Z88⟩,⟨(R u29 Z1266 29),(R Z5199 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2160,Z5796,Z2160,Z2160⟩,⟨Z2965,Z6951,Z2965,Z2965⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4583,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u60 Z1417 60),(R (R (R (R Z5319 u39 39) u84 84) u86 86) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2275,Z6138,Z2275,Z2275⟩,⟨Z3335,(R Z7540 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z548,(R (R Z4948 u84 84) u120 120),Z548,Z548⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5445 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6516,Z2435,Z2435⟩,⟨Z3641,(R Z7762 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z772 u80 80),(R Z5076 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1862,(R (R Z5590 u39 39) u103 103),Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6678,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4334 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1328,(R Z5222 u87 87),Z1328,Z1328⟩,⟨Z2188,(R (R (R Z5828 u39 39) u103 103) u120 120),Z2188,Z2188⟩,⟨(R u63 Z3011 63),(R (R Z7162 u52 52) u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z459,(R (R Z4627 u39 39) u103 103),Z459,Z459⟩,⟨(R u29 Z1473 29),(R Z5353 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z6214,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3427,Z7580,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z571 16),(R Z4974 u87 87),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1751,(R (R (R Z5481 u39 39) u86 86) u103 103),Z1751,Z1751⟩,⟨(R Z2487 u80 80),Z6556,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3690,(R Z7819 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5098 u86 86) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1935,(R (R Z5626 u39 39) u103 103),Z1935,Z1935⟩,⟨(R u113 Z2714 113),Z6757,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5131,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1976,Z5678,Z1976,Z1976⟩,⟨(R u63 Z2789 63),Z6832,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4415 u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨Z2237,Z6001,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7349,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z502,(R Z4714 u120 120),Z502,Z502⟩,⟨(R u29 Z1506 29),(R Z5388 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6370,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3528,(R Z7691 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z607,Z5023,Z607,Z607⟩,⟨Z1819,(R Z5526 u87 87),Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z6610,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3761,(R Z7848 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4222 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R (R Z5167 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2110 109),Z5769,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z2866 u24 24) u52 52) u64 64),(R Z6868 u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),Z4507,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1391,(R (R Z5287 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u60 Z2254 60),Z6058,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7496,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z531,Z4928,Z531,Z531⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5425 u86 86) u87 87),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2364 109),Z6430,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3579,Z7739,Z3579,Z3579⟩⟩,⟨⟨(R u16 Z684 16),(R Z5058 u86 86),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1850,(R (R (R Z5559 u39 39) u87 87) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z6654 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4260 u84 84) u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z5203 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,Z5802,Z2174,Z2174⟩,⟨Z2991,Z7007,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4591 u39 39) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1427,(R (R (R Z5323 u84 84) u86 86) u120 120),Z1427,Z1427⟩,⟨Z2283,Z6150,Z2283,Z2283⟩,⟨Z3351,Z7544,Z3351,Z3351⟩⟩,⟨⟨Z556,(R Z4957 u86 86),Z556,Z556⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5450 u86 86) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2453 16),Z6524,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3647,(R Z7781 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u16 Z778 16),(R Z5082 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1866,(R (R Z5609 u39 39) u103 103),Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z6688 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3885⟩⟩,⟨⟨⟨Z139,(R (R (R Z4340 u39 39) u86 86) u103 103),Z139,Z139⟩,⟨Z1333,(R (R (R Z5227 u39 39) u87 87) u103 103),Z1333,Z1333⟩,⟨Z2199,Z5841,Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),Z7177,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z475,(R (R (R Z4635 u39 39) u103 103) u120 120),Z475,Z475⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5357 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2315 109),Z6224,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3469,Z7584,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z576 16),Z4981,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1760,(R (R (R Z5486 u39 39) u86 86) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2498 49),(R Z6568 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3710,Z7825,Z3710,Z3710⟩⟩,⟨⟨Z883,(R Z5106 u87 87),Z883,Z883⟩,⟨Z1943,Z5632,Z1943,Z1943⟩,⟨Z2736,(R Z6773 u52 52),Z2736,Z2736⟩,(R Z4107 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4175 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z988 u87 87),(R (R Z5149 u39 39) u103 103),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2044,(R (R (R Z5683 u39 39) u103 103) u120 120),Z2044,Z2044⟩,⟨(R u63 Z2796 63),(R Z6838 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4440 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,Z5268,Z1368,Z1368⟩,⟨Z2241,(R Z6008 u52 52),Z2241,Z2241⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7384 u52 52),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z507,(R Z4906 u86 86),Z507,Z507⟩,⟨(R u29 Z1510 29),(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6382,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3536,Z7714,Z3536,Z3536⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5030 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1825,(R Z5542 u87 87),Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z6624,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R Z5174 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2136,(R Z5775 u120 120),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6874,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z314,(R (R Z4560 u39 39) u103 103),Z314,Z314⟩,⟨Z1406,(R Z5294 u120 120),Z1406,Z1406⟩,⟨(R u60 Z2259 60),(R Z6078 u52 52),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7516 u52 52),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z539,(R Z4933 u120 120),Z539,Z539⟩,⟨(R u93 Z1591 93),(R Z5433 u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6446 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3596,(R Z7747 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5065 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1854,(R (R (R Z5564 u39 39) u87 87) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2588 49),(R Z6662 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R Z5210 u86 86),Z1307,Z1307⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R Z2996 u124 124),Z7029,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨(R u96 Z1440 96),(R (R Z5335 u84 84) u87 87),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2291 u124 124),Z6196,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3359,(R Z7552 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z561,(R Z4961 u86 86),Z561,Z561⟩,⟨Z1723,(R Z5468 u86 86),Z1723,Z1723⟩,⟨Z2472,Z6537,Z2472,Z2472⟩,⟨Z3656,Z7789,Z3656,Z3656⟩⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),(R Z5089 u86 86),(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1870,Z5615,Z1870,Z1870⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6704,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z4056⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4354 u86 86) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1342,(R (R Z5231 u87 87) u120 120),Z1342,Z1342⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨(R (R Z3050 u124 124) u127 127),Z7211,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z485,Z4651,Z485,Z485⟩,⟨(R u93 Z1487 93),(R Z5373 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3488,(R Z7612 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z580,Z4986,Z580,Z580⟩,⟨Z1765,(R (R Z5495 u86 86) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z6578 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3718,(R Z7832 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z907,(R Z5110 u87 87),Z907,Z907⟩,⟨Z1948,(R Z5639 u120 120),Z1948,Z1948⟩,⟨Z2749,(R Z6800 u52 52),Z2749,Z2749⟩,(R Z4126 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4152,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z934 u86 86),Z5121,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1966,(R (R Z5664 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2777,Z6810,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z172 72),(R Z4374 u87 87),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨Z2222,Z5978,Z2222,Z2222⟩,⟨(R u60 Z3068 60),Z7255,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z492,Z4667,Z492,Z492⟩,⟨(R u93 Z1492 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z6272 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,Z7623,Z3500,Z3500⟩⟩,⟨⟨Z593,Z4997,Z593,Z593⟩,⟨Z1800,(R Z5512 u87 87),Z1800,Z1800⟩,⟨(R u113 Z2513 113),Z6592,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3737,(R (R Z7839 u52 52) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4195 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1013 u52 52),Z5158,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z2067,(R (R Z5753 u39 39) u103 103),Z2067,Z2067⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),Z6849,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z267,Z4451,Z267,Z267⟩,⟨Z1381,Z5278,Z1381,Z1381⟩,⟨Z2246,Z6020,Z2246,Z2246⟩,⟨Z3205,(R Z7391 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z512,(R Z4917 u120 120),Z512,Z512⟩,⟨(R u93 Z1533 93),(R Z5403 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3566,Z7723,Z3566,Z3566⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5037,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1836,(R (R Z5547 u87 87) u120 120),Z1836,Z1836⟩,⟨(R u113 Z2551 113),Z6636,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4237 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),(R (R Z5193 u84 84) u86 86),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2157,(R (R Z5790 u39 39) u103 103),Z2157,Z2157⟩,⟨(R u60 Z2959 60),(R Z6880 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4574 u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨Z2270,Z6106,Z2270,Z2270⟩,⟨Z3328,Z7523,Z3328,Z3328⟩⟩,⟨⟨Z545,(R (R (R Z4944 u39 39) u84 84) u103 103),Z545,Z545⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5438 u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u109 Z2409 109),(R Z6510 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3635,(R Z7755 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u16 Z729 16),Z5071,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1859,(R Z5575 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R (R Z6672 u52 52) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4319 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1322,(R Z5217 u86 86),Z1322,Z1322⟩,⟨Z2185,(R (R Z5823 u39 39) u103 103),Z2185,Z2185⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7122 u52 52),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4614,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R Z5343 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2301 45),Z6206,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3413,(R Z7560 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4971 u39 39) u87 87) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1735,(R Z5476 u86 86),Z1735,Z1735⟩,⟨(R Z2484 u80 80),(R Z6548 u52 52),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3675,(R (R Z7807 u52 52) u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5095 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1925,(R Z5621 u120 120),Z1925,Z1925⟩,⟨(R u49 Z2682 49),(R Z6742 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4160 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,Z5128,Z959,Z959⟩,⟨Z1973,Z5674,Z1973,Z1973⟩,⟨(R (R Z2784 u86 86) u120 120),Z6814,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z180 72),(R (R (R Z4392 u39 39) u87 87) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1355,Z5249,Z1355,Z1355⟩,⟨Z2233,Z5994,Z2233,Z2233⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7285,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z499,(R Z4694 u120 120),Z499,Z499⟩,⟨(R u93 Z1499 93),(R Z5384 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R Z6292 u64 64),Z2329,Z2329⟩,⟨Z3508,(R Z7629 u64 64),Z3508,Z3508⟩⟩,⟨⟨Z600,(R Z5017 u120 120),Z600,Z600⟩,⟨Z1815,(R (R Z5517 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2517 113),Z6604,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3758,(R Z7845 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4207,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5163,Z1101,Z1101⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5763 u39 39) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R (R Z2862 u24 24) u52 52) u64 64),(R Z6862 u64 64),(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),Z4487,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1385,Z5283,Z1385,Z1385⟩,⟨(R u60 Z2250 60),(R Z6028 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3209,Z7493,Z3209,Z3209⟩⟩,⟨⟨Z525,(R Z4923 u87 87),Z525,Z525⟩,⟨(R u29 Z1565 29),(R (R Z5421 u86 86) u87 87),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6424,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3574,(R Z7729 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5045,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1847,(R Z5554 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6648,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4247,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,Z5797,Z2161,Z2161⟩,⟨Z2979,(R Z6965 u52 52),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z386 72),Z4584,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1421,(R (R Z5320 u84 84) u86 86),Z1421,Z1421⟩,⟨Z2277,Z6140,Z2277,Z2277⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩,⟨⟨Z550,(R (R Z4952 u86 86) u87 87),Z550,Z550⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5446 u39 39) u86 86) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2444 16),Z6517,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3642,(R Z7768 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R Z773 u80 80),(R Z5079 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1863,Z5593,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4336 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1329,(R Z5223 u87 87),Z1329,Z1329⟩,⟨Z2189,(R (R Z5830 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u63 Z3012 63),Z7165,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z469,(R (R Z4631 u39 39) u103 103),Z469,Z469⟩,⟨(R u29 Z1474 29),(R Z5354 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6216,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3452,Z7581,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4975 u87 87) u120 120),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1756,(R (R (R Z5482 u39 39) u86 86) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3692,(R Z7821 u52 52),Z3692,Z3692⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5100 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1936,(R (R Z5627 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6758 u52 52),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4168,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z5132,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2030,(R (R Z5680 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2791,(R Z6833 u52 52),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z195 1),Z4432,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7351,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z503,(R Z4715 u120 120),Z503,Z503⟩,⟨(R u29 Z1507 29),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6372,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3530,(R Z7699 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z611,Z5024,Z611,Z611⟩,⟨Z1820,(R Z5527 u87 87),Z1820,Z1820⟩,⟨Z2522,Z6612,Z2522,Z2522⟩,⟨Z3762,(R Z7851 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4223 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z5168 u39 39) u103 103) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2116 109),(R Z5770 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,(R Z6869 u52 52),Z2893,Z2893⟩⟩,⟨⟨Z291,Z4555,Z291,Z291⟩,⟨Z1394,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1394,Z1394⟩,⟨Z2255,Z6064,Z2255,Z2255⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7500 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z532,(R (R Z4929 u39 39) u103 103),Z532,Z532⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5426 u86 86) u87 87),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2365 109),Z6432,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3589,(R Z7740 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u16 Z686 16),(R Z5059 u87 87),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1851,(R (R (R Z5560 u39 39) u87 87) u103 103),Z1851,Z1851⟩,⟨Z2575,(R Z6656 u52 52),Z2575,Z2575⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4277 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R Z5803 u120 120),Z2176,Z2176⟩,⟨(R Z2993 u124 124),(R Z7010 u52 52),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4592 u39 39) u103 103),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u60 Z1428 60),(R (R Z5331 u84 84) u87 87),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2286,Z6156,Z2286,Z2286⟩,⟨Z3352,(R Z7545 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z557,(R (R (R Z4958 u39 39) u86 86) u103 103),Z557,Z557⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5452 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6532 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3649,(R Z7783 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u16 Z781 16),(R Z5083 u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1867,Z5610,Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R Z4343 u86 86),Z141,Z141⟩,⟨Z1336,(R Z5228 u87 87),Z1336,Z1336⟩,⟨Z2209,(R Z5848 u120 120),Z2209,Z2209⟩,⟨(R (R Z3047 u124 124) u127 127),Z7181,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z478,(R (R (R Z4636 u39 39) u103 103) u120 120),Z478,Z478⟩,⟨(R u93 Z1484 93),(R Z5358 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6228,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3470,Z7586,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z577 16),Z4982,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1761,(R Z5488 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z6572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3712,(R Z7826 u64 64),Z3712,Z3712⟩⟩,⟨⟨Z894,(R (R (R Z5107 u39 39) u87 87) u103 103),Z894,Z894⟩,⟨Z1945,(R Z5634 u120 120),Z1945,Z1945⟩,⟨Z2738,Z6775,Z2738,Z2738⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4182,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,Z5150,Z991,Z991⟩,⟨Z2047,(R (R Z5685 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u63 Z2802 63),Z6839,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4443,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z5269 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7386 u52 52),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z508,(R Z4907 u87 87),Z508,Z508⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2337 45),Z6384,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3538,(R Z7718 u52 52),Z3538,Z3538⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5031 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1827,(R (R (R Z5543 u39 39) u87 87) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2531 49),(R Z6628 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4231,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,Z5176,Z1160,Z1160⟩,⟨Z2145,(R Z5779 u120 120),Z2145,Z2145⟩,⟨(R u113 Z2928 113),Z6875,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z317,Z4563,Z317,Z317⟩,⟨Z1407,Z5296,Z1407,Z1407⟩,⟨Z2260,(R Z6080 u52 52),Z2260,Z2260⟩,⟨Z3318,Z7517,Z3318,Z3318⟩⟩,⟨⟨Z541,Z4935,Z541,Z541⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z5434 u86 86),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u45 Z2386 45),(R Z6448 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3613,(R Z7748 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z720 u80 80),Z5066,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1855,(R Z5566 u87 87),Z1855,Z1855⟩,⟨(R u49 Z2589 49),(R Z6664 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4291 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1311,(R Z5213 u86 86),Z1311,Z1311⟩,⟨Z2181,(R (R Z5817 u39 39) u103 103),Z2181,Z2181⟩,⟨(R Z2998 u124 124),(R Z7030 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4599,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1442,(R (R (R Z5336 u84 84) u87 87) u120 120),Z1442,Z1442⟩,⟨(R Z2292 u124 124),Z6198,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3375,(R Z7553 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z562,(R (R Z4962 u86 86) u120 120),Z562,Z562⟩,⟨Z1729,(R (R Z5469 u86 86) u120 120),Z1729,Z1729⟩,⟨Z2473,Z6540,Z2473,Z2473⟩,⟨Z3658,(R Z7797 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5090 u86 86),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1871,(R (R Z5617 u39 39) u103 103),Z1871,Z1871⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6706 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(R Z4063 u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4355 u86 86) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1343,(R Z5233 u87 87),Z1343,Z1343⟩,⟨Z2215,Z5962,Z2215,Z2215⟩,⟨(R Z3051 u127 127),(R Z7221 u52 52),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z486,Z4652,Z486,Z486⟩,⟨(R u93 Z1488 93),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6250,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3489,(R Z7617 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u16 Z582 16),(R Z4987 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1787 u39 39),(R Z5497 u86 86),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2509 113),(R Z6580 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3719,(R Z7833 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5111 u87 87) u120 120),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1949,(R Z5643 u120 120),Z1949,Z1949⟩,⟨Z2750,Z6801,Z2750,Z2750⟩,(R Z4130 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4155,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z5122,Z936,Z936⟩,⟨Z1969,(R Z5668 u120 120),Z1969,Z1969⟩,⟨(R Z2781 u120 120),Z6811,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4381 u87 87),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1350,Z5242,Z1350,Z1350⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7259 u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z496,Z4668,Z496,Z496⟩,⟨(R u93 Z1494 93),(R Z5380 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6274,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3501,Z7625,Z3501,Z3501⟩⟩,⟨⟨Z594,(R Z4998 u120 120),Z594,Z594⟩,⟨(R Z1812 u103 103),(R (R (R Z5513 u39 39) u87 87) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),Z6596,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3738,(R (R Z7841 u52 52) u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4198 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1015 u24 24) u52 52),Z5159,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u72 Z2069 72),Z5756,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R Z6850 u52 52),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z269 u8 8),Z4475,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1382,Z5279,Z1382,Z1382⟩,⟨Z2247,Z6022,Z2247,Z2247⟩,⟨Z3206,Z7393,Z3206,Z3206⟩⟩,⟨⟨Z518,Z4919,Z518,Z518⟩,⟨(R u93 Z1536 93),(R (R Z5404 u84 84) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z6412,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3568,Z7724,Z3568,Z3568⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5038 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1839 u52 52),(R Z5549 u87 87),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2552 113),Z6640,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4238 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R (R Z5194 u84 84) u87 87),Z1254,Z1254⟩,⟨Z2158,(R (R (R Z5792 u39 39) u103 103) u120 120),Z2158,Z2158⟩,⟨(R u60 Z2962 60),(R Z6911 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4575 u120 120),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1415,(R Z5308 u120 120),Z1415,Z1415⟩,⟨Z2272,Z6126,Z2272,Z2272⟩,⟨Z3331,Z7531,Z3331,Z3331⟩⟩,⟨⟨Z546,(R Z4946 u84 84),Z546,Z546⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5439 u86 86) u120 120),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u109 Z2412 109),(R Z6512 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3637,(R (R Z7758 u52 52) u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z5073 u84 84) u86 86),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1860,(R (R Z5582 u87 87) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6674,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4323 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,(R (R Z5218 u86 86) u120 120),Z1323,Z1323⟩,⟨Z2186,(R (R (R Z5824 u39 39) u103 103) u120 120),Z2186,Z2186⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7152 u52 52),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4615,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),(R Z6210 u52 52),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3417,Z7562,Z3417,Z3417⟩⟩,⟨⟨Z567,(R Z4972 u87 87),Z567,Z567⟩,⟨Z1736,(R (R Z5477 u86 86) u120 120),Z1736,Z1736⟩,⟨(R Z2485 u80 80),Z6550,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3677,Z7810,Z3677,Z3677⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5096 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1928,Z5623,Z1928,Z1928⟩,⟨(R u113 Z2708 113),Z6748,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4163,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z5129,Z960,Z960⟩,⟨Z1974,Z5675,Z1974,Z1974⟩,⟨(R Z2785 u86 86),(R Z6817 u64 64),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z182,(R Z4395 u87 87),Z182,Z182⟩,⟨Z1356,(R (R Z5250 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2235,Z5996,Z2235,Z2235⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7286 u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z500,Z4702,Z500,Z500⟩,⟨Z1500,(R Z5385 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6350,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3512,(R Z7632 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z601,(R (R Z5021 u39 39) u103 103),Z601,Z601⟩,⟨(R Z1817 u103 103),(R Z5523 u87 87),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),(R Z6606 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3759,Z7846,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5165 u39 39) u103 103),Z1114,Z1114⟩,⟨Z2083,(R (R (R Z5764 u39 39) u103 103) u120 120),Z2083,Z2083⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6863 u52 52),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),Z4492,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1388,(R (R Z5285 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u60 Z2252 60),Z6036,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7494,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z528,Z4924,Z528,Z528⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5422 u86 86) u87 87),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2362 109),(R Z6426 u52 52),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3575,(R Z7732 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z671,(R Z5052 u120 120),Z671,Z671⟩,⟨Z1848,(R (R Z5555 u87 87) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R Z6650 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4256 u84 84) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z5201 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2162,(R Z5798 u120 120),Z2162,Z2162⟩,⟨Z2989,(R Z6986 u52 52),Z2989,Z2989⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4589 u39 39) u103 103),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u60 Z1422 60),(R (R Z5321 u84 84) u86 86),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2279,(R Z6146 u52 52),Z2279,Z2279⟩,⟨Z3339,Z7542,Z3339,Z3339⟩⟩,⟨⟨Z551,(R Z4953 u86 86),Z551,Z551⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5448 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2448 16),Z6518,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3644,(R Z7770 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5080 u39 39) u84 84) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1864,(R Z5594 u120 120),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6682,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4338 u39 39) u86 86) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,(R Z5225 u87 87),Z1330,Z1330⟩,⟨Z2197,(R (R (R Z5833 u39 39) u103 103) u120 120),Z2197,Z2197⟩,⟨(R u63 Z3016 63),(R Z7166 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z471,(R (R Z4632 u39 39) u103 103),Z471,Z471⟩,⟨(R u29 Z1475 29),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z6218,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,(R Z7582 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z573,(R Z4977 u87 87),Z573,Z573⟩,⟨Z1757,(R (R (R Z5483 u39 39) u86 86) u103 103),Z1757,Z1757⟩,⟨(R u49 Z2493 49),Z6564,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3707,(R (R Z7822 u52 52) u64 64),Z3707,Z3707⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5103 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1937,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2726 113),Z6768,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z5133,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2041,(R (R Z5681 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u63 Z2792 63),Z6834,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4435,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,(R Z5254 u120 120),Z1360,Z1360⟩,⟨Z2239,Z6004,Z2239,Z2239⟩,⟨Z3158,Z7379,Z3158,Z3158⟩⟩,⟨⟨Z504,Z4904,Z504,Z504⟩,⟨(R u29 Z1508 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R Z6378 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3531,Z7701,Z3531,Z3531⟩⟩,⟨⟨(R Z612 u80 80),(R Z5025 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1822,(R (R Z5528 u87 87) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2527 49),Z6616,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4224 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),(R (R Z5170 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2122 109),Z5772,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z6870 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4556,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1395,(R (R Z5290 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u60 Z2256 60),Z6070,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7514,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z533,Z4930,Z533,Z533⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R (R Z5427 u86 86) u87 87) u120 120),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,⟨Z3591,(R Z7742 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z696,Z5061,Z696,Z696⟩,⟨Z1852,(R (R (R Z5561 u39 39) u87 87) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2586 49),(R Z6658 u52 52),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4280 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R Z5206 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z5805,Z2177,Z2177⟩,⟨(R Z2994 u124 124),(R Z7022 u52 52),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4593,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u60 Z1429 60),(R (R (R (R Z5332 u39 39) u84 84) u87 87) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2289 u124 124),Z6170,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3353,(R Z7546 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z559,(R Z4959 u86 86),Z559,Z559⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5464 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2466,Z6533,Z2466,Z2466⟩,⟨Z3651,(R (R Z7786 u52 52) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5084 u84 84) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1868,Z5612,Z1868,Z1868⟩,⟨Z2626,Z6693,Z2626,Z2626⟩,Z4052⟩⟩,⟨⟨⟨Z161,(R Z4350 u86 86),Z161,Z161⟩,⟨Z1337,(R Z5229 u87 87),Z1337,Z1337⟩,⟨Z2210,(R Z5858 u120 120),Z2210,Z2210⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7187 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z479,(R (R Z4643 u39 39) u103 103),Z479,Z479⟩,⟨(R u93 Z1485 93),(R (R Z5359 u84 84) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R Z6230 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3471,(R Z7587 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4983 u39 39) u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1762,(R (R Z5490 u86 86) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z6573,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3715,Z7828,Z3715,Z3715⟩⟩,⟨⟨Z896,(R Z5108 u87 87),Z896,Z896⟩,⟨Z1946,Z5636,Z1946,Z1946⟩,⟨Z2747,Z6798,Z2747,Z2747⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4183,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,Z5152,Z992,Z992⟩,⟨(R Z2051 u39 39),Z5693,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6842 u52 52),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z244,Z4444,Z244,Z244⟩,⟨Z1370,Z5270,Z1370,Z1370⟩,⟨Z2243,Z6014,Z2243,Z2243⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7387 u52 52) u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z509,Z4908,Z509,Z509⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5398 u84 84),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u45 Z2338 45),Z6385,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3540,(R Z7719 u52 52),Z3540,Z3540⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5032 u39 39) u103 103) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1829,(R Z5544 u87 87),Z1829,Z1829⟩,⟨(R u49 Z2532 49),(R Z6630 u52 52),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z5179 u120 120),Z1167,Z1167⟩,⟨Z2150,Z5781,Z2150,Z2150⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4567,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1408,(R Z5299 u120 120),Z1408,Z1408⟩,⟨(R u60 Z2261 60),Z6082,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩,⟨⟨Z542,(R (R Z4937 u84 84) u86 86),Z542,Z542⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R (R Z5435 u39 39) u86 86) u103 103),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6500,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3620,Z7749,Z3620,Z3620⟩⟩,⟨⟨(R Z721 u80 80),Z5067,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1856,(R (R Z5568 u87 87) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2590 49),(R Z6666 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4294 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,(R (R (R Z5214 u39 39) u86 86) u103 103),Z1315,Z1315⟩,⟨Z2182,(R (R Z5818 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z420 1),Z4603,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1445 96),(R (R Z5338 u84 84) u87 87),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2297 45),Z6200,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3376,(R (R Z7556 u52 52) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z563,(R Z4964 u86 86),Z563,Z563⟩,⟨Z1730,(R Z5471 u86 86),Z1730,Z1730⟩,⟨Z2475,Z6541,Z2475,Z2475⟩,⟨Z3671,(R Z7803 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u32 32),(R Z5092 u86 86),(R (R u16 (R Z802 u8 8) 16) u32 32),(R (R u16 (R Z802 u8 8) 16) u32 32)⟩,⟨(R u109 Z1905 109),Z5618,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6708 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z4075⟩⟩,⟨⟨⟨Z165,(R (R Z4356 u86 86) u120 120),Z165,Z165⟩,⟨Z1345,Z5235,Z1345,Z1345⟩,⟨Z2217,Z5964,Z2217,Z2217⟩,⟨(R u60 Z3055 60),Z7241,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z488,Z4655,Z488,Z488⟩,⟨(R u93 Z1489 93),(R Z5375 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6256,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,(R Z7618 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u16 Z583 16),Z4993,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1788 u39 39),(R (R Z5499 u86 86) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2510 113),Z6582,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3722,(R Z7835 u52 52),Z3722,Z3722⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5113 u87 87),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨Z2752,Z6802,Z2752,Z2752⟩,(R Z4134 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26171 ok26171)
