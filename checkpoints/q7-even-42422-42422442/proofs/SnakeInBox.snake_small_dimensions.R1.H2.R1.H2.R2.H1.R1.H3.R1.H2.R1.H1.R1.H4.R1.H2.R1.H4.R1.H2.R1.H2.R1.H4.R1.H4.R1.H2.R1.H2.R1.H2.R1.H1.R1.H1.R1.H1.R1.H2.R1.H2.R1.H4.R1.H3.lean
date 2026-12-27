import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s36097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 8560172045895129923620) (lf 57349)) (node (lf 972878684850667656) (lf 702640710331105296) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227824150015983770) (lf 1144008871808434220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1130522264866586662) (lf 843877) (lf 843877))) (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 7895909108658213191704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430036103) (lf 1144037459110920246) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1108016360619688046) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 774702701744513048) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745452171) (lf 86871887822876) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632900) (lf 10403020812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657969263) (lf 118756785979406) (lf 8657969263) (lf 8657969263))) (node (node (lf 99516071190661) (lf 107214463926324) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 9371900839435329765406) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 16845553686) (lf 761931) (lf 761931)) (node (lf 70927023792239) (lf 129753378816036) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1597575) (lf 3277113) (lf 9002893904764476096550) (lf 1597575)) (node (lf 121506572181645) (lf 7895963147455695224848) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 1008901980485500974) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891))) (node (node (lf 11342520455) (lf 3195245) (lf 11342520455) (lf 11342520455)) (node (lf 1035920284480454790) (lf 92369177608216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127557845942408) (lf 131955623329876) (lf 127557845942408) (lf 127557845942408)) (node (lf 1080992019110461608) (lf 107761266884616) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 11745222791) (lf 11745222791)) (node (lf 130303739076749) (lf 1144000075715231772) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 1071941932861472780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663525096) (lf 9003074035555431710734) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 47830836387863) (lf 622659) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 783718699239850024) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667)) (node (lf 17249067249) (lf 118759604551736) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 9076897081329353392216) (lf 4630683653)) (node (lf 855771350710796430) (lf 8855220860888101011472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17181425852) (lf 123156980039726) (lf 17181425852) (lf 17181425852)) (node (lf 6778560549) (lf 1130537660042870852) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 31338833158153) (lf 98966247473176) (lf 31338833158153) (lf 31338833158153)) (node (lf 14966907023) (lf 698140414741495816) (lf 14966907023) (lf 14966907023)) (node (lf 110016382146554406048989228) (lf 8707691939896383438856) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79724123619464) (lf 10940039198) (lf 79724123619464) (lf 79724123619464)) (node (lf 131403384971407) (lf 8264898036627138740254) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 1130511268139532302) (lf 119311441748119) (lf 119311441748119)) (node (lf 134705544077493) (lf 7305658332095684329492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7895918115861830975622) (lf 1144031966183538774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 1080956277062467624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 14496784472) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 135253218738246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 55528894341157) (lf 1143993478645645328) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674949) (lf 9371954894725486215220) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 1130533263338471512) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 878296495001272336) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447385737) (lf 8265105198911463276568) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 134149814779916) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 94568939356204) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583670289) (lf 810734799445983262) (lf 7583670289) (lf 7583670289)) (node (lf 53332287332377) (lf 16845537300) (lf 53332287332377) (lf 53332287332377)) (node (lf 1144050111280365782) (lf 6789140491931134230550) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10330573028832560988180) (lf 5756068777307456864272) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11584834534455200006170) (lf 810742496027377708) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14967038111) (lf 1130512369127571492) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 135256305746036) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3424553) (lf 8707908128071660404772) (lf 90119)) (node (lf 253979) (lf 9371648630159615164432) (lf 253979) (lf 253979)) (node (lf 499765) (lf 8855401020266358947884) (lf 499765) (lf 499765)) (node (lf 843843) (lf 1130533259983028262) (lf 843843) (lf 843843))) (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724199943) (lf 9371648634557661675544) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638143175) (lf 1080980466318344268) (lf 15638143175) (lf 15638143175)) (node (lf 13282160193960349040680) (lf 5534662808028219293704) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96216999387275) (lf 10200834072) (lf 96216999387275) (lf 96216999387275)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 134704738771155) (lf 828747552983023628) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 135249460641806) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 9371909846634584522782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765570287955020955674) (lf 882790749182656534) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14093884494345342271550) (lf 140748495257636) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335443) (lf 3473723) (lf 7305793459875714990136) (lf 1335443)) (node (lf 990895282651873420) (lf 6420241635954756255760) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 954858784151928878) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1130537659237564472) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3244399) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833174565) (lf 7895981166252251250712) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663115) (lf 9372026971011221946454) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 130851011411976) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 1080971123422527516) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062952877763674252) (lf 10469605404) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834291348) (lf 1107970729880502284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 101165002326036) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 963886874261880899) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424759956) (lf 95668786282536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 16845668388) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 134152767569976) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 9445795942803289505896) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 8855247882485865283600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 98961147215924) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1130522267014070342) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046897705) (lf 1008889885857595416) (lf 7046897705) (lf 7046897705)) (node (lf 122059348295822) (lf 738675560167014408) (lf 122059348295822) (lf 122059348295822)) (node (lf 1080994218402152620) (lf 9445372553860781031436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731932296) (lf 878296496611885096) (lf 9731932296) (lf 9731932296)) (node (lf 1071961176664260774) (lf 774706000950558750) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 1130522263255973902) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 9002902902068126203924) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963857191810515078) (lf 15033720928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813353) (lf 116559507521576) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 15838961772) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 134154915053656) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 9371900831738748370960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 131948912148534) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 107212048007184) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044928033423917192) (lf 8855446045267516456984) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309199059) (lf 1130534357481406472) (lf 16309199059) (lf 16309199059)) (node (lf 17114718443) (lf 7305658327697637818380) (lf 17114718443) (lf 17114718443))) (node (node (lf 83417800140907063963435012) (lf 11543273516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124825265393434640) (lf 98966650126366) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1549291054346960920) (lf 1130504671472320532) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 139654554501334) (lf 9002749780780306956310) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 101715094462613) (lf 6420151563962208682000) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 8855247897879028072492) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1062939682415673380) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 9003074047650059616292) (lf 1106053)) (node (lf 1269899) (lf 711647909585862672) (lf 1269899) (lf 1269899)) (node (lf 1548469) (lf 9371954890327439704108) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349))) (node (node (lf 9740061028098481635332) (lf 3309923) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 711652309108768792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564237449) (lf 14362001484) (lf 14564237449) (lf 14564237449)) (node (lf 1621357445551783976) (lf 81372987424776) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 96217938927759) (lf 878288799225069596) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009381) (lf 95667980976156) (lf 4094009381) (lf 4094009381)) (node (lf 134705007239381) (lf 891797947766325260) (lf 134705007239381) (lf 134705007239381)) (node (lf 1056881) (lf 7231862345302922264590) (lf 1056881) (lf 1056881))) (node (node (lf 7822122132367603810436) (lf 1597494) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 1130522263792844822) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 127554489745446) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8560181070686570725444) (lf 872488965)) (node (lf 52228882882575) (lf 8855211853688846254096) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 1144009971320061998) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 1130522266879852612) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268844169) (lf 3195253) (lf 10268844169) (lf 10268844169)) (node (lf 2751782921) (lf 783709903146827800) (lf 2751782921) (lf 2751782921)) (node (lf 7315497029) (lf 139653010145376) (lf 7315497029) (lf 7315497029)) (node (lf 1941613) (lf 7969732104954111623176) (lf 1941613) (lf 1941613))) (node (node (lf 1140973577) (lf 13087506460) (lf 1140973577) (lf 1140973577)) (node (lf 3154468903) (lf 8855401011470265925660) (lf 3154468903) (lf 3154468903)) (node (lf 65426915254343) (lf 1130485979371716622) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 129752305074196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 14228414548) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 98967321215016) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 16845832248) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 129755526299716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 954842291477331984) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 963869282075770932) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1130533262130511942) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716168335525) (lf 1008889885857775640) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770662473870) (lf 1130504670667014152) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 131957302001836) (lf 90169349013516) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 14161191059) (lf 954870334661230632) (lf 14161191059) (lf 14161191059)) (node (lf 3154485289) (lf 94568603549726) (lf 3154485289) (lf 3154485289)) (node (lf 9076798002144061571222) (lf 1130533258372415502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 101165136543766) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31337759301641) (lf 16107044931) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405154423310975000) (lf 123156577386536) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6376054815) (lf 16375513115) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 134155988795496) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 131951059927056) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 14227767350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1130538761970434152) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 1080971122617221136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154485291) (lf 139648178307096) (lf 3154485291) (lf 3154485291)) (node (lf 16309182611) (lf 1130538755527983112) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 9003074034455920082956) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516071190675) (lf 95668450983982) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 10603642910) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 1130512368053829652) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 8781713111068560949270) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007063) (lf 8855121781696298680336) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 1008900880973873196) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 1153011674963247140) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440927) (lf 9002758795676143108132) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 9076626837863919976486) (lf 1597573)) (node (lf 10478164998020038606868) (lf 9371657637358869921808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 8855247898978539700270) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454791) (lf 3228009) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338427527) (lf 86871619387416) (lf 127005338427527) (lf 127005338427527)) (node (lf 118760544960648) (lf 17046683724) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175145189) (lf 9076473698983914684424) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480971) (lf 878297595318222876) (lf 10671480971) (lf 10671480971)) (node (lf 90673421238057828838834188) (lf 98966515908636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134704738771093) (lf 1044920335097200652) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 8781388847497343172622) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957885309060) (lf 117653516156995) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 8264916056523206393896) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 1071941933532561430) (lf 2056415) (lf 2056415)) (node (lf 8658083937) (lf 135251071254566) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 8560262136579375169606) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 783705505100316688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248526521) (lf 8855401021365870575662) (lf 17248526521) (lf 17248526521)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 95667712540696) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040681671) (lf 698136016694919176) (lf 16040681671) (lf 16040681671)) (node (lf 7584194605) (lf 7969741112153366380552) (lf 7584194605) (lf 7584194605))) (node (node (lf 139277) (lf 86866519416862) (lf 139277) (lf 139277)) (node (lf 7449468943) (lf 131951865233436) (lf 7449468943) (lf 7449468943)) (node (lf 103367511432038939215151174) (lf 1130494775464869902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 140747421515796) (lf 7852564533) (lf 7852564533))) (node (node (lf 118207768879239) (lf 14362632278) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258007) (lf 11274731560) (lf 65424633258007) (lf 65424633258007)) (node (lf 761933) (lf 13288128539) (lf 761933) (lf 761933)) (node (lf 3350935) (lf 118760544075846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 1143993478645465104) (lf 1466531) (lf 1466531)) (node (lf 11953940565911115702338) (lf 8265096207105371308084) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892455) (lf 1130537660177088582) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 702640711203520528) (lf 42333143932933) (lf 42333143932933)) (node (lf 128105521160359) (lf 7896161310237346398232) (lf 128105521160359) (lf 128105521160359)) (node (lf 7584096273) (lf 1130512367248523272) (lf 7584096273) (lf 7584096273)) (node (lf 69826438291503) (lf 118756651761676) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 1144006675268616232) (lf 1220629) (lf 1220629)) (node (lf 7583686697) (lf 783713201681711134) (lf 7583686697) (lf 7583686697)) (node (lf 1777753) (lf 1107970730014720014) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 127553416003606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945329673) (lf 17046683683) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416524441) (lf 139649252048936) (lf 12416524441) (lf 12416524441)) (node (lf 17114603743) (lf 747687708499165220) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 135255768875116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 6420169582758764707864) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630343) (lf 14362001462) (lf 1630343) (lf 1630343)) (node (lf 16040911047) (lf 1099008059235991579) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (node (lf 7181033515) (lf 711654508132024348) (lf 7181033515) (lf 7181033515)) (node (lf 64327403610181) (lf 698139315498287116) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211053) (lf 9076473702282449567758) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136283283) (lf 1080959575597277230) (lf 117110136283283) (lf 117110136283283)) (node (lf 1089970077883973778) (lf 10603823134) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709622493337) (lf 1071941933398343700) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711438234930348092) (lf 107763145932836) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 119309428007049) (lf 6198808649475800924176) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056371) (lf 963864884029259820) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1130511269750145062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 8560118002699601379364) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7969885242734605287460) (lf 90117)) (node (lf 972878684850651272) (lf 702640711807500304) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 8855392013067104190508) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1044926383417786406) (lf 876645) (lf 876645))) (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253893) (lf 16107044918) (lf 14564253893) (lf 14564253893)) (node (lf 9076870068535266164902) (lf 1130538762373087342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448974183116652550) (lf 783709901133471768) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15772016811) (lf 8264898035527627112476) (lf 15772016811) (lf 15772016811)) (node (lf 102762089264516544363790356) (lf 738675560435449868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8657969263) (lf 129751902421006) (lf 8657969263) (lf 8657969263))) (node (node (lf 117108257235077) (lf 1008913530995081268) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 738675561106538518) (lf 778323) (lf 778323)) (node (lf 14093889002893308969054) (lf 130852890460196) (lf 14093889002893308969054) (lf 14093889002893308969054)))) (node (node (node (lf 1204363) (lf 3359035) (lf 8560181054193896308774) (lf 1204363)) (node (lf 846763051944411276) (lf 8264898028930557345808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 1080959575597170734) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1130533261190987832) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 9371702677753190219800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 139652204838996) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 118756383326216) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 963877533110681628) (lf 11745353871) (lf 11745353871)) (node (lf 846771849111306380) (lf 954848888547278876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406036) (lf 1130534357749841932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 82473304375316) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238247673863) (lf 1597516) (lf 30238247673863) (lf 30238247673863)) (node (lf 134702322458773) (lf 7895990182247599030312) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 17249067233) (lf 127555697705016) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 9445840970003470270552) (lf 4630814725)) (node (lf 999886538786652302) (lf 95667175669776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17181425848) (lf 9371954891426951331886) (lf 17181425848) (lf 17181425848)) (node (lf 15906709733) (lf 1107993270875504708) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999397) (lf 9371756720948718764056) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040648847) (lf 1130485978969063432) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873069) (lf 9445561702846107680776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724123619464) (lf 10603749406) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015105872015) (lf 8855193846986918133790) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 891797947900542990) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416615636) (lf 8707691946493453205524) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 963857191877664914) (lf 1080987066810892384) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 93696104703966975552176150) (lf 11274911784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832803997) (lf 15570526312) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 127557845188696) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 8265096187314162008080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295801989) (lf 131953475846196) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 1071975468972752984) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160329) (lf 8855401009271242670104) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839167571) (lf 1062934733338279944) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 135249326424076) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801155093) (lf 107213927055404) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583637521) (lf 7896017198347805163550) (lf 7583637521) (lf 7583637521)) (node (lf 1549291054346977364) (lf 738675560972320788) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139654554599654) (lf 7305649325995941199894) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10330573028832560988168) (lf 5829855753602429288464) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 7822230229749414133804) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 972867689868099620) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 140753863966836) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 8781695104366632828964) (lf 548871)) (node (lf 1286299) (lf 6198817656675055681552) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 117659287601196) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 1071947981182058534) (lf 942147) (lf 942147))) (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 6346391613663047041048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253833) (lf 14227767372) (lf 14564253833) (lf 14564253833)) (node (lf 13282160193960349040680) (lf 78074452492296) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956875) (lf 10939990040) (lf 9731956875) (lf 9731956875)) (node (lf 3020251173) (lf 783712100693688348) (lf 3020251173) (lf 3020251173)) (node (lf 119311307530389) (lf 1130504670935449612) (lf 119311307530389) (lf 119311307530389)) (node (lf 925805) (lf 140747018862606) (lf 925805) (lf 925805))) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 8855446048566051340318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827037) (lf 1130511268676403222) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 101166210285606) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3506491) (lf 9002893914660080746552) (lf 1597587)) (node (lf 8117414155484147122316) (lf 774698304369164304) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 963865983540887598) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 891820488761327684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 22542605918217) (lf 8855211858086892765208) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246155) (lf 139652339056726) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 134149546344456) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973581) (lf 10469269532) (lf 1140973581) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 8265096193911231774748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 1130538755796418572) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 1008922877850550356) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 9371729708147047514152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 11141341222) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 135252279214136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 9076897093423981297774) (lf 13221568645)) (node (lf 303139) (lf 98965710602256) (lf 303139) (lf 303139)) (node (lf 614467) (lf 12080037940) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1044943975603830854) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 10200989720) (lf 7046766601) (lf 7046766601)) (node (lf 130855441318030) (lf 747682759421771784) (lf 130855441318030) (lf 130855441318030)) (node (lf 1080994218402152620) (lf 81373255860236) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1543675923) (lf 783718705078321192) (lf 1543675923) (lf 1543675923)) (node (lf 1071952929991475342) (lf 774706002426953758) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 1044920335231418382) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 9076897043945958047764) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 8855401018067335692328) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523620447) (lf 16846258284) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 135254426697816) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (node (lf 99517413531813) (lf 8855401004873196158992) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387742274) (lf 622646) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 963877532305375248) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468488) (lf 123155503644696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14295916691) (lf 1098963530357309448) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 8560036924712169029644) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369155862459121680) (lf 9371756724247253647390) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 123709622509781) (lf 882790749048438804) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280365782) (lf 7231871356900223533078) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 119307280507029) (lf 684626311821590544) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 98967589650476) (lf 2056381) (lf 2056381)) (node (lf 6510338137) (lf 1071946881670430756) (lf 6510338137) (lf 6510338137)) (node (lf 3522845) (lf 7969741127546529169444) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 9445795905419894161444) (lf 1138821)) (node (lf 1286173) (lf 711647911062257680) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 131952938975276) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 1107976778201088038) (lf 1990885) (lf 1990885))) (node (node (lf 9740061028098951421958) (lf 3342691) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811120685952352403462) (lf 7895918115857467949080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 1080987063388209228) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 82472499068936) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671497359) (lf 774708756574732316) (lf 10671497359) (lf 10671497359)) (node (lf 3020201997) (lf 810733699934355484) (lf 3020201997) (lf 3020201997)) (node (lf 121510599237781) (lf 1130512367516958732) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107241) (lf 7305649321597894688782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230220957885309074) (lf 139646432993334) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740181) (lf 139648580960286) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 1044920335768289302) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 129753513033766) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 9002902928456405270596) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 94567664025616) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 8855392014166615818286) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342585993) (lf 3277173) (lf 11342585993) (lf 11342585993)) (node (lf 7046766631) (lf 7822203197156533583896) (lf 7046766631) (lf 7046766631)) (node (lf 5167947789) (lf 139654083887216) (lf 5167947789) (lf 5167947789)) (node (lf 7315742797) (lf 8707601867903835865096) (lf 7315742797) (lf 7315742797))) (node (node (lf 139279) (lf 1144000075715338268) (lf 139279) (lf 139279)) (node (lf 7449468971) (lf 117658213859356) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 10403037198) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 130851816718356) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 963862685005824040) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 13153894427) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 134153572876356) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 1008885487811084304) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1080962874132234292) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1071965573368102982) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 92919941079177) (lf 1080947480969445400) (lf 92919941079177) (lf 92919941079177)) (node (lf 7584096333) (lf 882790748243132424) (lf 7584096333) (lf 7584096333)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 963862690173468712) (lf 12013723795) (lf 12013723795)) (node (lf 3154485265) (lf 9371720695450234617886) (lf 3154485265) (lf 3154485265)) (node (lf 9076770979996205891734) (lf 1071941932995690510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 107762206408726) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 48929945346057) (lf 16107724912) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622761) (lf 9371954888128416448552) (lf 12416622761) (lf 12416622761)) (node (lf 8523603999) (lf 16510050422) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 135255500439656) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3293529) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 139647641436176) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504384708614) (lf 1144030862041055286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1153059508886437992) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907479523466) (lf 9663963152) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3020251147) (lf 6346391615862070296604) (lf 3020251147) (lf 3020251147)) (node (lf 8929188018558074372242) (lf 1153006725885853704) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 81373390077966) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235091) (lf 107214061273134) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 954849988058906654) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 1044920335634071572) (lf 123709622509721) (lf 123709622509721)) (node (lf 8658002029) (lf 9076897045045469675542) (lf 8658002029) (lf 8658002029))) (node (node (lf 101715094446217) (lf 83572547584016) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 11543167020) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 828753601303609382) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490079) (lf 9076545771971115532324) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 9445561719338782097446) (lf 1138823)) (node (lf 10478164998020038606860) (lf 6346436645261274316816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 98967723868206) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 972878684984377400) (lf 1990887) (lf 1990887))) (node (node (lf 9731907719) (lf 3260777) (lf 9731907719) (lf 9731907719)) (node (lf 783718705347707014) (lf 9371657641756916432920) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127556637982856) (lf 117661971955796) (lf 127556637982856) (lf 127556637982856)) (node (lf 132506789388457) (lf 90169080578056) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222795) (lf 810733699330375708) (lf 11745222795) (lf 11745222795)) (node (lf 95119232770189) (lf 85767007682588) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 1130531059214909452) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 9002749776382260445198) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 131954482479180) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8855211866882985787432) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 1130534358420930582) (lf 1826971) (lf 1826971)) (node (lf 70927023743073) (lf 140748629475366) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 8707836089169320017990) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 7822203192758487072784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12752224440) (lf 117659421818926) (lf 12752224440) (lf 12752224440)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 9371729699350954491928) (lf 3825541157) (lf 3825541157)) (node (lf 13624729743) (lf 1130481580922486792) (lf 13624729743) (lf 13624729743)) (node (lf 7315693645) (lf 8707610875103090622472) (lf 7315693645) (lf 7315693645))) (node (node (lf 139273) (lf 954849988058832926) (lf 139273) (lf 139273)) (node (lf 25841409253391) (lf 139648446742556) (lf 25841409253391) (lf 25841409253391)) (node (lf 103366625961301253300994070) (lf 828747553117241358) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852433461) (lf 7305649324896429572116) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 954855485617045544) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 13288824902) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 127556637229126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 954842291477512208) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 116560312827956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449944167) (lf 1107994370387132486) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 878287698908119056) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 8265096191712208519192) (lf 128104447402121) (lf 128104447402121)) (node (lf 184725470281744) (lf 972862740790706184) (lf 184725470281744) (lf 184725470281744)) (node (lf 13503521126143666995246) (lf 127552744914956) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 15944596496403) (lf 15944596496403)) (node (lf 7583686673) (lf 7822203200455068467230) (lf 7583686673) (lf 7583686673)) (node (lf 53332287348821) (lf 1130538755930636302) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390102) (lf 129752439291926) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 48932092846101) (lf 17046986878) (lf 48932092846101) (lf 48932092846101)) (node (lf 101716906541208) (lf 7895990184446622285868) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321375) (lf 828752501791981604) (lf 15101321375) (lf 15101321375)) (node (lf 3375385) (lf 140753327095916) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 6641530511643681980440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 1144031961552699446) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204107) (lf 1143993478645571600) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745468587) (lf 7895918118056491204636) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211053) (lf 90169483231246) (lf 7584211053) (lf 7584211053))) (node (node (lf 86321931657349) (lf 1080971124630487086) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 1144001175227039774) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 1130534358286712852) (lf 14564368537) (lf 14564368537)) (node (lf 1711438234393477180) (lf 108862657576996) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 828746454143238280) (lf 6346382602065745772560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1008900880974053420) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 891803996086911014) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 8707691955289546227748) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 8560181053094384680996) (lf 286725)) (node (lf 1269787) (lf 8855139796094808195088) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 116559775957036) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459))) (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 8855139800492854706200) (lf 1368103) (lf 1368103)) (node (lf 15637995717) (lf 17046683702) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879765196806) (lf 83567984533528) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 15771984011) (lf 92369446043676) (lf 15771984011) (lf 15771984011)) (node (lf 102762974726248130400632852) (lf 747682759690207244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 925807) (lf 130851414065166) (lf 925807) (lf 925807))) (node (node (lf 117110136316053) (lf 12080021539) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864341) (lf 8855401012569777553438) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 747682760361295894) (lf 680011) (lf 680011)) (node (lf 14093889002893308837950) (lf 134151425392676) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1335435) (lf 3391803) (lf 8560262118987189125158) (lf 1335435)) (node (lf 990878240020267148) (lf 8855193839290336739344) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 11677384750) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1071957876786708536) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 774702702415675416) (lf 1384489) (lf 1384489)) (node (lf 12175328511995280900106) (lf 123159664394326) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040960235) (lf 127552476479496) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 1008913529384468508) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877763674276) (lf 963856087936237596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9002984002601856041108) (lf 1098963530625744908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679251) (lf 90169885884436) (lf 7852679251) (lf 7852679251))) (node (node (lf 47832447000599) (lf 139646433067075) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 8264925063722461151272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 11006148635) (lf 1663131) (lf 1663131)) (node (lf 17248952545) (lf 129754720993336) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 8781713156148537688168) (lf 9463472261)) (node (lf 999903581552459926) (lf 9371729694952907980816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17181409464) (lf 131953073193006) (lf 17181409464) (lf 17181409464)) (node (lf 16443580645) (lf 1130538759554515012) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 57727112224777) (lf 83567984427032) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845455) (lf 10402988040) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823917) (lf 8560262102494514708488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731948684) (lf 13087522846) (lf 9731948684) (lf 9731948684)) (node (lf 131403384938639) (lf 92369580261406) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 1130512367651176462) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 9002893894868871446548) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 963853893275631750) (lf 1080987068958376032) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 1144006672785178664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135106716) (lf 16846225512) (lf 123160135106716) (lf 123160135106716)) (node (lf 3227913) (lf 129756868477016) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 8855391997673941401616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543813) (lf 139650057355316) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 1130534362850115672) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720901) (lf 79168461365264) (lf 86321394720901) (lf 86321394720901)) (node (lf 828755251310133384) (lf 117657945423896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438002440724053245970) (lf 1130533257969762312) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203907735727) (lf 140746884644876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004465157) (lf 1080958479508570156) (lf 29139004465157) (lf 29139004465157)) (node (lf 1369119578441187344) (lf 8264952079822667284510) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1549287205854937112) (lf 747682760227078164) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 139654554599638) (lf 7969732112650693017622) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 10330573028832560971784) (lf 6198790635077291409424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 1044925283906158628) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 140753998184566) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 9076843009546522525732) (lf 548883)) (node (lf 1302683) (lf 6346391609265000529936) (lf 1302683) (lf 1302683)) (node (lf 499757) (lf 8855446056262632734764) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9739988966106397196292) (lf 3228003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952419553314) (lf 6420178589958019465240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15637995657) (lf 1144030862041055308) (lf 15637995657) (lf 15637995657)) (node (lf 1621353597059760168) (lf 6051171642093026263048) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 96216999387271) (lf 10201096216) (lf 96216999387271) (lf 96216999387271)) (node (lf 3020251149) (lf 8264925057125391384604) (lf 3020251149) (lf 3020251149)) (node (lf 117112149942421) (lf 882790748511567884) (lf 117112149942421) (lf 117112149942421)) (node (lf 8657969257) (lf 6125057700878335901710) (lf 8657969257) (lf 8657969257))) (node (node (lf 117110136283269) (lf 1335350) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106302) (lf 107763280150566) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 8707836081472738623544) (lf 7158066364012550996100)) (node (lf 1302559) (lf 774698305845559312) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 1080959575597350958) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069))) (node (node (lf 11342520453) (lf 3309935) (lf 11342520453) (lf 11342520453)) (node (lf 57727112241189) (lf 94568200896536) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996997) (lf 131956428636256) (lf 5167996997) (lf 5167996997)) (node (lf 16040943787) (lf 135249057988616) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973581) (lf 10940022812) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877763625100) (lf 8855392004271011168284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254355) (lf 1153006726154289164) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880243) (lf 118757188632596) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 1080980466318344259) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7896017203845363302440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 16845684774) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 118760409858116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 9371756716550672252944) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1144013269854765108) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1130531063107223622) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559947) (lf 3359103) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999369) (lf 1143997876691976216) (lf 57728185999369) (lf 57728185999369)) (node (lf 130856783528078) (lf 1130494775062216712) (lf 130856783528078) (lf 130856783528078)) (node (lf 131957302050988) (lf 6124994649384040972300) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10134659219) (lf 92369915920424) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664260750) (lf 7895981169550786134046) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571270) (lf 1130531059349127182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705476960436) (lf 90170020102166) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 117659019165736) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510338079) (lf 15973179502) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 140751984918616) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3178841) (lf 4764917767) (lf 4764917767)) (node (lf 95119098552453) (lf 117657408552976) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468220762288046086) (lf 139646433067062) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 1008913528579162128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936279962452104) (lf 9371954879332323426328) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16309215443) (lf 1130537656016338952) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 7305793435686459179020) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 1144021519279570988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369155862324903952) (lf 1008893184392478750) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 14564384981) (lf 1130511268542185492) (lf 14564384981) (lf 14564384981)) (node (lf 2089211) (lf 9076680872263355498518) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462601) (lf 684626313297985552) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 94563100704812) (lf 1564851) (lf 1564851)) (node (lf 8657838169) (lf 1098968479434702884) (lf 8657838169) (lf 8657838169)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 9076897052742051069988) (lf 1204357)) (node (lf 10478020865789331144716) (lf 8855148803294062952464) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548445) (lf 139649520484396) (lf 1548445) (lf 1548445)) (node (lf 1876163) (lf 882806692436803640) (lf 1876163) (lf 1876163))) (node (node (lf 9740061028098951421956) (lf 3178857) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 96218610196615) (lf 8264852997332330070040) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638143113) (lf 15033172044) (lf 15638143113) (lf 15638143113)) (node (lf 132506789404841) (lf 6789077433839769534472) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745239183) (lf 783715955829489692) (lf 11745239183) (lf 11745239183)) (node (lf 7315234853) (lf 8264952078723155656732) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771141) (lf 972862741059141644) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 7969732108252646506510) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230218758660702340) (lf 116553870311491) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 6420241649148895789096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 1130531059885998102) (lf 1827027) (lf 1827027)) (node (lf 2105473) (lf 130853024677926) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 9445624786226239815748) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 9371720687753653223440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 116559910174766) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342651529) (lf 3162487) (lf 11342651529) (lf 11342651529)) (node (lf 31338833174537) (lf 7895990173451506008088) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315496973) (lf 698134917183275016) (lf 7315496973) (lf 7315496973)) (node (lf 7315742765) (lf 9002749773083725561864) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 1144021518205829148) (lf 1140957193) (lf 1140957193)) (node (lf 3154436111) (lf 8855446047466539712540) (lf 3154436111) (lf 3154436111)) (node (lf 65426915254295) (lf 738675560569667598) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679253) (lf 134150351650836) (lf 7852679253) (lf 7852679253))) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 1008898681950617640) (lf 65424767508503) (lf 65424767508503)) (node (lf 761941) (lf 13154607172) (lf 761941) (lf 761941)) (node (lf 3293443) (lf 135253084520516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 1080943082922754064) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 12080218164) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3506559) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104447402149) (lf 10201169944) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510190609) (lf 1130511267736879112) (lf 6510190609) (lf 6510190609)) (node (lf 69826572574767) (lf 101164465455116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 11275624488) (lf 14161207443) (lf 14161207443)) (node (lf 7583686701) (lf 6641611579735509680158) (lf 7583686701) (lf 7583686701)) (node (lf 9076798002144061472918) (lf 1130534357884059662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975162455) (lf 108861718052886) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 48932092846103) (lf 1144046255204073539) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416622745) (lf 131952670539816) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 16846340214) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 140753058660456) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 125905424130181) (lf 5829873772398985314328) (lf 125905424130181) (lf 125905424130181)) (node (lf 1761479) (lf 1008923970718318646) (lf 1761479) (lf 1761479)) (node (lf 15638257831) (lf 1071986464089030764) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 10939924496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7181017131) (lf 6641539521041959993372) (lf 7181017131) (lf 7181017131)) (node (lf 1744981) (lf 698136016963354636) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 6051198666989325418510) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 1080959575597105187) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 963857187447865374) (lf 16308936883) (lf 16308936883)) (node (lf 14564384921) (lf 1130531059751780372) (lf 14564384921) (lf 14564384921)) (node (lf 1711438234930479196) (lf 91270471270436) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 119307280490633) (lf 9371630615761105649680) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 1144008871808253996) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 1130504672680280102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522847) (lf 9445480653445977653284) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 7305793449980110340134) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 6420223621556246741008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 95662612332590) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1130522266074546232) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3309929) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035923583082487970) (lf 7895963151853741735960) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1044953874094915720) (lf 9371909876321398472788) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15638241449) (lf 91268592222216) (lf 15638241449) (lf 15638241449))) (node (node (lf 96217938911367) (lf 85767007789084) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739125925) (lf 1008892084880850972) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470204565) (lf 1062934733606715404) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541484) (lf 9076536752677232869390) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 30238247673875) (lf 622627) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025317) (lf 94569274638376) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 1098963531296833558) (lf 1728715) (lf 1728715)) (node (lf 8657969249) (lf 107764488110136) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 9003074066341757288518) (lf 4630618117)) (node (lf 105014031999119) (lf 7895990169053459496976) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750240579768) (lf 9371909855430677545006) (lf 140750240579768) (lf 140750240579768)) (node (lf 7852564549) (lf 1130534361507938372) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (node (lf 2751766537) (lf 810731500911099928) (lf 2751766537) (lf 2751766537)) (node (lf 16040681615) (lf 698139315229851656) (lf 16040681615) (lf 16040681615)) (node (lf 7315693613) (lf 9002758780282980319240) (lf 7315693613) (lf 7315693613))) (node (node (lf 79724190736521) (lf 963877533244899358) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049810447) (lf 7822176178857304195102) (lf 61026049810447) (lf 61026049810447)) (node (lf 103367511432038939215151126) (lf 1130504671069667342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 8560027921910960783380) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 963862685006004264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761885) (lf 16845946950) (lf 761885) (lf 761885)) (node (lf 3449251) (lf 129755660517446) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 29140078370853) (lf 1080943082922934288) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512599404548) (lf 117659824472116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 711647910458277904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 116558433779736) (lf 101716168319113) (lf 101716168319113)) (node (lf 184725470445584) (lf 1130522262853320712) (lf 184725470445584) (lf 184725470445584)) (node (lf 16175194347) (lf 129751768203276) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004465171) (lf 878297596391964716) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020234769) (lf 8855220868584682405918) (lf 3020234769) (lf 3020234769)) (node (lf 48934106603545) (lf 698140415546802196) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310421719) (lf 135249997512726) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48932092846089) (lf 17046683715) (lf 48932092846089) (lf 48932092846089)) (node (lf 516157) (lf 8264925065921484406828) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 882795697320525860) (lf 1827031) (lf 1827031)) (node (lf 3408153) (lf 135255903092846) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 702645108377616408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 1080987063388209206) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 1099009161364930670) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 702645109250031640) (lf 25840603766799) (lf 25840603766799)) (node (lf 11611234443) (lf 8264852999531353325596) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610133) (lf 698140415009931276) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211049) (lf 91268994875406) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339658901) (lf 11678277678) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579237) (lf 8855392005370522796062) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272217) (lf 1130538756333289492) (lf 15101272217) (lf 15101272217)) (node (lf 1711431637323710524) (lf 118758262374436) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 972861642219094152) (lf 6420169578360718196752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056363) (lf 1080958476085723180) (lf 2056363) (lf 2056363)) (node (lf 140752589668568) (lf 1130512369261789222) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 9445561718239270469668) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 8560262117887677497380) (lf 548869)) (node (lf 237595) (lf 85771570872336) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 9371900847131911159852) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 1062940781927301158) (lf 876647) (lf 876647))) (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 85772107743256) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277897) (lf 963886874261880908) (lf 13356277897) (lf 13356277897)) (node (lf 1621357445551800420) (lf 5460875831733246869512) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 87420906365067) (lf 1080971123154092056) (lf 87420906365067) (lf 87420906365067)) (node (lf 8633859947400709554314) (lf 774704902915325980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726246480931749908) (lf 1130494775330652172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194665) (lf 134149948997646) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 679963) (lf 1130504671606538262) (lf 679963) (lf 679963)) (node (lf 14093889002892771967038) (lf 135250937036836) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1597579) (lf 3440955) (lf 9076897053841562697766) (lf 1597579)) (node (lf 990895282651873428) (lf 92368640737296) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 1144009971319881774) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 1130534360702631992) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 3162479) (lf 9731907717) (lf 9731907717)) (node (lf 2751782949) (lf 7822194189957278826520) (lf 2751782949) (lf 2751782949)) (node (lf 1925323) (lf 131955757547606) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 129751499767816) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 1080949679992627228) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 1008892084881031196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 1130537656284774412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 139651063988300) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 8855220874082240544808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 11007123492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291786976) (lf 130854232637496) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 9003074085033454960744) (lf 10000343173)) (node (lf 999903581552459918) (lf 8264952072126085890064) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 139649654702126) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153029267149291588) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 3825541129) (lf 954846689523843096) (lf 3825541129) (lf 3825541129)) (node (lf 130856783528134) (lf 16845438984) (lf 130856783528134) (lf 130856783528134)) (node (lf 131957302051044) (lf 78074720927756) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731948680) (lf 774711505823563816) (lf 9731948680) (lf 9731948680)) (node (lf 855780147877691534) (lf 9371702681051725103134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 972862741193359374) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416484532) (lf 7969885233938512265236) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 963857191877664902) (lf 15033172003) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515577) (lf 8855392010868080934952) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 15838576667) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 130856380121176) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 116557896908816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 117653516156982) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 79169937760272) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936279962468516) (lf 9371909843336049639448) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430150867) (lf 1071941932593037320) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 7231871351402665394188) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 11544059948) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369155862459154472) (lf 8855247890182446678046) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1549291054346977304) (lf 1130494775867523092) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 135805928259798) (lf 8560027923010472411158) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84122774184073) (lf 6346364587667236257808) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 1130531060825522212) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 6789149506826970382372) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 9445777891021384646692) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 6420178585559972954128) (lf 1269907) (lf 1269907)) (node (lf 499741) (lf 123156845821996) (lf 499741) (lf 499741)) (node (lf 1892581) (lf 1098969578946330662) (lf 1892581) (lf 1892581))) (node (node (lf 9740061023700435124228) (lf 3260771) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 711652307632373784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143173) (lf 1080981565829988428) (lf 15638143173) (lf 15638143173)) (node (lf 1621357445551800360) (lf 6124958618387998687240) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 9731956871) (lf 13087473688) (lf 9731956871) (lf 9731956871)) (node (lf 7315234859) (lf 8855220867485170778140) (lf 7315234859) (lf 7315234859)) (node (lf 121510599237829) (lf 1130511268005314572) (lf 121510599237829) (lf 121510599237829)) (node (lf 925801) (lf 6789140487533087719438) (lf 925801) (lf 925801))) (node (node (lf 6641530511650192507012) (lf 548918) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 9371954882630858309662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 118758396592166) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8707908139066776682552) (lf 1089541)) (node (lf 34636696838159) (lf 7822194185559232315408) (lf 34636696838159) (lf 34636696838159)) (node (lf 2089151) (lf 11677564974) (lf 2089151) (lf 2089151)) (node (lf 7315726437) (lf 972885282054144068) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541159) (lf 9371720692151699734552) (lf 3825541159) (lf 3825541159)) (node (lf 5167996941) (lf 9372026976508780085344) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234301610) (lf 140746616209416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973577) (lf 10469531676) (lf 1140973577) (lf 1140973577)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 698140415144149006) (lf 48934106587159) (lf 48934106587159)) (node (lf 16309182643) (lf 127553281785876) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546404981246148614) (lf 1080980471888609364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 8264952085320225423400) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794717) (lf 12349300792) (lf 794717) (lf 794717)) (node (lf 3219847) (lf 127556503011396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 352291) (lf 79169937915920) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 954862082686812212) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1062958374113345606) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 89464347826474012186542088) (lf 963853888912982040) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 130856783495310) (lf 828747552714588168) (lf 130856783495310) (lf 130856783495310)) (node (lf 130307833233580) (lf 7305586270103599759372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013707411) (lf 107213658619944) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176664227982) (lf 8855211861385427648542) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191327264458147414166) (lf 1062934733740933134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 91269531746326) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 1144037463741677664) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638497305) (lf 8855446054063609479208) (lf 31339638497305) (lf 31339638497305)) (node (lf 8523604055) (lf 16846274670) (lf 8523604055) (lf 8523604055)) (node (lf 3162383) (lf 129757942218856) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 123154966773776) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468229558381068294) (lf 1080980466318344246) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040927463) (lf 1130537662458789992) (lf 16040927463) (lf 16040927463))) (node (node (lf 702640716170477700) (lf 1080943082922860560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1107970729612066824) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 9076689873965052117004) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 810743601377476654) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 1080950779504148510) (lf 1466419) (lf 1466419)) (node (lf 119311441764505) (lf 891797948303196180) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056435) (lf 8781695096670051434518) (lf 2056435) (lf 2056435))) (node (node (lf 119307280507017) (lf 7895891089861657165840) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 954857684640120876) (lf 1564843) (lf 1564843)) (node (lf 12987084341976450695256) (lf 1107975678689460260) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408159) (lf 8707610890496253411364) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 8560118003799113007142) (lf 1335429)) (node (lf 10478164980977407000588) (lf 86871082516496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1130511270958104632) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 3211625) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 8855148807692109463576) (lf 127005338443943) (lf 127005338443943)) (node (lf 127557845958852) (lf 16107044940) (lf 127557845958852) (lf 127557845958852)) (node (lf 15638257833) (lf 9002686722688942260232) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 783712101566103580) (lf 96217938911371) (lf 96217938911371)) (node (lf 7315234829) (lf 8855247889082935050268) (lf 7315234829) (lf 7315234829)) (node (lf 119311307415701) (lf 1130522263121756172) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 8560027918612425900046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230220957683957892) (lf 116561319460940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 774711499985092648) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 1130533258909286422) (lf 1827019) (lf 1827019)) (node (lf 8658083953) (lf 134151559610406) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 9003074065242245660740) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 783705503623921680) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248542905) (lf 9371900848231422787630) (lf 17248542905) (lf 17248542905)) (node (lf 7852630117) (lf 1062957274601717828) (lf 7852630117) (lf 7852630117))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 8855220865286147522584) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 1130480481410842632) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 9445471630853560107016) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140957193) (lf 756694358199435294) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 747682759824424974) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679221) (lf 135249863294996) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171548823) (lf 1080981571400237142) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258023) (lf 1080956277062287400) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 16845930564) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 140750642741316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 13221798021) (lf 13221798021)) (node (lf 1400995) (lf 9664118800) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1144013269854945332) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1098987171132375110) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716168335497) (lf 1143997876692156440) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583932433) (lf 891797947497889800) (lf 7583932433) (lf 7583932433)) (node (lf 69826438324271) (lf 107761535320076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154452497) (lf 783713200205316126) (lf 3154452497) (lf 3154452497)) (node (lf 9076798001593970114710) (lf 1130537656418992142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162423) (lf 118757322850326) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 31337759285257) (lf 1144046259834699888) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 9372026945722454507560) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843423) (lf 17181925504) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 134156257230956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 6346382606463792283672) (lf 99517413499013) (lf 99517413499013)) (node (lf 1892551) (lf 1080981565829988406) (lf 1892551) (lf 1892551)) (node (lf 16577847527) (lf 1130534364192292972) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907479523460) (lf 9664225296) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3154468875) (lf 711654506655629340) (lf 3154468875) (lf 3154468875)) (node (lf 48933972369477) (lf 1130481581190922252) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 6051207674188580175886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670547) (lf 1080959579020197934) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308920467) (lf 1080950779504328734) (lf 16308920467) (lf 16308920467)) (node (lf 15101272277) (lf 1130533258775068692) (lf 15101272277) (lf 15101272277)) (node (lf 1711438234930479164) (lf 101166076067876) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 119309428007061) (lf 5829873768000938803216) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 954857684640301100) (lf 1466523) (lf 1466523)) (node (lf 123709958095064) (lf 882796796832153638) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178789) (lf 7305739405685070168100) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 8560172046994641551398) (lf 1335431)) (node (lf 103914386137229) (lf 756683907336044560) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 963865983540707374) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1044936279022436408) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 3342697) (lf 10268778631) (lf 10268778631)) (node (lf 8486285992611741450374) (lf 8855193843688383250456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557845958792) (lf 123159530176596) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175145129) (lf 101164197019656) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671480967) (lf 107212853313564) (lf 10671480967) (lf 10671480967)) (node (lf 130303739125901) (lf 10469425180) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 1130533258238197772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541480) (lf 9445471634152094990350) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 30238650343447) (lf 1335372) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 783718697763455016) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 141304358904033) (lf 108863999754296) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 9076897071433748742214) (lf 2483200005)) (node (lf 122606218043535) (lf 8264925050528321617936) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750240579768) (lf 8855446057362144362542) (lf 140750240579768) (lf 140750240579768)) (node (lf 7852564517) (lf 1098986071620747332) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 8264952076524132401176) (lf 7046766629) (lf 7046766629)) (node (lf 16040845511) (lf 1130484879457419272) (lf 16040845511) (lf 16040845511)) (node (lf 7315497005) (lf 9445480638052814864392) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724123619464) (lf 1080971123556745246) (lf 79724123619464) (lf 79724123619464)) (node (lf 96218744414351) (lf 7895963155152276619294) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511405016791359471638) (lf 882790748645785614) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 134706483601589) (lf 8707601874500905631764) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 711652314142883974) (lf 1144031961552699459) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855654) (lf 1008898681950797864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 14496235547) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 134153707094086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (node (lf 29140078338053) (lf 9664299024) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940565910645915652) (lf 123157382692916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 774708755769425936) (lf 86321394720907) (lf 86321394720907)) (node (lf 128105521160357) (lf 9371900836136794882072) (lf 128105521160357) (lf 128105521160357)) (node (lf 1513271053890715664) (lf 1044920334828765192) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16175194343) (lf 130851279847436) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004497941) (lf 810742501865848876) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583670313) (lf 95668115193886) (lf 7583670313) (lf 7583670313)) (node (lf 53332287348761) (lf 10403086356) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310323415) (lf 140747555733526) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516147) (lf 95669054717996) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 891802896575283236) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 140753461313646) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 702645109854011416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 15033172022) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1130537662861443182) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 878287699444989976) (lf 25840603750411) (lf 25840603750411)) (node (lf 15772000427) (lf 8855148809891132719132) (lf 15772000427) (lf 15772000427)) (node (lf 64327135043605) (lf 1130485979237498892) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 101164599672846) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525703317) (lf 13087653934) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987412517) (lf 116558836432926) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008925627905638552) (lf 10403102742) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2089087) (lf 127554355527716) (lf 2089087) (lf 2089087))) (node (node (lf 972878684850667668) (lf 6641530507245635469328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056347) (lf 11543347244) (lf 2056347) (lf 2056347)) (node (lf 140752589652184) (lf 972868789379727398) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326245) (lf 7305793448880598712356) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p36097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c8e7c82f1092452a8e6c4490cd214c423851cb886a179c88351c9913a1a322aac555100d471e43f8804a38b19dc3c591c3a2d6150e31086f28a83150c2a085a6a3831a348dfd11d112946f619b828ea3771b248dcc6210e8546de223863d09f2117a2aac82f109211ba2a9c5530b2a15528dac56f2367139c2a851b18e4e194431551af89f6117a8d6c4750afd1f661dd87d8a35719a429b8470a35302443e4c87f0f91469e022813d0ed1445612591148fb309343ec51a5885e42128d1c24d07660adc148912f0d1d200e40187d1916e1f42455c015002206fa3ecc66100d60a421d7c8ab0fb10eae1d783e50755468610485cb08521e148308236a33f177423a854ca33b16fc2ea85f6a15b020c85650bb8bae17ea0e3c4332175070e0e3801d0385466e7f18f89070e3ce28ccce911d560e1c74d48af84a6013c13d474d829a063a3a3c73b165d1b462df85770bed1b363a686130e8d184636886110d99202e457880aa32f133c26380c70249465632f868ca3271954141450d8a1a169a8c8c0bf01d9463e3938744a31b1c9c3288744a317046401651898da6131a151c4310545461e314802ca30b05340e051838c221bca8c0c5990991227e417889e8f571eac44a4245841a10b482e824522ff05340ca517d8d4a1b3a8bdc0bf024945e62ee85a68ed302fc07847658eca186c3b4517786e223061f088c1117d055610681550b4d45d60bb9166a2e7095433f82a2a17f10ac85f51718b16163c26348d7889e16fc23345ff8bca09122fec5ff0b1617f2416c8d707c220c4416516f878245b6469881d917220728b5c6770f161d8a8b4c44f0ca2119c2e1851d20a5459e2e19052a2cb0c9419682fd01dd091e21882468453082c11451638bb617da8b0c0bf01dd457e108820b01dd45762748730916322f4458515b84ae0bf401651598f161bca894c0632251455e82e83d9031d45561d98290a2a710ac21d5151821e051a8a7c7c10f571eac41f846ea29b007c315514b8cda11be224846ea293166c2645147889201bc23848b3915622ca8a2c3e907f60c8a8a1c2550cf618aa8a0c291227f41b43e0513d8bae132289dc071222144e604787f98ff244de45e87c2a26b2264408c8b7102144ce3459131851e44be836889490a721fc429480d91762032896c1391dc144ae88e884ca2531124237808f224f20fc45d87c0a24b0bec1a351238a02231442ec8b910b94486315876f0e56169a88fc66f0d41230646788228eeb16f43ba87bb91821eec44185ee8eeb16f43ba445d888e1172235c44908d5447645d883e93df27bc7c882a71efd27be15f82b31ee90996125826493d701c403b84c893c727bc4f581ad13c51dde2048776a22f1dbc88b511b888e18cc22e51198bae17da88bc7290b4d44561c08635007e099a889c6330d19444617d80c50249443e09c81331d8d44360a6819081ef179c21a879081e703cc00980f6a2170824210819f046d442620686bf0ef5441e1068244a20b17643b687a3220710bc3c851018a7a1ef43f850ff995a1ebe3cb8cb08333081c2f784fd0431064e0c980150331111612980490ca60e7416e8280888711141f184428f5b003c3d787aca1fb1e1c87dc8cd11011f7e45c87dea1f310cc3c950f784aa0b6415050f58dfe196c34750f38c6a0992878c5190afd43be33a82a0a1b71914350400b8016000486d50ed91762252875d0551652035458450e9829a07123c9c76d0f2520864558820a1cf113c12980570059439632684668fab22f43ea48a79176229a6a9cd551aa6169a41dc87f107521be43790e3917a1fe2870c7270ecd437e0a78400a1bb05343ffc053074606523dcc7b90ffd032610880c8a1b718cc346909908bd21c64558870a14f0e1462d47eda14e1fb286cc26d0059431e86387eca1af1b4c1a650d58eda0a8c33d867f0f25434e33f82a0a1a3095415150cf82a606fa866c14d037d415e2e09056a197048c1a650c98836089a863c8cf110143160c481770059430e0b981830059430609190bf85f60d32113c5c3044d42f61ec9088848f17941068123048d42ee3b685e30de21e4285cc2550d020a8a85bc415088142d6209843ca1672bc41ec8bd8a14b082c85247d791561f5a451c8b7114542c63938742a15f22f441a50ad8d020a82431c8cf10c542ae3f18882a153419444150a7919e22fa434c88910d11ef63de8866a14b105411450a3907621fc3fe50a18826420284fc835117a21ba84ec81511721f923c6c76d0f19426e00580010c6611743469099906a22f444b5097902a22e4462509585f60d22849c60f0ec542463df88c8a11f032c3589080a11b19dc3b15079881641e2845c8cd117d4226209843aa10f0f6421d508587aa416a841c25704b21002840c2fb06511f8e46187e2a0ff09ac20b832282ab0554122507d88a611542d3507b89c614f283cc5bd0d721dea83bc2fb082e100283ac2070b7a0862839c41902fa414a838c5bd0ef141be0c28202a0db22ec400506b829a00b2834c20d048d419e2738522a0cb230c4605063919e1fb2830c8d50fe722243f948cd919e233282fc0cb065141761e9905b882210ea82cc4170649415e20d82288f7f1efc3f45055a0aa2ffc0698a32a0ab034406d8a5e844f082c0bf8226a0a7082c1135051816a080a827c6af07f6169a826c4a7098d) (ReplayFast.packedGroup 6 0xa3c4018104a5071c3c382900aa4ff12cc88d4f3ba006076c79d525f9df63dec7ba91f580d247d28ded1bd2295490e2ca859d099148661649004a403037c01651f5a29619b419a91bca3a71e9422151c78bb641a28dec849100e0a3a8d8c2c9055e3fb28d5d1190bae49fa8d1c67b053d45062df90baa26708b40e151318bca10d4834400f8fae003a879c5e520d143b688c85d721d906662d88198a1ab19fc3b1504f80fe4a0a467c6612345230e15a9140917b1984899483f8c5e20fa45dc661226122e633091bc916f083492f489380de471a448c25521a9223e3b8904e911b017492148898df64802443c06123a521fe22791b090fb01bc8fa487b889246aa418c06f2431092e12590f28433081c10c4233841208ca11cc209047109a6125826884c7092c13142678496099a10dc20704350876103821c842b081c10a4217840e085a22cc44708b1116e223845a8477082411d4237841208da11ac20904690a4e126829285170934145428f849a0a3a146c24d051911ce22484728feb20c43fa47eb90621faa415c8891055217e4448886905f222442f47b7905e1eda3e5c82f0f95129643f84a48f6b21fc3da487390fe21ca423c87f108d205645c8814901322e44044829918620a23d9c8c30f65212e467884a9033233c40c4851916e21423e6c8bd0f991ea645d87a88c1b224c30648799122183243bc88f0c1921d6446860c8b1321f42c4485790f21622425c8750b1120ae43d8588905321dc2c444e590ae1392252c84b09490f8641583e0904f209c1f0482590520f823d9c82507c1003e3d9800e8f631ec400747a98f52003a3dac7b5001d1ede3db800ea377192c8dd520f8416483a8f9c06923e54a362b5919ca3ab01bc8ea42a384aa0a8a8c9c253232545763b7915ca29701bc8a5511585864452945c42b2111440e3b69102a1cb113c87250578416415a0abc20f02ad1cc63b78730860f095c183478f8eda1e3a3c8c76d0f210a7e12a829e853b095414e42238416088a112c20b044908ae105822a8507094c141428184a60a0213ec25304f909fe129827e8537095414d4467889e119a357c7710d5d0de612c837889e71154279427b84a609ea121c20d048509261068248848308341205071881e41c2944c07f21a543e62f190f8a1ef01fc87b40f78eda03da85cc08321714a1e20883daa50b00b430e829ea50709540e1811105354a060d8802c865b041c01642918cc209349308290864f0c9c1f3832ca4ff163c266527d8dce1c6a93dc6f70d0d49be2c483e124de21ea8d7c041235d49e601180eca2670acc8995277822a051293ac65d24c21f62939c04b092d49c62c590ed8b1e1322238c65f08e243b48ca47e98fd20f84937c889105549b616b82a180ea095433d82a0a4d70dec0ca526980ea0b5c8694807905e201a91ac78b0ec920fe164923488e3112441f84710a560712898c2b3049a43d419b9130a37b0acc8de52518cee4942899c24d066e1bfc8995267a25e1a2a932c6a520991eae32f87aaa4c701048899099235d4986897868ca4bf09541518240a4bb46fc345525b8b3a155a92cc2550cfe0a72869c25521a5216e461885aa35f111c31991aea48b112492252578cfe438228dc1510b4d143628d850c88bf111c22f52558c621a32929c24d0521453e32f914ea4a31e2c3b041298252023a927c07f22e5493632590b0a497197c2375249806607640485247823600b2922c53308e146f6386868e90cf09348de45398a72162443388b910f1490e33091d2a483030c2d3523f8c66196c37f868aa47b04d404751ed8e4e19448f6523ba132465291cc6a50d8d227e3e5889f0d1548de44f87caa1f31bc487c52358e121a2a0d7c14b039e06ba919d13f0115142e28585a6914313042d344cf917a2282265c4cb0b2e133a3e7c8bb0f9d22a645b88a8a4030c5c31c84b7240148c64008368a40b07c4902480d849a2032917c0b9020548b63cf922b8bb217ea411c8cf10460f82914c42f0f421102913c14b039e13ec020816ca44b105c1d651d3849a0ac48e952238bae17d2910c7270ec1471e29991c6a43f190c35287130d954876300846ea4371f2c417884908db112423651c788920ad433691c724330ec48ea51cf885e4172436c83f117621b42b250ef80de473c8ea50ad84aa42b2294c25521dd1496292858d0a51480e0379202a39f473c403521788260c8a90ac67121c1471e8e38470a42711bc908c1030fa2210a907c5c304494836322920b8ce21a828f5c59d0b2e153241ac835117a01bc8f5480d851e0dac400c80d10011556336806f0aa9482651380b11541481e2ce854ca40b15240e1439987320e4c2005203a39a471c04a51d1a3a2024204ac24d0129480635186c0a3ff0e7c0c951fd8c8e12628fdc6470d4147e629587648bff17fc8bd51f78c3a187c01651f588920eec8d591d5238f471c42351f38cca11ba8f8c6012251222e45e888b0c1947be12a82a0916b22ec45a51ed8a3a0e7c3a451eb9082452a8aac02301e9025633591548127024c0008094a3d3111c01b845ea3cf07a487451e5819605228f1c66d225147868dc86c6a3bf04540a351dd8fc61fba89bd1371069476e10f8196a3b300dc8db51d7849a19ac1dd8290a3ab09343368290a1ef19d487b5141849a07441d891410125474e19a828ea3a3)) (q (ReplayFast.packedGroup 6 0x1532910d0e304cd48762f29106a433010c31a868b112e438c13292158612469a908c04308be099c27a926aa25f19848975001a00242e2904c66105720a3a8d8c06105724922899c7a7086e1e4a879c66d00de0cdc8de4ef580823bd2870c681022a0a7a807ca6d14de156c533500d8c6648ec93f500b868a401633d90d0865b05341969184a0070d148d150018246070a7fbd29724fd144e278872d02ad142e289850a9df701b492240bd817a3bea7f6c03d09663e0a412c319101620927c4c5ef1052220a7c1c4db109e2134857911d2439211603491f306724842403c2c90d1d19a62af8a6c8acb0c0c31540bd900e01a405e8565108a49a47be8f87092a12443348f7f1ef211bc319911d112a3d9e38786869ec7166c2d284c89e7b0ce436d48458aca201c0348f771efa12542488f7f1ef20b248e047a98a3a119a2b2c80708d202f403a85590aca1ea442284570a52125a422c5651ef2124c7bf47a985b63dfa2b2c559100e01a423480bd00ea1a1432f849708de012c4218845223a214443888950a5e3cf47b192691ece049c05b8f87039607cc29887a90ac93d9e05e92690cbe14bc234870f09ba17b47c08f871f1214c4653871509953d8e034865f08de447444a870f0d1e0b247bb4f3f8c321b1a79ec80700d2197c237911d112a3cee1528f158e1e1a3a403c8071e763dea4f1c6ad01820c1a403c8071e2a3dea403cf7b017a201c2438681215a01d416b80b3054a1c3c0998f791eee1a3c44b90af235e3c9487488b71e9a07544f14807817a01d434080b5100e0a7a77bc4ad1051201e058870f0266201c3738a70900f02d477b8065100d3cee2458f7c9e3b49fc2598f0e9e3312b44254f15891a3dfa77bcf7b090e3e0c7bc8f4d0cb618cc0f38f25235e42643434807815602c403a82551ef6114424386811f063de414f865b0c660cbc3438897112a42bc3e7927f235e040c7688f25017200b40b780ee8ac74afc9484293885e1102082c42d088102f677d8f750266158c05e8ef7092a124c7bc8f7d00d2452c42488070cda0cd414988430fa204140818003108242bc8db8f4d07763c5277bc56323ea0acc7bf4105a26604123ebcaef0abe329a2b1cf750fae158a401c51f03291a4621690f28ac727bc3488f7e835f19bc32187130d4102f67ba80bd22962114438856303f207b40f981af09263df47bc8f4d0a663bdc79241af83f211a40d78f3a8ac702f423492ab24bd02f67ba80bd092a122c0fc92191e3102f62b18f1d0fae3cec05e92991e3102f605e88029e77401c78fc2b30d213c7609981cb1e3a123494e92089e3b3f9c0998f1b8396482278cc69120093c567c392151f093c4e258911a9e23446c787d2a909b53bde27d81cf0ac93bd627d845a9b4b190c350483989a629c23ebc48d1ef51ea627a84670c9a194479f84fd202106be0f681f3035d0ebe3188686835f072c03385591ef63c949538f4d229621141d78871035e159c1dd85ed1f0e3e2491a84ca8a5f18bc383868682d70e7c28f40bd83da07cc7bf8067049a072c223852f01963d346d28f25008246bc27d814b106620e43d487d710e202f40b5452f9e9a3b442978f249007121c7bc452f808202ec259880282d7489c0b585690aca101c2d8821b0bd614bc42587e09007111c0a584fb0f5220cc22d4563854a02cc05a80a10ac61254246869f09261a5c17188031e1a3fa47f5813314e227cc53687110aba14c4265927124863fd45338ff3256e147a401cf191e1e3c5478988031dee07542998ae490073c549018f1d1e223c540e28767029a1c9c4018ef49e3304cc8fa89f31fee400c79d81d521d23d8a401c52509f6076c56e45638ac6200a78bc5bf0a41200e1528f171fda47d4802848b200e0cd40998067016a02cc78c8f671006199c335900b201a48d480787110bda137442687cf20da0414145822d033e278a401c133054a200c4f981a114d93c667f68f17066a04cc17380a1016a02cc2458487200e400478c86590cce19ac805900d23ce48d48708f3d201e149427d871114ca1b9c51d4f199e2e3fb415291331005158e8d882a50ac64b14032869124423fa22b1c2a50916121c9608f0d1e2a3c440358661117618cc8898f1924ea0a4444d86791e3a21c487092351e363c7c27c85ed0ad206942b1512fa5261c3c89751b185ce0a9496191b1258b3c34789870f257e1a3a8d8c6911fd21c3c034865f23614b0e05082a50916121c9618ef71e1a3c54788866124c6479c77a52c3854a4b067ba8691a5261c3c8368690a4bb11bc37e925ca57f225495ed11d2295470632f846f0c66470295dc5e720d14ae60bc8156a4ff00f493f52b78e4e494295ac63d08bd4ace19a828e8f631ec408152b18dce132a957c5970bf5200e0998802a55b105482952ab855e3dda910c65f0e1e46c623791bf0d1d030e06180ee9ff319c49104fe7a3623fe41598fe68f631f443d852a990a220da348c8950d1f1a44300868ea54f3dec7be85331e9937866ef8de10b4d4a965b883c916d14a8e2f28242a54312cc22e521da43a117294fc07303894a767f482af1fed4a6e00a81c4a43348647fb5299a00a0acc7f45297a1324a42897d12f25214a5694886330082225c857845ea25744ac8a5529380ce0cd4330828ea52318cc345528f8cbe1c3c237912ba2561372401c067066a) (q (ReplayFast.packedGroup 6 0x51a6107820b1a1a3444681863904fe0a9416882d305aa342465a8d19006e018c384865f0d16225c44e90af0f92117c04884f50396075c0c88cf8a8cf348468e862f07d20fec194820f07e208446828349066e257418a8d0304a600b42288d1128cb01bc45e495d841e08444ae895b0059518e18a8d02a8c3068411a545f81b6086aa2ec69f05d2094c01682750c554ac623a812325611aae3b886ab0b4d516e12b8255068d51662e180c7017e169c1f58228a8af16c49c15455837606f4016545389ce15b4290545186020d32a27c61b0c1e1d22a26c5b12869512e2f081b7048551262f081b7220d511e2d89435288b42ac2f754438d2611ec24b54418b3a165c2a8543f8472431e86385eea87b15bca0c543b919a418c21493fb04721b4c07c84d0a4b7177492d84d0a873139c2ee84750ada50de8cf854f0e9e066c8d054358816034410d5433821e120426554318d9e1c6aa17c0cb01f20512a16c099028d50ae0be83aa871f425c1c75429815e0522a13c653050516162c284ad0a0550962ee848109a10d3e378834b869e0fbc1a5542382fe483a9fbc41927ed508608a941f8dce0d323cfc79f283b1b94a08541b81f208eaa0cc17f0a41505e3ca90baa82b06e410054138c920a0aa08c4330f21503e3d285fca81b1cec1c6540b885e10eaa04c16f280f13bc0ab54058856421a9f1c5d308521d649f1540388220f5421f540180f60a6a9ffd0ad09954f6e9ed88c4a7fb1b549fdc4290ba61e1a9fcc8150715440e2ef9102a7ef05f411153f58c9e09fa9cfc159273d4fce2159084a6d3102c9b4873b0fd6232c9ef45438c36150a9f8c5b90ef54fbe2e09118a7db0a541ed53eb8b8248aa9f4c07f21994cd63969334a7cf104421f53e588224dca9f1c1ad0f12418411d522b8f4648aa86bc0f921ad4d7e03f829aa2cf425c1c5482f8b8242ea40bc5bf26bd204e20a91668b0f0e344098817104620bc2c38504a7c30dc412e838aa7bf1afc2dc877ca21316e488453dd8baa17ea9edc85d0a094f1625493c4a7b31b14361862aa7af102439d87788a7b21a429e53d584d60dcc1d253d3883603a4111816f02f6025c057915b275d4f1e07393c6a7a30bec9e7c1150de210cc1a653cd8f2a17f29e5c26b07494f2636a8786a78f038401653c582160322280c4ad0a014f0e1b893c188124e043bc53bf903a1fc29dec67b05394eee372843306924ee603d834ca763106c9d853b78dce0d229dac4eb02ad4ece3f58860a76317049ad53af81d2088c194832302f64eaa9d6c3232757193c14053a987b2027410053a7881e16f4358877aa38719dc8e153a588264dca9d1c4e70a9d4e8623f862aa73f1ccc1d4539d850e0efa9cdc57322314e660ac83a8a72f16fc9cac57922314e4e03d802ca72312040dc8552a71f184c9a9538d8b824e2e3d290baa6cb10c49b2538988521e148308238a70f0f6485653858eb2329a9c1c15f04314e0684b838ca6ff0eb49bec3f506494dee21d937987de0c929bbc42f0f4611029bac18b20a54dce2158440a6e310ac1a645098a12169a9b7c5c125594db63ac8784a6d70dc4411437f86fe0c629afc5d526bd4da620285b301b64d9e0b3821ca6cb04448e353638b7e17e29b0c3d908854d7e2b585f8a6bb19d414e486990d2235213ec65304f94d6e07482288fbb1f8c3ee535986464d5e17f86c6a6ab192c3a293538c421b1a9a8c5190d994d3e029827aa69b192413e534b8b8242929a4c5c10451449e030866d0122449c23952db8c824b6a9a3c649268b012413f534380ba04bc045534183ae4b643fc8092a0d701e4835533f8276024a99ec14d21cd4cee336828ea6734b6c09a9138a66f1f240495335829e0de2999c07b20154cc601a813522724c42997c13701254cb6330863525bd4cae44e868aa653013c0a452b589fe4ad2801c07b20054c9e330868ca64b069c3d6532380664a72990c04f04fd4c7e1c08262a63b20143e4808ea6370af431f838701164c663fc8266a5e7014c97952118c82484298bc5e120d1476e02691daa62b01fc8f743a180a60e8413d841b0e994c4e029865307460a0229cc5c909c614e2988c63525b54c3e32a805708cd4c3604792c18f924b02985c65f006a18d444f5309860e1002356c6ad060d4c1e31a865b0dfe4b0c96d4129806201740945305829a0e6c0ca530385a242b2980c0310cb604dc37e889f913e023a97fc7c923914bf618d8400a4bb196c92e52fb8c824a7297cc64104ca0c243b452f786260da2294c2d50a51228625d88a090cf199c43352f589b621443e252f385be1924978c39b05014bb61c192eca5df190422e52ed8c7e099a950c64125414bae332803125d304dc89452e7a27e0a3a972c07f0a514b8e340829ea5c319940318031026e11bc893808ca5bf1c3c34552dd88ba426434552db80760c4c13252d980824b5e1c08266a5ab14ac23952d380d60ec4929485790ba215a968c653050148869108896a59f0da489ad1350d1d4b362c58550a597105c84052c98366055a963c0750a514b16324827ea587438c44b868aa5832274347517989ce45e295bc5bf0a424aae2ca85f6a54f01bc3368866a53b13ec22f5299a57e1a2a94bc067066a198440652758caa0a02935c4130876497e1f78328a48b195413f486d9df614cc436523b80e607b405b52278bba) (ReplayFast.packedGroup 6 0xb4686802f00a633e4a44933f1c0e072ca45d47b19f952263e187c9215e227495a923f25223494690865d0cc21a946948d050e4e450a4b5c20f04223444a44865f00c6439c686803712d64a4271bc0311c6d52266818d112617018c9855257811e018c6dd51ff8b4a166c2634845817604ac4224f678986050a6cec0692425356615f931092f7151492b468d841e0844346897b196a334c8738cc9057e4c4487188970422083c8738cc9057e3c524bdcdb50596083c105821121ce25ec6818635006a3c5444b889d21c61f24133933f06f6072c0e981d919fa33e402a874c92f73564108820f21ce0b2c675820f041a4cbc0e581d312f53566165931121c6522a66bc2cb1a5237bc998930700c601747408e5b09863562346c68d0596335c675c7c9113a3c5266bc68d0596335c67590af291533ae16580370c66115c8d7845f236e13d46d78f67026a4cbc04781cb19d601841058e0f23fe3592675cf67026a023c031932f03a6072c107821104aa33ac1688d9d1ade0164a444d9d841608346ce4f67841633e4692839f0326072c0f4809100be33f2675c20b041a04d4997808f0396074c0318ceb1b3b4fa40c9839f1b3933ae8568d6e9973083c105805303211a3666b8633196a333c01e868d054a0afc1598cc9199632e48d791b7197a4c4c6754cb9a1a633bc32e90af112e3d9a346c68d0cb2196c32e866119ce33bc66590d321a24ccc168832f1972332409583130e1e4b3a346c03d0c66083c105868d24c6225c65e90af21c6117c8db92db09ea33ac664839f00a6065a66bc633041e082c1648cd70d1a498c44b889d215e438c3e49487196a32f401e92db08be46dc66484f519d6014c1d1819699af0b2466b948b912e3c5266bc6610cbe0b241078211215e438c8d7870f0d1e22743e49487196a335c6658cbd25b60954664805329131144016548783ba4cfaa41c6a5228551f62278451093905ae107820b0b2616840c8816b031d51ee107820d0a8e0702a39c65d0d1951be1fd83e923761b34a36c2770645461e10782110c4e461aa35c387130d519e03182c128cd51a615a946783ba02422fac5f50bda27228fbc20f042247daa31c5a50b3619bc33984c69e1f18643674e7589f62eea727c139096628b271bc2cb28e923864708dc89c0f017c0e6808a91c30fa41fd832911c2393c6628e07009636d418b8e369c0f32d4025804928ba381a733cf0f08b9393e6808135062e021c1f483fb065212d40a48a2c9c6f12dc5ff4e07a8da2ffa6f4c45d1a9f44dc04748a5914a20ec22e480fa1c6203a68ec8ab1b11338e107820d039607344bdc1bf1b0525ce2e6943e92d748dc04749618cea4342489c33902560da2470c3e907f60ca410783f10422244c470825304b6439c4b1802d12c225ac18b94691a423414a3383490df60cdc68c869f12f525ae22883fb04160fc468e8e751c6e393c4b583491c0e0cdc4b980db123125ae332803d054a0b4c16a8ce31cce04d4031808f0dfe48dc94849619b920fa41fd83290422083c470896104a600b412d891307e251a41a4947b28c5238648983e907f60ca410783f104225174470834904aa25ac01648e1a8ba25841078211041a2574a31947b1cea37a419b83390076381c6a78255024a00b4093861d11c20a7c73382a528d5518e4ae820f0422347469083371a0a0954016844f28d95176a2e94631a39517618983171bd1354e6a98339066a382a6a9c5a50b36164c2d08d37066e354a489c3e907f60ca410783f1042251bc489945d068e51f4a39825321ce00b422894831a0a33d48fa8d10a9070c5ca43895ca8e70fc41f483fb065251bca2e83471226083c1089483062e51cc4ae802d089e521e4b084b7290b37dc19a8d3ea907341467a8d03066a0c544ae547392260c5c1f483fb0652244ca2e946f28fa251c2d2859b09922584a39946ca8fb51bca3e548188a213224b1c20f0422258aa3fc2a528fd517648983e907f60ca4a37945d28fb0a94a3e947f9a0a0a9c1598d03258a3462a2ed45d28fb0c5ca3dc4b512c151761078211041a1c2ca3d8d03062a2584a36844f005a18a430f8625128e2594373945d01660492a3dc4c3041e0844106825321ce00b4a36894f13361b9c34f81250166126aa3cc69f0935258e13f82530c2a00b24b0c20f042225844b1802ca8ef47242499471a8e20a9c15e8ccaa8e337641588cc8a393472415f82b31bb147266f282a71c05244e1f483fb065251bc10782111a3a381c8e4802d04a637a418982a7128e51c471b94731c9e19b468e82531bd20c4c4a3820b122600ec4b080d311be44a40598ce2a8e7121c24282e8a8e30fa41fd832904a637a468e831309662582974c0b305d147261f483fb065251bc68e844f1c6e4724a388de8a393381c2288e4f0cda113c71b803d0c2a09fc15291c91cce0b849748ce2a3930a9470384511c9e01bc336844f1c6e18cc8e4884708dd472633691c8a8df083c1088255005a113c228861528de347471b8e4f007a51cc6f4827f054a0b4c16a8ce31cce04d4a3ac65f225151ce2278e3728e30c4c2598962a8d7113c71b8641062600f42288e4f12920b6ca358ce291c323842288e4f057e092c4a487fd01661f246718063011d51bea34844f062a258ca36c4b509623432a35c063267151a630a8451089e51a418b84b512c5)))) (q (q (ReplayFast.packedGroup 6 0x238c016804b1a1a487c8978d1891c70fc41fd83471a0a33d40998335028a238a2b1c94f08d20fa41fd8cd70646022c470856323fe34b48e481390416251c50fc0ad014e27e450f80db1435251e8e48139041e08440168da70626237e4a380b311bd351e1898da69a5b23841f483fb19ae0c8c90f45639a0a340c15385628beb4afc9964563841e166c2c982110ac63434326804b005a124431290f31a2a1b2c69087150bea34b22b1c66d21e6348490f8d190e1e158a4a7c3e907f6335c19188e1089e006430a86230d961bd44a78d0d1a0a51fc33690f31a42487c2b18d18929f351c31183e907f6335c19188e10c2a1b2c04583f1276e253a6e0c3131bb9253e22784690b4a166c108820d024a131c90f91c91b6a12cc059894e9a8f1694234914899af022c6808211041e094c024802d21ce36d409c85930b4212cc47480b3129e36ac15982af1b8636bc24a92f30a4237046af84fb132d334e2288dba92930fec1f88211041a04942618348928f083c1088947129200b2346c46923fd081615891e281172384102808b0d1a32f632191ff0f9b1a9406ec7130d8d002601e84db1fda213c00487cd01b932d61528cb492d738ec4b58d3e996b16942cd81af098d25ae8018df68f5b19d4350468d9a32337c725813b041e084434694971bc91a360318031057a47c499c408b840a022c6e1418d9a8e25aa045c7ad11c20fec1f4864301161a9438981af05aa387a045c7ad183223841f483f1197a32d42448593090a084410784510f5a0954016802f11c216840458d091a1a345416394870f8642bc8db8d2528de4d540c68520811732d409d8489090a084410784510f5a0954016868111c21a3471d8e150e0a0b1c66982d5011643845124cd387f60fa46f9468d91c2190c1fd83e90966334c731868d0e0a2f0416a83231bc60c4c5fe4cd3896600bc64b87051c4a0b1ca4387c3215e4a8477a8deb00a635e265ac48511c232d46738cd30e0a12cc66b8c969be70c8c3084cd787d20fc465ec7190879306616c90ac8f5b335c60c8cb50f5a23843218451041e164c2d082111be61a94389900b04a6439c0168cd300a61b2c2598cbd091209b466d85211ce9402e47087ad1be61c4c352864307f60fa470fc3230d9537ce66b8c1919961eb41fd83f10692339c19b8705090a32d466984b317421a7c6164cd79832332c65a87ad11c20fec10783f10b26168410882a5055e51c466790e725e612246698cbd0a42336c25984fb035e0d246738337185130663d6820f0b261684108813b18320ac416394711a0a37cc87392f3091237dc2908d651bfe12cc27d814914b5306609d87ad11c2190c22883fb041e0fa41088cd71a0a018460c8a85011e1f0483688671c3e34827b3cddd0e0a4bda71bc0612466219a66bc13b0f5a2384321845107f6083c1f482111832335c70fc6a50e261b2c1918253005a09b40d74cd780621144107821119ae094c01680531c3e018404787c30f8242bc83688671c7635e42598ef50912398a70fccd70422083c2288253005a014c7058df71aca1c1425992f5012607642448dfe99af00c466b8df71bb24b6c6a3d0a32541335e0188061011e1f0c3e090e320da219c6f592db1c75306624287ad840a0fec10783e90422346466f8e03026a0ac460c8e6b0f5a38cc87383231bca0ba41898f6714351eb660c8e6b00c20ac409a80310966023c3e187c1215e41b422e8601110e1eb260cc061056204d4587c031263a219a54fc2c71c3d2a1601880371a1929ae1f483f1087525e6332912892eb0af41638dda92d70af496d47ad8986352a346c2a50d4109c605d92128117014c6b58135006238ec1fd820b07e20d3469f80bb00ba0ce44bc8ba7161e25d41388c1902ba057c3d687c3011514e6731923f1c5d08169838cc505961a34470820502762a1468a870f12d652242348d030c6a00d4a4587c30f8a1f248578851113a1a2c32d865d1a42335c2a284830986343426e84db0286117c2d584ad0a7229aa542cd472932351c470864f260e48e4108820f1a8e439c34284a1198a04ec6a3870f0422083c1298451005a014c873825b260e0b2c470820b1e3a35ac71d94930cb61a2c3188e3f1c6e1f0c857900b150a2a7c0a48a24953f193c138826d0d9618842bd8748950b2a7c5698a8504da036c555500b83960734a474e3780624cbc70381cb1b3351ec6c44d47998a04ec3468e372016369c6cc8d46a60f3314165868d11c204eca46803126225264a3a900b859616942cd85930b423784998930700c201747298dfb2016350aa4dce2b26163772a4cc685041e0844a4bd0e709354c4666288e10d1a5234342820f04224c446a38de321ce12826a3c2cb26624c1c02e8e630986351a988c8e10d1a3314a468d991b4e2384662868d291a4c4437a813b1b321144165820f0422094c873802d00a63c7471d8d6b292643d2a4ac6210d9d524e0188897113a42bc3e4932f1c0e072ca47d47b291d524644b90af24fd4c4637a813b05964b04988548f841e08446c190e724fe3622988c031265e04a404781cb00be51eca474d9985964c4499893070ffa017402f87c9265e072ca3d8d99291f130c697548d82761bd41658d1512d65224681803529161f2444e86f505961a3aa45d33f011e072c02f948aa9130b2c4b58451041e0844129864f21ce) (ReplayFast.packedGroup 6 0xc40198d1119fa21f46908cf928ca230c3188d0923da3492660c08b00b604ac0b5808f0f8241b4904833702d6198409591291ca52c3e045805b025634647018b0f1cd52b66045897500f61e040958ad91c9634647018cb58062081256cc16b15b23724352812b196a197c8948a850c9a1b1a65ac16b0f02022c02d812b0e1e32d243eccfd1a0a21f46944ad995b200c46804ad982d604ac045805b0f0225d403d86f5196a2b641028e02996b392c688803126192b6632f812b02d644a254fc66d110d25d63c08f628fa3380c705923f1bed1e0623c808a82d73724152816b196a287c56c883b0116020c152816b196a2b6441d808b143e01ec65a85a50b361344352816b054a0fdc2d08a1f0cf61e0498a82cb057a392c6a58d931bca018c097864f1076022c68c8021002200c405d914305020e6c1ce8d730e62073492c832f02061f443e2808c8f030b2c54f416b92ea19c466082a50c861e0441d808b00b605ac662812b0b360fc42d081af2416237c7b386f50f221d9423e854f091e0ac46828dfb1fda37da660c2a50f0220ec0d7808b010216942cd807909a125d6a31897507ee16843c082a51076022c00892c50c860a04010816b04a61a84361862b0e621cfc9878479093125d615285a50b3606bc660483b809e20ea3c0c16b054a16942cd83f128e219d44ba8cc90576333c87b88df19e606bc6738f670f221e04660c489098d1e066778cc10b3616842a8878119b525d60b59471054a0af44ba867511be37c487b8d830b360fc42d081af1ece37ac3c88def23fe12242a887811bc5237e32188de9ecf0fec1f892591b5f4ee486947818a6a1e046554cb582d6331256ccda7058a370a48ac1e7016d20ee327832104fd05ae56c8dab00ea05ac152808b122a20ea56cc16b055e36ba0b5c2a502d62b6465a80ab23ee47ba65accb5091a28a265accb51451334e09e808a95b30a94038807500ee28a42cd85a515b105ae15285a50b3605ac7b3807100ea01dc0398d850566334a7b3c16b041e08340df8d7e922b0c8448a4cd39b262b660d784d082d705ac4f5c011008a022a138c20f042209c20b5c9eb19a63d9c0cd82a50b36168405b808b027a428c8e4848d092a153c0b58ad9054e02f2851c5a5041e166c108825512b9334e7b389eb19a60954a3b49eb8b4a166c4f54f67854a16942cd864f04fe0c847b3500b8b4a166c7b3c9eb01152b662d085930a42166c0cd854f1bfe37ec6fb8d650a6613ec0e78ad8846344dc924422f845e08c49374f1185620cd40e883b1268644fc1454e7587f60fa4105821101de03cc02783249c67083c1088255010600b2715c641008644e41324e2581f2132270fc2cd03a2024a6f9c2ab011d370619a8a389b43174c11c4d478c5e0ae43454d2da9221a1a686c5bd081e1dea681c1ad0eb2368266bc08325c52e5682a8a069453370c1598daa943f0ac41658e0292e316942cd84cc91c70cd450e47b9a46e20fa0b6c3372462219a007c00f02d9158e0e98533224d04ae0458d01025604d46998071198909c630a86170059022e045856304aa334c10782111a0209c415282db05a6238c3dc8e331bca25ae259803d06261904470c265214611723dcc5a50b36164c2d0870f11c249fc7fb883d0cbe1ee46ac8de091c338ac6ee865f101f356431a92c284e328a44b88563101e19ec14f832f1a0204e4369808b04aa334c14288e11c5625ac32f806904e12386108820f0ac60954470802d101e400c68081390966051447448e192e21c3c470856301160954669880f035e340409c83fb07d201241918f1d143d28a64b888e10ac6022c12a8cd3101e06bc680813907f6083c1f4821108a200b40248323143e49fc41e87b91ab2369a50fc0490416335c50f497191c2158c045825519a6203c0d790031a020fec10783e9042238cc2598f6308a200b402483231bca0c4c5ff495da90200b2407c08b0ac6203c2d2859b098e0954107821111c71144056802c901f022c2b182550b4a083c2cd8211101e0124514480f8116158c4ae88e304aa334c1fd83e907e20c8c5ca804723fe4b8c197834d12e204e440781151c9d203e7198ddd1c76335c7b3880f1ab125c64b88d0c99af38cc15f8ddc972b1694107859b042228a6016896388a2131a471c30911c62456024896291c7095466988e3041e0844346891508a200b4017804712e204e418984b31bca4a0c78849719a0634646908cf9057e1c3c32d929509f6122c68a495d8b4a022c2cd848d098d238e6e08d0c801312cc00448df8e321a8241dcda7057636ba2b1c08b07f60fa41f88211041a335c191883b11c6158c1a491ff024a237c24691c891bf049c46f8d471a01237e514895c8ac720ec2b188de922b16942cd85930b4234441898de091c720ec2b188df1b560cdc6e648df898636ea41dc3e907f6335c191808b11c2238c48a8d53243e47244a7831312e235643fe883b11be49fca4248df8272012c46f8cd292e3352c19a8e02929f376419a8d34922b238c1f883fb068e0fa466b83230416253c4ad891501b625c2514ca29014a2e52669c20f0422113c025802c929f238c09c83fb0ac60fa466b8323011623842d2820f0416166c1088cd3005a287c8e48947a43e1332471c3fb0ac60fa466b8323011623842d2820f0b3608446888d0519ea340c22882a7099a)) (q (ReplayFast.packedGroup 6 0x25c6030920892bb42bc87192108f5301543d4494f8c5e49ea4a5c0430c82117a4a4c073029a079c0e249479d1e0a9c74648e7834206945b847d1841e08443e848e18a8a1d92461c64b23c10a3e933828e85230ec4148488d80f2072229cc6331179050e0a1853919891a361ec82e48a7314e4346883d80e2334a346c53902d6026c4f585a5041e166c10880b312ba0fc412a945b129636ac19a8d328a7327ac29c915f011514e64f5853902d6166c2d0807700ea028404f807100e6153c346915f02551a361f883fb068e083450e89e5141628840d08d85066a34ba335c6410d1914e629c848b0a7227ac805866b22bd1a3602188e08cd716942cd813d099114e60a18cc487a3010c3208264870301f44a4414387a2050c1c0853902d61144719848508f219ac4a48127118636d42288e330422083c01682530d1a00dc04787c120da219c261888c8d1b20f46fb466b88a20e04719866b00c2017469b466b87e211441c08e3307f60d1c09d8211041e11e40168253230e050c29c8dc9090a05ac346871311ce34fc6fb8ddd066a00d44bb808f08ea1c443e08e4720da4944959866b1c85239e0b5838108a238cc29c8253107a00dc04787c120da19cc105821101ea0c247158475129e0a3c33587671bdd20f61058211107a3762346c13b0d1a223610582111bd638ec41ec9751c551a3610582110e0a25d40b68dd91c5637da0a1cdc90a7216942cd808b0d1a01f40a19145128d1a360b5868d011604ac02d8dc90a72190c6888031011e1f048368f6300f637ec43387cd1ca5050e0b58381011604ac02d80210a72021c1fd83f11c66020403e8485068e050c542808f0f8625c441e8d0519fa33d47888d08907b083441e8df71b0a34dc22384b30176239c5099325149d20f6587883d1b12223469749719b920b7c0d78970961f385469d888d8966370241ec3b11e2234fc2598a4e8d1b20f4346487d85aa20ea41ecdc907ee14e2410c02122991f1e44681d723521ff21c0c38107a3372465e8538870300440458539070212240308673009e0134028802f002e004400c8dc90c8605ac1e887c71ac604ec0478e2b0f820c248368867243e35e23e3c061009e00bc0b58dc90f8e1f0c3e090af20da219c09d88212646378c7318e2b0612487a410c04f1b9219041fb8dea8f8f04ec04743f78c861f321e8c06102d637246b58ddd1c5e20f409d92491c6e4c6c3e08e3b1c7e41b4352862b0e4e390c3358887098634fa1c0c13b0a720044045804f1b561224028802f02d621f460c8b0f03b2024c3e187c7215e20841c08e1525f6376a1c0c01101160144026804f07d20fdc1d2802f1b920e046ee92b51bda0f4438c935487a30fa41f8843c870305ac1c083d099831c648dd4b0f9c5e378c70d8ad98c824d02446c64125b121f6008808b009a357a41ec1d91c5e072c0e68d988fa3094c027802c8a7314e46e14781825e023a3a4c061117914e63a4878102d621f4446801100a2013402787d102761c3c41e84c315b218cc587923f252235e432e8e8122e60cbc29c883712f720441b54539a47e4ad48d78e7d12f614e2587c011041a225c44e90af21c61f2422f808f0126017c0e58b0f11563572587ccc119c52b661068ddd1ad618d471d865b0d1622743e480931c0e072c68e483d8e1e014409d804f009a11440b58dc9107a37746b58d3f0c6a017404787c30f92438c44e82670d160e1c32e865b1c7e390c56c8e3a907b1c3c09d804f009a1144043816b1b92082c41e814701e60c2466487c30f92438c44e824b247e4a446b1865d256a2c3a664c08f00ba34ca41ec20d107a1f2c047809300ba017c0e588ab1a5d33060b18266961f37ac6f78ded15b31a94393864b22851f4609d8781111a0134008887d0e9205ac3e8808f0126018402f81cb1aca3614a3d81d91bfd1f463c0888d009e0134028801710fa1d240b587c9113a2b6458787c9113a1f0c857845102d637246fb87d11aca1c3c3528679256a4a44707865d0c96384c393862a961f05ac3e4889d26592b666ee8dd90c664c9a446c74908a238cc43e878102d6082c10880f522be0c24093888d04961ff43e4808f118701846d5488da2be049c6e48211041603d4190830908a238cc0b58dd90e1e01840b6808f1bd61f04836888d118521f63a484510f0205ac6e4820b0422000401780351c6604ec38780f506120c846ec816d10fa3c7c461c4c311851d263c080871b9247fc3a4802f006e00d4019820b042203d41908ddd1ac619342338517093d1d263a4816b02762b643e1925695b304ec0b58dc90b4a082c2cd85930b42084487180f506120c841258ad91bc11d266e486a50e92013c008816b0612039c58790e30496369a587cb0f1082492c6dd4b0f84220834031806100ba37ec6a1834502491d26027804d00a205ac105820d01e6049c3a487c3011e024c031805f039622ac6c6474982d6372487187491ad6526c6ee86f50c6a099c36583870c9638fa3a4d0e3215e05ac6e4863308be13d456c8d6f1bbe4ad41338e5706f6058c32580930e921b2c3e487270dea227472d865d25212b660b5947492eb0c2407a487d8416084443e8dea9187082c1088d3510fb0c8407a478182d6022c3c0897500f62b6443e8d051bf64bac705487d82d6022c4ba807b15b21e04587807900b604ac3308cc1150a) (q (ReplayFast.packedGroup 6 0x521e1239418a0ef331c7529077057e0e4474d546d882e51cca3652b3885236843f792b3166d36be3788daf21f1521620b8441283242543739419212a1bc43d352b3881e4acaa36d46d016d52069459418a8ff232c3be431d863a1002a3dd10700f241a2a3bc417030e03ac1115475816e51cc0238222a8335064620542d917e23346805419a8320f4ca165473808a02daa37d18b048151a666882c919c151963f78236a8c750b462054618e860e9aa2fc073037d516e88f86a128b319c43c9543da22245ec194542d86ae2f42a0fc4750bba131aa0cc41708754fc63a183aca5ef177497b5325a2da4c929adc4250f2e4d6a9f4c071016e004c09253df915601cc05b44f389e6169a9ebcc3f0f2e310a9e9c5d1085234040d692d8a7934f2415b82b51d494f267c882cd1d394ee67e28fc70dee3f0a9dac6130d414e7e40c87e09feb0f345754ebfa0363afc1608ff4a5f7179488392fb20d1150e33b85430ec54e4e3a78788a71303e4a0f4a2184f22882150c34d05420d1a9c1c07523dd4dd68308dc2a6db0bb4173807522e5401603a9004a6b71b54747906127f54d562e78dc2a1970bec21890caa0f7157483d5347833e0f02996d3bd26594d0e2e9910aa68316e425a877aa67749649de90b90536500403f925aa673490c2a75331a4b242e414d807f0aa54cb685c940109954c960d287590785471e2f38435238d4c7e1b9814d07494c761fa83aca1971b9c865531b8e9e3442988d18b20d14c2e8ee8e8ea60f09ac19352fb8362462a181c30322a94bde8a2854ea5eb11d424c47918dc61e42977c1f1220d4b9623a84caa5c742b42a952d9a0c208da961c25922994aee37280f6a1af4fec86b8da0a56b424450e52b3a0ca1f8c2de8a1d0ef6032c35892caa1831bc486052818ee20bfc2004e8f8ba63a3a5eec1b525012c365ee8dff16191fb63f6877c963b2c745f852a183624ed28c5c11f23151e462f18790a53b1f8c4f58c94a52f0bbc19252958b7a1dea949c42504714a3e0278768a48f04849235283841e0dcc83b527b8b7a103c9338218823b15d41004117823a045a937c25b0749386e07e84251c353bfe77f94011f15499e8489070a4af420c3154b1d9c0e2c72928c27722c149168bd80110ed148ce82684cb02320c1a918c07f053d484e2ae8c9ea4131d0c1d451ff82ea061c01651f1828604ac8f6c6b11ce9478e27f9294a3c3515488351c98d4a0c928e3c89100f64aea8ddc0cb143946a66568c0f1bfe2cda2b2c3f507ce0fec2b24ae195c206b454a4117822e00b28c9c0b505d931d60b8802c82ab441c0aa81c495932b2463a81a116d9461e1ba8730938b0e9c1d4805304fd270e4e189c50c552fee35c8bfa964f16e42de8b26a18310cc8605155894e1aba8a6c3730059452620b907721060dd431551458b3a131a89cc34921460d32880c0510941402e829900b045115968418565080143ee02792c4a1c301ec86950a380f647ba805c04d01e13d9e1149053009a1da278fd11122f641fa788c37508013a3e07e82389d1b06b41194e8188c21d0432b4e7d8c26183c3b3432b86560eb2735c40121060bfc315496388a6258a71fc4171c7d398e02884669cb7008c0e24e578d6e3f6a729c0750535392e3ca81c69c8f13a42934e43818a0c1a71fc3251c770e442004e378bce10d43c94d1d8b863472719d07102b21ccc2924e2f8af6506270dc5d10471385607e8e13833e08ca6a1c4191a85383e0d685d1046d2c3e20b826b161e0eb2705c6b727e1381e2de94349c0734d413f8049094137fe83c85bd212250d2195c3f506551cd639a888a9bf71b7436f862a9bef10648294df18bba13326f7c2fb064937b623a85529bd71b849e94de5856238da6f1c0611e213786099928e9a8f19846a34585841651622c0c5810b09377e03094689bbb0afc9984ddb85664a5a6ecc2d525c9370e21393c899931724664494f8cb6253a6e0c63128e5063601a818c9b77139ca1e4db5821a50b26d5c5d128c1369e2e993889b33101c9c14d93807e4c7a6c6c2c52615362601d92a09b0b010494e4d8382a607126bcc0672565139622684e4894b112c2524d2188163482688c5d31a2134062118d00943b103c50e4d7380864bba6b7c06f267535ae2da93d69acb010495a4d6383d24fa26aec40d27bd352e20d935a9a87170c9ba4d3f85664a4a43dc06d10f534ee21691c68ccb1bec33283390d461b6a69bc415044d09262f28248878b193c1e247a98ca21ea269ac057248934ce17093469a5f015c8c94d258852418c4668d249a5310b4a244d258ba6344411b874f03361542690c5bb28bd34768298229017e431268cc1890455345619c93fa9a2310a43c24d09881e16f43f1906504324e7c8384d058b6a058420782189a03173c9b649eb8b7627aa124c43102460922370c0e927ed0a5e14b86e1212933f62e485b10bdd33e668b8d150b4d33d6880823699e70fbc1f1832499df1064113400f817600e40074ce78ba2068411b4ce38bb61e942fd4cdb8bca334e0899068999f17bc87d87849993156c83d4cbd8bce10d43c74c198dc603da587c3f507ca09ac1924a8586920d3405f93929443105c9be83a6943b16f410d497792ee13324f5c0d3043525de8bd807d098d0f7e13582ec878b013c190828287870f141ef83c292eb013410f915523b5) (ReplayFast.packedGroup 6 0x5432a06c4072a1e4274a06402f805e32c2397c72f09de0de28dac19b236900be0178bd0a9ef1e549d2438b86e20e2a395c7650e56153aa6bc4f10e614fe69fc94490ec9531ea7b8c7ea94304cc785544f82763aba9fcd44929ee3f929e0cf0b025e3aba94ec76f06ee100293cc023002a03ba124c02301dd00be0178b0d04922cdc209927926e5435e83188cd21ad49e63ca841308564e245c64ad189d2148a124c249166d0bde39d85b502c64f02124cb0d005e0a6462f820708265014215840705ee1f84a8e8c7f08460dc412442f7880e27ac17b8ad0971f101c17b8ae896cb173ca6b402f805e32c46208b65166e101c5c78b8d1d1e4a743f751db88ea127a8d4c1631655421ea8790911ad51ce6129825505cd00be5e8829918be00bc59b4737808a03ba1dfc60f0de500be586841305f2547401742f9885a421a17bc15f20e9068e216819d88261102017c407040e2f9c2168b0d0826049c6208c7f1962272c4e38aeb0b7a0dc40af8d990fc21f9440c8823102a0bbc17b82f9071a0e2439c873704b60c8c19883bd077e066c0d1819d0eae09043069161005e1eda0f0c1a103c1209e9fc8826a2df1a7c3904da18e4e1d8a657c6730c55310e026927923b53086393944f0ec52f9ea528c210846310a5b2c29918bd2c365868b36963b1e840e34b0d981e546c5868b6d161a54648b781c6961b2c347038b1d08562e345b283e7088210ac3f0840f0f2a31fca688cb096cb381c5c68da119612c765b28b1d06e22f9c6204b0da9422c3421590ff1c0e1f842078dff195d1ab6a6387e4870b103c1c2434186821ab28b7d1a90f4d092640c882305de0924091819b068e0a141de416588461d648b78d0082bb05740b287b68f071b4c3a78782aa3b2bac1e58c7eaa37091c607951986a63102a8bc7a1257546a63ca87a12351545617d9081064a013ca89c64905014e2617d908f11a21fbc86b4da188521f8483193891b4146d62ee91b4870b1f8c8329075070a41c2a06c1672819544633a90a2870f0e1c838550f880e16dc0b38218a11f103c2de87e320ca423a86bc42921ad5436a4290911c15383e2108e0eaa17183c3a2508f943a423c3bd5509a4b24ef43c9530b8fc6086293ac05724e93e8e3f28815071131860d685d107824efc11b4c17902a1fc25f3c2f1081a381c20f8fa296cb0a6458a8c1716ca2f9c6308b8f26152c7658e8c20aa0f19143a25505885610f2a81c8c90f7e3662a80c015003a02daa3fc5bd081e51fc50e54ff809e4b42a7ec04f009a0e92a7dcea302623c02a7ccc7f196253de3ac8ca4a537477469046a7a9ea4a6c07844d18d4e1342a7ac01b002203c2a79c5d3085208daa78c4291b4153be34984770935538ea6c8049074952ce0be932127ed0a66a5983d30532538aa59d4b329db10448a94c938d7e324aa75c6490c8a0eaaa74c4752673177499c4b83834a067c5c154e78da603e41a553ffa7fe0d2aa72c6210c321d9aa71cbd106ba303aa70c67f0ecd537e12b8255069153762ef8792a9b74efc1de54d9874a530413f4caf98fa32bca688b8aa9af1d643c454d58c321b22a68c8cd29a2534e36993faa9a310841049063119a36841dc80f910460bbc1a64f11a91e01fc1a343b98846174c68883b9046d2f3e3b78f10973353445cc8361179d53461ae83631819523ea47834ca99f3a9474e82ad1d351ab606286aca99b1a7c38f54cb8e4e424c3a153118bca41f498854c98fe2531e3ef81e0a98b0ea4a6094c3a22e1d0a9d0c4cd0996129c9d05321a9824c841d254c1874a194c1d454bf8e9e155aa5ec081038952ee8318daa952b17442ae8a94a9730e9c32789c4a96f0b9c176807521a152d67478e15190152ce620829906a6303aa58c079037d4f5e0bc83a896db10bc5b64b0d987e4f5c58654af885e1e84a0154ada2f600448c854ab896235caa54c42d20d1416e216905aa94f19f43b154a5883e109c6404791885e1e42a51c8cd26a952861ad83531819499e9338e06a93f10b4842547f8fd651fa985d30b1c0d2e3e2128427171d4f26217949ea613168c06384a726113e8e10387e89dff4f247d18eff05723a7aa4fc7a1087d52762cf85910a412db63d08790963b2c746408b6d29371f8421390631d1d52069e494811d3d52662f3907ca8b319bca2c47dd8fba0792a48c5b72921525e8bd801122c1524e0da92a29147228c44c549182c20862a47c6ef23de0d1a18ec41707220c72a46c467261e014419153b5803200ac0c84ff59fea31fa78fc671276a1d8a14cc29908563c7aa45c597290f038c0645485881e27aaa40c2cb0562405a78fc299085e3c7aa36c40f20e9518e23b84ca9e3f3c7c1e994629e3f41dc14c946d217210b41f78417024e518c135832508861c6438a82ed1e3e132aa36c29907de105c83b946304d60c94a0cc2e70e32110a96cd3d9256745543154f1f80e23c7a83bc7a7088533d63ca8442952b138c67a4a858852174c96c93fa8533105c22082992902521412a941905f6105ca3b8a950c3a19eca458a8515db0c8c1cd8222952b5204a4694188533521ca4083d307aa5214a0c82fb082e049c2208795291e19fc33d82990cea42fca3680f921f22f4454a8089198a41da54aca9525662bb2a47c41728325204220948d87a6521417d91391b5e1b9c3d3548b82ea4a0ca44c5911bed))))) (q (q (q (ReplayFast.packedGroup 6 0x13ce1b984f29c9f0ca41fe81552221004e85683810bd246b420885ff08ea130425d80130e325654250864d00aa015c2e294c30759004e23a8015297a004c85683810bd246b420885ff00fa130425d871b0d3212149f88437220e049484a957101e6393aacbd4d70c5552563099494ab2b00542e284f2ab271214ac980371f59564e37a8719090a3f147d68e67896218e473353f1802a171427994c500a64fc2279c3f906ea13ca2ffc07d083217fc0be8223210a10b4215917a8bff17a48d685fe9fd7106496183a9074e094c8ff45ffab2617fc38d8ec7a1ca12822ffd593083211d403e8719090a55c4acb85ff24d64a2c21d80bf085a04922ffd0ad041601f421b9595212a17fc8f38df70b2238fc18d8ec69d633fac75c82a71d613fae15e82b11fd5565e24290ad2ae24b147635595886e1064105807d08a2088c11483930b22100484180c523fd564e2f491ad030e1064ac9871b0942398c1115593830e106423a8719090a55c411190ad009e3b1aa5dc5cd12e617bc2148421110231eca5d8acca49f493c2a65591833638eaac7c2fb0645563651989f71a42284aac5d4fd01e94ae61b992b8ab13185c31286ceab0f193c9a252c986e64b22787c60f1e1d561639f93d8a18f070c0ab42358b9a431c11a4a3d946e383c51e55838e7e4572ac0c4a108c21b3a334c01300220492288c66913e514262888508a7af1cfc9eb4e6b882e39aaabfc203040205c40e453f1a9860e9a88bc3ad222e4fc2abec7e3043555ee35f947eaaf302cc0a34c75809a31d2abbc69f05da0bac98794ef21a155363d483a6a6ff105c9bf5207a40e131a731c64d1cc53e9e1f683e307593e760a48e6309313e2e7e38f8f1efa3ee415390f29bcb3e2c74f8fa71f3a00dc6f24ec7aa9a3f1418a8f7c8eeb1afc3ba4137826e04b40988e84826f3b1c09b8e8a9c7717348638236872f0e5c71d55759a6a54fc2505007830205c48c542ada00e55d415682c51d7155d675882b91fd5401e8038ec505564092ab9c41700a201541955571a7562b942ad8adcaadf196c345556d827204ec74254df8c56537ca9d531d8c9219148b28327064a013498e4e4f9f8a3b647d683171c9d55ae20c820b229b420c8a68400aad30ce419a8f94aacf11d4ab2c5e9201d558e30d860f0e855186129825928c1558654c856116fd557e5c3855b16fd55765bc955b89aa285aa30c6290c2e5182aacc419041618847218bceaaaf44245a85555884a25caaa9c5c9170d55460748148aa9b3e3c7518fad1f8a3df415884b10cd54fc613f93f0aa370ea43939209a98248229d5c55f0ac2326a72dc01b1cb54a562e18d4aa307163439850ff803a00440cb4233884a08241194c7d815e051a61fc1132261305e194805327552e3e1ed8442971701fc2a7426f995a09bc5c593a506b231025c5c26f195a0d7c607426f84de2f4259ac1671f46543a1c4c371080e057c9a18c1707110a4e88f866f230509be137842f216e0a4c62f4ae9881e1f8c8328a1d252a032ca8d42938676334c9b0826f0bc610bc3c781c70e9e2ba4149841318820d546074ae9966a2e2c5748c3f084a31f49a3881b0fc62e3a137c26f18bd324e6e1908b1c1509be6588443067632b4aa6841508824dcc1f790ff1926310407486d506520c8c7ef86a504de1b1aaa6ccd307b231fc87f8b8d0ba655446e18b37188210242de8aeb08565344aa6555191aa1fcc9a18aea99a717942168cd2867700bc5374233a0c62064411823306760ef2aa7d08b0ef555363f08d98aa970dc4a944331915e4d3c111402f805e0cc4570c41505252b265708ac89903108464051b192e244fc8d855498ca61d126ddc5c31b751f1e01b87c6aa8f02443fc8264aa8b170c114437987a60de2a9dc01f2a7618aa446d53d11192e0ea9e94b095c32e0c57055438c860b9aaa0c17b04454a7ea80929eaa7f012405b553d80460074092553b9042009c09255398986125aa08c0b505c94e762ef941098c310841e4837118c145b63968378805f32b41b1802e96cb108c3ac8b6522da4e729b3c4070b6e4d9a57ec20704122bf2a20c1ad02c94efe1b883c90ba6109c3ac81ad273a4efc11d51e18bc247829fcc3ed26410cc61988cb0a713104c2159388a6b751046f84d198b86106c0758d1897331cec64f433197324e941988cad21fe4d6c21693f918fd0cc65cc93a5066154de03f90ce866332b4198935b98824d6c5c643319732104c1988299085a0f6c21f5535885a4872a99c42316c93a3e2138e8ea353057c8d44b9986622e62a98c1611e710cc61528330aa5f1774692552d894e1aac447408589020212a95c0510ed14e069c09526a96b170c8bc5493a316524c01651218cfa4482640c7f1103a4d1a198c02f082a4dcc1984be7884210a46404331805e41d414c8be708860f1c1ec8c4115d6317c5c68209296a1fbc3f8881d18fe0dc40cf83bd06e2102419887b2aa530bc420287b2a68f0dc41e59346aa4f10243be55258c1e193ca5b552385e2303a1c6c3cb071941d620a8104992718447ed8bfb99261adc5fd4c93992630321c3c38720e9548613782e6aa3f193c363401f804a007c092551d885e0672586c3cb078100be0178b0d166e10bc209922908821e54656950d1929546e3588326a6d7107c9b5509da13a3662a8cc40702be3e8c6cc550d881e) (ReplayFast.packedGroup 6 0x5e600a837302f253622d2c0ef04ee4df4a7e411b8b4a004c3d08d4307aa0f4c21b84110f2a046c38d947d101a16bc2ac80f90ada52ec50b956d017e525c077831f08c653bc89c480d802616943d0841107aa10dc1e9811b28fa156438d8d430f2a1bd407c85af1e1e03cc851956d142628cc98a80db1d0a3b7c76d8ed30596196c19b8061101951f638d86b10286560436186c5093e51f403e847722222f3ca6f55818e36350c37a8e479e1e03cc851956d222e2b468ed851082370f4c21b83d50822004c3d085a51a861e5438c958115a2046c3349497287a4594194807d04f20e741cd82ff22e21a4c2478e4710412b466a1811b0cd2525ca1e91650652008403e827907220e741cd83fb07fa45c43498ad11cd5560607c80f327ea55b4506c5590b5e28329fac0f32ada1bd434990a3222e14442ee84e708ea4e8c2a6917100f243346d0852289d713ac95c4d8389d60722501c5b10b5a280a2d2c3d50246179400987a112c6169421b83d3220e5004ac093f50e32360a727c3752b05360e3628417023e15b43b281c523ce360c014958d1c9e5612ac6c4770d054fd63d080130b4a179421b910712c6350c9fa55818bca1e8400985a5086e441c4b18d432b021c643628417023e127c23b84751c9e07148f38d8300525616ac283acab0317944b193f58e36105c10686930d32393c1939165064a01341fa83fd26fe1cfc7354e4f882e0464106825304ee0e441ce945523164a043b295968b4b004c208843707a61694ac085e5220e047c106856d038a393c8f38d83002a12ec9fa83ad0e8214243b886ceab03169421b841100261c6c244856d1c9d16962f284370822258c08f8119041a004c2d2871924671284ac084630ee21aa48a645a582460f4ca0084370822004c6a187a10dea1c6c079956d0b4a144488b45a58d26179410684e708ea467c9198bcf0ec50ab615685a4a8d351a416382cb1c4155ce22a86270c3a1d8c2a652fd882e0e441cd8df70446164497e52cba3fe414a763c3371d8d046e20b811b05f64b2c192804f01dd530e22a86270c3a1d8c2ab54bd84ae0c92a18c64f0d9d4fc6175871b1e1e4342964c6b10285493627792c8941b4c545098a61141a493451a4a619a421fac46591089427284c9268a60a62b282492689f694b716b42d58a5aa49b10a44b95145a28a155a8dcc64b23721b3a8a4c6450c920e9a812c2b10596409288bcea31f8e3e3c09d8061066e0ac4763c6671019393e10685e50246047c88384c71b064c225abc055075516967e18ea31f8a3e3c7be862f1a8e00d4910401380261a7c2d2849b07a64c3c17645a580261a7c2f485a4926f10ac85c45a587a60bb41758411261e12848d6940521710c0e02b95728027004c18185a50936439438d45a58b4a105c18180130f421e5438c86930d3224dc5ab83ef22c20ca25abc5e916ae428c20b843b210a42544a9c417287a008407c85e922c2119c8b283292ada12641c8839d07f60ff42ac857f1cd613b48c3874f0b5e254c5394b57841a179408c842d220e258c26390850b462d5c23381bb0afe1262667cb1f27a62cca4bbc5cb199e17bc21384231106342458549378d321a4c2d28303002645c407c87a10f2a17a4105907308ce16bc24c85590afe1774a0f8963209a16742d184a91bee05d45ab8977083a10ac5c185570e9e254c4b98937143125de2d7841701f210ec8a494df073e461c3a7895312b225dc26a8bab86ae30c25abc417023e10b48ad914c92ef2914aaa8a1892b32eacaaa8b4692a7172c6678da7084e108c5ab494d884a309a49bc4d516f51dd64b989448b4b0c0c00985a50936439438d85a5860624dc8c8801301f21e843ca869908ce12642ac956d0822281c2d283d5210a0fb421689c5129a1ccc3ba45a58822156407c85e90afe29cc2ee941f12c61694254894d0246047c21692c3261125362e585af12a524de20c8303002645c43b48228867f32ac2ad8ca28607004c2f480110606105c13b833f0936127c028846500aa0c8c1fa83ef22220eb41d285e5098e4bbc2ce857f0e3649343a185570c364c54ab6872993de289a19fc30304ee1e8400989370f2a1c6419380510932156439485af140e0cfc53947298b5e13545948c99067f172c2f78ae911050c0e2f480130606126c24f846500aa015ca188621094e1d0ca0f83ab07aa15fa181c013002e004400c87190d261a644a683030c560dd4208842b12b2123c028805500ae022c1d683a5179e1ca485883d5067e467cab88f8a92b317a43d080130e321a4c34c894d060610ac49b85af0032005c315812301f21e5424c8559210a22ac2bf85dd09da155c079874f2ada29cc2e58ccf1b4e108c50849538bde220444190630fc653c4ac64775943228d453085cd0ee9253600b80190cd208342f284c7209a18ac1ba8411085a4c2249bd171030e37da447c5cb199d17fe4ac8953126e4f4c4a643818832061c02882228027004c26084bb07aa0e0438c9085085a10ac4bb956d215a13cea408a26870310441ea946108ea01f4228871b09120f5410190072afd004e2ff847508ee130425d87a10bd246b400983810e323b1a1c0d0ad0702104403e84510e361a64279843b07da10b4215953d287a0644a6c44f38eca10442f4843722c2171472792c509e6445c0c88151073e00a4a6b888f0c55)) (q (ReplayFast.packedGroup 6 0x2034301849a8a131c6c34f871b09121044009871b1d8a042c087811302361e842f491711da610ec1f69149138a4c84a7e90f10a3243342ee946129864b2c07a44c58816086a08dc3d50026046c2848ec509861314085810f02261e84769906f04061044a30957f2ae631d2769c14900252d1e2e585cd168d20b6178882c8a13046c38b8ec50a120f5c99982ea8a130f54762811b098a12f4009810b021e1c542f48ed3082e2f3c370908524d60fb41f883f30a12171483e8c75298914261f983f107da06142844ed39d8a004c0858411210a05241f694b32b153b160a380129d73006c00880f49d1709549424de596a234845804a1382e24932508c2ad261115062ee86730ce2451208dc01308220f546698149028e02fc087811b20de080cabf9461142631d2279c1290b5e17ba08dc411002605241ea843b07da53f40a3810f27e6046c0be8d430dc255dca6c411b8ab21044009814907aa10ec1f694fd028e043c20e80bf19a6049c3ca85af01ea15eca3094fd01f202fc0e5877518ea530490483a508ce186c13590a3023504a62e585cd0b922e2208dc973168a379416382af1d39004e27985410dce04a408d80130f421b4c2ac87950b5e1cac5084e85aa9a0e9251ec65108cd28465ab8a170bde220483188cd142227d48858a5889e713cc2a086e70e2e004c1ea907324e242e451e4df181fa55525abc5cb0b9a2862279c5410dce1c5c094811b00260f542ac87950e562d5c1ef93bd09e52b463f18a1d0196105c19483f51a11238e6848a1d07ea417a2a0cad11be2150409485590236004c3ca85e907a610dc265871b11c64ffc8d68cd71a861cac742473f86ea1cfc3984e858d62050c5ab8a27063a27ba5abca03142e2d5c2e69444947b52041758a3c8a1314241d44df187aa2b425abca33140e348452f4ad18a822b441758013082210ec49b84ca95a3150400994ed0996335ca408a3d8e56289a4a9ca3d141d216e07e92928a8304a400984891be104a6009812910b653b44a987170dbe0f7c14e872b0a823a2c8378ad092a7216c5ab885b0252254c1ef8e8492a704a420b885b08760fbc08d80130dea1c646f8832504d611d423c957f12a53a2eab3849e91c716642d184cc90b7004c76283d51d721b9c74580130e560f4c856885b0a833c047c7854111c53a2e1ea87171d153b1624f8df18e2e132a453c5dd0a9d04a60948ec50236229c24f847508f255fa5abc20302e20604100906f0236004c265845101021044a30802d095237c4abf48a780261c5c26581291d8a41bc39595672b263a8a394c6810c55180e326930f08ce46e45ab42ad84b23b4a094cec500261bd41bd81290e2a1c5c208843b0e56127c49b82eb055904a60098ec50e52350c265847502521cac28841298dea53ec7518f011f423f1c02e95931f860b3432d80f31db204a498087c10c06229c79e47299dbe1b9c38b87151d8a1bd41bd849f21720bac3944edf9dbe004c97295709dbf004c2658ec50dea104421d8937222d3b4e1fa837525653b1600986f506f60f541e98eb90e2a1c5c37393bd0e560ab624f847508f255d428882ac9d730f54745c3d31d0b004c37a8952967b4a242a64953899642b488b872b10b711d4288472b826604ec745472988ea11e4aba957105590c1618286ae8b4b18ac17f92d88a83409476282b31d71143e2058218872712a4264415587da0f8c1d3411f80c2233a08dc5e5002652a2078c023002a03c2009c7a100261b9c26186df0dba131408d8393023e1c546a18417287a01e442d8669143645941fa82792a764574395856d2469047e08d8417085a10ec00984c5085a0f5408d87150726350c08f84c3097a1c5c50d83fd093e126c2b6850f02a90e4e08d841700261b7c37387170e2a1e841c9854124d602fc2d245418726131426184bd0f2a0f5421b85410cd2105c8b2827912a515061ea9107023e08342f48a1b0b8a0ff40aa8541093d0e4e20b84c30e5210ec1f7839306491ca62d7820b082e131426184bd01f21e5421b83d325fa51dc9998325064e0ff47428b3d26fe056411085a709c2127c24d855908ae1ca2508d3fb0f0e283c20f8a108e5327bc4ac85cb0bde220439488829d0b45a424d4bcf84a652f259ed4770416105c97e8325064e4dfc1fe825702ea08849884a1b882e0c94928832890b71d0439f953a901b127c24d85170a2a113c23192c30751046e08d80130dce1c5c208843b266610b41759481248a55b45134729a876216c2818b3c8237004c1a084c30dce1c5c38a811b1a8603ccab68411086e0f4c999880d0cd21ca43098bcf04fe28a4506d45d1435203621b84110026046c1a08d4309861c5c1068bcf0e5303ccab6849b089e118447a8dfa8237046c00984c30dce1c5c1e99333248a1ca208dc119041a004c1a084c30e2e104421b83d32666046c0798729aada1ca41c9d30f0935046e805859108020e4c24d952b0445004e08d8a0d25162834009880d02363a1438c83df1a86525ca00956d09e53a165068013101a046c6a1949724d5391e2cc85a3098d2836506811b29d928360098d43101a3a14506866902361bd4208843b07da3b4ca6c94b9030a14647234ed385d601ec9f84e858e3628363d080131a862034a56956d01f21e5450687a10026350c406811b20de1a7c9fa4a138bba258a406c11b20b5) (q (ReplayFast.packedGroup 6 0x28dc84dcdbd00de36b251bc2d305ba28dc6d68db10766375251bc45107e60b4c152914520da1dc41fe876f04a6451c1a38a37229234fc19b8d550cf244e43158d410c9e426c2588d50a29311443b8876f04a634e419c8e0d0cf244e43158df90c9e426c2588e08946f0a941468d39016604cc51b514785a60a948a2906d228e0a346d6514785a636b415283370916167c243919f098625247328e3d24c635ea8a2c89505c20a9478a8dc4a2731dc43b78253089e1954315512f8c6e13e42588458a22f0cd42618d4ca1fb20fc92a8e7aa1f7197c3308dfc9a93380469f8d489c8318cc3188e40a1e30c54132428f80ce0acc19a828ea0df1faca424a5d8d721afc52e50678c66465282fc4150445416e337867b05d14136258863908de000422e428f8cc20a3a162d4cf058a0ae47ba502582c21ab4a484199833241c27e3c5db085a441a7d0c19f22160f2ca644f9d862a0af4aa34ebf873a53fa75bc70502d9200675f82b505523ada1b3c06f066e219c40083669e7b00c4158923c9be700d46f94edf80c20ac40474ed38cda451a452c2e11075222625b803d114a2222762c5bf0a3d3a3620a95449c5f16742c7851e9807300c35f8c889bc310b48f04ccf833e108471d456b8b7e15ac833432b882e09ac1954b47a8da2c9e8ee823695d336648ee8ce695a30f548428a21888610bc3d3478d88661e32508cd6b0e764f6a4bbc40704312536214823a901b109c44747d18b8638ba3bac0691bc11b7601a94668c330acc897460388423a322ffc173254115062d78b2689e7101ca2b437786ee535a238c3fb02861ac41f48328865b01bc238422f841208ba183c04325f10ab62e9943a846b106c9d7411b80f20cb2009c2ad083208d408d801319a60f4c21b8149028e55446a180df01ca045408783070e2e278c26185410936113c8b484670c2e13ca2a0c20b073652241cb4307829255446a180df01ca051c0878541022a5564a0084190416049c37a85e90e3643ec183869908ce3e743a192f508a255c427990831cca380466e8eb100c23b1a183c57f235a17741838e47209a1a644b192568a8320ecac491b90c0613ce20c91ff25860eb2278d1ad093512ee23184eb00590ab611a80130822334c1e984370292051c08782ad0a8212ec2ac82350236004c3d087170e322f3c349869909e60c941fa83fb07fa2b442ac93c71cd613c44a68475233e229c6d090cd26fd12ee2ac8013028e0454a00810f029208d43d087950976255c24f91db098611dc2ff871b278e0c7c9ec859b841e4a72279c31b09e645542cc876f12c618aa2a0c013046a052415685af07a6051c08a9401021e03e421b8cd308221e843ca86f5101a150430c84bb0e2e445c2448e4709e62ba444185ef0b962e4a279c391063610042cd89630fa112ee4f78a2906360e5c66382cb1b890ab60098235028e045407c83d319a61e843ca84bb0b5e0ab440644bb89e60ab62ac823507a6004c0a484bb21f61c6438b8147021603e40658cd30822046c3d0879501ea16bc00c804d00a21a4c34c92f5055a27141d687330dba2c04abd8b788dbb2d1c66794f1081655f43f744f3802608d41e98147022a50040a484bb21f651c438c87170216043c07c80cb086e334c208811b0f421e5427985dd12c60c1c34c8a11283d18664b98425084210a461345419602555458843078bba258c30c86730a820c1c72388ab229913ce27985af110652ec3f18b51098a2c0225dc23507a6004c0a381152802042c08780f9029210dc66984110f421e5425d871b09861b744f78ede8dbb013c07a44bb8d6220ec0a189ef0b5e20342ac8eff12ae48cc73142358976004c11a8717082e1c545e786dd0dbe1b9c08d87a10292454407080e719a60f7c20b829f29021dd42ac8eff12ae476c9e392c32ae211849eb862a8eeb0f7c14f94810b5e1e540a380f9101908d600984bb2aa23cf4009811b1d8a12ec38c8a21021e3b4c20b8bcf08760fb41f78235082e1564349877512ee2b462278451093125de20b93c727ae16923bac559291a4bd4ab8423589763cf438c841700263b14769843b07de0c9420e83ed0b5e043c08a8bcf144203e4669811b0f421e543ba93c70d2608d42d2494d83864ae4ab8423589e2105c56891870e9e25dc5788b93046a25cc0cf894c95a313c41d18157033608d45808b930b9617bc56888829e7b004c762811501f2334c25d84170f421e5438d83df0b5e3b4c190843b02aa50041f69481074a1ea44068eff8ab21282510c645144112ee25d87171dfe0bac9998ec49e03172c87e85ee9dff12ec373871700261e843ca8cd3028e03e426190031dfe3b7e2d7880d1d0b156424f49598bba481a260c4c101e9180e30a86230d9d12ee00984111d8a043c08586030e3212ec228814908760fb449b94fd05d65364ac491ff2b1512ee30187190976127a301c0130e36180c33984511d8a042c08784110d3e1a64156814912b2562c0c5946123fd2d1e578855f19552716556855f1815180e38d841109761a7c34986990932113c69a82ad1d09142620687788983008c0c844bb80263b1428484bb0e320bac085810f022a104485c86028977142435881430e32004c762810b021e046c2f484110c0612ec26091ad082210ec4ac83f30a152566208814927f210ea406cb4712b22d14214943e8c07) (ReplayFast.packedGroup 6 0x1a2470b8d8b0276387a42ace351b2a04ec01b84b100be37a241fc7290c5a020c152888b107e388470b8e291ad21c1c8f1483f82761c2c41f84db116212c43e4932b1c6920fe42a88530f962274049883f1a6122c626d80930962075c6b6488b88a2053401684a10b320fcc2a381eb230a046483448038d6636f2344c0371e2509ce359824d04a609cc32a87291b7909ce344854b0fb2093416882a51006193c13a82731c4638e473d90fd0276225c44e90af0f92361c6b28e1f012613d46bb8caf1b2d200e344854b0d660934152877104a61ca4716870f1fee344c6bd8e508e531dc43b784510e511a26359824d05aa1dc43b782531c9a39a422886810d11152e3ec86b3049a0b4416a87710ede094c32c91391006152c7268e6908a21a26327862a8a970a9412682d505a21acc3ec86592272019c12988031116152c3b8876f0cba04ec344864f0c56114424d46899c463f6473d868f112e227485787c923b2387c73086891b2d222e38786b3049a0b543b78e4d1cd21c14228864f290639b2401c70b054a200c2a5ce171c6a38b432e813b1c8a1a3c44e87c91c3e362c2a5867e9007180401b84b108ba20dc428813b09b51f66359824d05aa019c15287710ede094c6708cd908a21a0489c862b19aa18b4327865304e6339467687090d1e225c85784b108b21cec62a46b380ce331c6bc82a510063c52344c5490cfd0e8e1d183c48cff1dbc3b6867f0ec11516029930487631dbc3b68544849b09346d6428d878a0522126c2a500ce35e43308d5507621a2444a906d1a7e32ec146911d112e356c67686310fb233744588cd919da2384678872308a23374857824d0ee21dbc1298a37227218ac66a864f088e13e4672888b0d66116251bc8e119e219e423d8a3691c31dbc3b694a691631db403791cd1da647e467847d99af2019c6aa83b1054a1984344889520da34fc65d828d223a225c45888e119e21f646618d9b19b201bc96a8cd900f207c46ad8ced0e4618c41f585910eda479c65f90531da61d645788b3b02be058439e4d9b8a8e130c51bc3fd07e61db41a48ce9066e311c3ac8c3a851b0a348ea8337146e3362470c76f0eda23848468cd9254e33a2344cd5500ce0ec46bc8661054a1c3c34486311ab633b22a2c67d0a8a1d826c8c847249535566aa906d112a3cec6bc4d878c6647a26bdc3210d9d35561d8876f1b0e35e46aa8d7b1b2201841528d791aaa22544338d3f1c7a350426192bd1c5936466bc8d551af622743e4803702763b7a6bdce41054a4c9a6adc76f1b0d35560308d790cc20ec416f82a510ce356c387813b1aaa0e741cd8e7f1af618c40198d7d8d1648dc76f4d5580c2219c69f8d550caa113c33092530ee2168c1ff85990b221db41298d911d06448472a8d9f1e7a024c69183c51cee351c44a911d1da606946cd80791af9367e3e0911d23f23b4a6c8c06110ce34fc6aa91390ede1d3c3ec86831b3601f46be8d231e7a1f2444e8dc11b3d35f603083c5017e39dc8738d47029a22746bd87c90066023a6adcd791a7e44e4152866100c2494c1d8876f0cee389c8a78f3d1ab635f46c88dc11b4639741e295491a4d39763b795491cf5368e32a8771073a09ac3678e7a9afb35e415283b100c21eac7134d5b80c23cf46ad8d2b0e1e04ec04780930066072c6be839b078a3f646a38895223a3b4c29581a51b4601e48744e27a27219dc33c8d3f0ede351472e87d90276363c71387c9113a37046c38e589c4f01e40308f3d011e344c01980bf267a35c26cfd5491cfd36463848d469b0f0e74aa44d7987620b7c6e24d3da1e639b20b6c3092272018433c8e6d1a7a346c1908e690df604ec0b64d3da27219e4736830900c204d475b4d3183ae35d2657c1cb22fd30ce3b8876f08a232ba51bc4c319d1200e03187aa8ed700c40198cfa896f00c491e4473896e11721d8c3eb07e610ea145c54f0ec90256329874280cf0b8423980951c9a122c033409588e60b848a282d3257a3812033c47305c20a948a2906d05ba38841698e05051636543b7876d076235340338d79012a19648a38e7087630b8416982dd08e6121c22882a5228a41b47108e050ee20ff42d183ff0b320fcc2c8825309860d247368667066e0a341d883b3224239c21d8ce6d1c6a397c2c8859f0c9e194c7348e6f0a3e13e437d871b18650a2e03588310762219c726828b222e39b2239d145223a41b416e82a51e2a225c85784732136198469f88030ed601ac96988671a7a389c70e8efb098638623b5c76f0b321db42cf8d871a62364451b8da31b3e363c2a7806f0ed6219c33b8d9a9b3f1dc42d183ff0b32164412984510cfa448489c864f0ca6362c6cb912f1b3d28de6c883b3240643ea401c803146d43ee1468d8f066e130c6cd4a378916452c6c748038cc24b4c245914b1c3111ce15282d31e2a225c85784730cb2198440190fa88e74514836876f0eda28dc84d8d3f22a2452488e82a520da219c3b7876d08e61dac33b914b1ca911ce29584731b794546152914520da219c16e91511a7a389c26192bd1c314546152914520da219c88e80951ab63a0c261914b1cb9426e1698dac90070b4c22880490ee21dbc2c8859f04a644e43158df90ca609cc7088d651ace25240f3814d0a8e200a51bc76f0eda28dc84d91498cfa451e2a5876aa1370b4c84d4a3785a6)))) (q (q (ReplayFast.packedGroup 6 0xb40b79052909b1ac41fe83eb0652343c25a831717f91f663ec912e8a2b42bc42644cf8092019c13f83090c5e133c68784b5129e228c28a44cf8092019c13f83090cb618bc2588515099e213644b852e906b1be43588e35096220d241bc51f09f2322a41ace350da616442cf871b0916397c41a86531cde147c27c8c88906b1b4c03383f304a61ca47018e05212a0cdc616483380e624523ecd0af0fb1208619b897090070cbc19b8cd719991b060048dbc8c0f44dc76f4527856204d403092e71dbd0ec61d88fd888e746dc84c911283df0acc6d6412d8ee250c206ec6b70d722ffa004c1ef0012019c3b8876f04a62e7c09686490cde20843158019258a0a0406e83fd07d60ca423984b1134511ce00c859112ae400c70482b119ca04f4a39907322c103763b880dc825b07bc033812d096212cc2398e691076346a239cb9f03de04b42598950825b2e7c0f7800908d2019c0968a1b08e639a443d90030e16381415784970936388403881f92a7e04f42938d1a88e704b450d8b9f03de11a4033887b2006200c93f8833106e447442881392296136c3838e08825b2e7c033812d0c0e20ec68d8473100633da303c12d0dea2e7c0f7800908d2019c6578e691a36181c6a690031c0a0ac41578ce1106a3882303c63900d204cc26d8f83109e213400184cf215e44743e7904d0206181c1a886c0995f2e7c096895188d2168c2cc84c91007002423480672006200c4a882cb0592333441a8df492a30acc004483580e204f44a8953e90070acc683447388d2168c2cc8e24825b1bd45cf81ef08d2019c2d18599025a200c6578e691c0a18e441a8472995f32fc0f7452781960ff41f58329197e39a418b8bfe825b07bc37a812d007a2e7c033864f0e2a32fc73981390a4e35348018e048a4f07bc00480670b221db42cf82b1055e338471084450dee32bc73785271aea117427f8837191a21443cc84de997f197c3198d2c825b01a40968fec946f35341598d3894371dc4a8f41ef88d21dc40f78e350c92286c66e8e3894372e7c4ab86b103de38d432480670ee20ff43b783eb04a619bc315801904fe0ca403381ef1c6a1924129876f0ee219bc3158019050209fc8018df9104200241fe85910562335409e953f20e6286a4abc46910f7168c8c041ef8012197c0f78d4110da211c44e82c905961c3c70b8cd5088a390434341ef8cbe002403382c905960acc3878e1719aa37e40248071088a434c7208e450d0e225488e846b10f614ac2988d8b1c6207bc827923a92a307e424b486d80d2492a004c0091b6d0db689a836c9007400c26446b38cde391a139c95717a900260338a370011002e789909910d9002600486b300150256730883b19f1002e004846900161a1424b400b80160564004949d08d2019c4018cff09fe254424c84971776330a004c00b00ce002404a8273100633fc31e84ff12a22eec7348cc319f52eee03387710ede094c41d864f1a3618ac34986c69007019c2598bbb09fe39ec5cf81af1cdd09ce0058009012a4034833827319fd02563b780948013002c0ac85910b3e149c401856d00ce1db40048c33979a22c65ec8759177119fe8a18e468013194c0338771116220ec36386cf0dea0c2433f8d2b0272002233fc76f0eda3fe433f87611c0a19dc69e48b18eda39a47fc8fd8900713d4020863308be42bc44b90668017019c00584b31785002e03388b12626167c2c888030a3e28dc005486d8cbe1c1c948400b80ce30cc27a886d1076346c32f800b197d21b64368e6899ff019c73d883b1a4d32be319863d1cdd30ce27a8067262632bc24a8c3319f620ec31e8e7a99f7019c619883b19ca018c01b91e90276353a657c067146f12c45e149578d26255a239c03d08e5200e03388b1262611a43b88a37096212cc4018649195e330c66ec6c70e26391a661c64900ce1dc43b782531cf6330c31586750cde3824663d0f31ced330e4a8849509f23982657c0670c921dc43b78253186620ec6728037027625e473b866f12af255c3154c338c921dc465b8d1f006e1b1c389813b12f2348a401c4b10966200c0298469092e126c0fa8caf186644346618cff00da32fa661c067198530ce25984b100ce014c61980b700b632fc661c83b1b9532fe8e08d1a9867019c98980530b2230cc30a8d4b04fd32be02980670b224d3c0c981951a965402401c06708d21bdc1cd864f269e347c24b849b03ee200c074819298670fac2c8809b1fd6037c1144ba7912e2254857911d20992e7e2348e46916322c451bc067178522c603384b10966222e6bb883b19f521b632f800b238121566d682b71b6107560ea886c907f018c01981d70121200e024839b03e654040ca47d9912e253a359c6530d651bde02992f08d67019c3b79313293a1d0a316c76d0f4d152e19b8ba682db115c12986550e5238140338d35056205b228ac6a30dee1b0213acce9199a0ff41f98349056609d222bc2530c9230ca13ac337173d09ce84c8d64849b4b0404940678fb21acc12682d105aa0a9412982730ca61ca470c8e4d02761c3c0338e2d04ea1a3a033c253049a09cc329872905aa019c22b849a84eb22743e48e1f0126363c0e581dd03ae39246b8851521b909ce3ec824d05a20b5403382a504a6152c13988030d021ca489c862d04ea20fc42a87070d16225c44e90af0f92) (q (ReplayFast.packedGroup 6 0x336466884570e52448433c8ce1199a33c41d982748a4f047c00491390a4e1a046de45278276047c03380091a6a0c2489c852702da393470c8dfd0cde0b1c0308eb71ca9149e3429469027600240338d3506121c3c1b6411f88d21dc4004844f0ede195433f80092272047c293870f0e0a33843378ce88a4f047c25d806702761c3c382852f1cee3834293883b196a1b02297c0092272019c3378e691c0a20ec65a8d1a84e717a43d3411f801244e42978683027612ec32c806704e619bc33b8e691c0a20ec158811f225109ce25d800900ce09cc7028e091c1a1a2441d82c71a0e37d497092f31ace07642478e0084e7002432a80670ee21dbc12982b121e609cc736468388d21acc670452f8a5e1a0c6668ce9056643ca341c68508d2002489c86830976019c3b6806305961a246cf813b011e00c4360883b198d1b068798d228d1312ec0338e091c1a20ec9758d068a5f1a1425d80092272019c33b852f00c60b2c3448e09107604ec08f930c8d13002403191390cee12ec2a580630276453c76f454b8d0a002432a80670066047c41d8fd91aee233c37b8e22823f002432a806700621dac37b811e8a5f002489c867700ce49d46668cf1056601bc4678cd1073a33b495f8dc08977002489c86590caa019c2d1859904a61ac425d852f0d123384383862f0a963364263867b199a0acc94c454b99c20ff41f987290cf2333438d8ce906920acc2a5468980ce002469a86b107fa0fac19486890ca6002489c806724ea015c22785a30b320fe42cf825309921bbc038813d017e049405b90e7200e2f740ab46899c8e194e24380088a5f002429791388c0f135464b45398cee391a08fcd1b1a0e34ac08f8d0a8a4f0ac470644bb8976021c00491390a4e05b4359849e8a5f115c35945278d0a12ec0438009227211dc24f44db8dee148a25dc13b0c0e1c1c00491390cb2019c93a848f0a5e19ec165862f0d1622743e485391a6a1ac41fe83eb0652120c43d80bf09b6113c1298a250126044c08781cb261e12ec8c285268c0f019c0048539227214bc33b867b0906123c26d876d1c9a3814738870b05622f5c5e5875921dd14e6004852f0caa113c3b782531bf514be00484831c8d149e6e28dad1ac218bc01983b089b704b400442af8d02391a096c56d261d0026360800900ce42b2004c12d0d82115c00482af0e0e18bc26d8df9051e01846a088bd098638f226dc12d00121b0422b82af0e0e1a2485788971a8e36b2157ce351c0a00dc31c84b10276181c22e412d8d82115c004812d1c7239a401b8633055e38241d8c2b90cc204ec3878d7c855f04b436083b11cee002471c803708ae39a40338cd720060cbc1578d5102761c3c02e808f12f61f121d8c12d0d82115c734800900ce0ff41f986d30dfa0ec47048cd7055e1c6c1a6813b022a28921d8c12d1c721b0422b8e690c661d24004412d87621b0422b84510012019c3b782531076193c50d812d27b21ca433c84db0966346c6918d070c661d2226dc2530d82193c3948457001238d42978df900c222ea1d8c6c100ce0ff41f98253076238e4297864f0da61ca415783491bf20cdc5d043b18d82115c22880090ede094c01b83b11cd2193c50d812d27b22eec39486590cf2381473684cf866e149a1d8c009006e021c3608457094218cc88d90af112e0abc1d88a1b0df21bd4ab743b18c660abc1d893271c110ec615786c104a61ca43298e7b1b820ec2157c6c108ae1144004876f04a60b2c1588e691c0a286c096868127b100260048253055e192422b8e2d099e39442588e470ee21dbc33789a30c55133e00484571c5a192403387710ede094c41d8a1b1a2612cc4d186930c550abe0048dbd00ce094c26782af09b6339466a883b0c9e286c37c8cb70e521bd432d85391999136e26d852f1b961be622880670ee21dbc129883b0c9e286c394862b0dea196433c8d231c1a14e61598ff68a5f11443b8876f04a638e471e864f0cf218aa26dc06704a61bf426d8e391076193c0968d0f0e520c246fc82b302720cdc96744db8cb61bf4033863309161a1c44b90af24fe02548d784db19fe4c4c445409580ce168c2cc85910b3e025226dc65b0dfa18cc3438897215e49fc0338253236e00046e5883b0c9e1ca429c8d06855f133c22880670ee20ff43b783f30b22167c1298e691c6a338441d864f1a361ca431584b31c0a19e409c8e6d06920cdc51c8ba1091611ec05882af1cbe30ac5588e210aba356c28f8c28899f133c2978dc51b6e019c85684da8cbb0b2470e44db89621c1c358845100ce1dc43b785910b3e094c32e86790c56194c26d8e11091620dc70044db8566136a28ac515225d136e33084b10e0e18bc345848b112e225444c90af20da21442618d49225e136c0998d568cbb383438d82b3178114be267806719c233a466a870709621974297889910a21be46668619098632ea37cd003197604cc26d465d99c2198432e8ccd19e2020c86944cf899e335425886f90da61ac403383fd07e6200c38d8c2d17820d249819468899f1be436986b108a2019c1f5859104a6012403b88350c5e1c6c42684b11112122c451884f099e345c32987d91a4d228e5e086d307fa0fcc1a68cd7185a0ce451b484d8c5e01dc37c86d308a20ff41f583f30b222134427834d1a82335c1478df8909f04f405f9161016e) (ReplayFast.packedGroup 6 0x3e447f8921117607044918dab0b663d4c2e884e31dee1fba2a5c6ef00121b043b387110a951dae79584b11e611d9e49f8539005600842be85770ae24ed448389af038226dc0b0876a8ddf002429c876d0d820064013820d129e10d466d86ef0b7e03bc44c8767276a23c447c84d7134523c64cd89af120e23c406981611d95226644c891e93870f644c048898f3a274a3c0c41326ed00263c089d3111200224c1d56d11f11e064e685af0f02187431186f313061b042ac86d30f4e10ac85b89ab126a10a478049c18162051a4d5c54b1221269e3d39372926b152c49a499780ce0ff41f583249307114422985e502461322360c00b139a1b0446dc8db11e213544cd4981882a10ea4bdc1112261236e26988da92a3106c4a849198a9624623b3c7671979253e106894e92e3152c498496d884a2ba24b1c3712a31194e22884530bc6194a4abc90f0abe26f24a8c0e92101253e3b694988a0b543c9d98504927b0ecc79649298c2a189c3a2492587a6110a3b3c61d0c4e1d9c3b18915886a5122489cff105623ad2476c3d5088523ae058820291d3058448748db89b223a2467c4271e0122ee47f89230342244242ac42f28051e0e44190651ad51bf6228844f0df9002e00588550f0617f2451c2e10501226649484d711b5002e88c85c10bfa1e5400545398416170429c488b934e44244b648898f2e277a42ac451089e125a427c3bf1ead21362169316906f10ac892463b8c7643c241ac33712fd200e2c590528fb3104c91447818c46187430a86270f02270c3cb89ce8f031e643ce89d68ed7068479146c18c2a1874228844f0d81002e2a58009124a002c49443f9886241a2005c4d3123d00262a586230c2a1144227800b0f0200242f985c10d8e247c24c89290d6e3ec425984d71dba236c09e92708013152c3b587810c3a185401580210032189c227853922321bbc2bb857d0ae20fe41f580090e861d846ea893120a606541d383d323de479c4c88dad077636023c0cdd70ed6114c22a89310b821e02005c54b00161704498400ba176152c3b5800b0dde114422784970f071c5c1b4c5d712c5002e2288453089e16640048db71bae36f46d484c700861c5c38a8dc506d2002c6e547818bae169a3b5c20b1261197632e946c8e93093c12887b28dfb02c424c46c189321b0424b467d82b251b22a5c67d0a951bbe2f985f120f9152e2a586ef0dfa1d2237cc45108a6179437c4749939a15dc4da46fd8a961bbc37e8559081e16f44e689bd0afa138c487949102c21ca63f2885d0a051bf62b889cc8ddf152c2ac85bd13461a2444185ef0b961bba37cc11309911bbe33f89de8d531044220467d8cf2268a2a5c67d0bfa152c3d2867d8cfa27322a5c67d089e114424b84990426187430a802b0032189c35080b505c602cc170854b11da0a643778745031e421c29289aa8a97084c31186150056006431380270a9606443a183ab0d8e03bc3548997210e2602354c6790d511bbe476829913051aa622786a90d6712d47d846a9889e3b5a33ec6a90cfa220c34489a28d53171c35485eb0d651b0605986a08d671154228854d08a6189ca0f916b1f991aa62e585c90b9a171c2288453127a270426384c90dc6044c4db84d911d519f633e85bd0bde11442278499134626f426a855f11f202c4487467f88a2114c4d184d30bc6194c4e9467d8cfa19fa344c40f0fc64194341d341143919fe4d184d308a6507c4ef86e313a519f6227867f136a19f43f190651c6651b233fc67d081e1f8c83281988cfb23442298455233e1e0ca0f4679896612c4299465da1223432329c6e3098d152e22784550b7e152c290873302b249ea2a5c44f08aa3b1229cc76d0bb241f2299d2b51a1914c602291008a5f18ec7ce45278d4a1aa41a644db80ba1e0225dc05f0975133e31a868a897700d40e882c1012111ee7be82bd1d45115e20a937287ff103435c85af0ef50efe1df8f550a6a3f021dfc5330a623d721d9c3b31e5613e479a43b389fa13ec7d940958c7602521b6c5bf0bed0da615f8dc4855f18d415f919482db1a941df86c6823f010c22f4095862a0aec13240678012047c24880092272019c33e853880cf002489c80670b32167c04a816d179a09d623d854c82db00240b6827522720da4157885486d309d40b68009227219ec42a4095812a002408f84bb0caa113c3b7825307fe121c1b483b31bf6286a04ac067001205b413a84bb1a6a0c2404a865d0e1e04e41b6427584ea047c004865500ce16442cf844509b50ffe1ff8653023d0ffe3698e46876739442988fd886d3395474185311cc909d6987800882db047c00484931b89047e25d80090caa019c08f82750dee0ecc1b4816d001244e432c80671ca239346b8883b0cde19d40198d131caa133c6fe43698766019c004865504ea1bdc93a839d023e12ec89c86591a6a0c2422787710ede0ffc7288e591ae220ec31880331a2604ec165870f07624b7c6fe88992286204472a836912260cbca008d4487ff094c00486550e5236b4004870f0766094c32a8729059604ec2cc844f0b221dc42d183ff224212ec030854b19d6023a1d9c0670012047c25d8d35061244e432a825319ca336441d84570e5219e465b8ce1199a1c3c67481390566200c9674275823e002489c8655089e019c3b885a307fe16642c882530a4e))) (q (ReplayFast.packedGroup 6 0x3e947c089652a0e257c1c18fd69a17095c12c8413179e4b242004d07857a0a9c75e4cff84ba404a162c2c5299e3e441558f7e870f066c0b243858fc641941c283871eed33ee3128617083633e63638bce99ef1d6452e4cf186e250324b2c31706263e024adc35d04aa095c1ab836312b6259421593b6961b24b4068896694bb0dc458647938dca1e4a516ca5d145a1adc5184ced99d2523a675d0ad003133a600d801101dd1ab6356946c99cb16d44144ce18342157c71d4cdd82264a8a66cc4310222090266ad339099633460cd86d31509191632290b08a0314044254ccd8de242fa663c42b20b9330e2af85ee997f10542e09349195e414a4a7d06928f6253a65dc5c913ad32de3af875d0c5532d62af8cfc995f3f1c51b8d3a9913173442d4c758b9616ac3cc87bb1ad5314e23a88a6985b17643d1842f0f1d30ae08a8c7c97fb532411b4be988ea1322282c5b702ce141254ac1a115292f7637686e90c552f06055809f00592eee921919e973f0ac44334ae9807a117a51cc03700c237a251bc0bf009a002250dd06907c608a208fc64109f6047a508cf0913bf04c475649d78b5617ba007d46d001e2872004c00920d5274e0048de0939f002496549cd801239aa2d2c0090b4926f600492c2936f00248a649b5801255aa4d7c00918e926ae00491fe93470024a49499b80122f724c8c0092741262e0048dfa93070024a37497f80124bea4b8c009248d255e004918a822f002408b4565801215924a7c0091a39251600493d8927f0024a2a49358012430a498c009218924a600493c6924700246f5411b8012046a490c00922b518ae004862a805b0024016491f8cc2018431a82c1006a247c929892101220f2c9109326924318d497f491f8cc218d4160926092331e9c0174911826244a211ec07f047a4332126c70f02760932451c049114508c61189322805716bc2e5802a921f138c483c5b5142123e601a805f012123c60a681e7008e2572081c133020523a68458d1091c323243df84f2851716643b6859f11c20a2a46dc6cd231a1482444c88917c21adc5f448898d7e1ae462948358ee2190c36346ef8c861bba3e3c67505b64e0a377c7190d9112de6c49137096d19fe0308df28ca70afc1538e048c4f04ec6c6462385ae0d1a30ec2bd12f1085e0b082168c2b00241948325017e43622a5c42f29b914de00480e5240111567a88e9f039a3ca2001cd9d000644a2229c4531d4a0ac47c8445385960acc74e445182fa4f2a1b4c5371f710d9e2f083f8804f1704a0b402185821f1a005c5910b3217ea004c00b13a6009c010800908a245c46a5836706d219fc4e643678042114400484cb022a03e422984c70bc6171c1b389ab126a24649ba94f086cf334c010c00b06d2236c4e6401988564252005c02708260da44e6861d0c2a008400c86270ca61154474876321a2188c2168d2905f24214005892905020d9c2a590c90ddd188e444861d0c4623a431386152a7600848688009106a55a44bf48358042187447490d100123bf441a8f0491d3009c004861d004210ac84a91ef004e115445cc41328090d9e01386f506120024228903f2096409c80a82a706cd222e074832288ab0da4329861d0c4e1d8c44589cd08aa15648cf895691170da44e685af0cfe00242288453121e264466789450bca131a444c0270012114444480e922e24292444c3690dde2732429c40b29211dae2148ce68ecf3f9c37ec2bb057e0a9c80b46f987aa50aa377c9710cff19fc444454b93161cec4da402b8f761dea013c00908a2114c26385e5128a114400484cb01f2114c26385e30b8e009c2ac8369139a16bc015444f81620522015c54b12e617bc214888320ca222a013c44f08a2126424b8d3306d2273400486230c2a1b3c8b884cb004e236c38e879512e210547b340278012114c22884cb283e113c24c8369139a00ac0108019004e04540598e8b0dfa3e2a1b4c00906d1002e4c889df0eb226f2004c0090dde27349c6800a877716d427181631421002e4d180090dde27343d284510042113c01388f1274a067421686f9024a0eec09e849b126223c437789cd0ece16fc00487a50886002c30a844f0e26226416f86f70afa1dac47489b48777008401380090dde27343d293a5033a10b430e951d0df2049409390d107de110c209800b00560c8c1948149088a1c4c0fc81bf0dde002437a8451089e1374429889d077612cc47c912b206a22e481848f988a2113c80f9021203a197c1d743bb8dde002437a84dd10a6227422888f907763bac77488ff8c66197c34343bb8c3a189c3b186ef00121bd4228912b1d9e3bbc1dd899091f31bbc00486f508a2113c776912b1dcd23c631186150032009c07a86cf11e2002437789cd0f4a002c3908495130523c600486ef139a1e940058149092a1c823b3c0090dde4e2c4e646f988a2114c89e458189c605842c0884a8ddf23c437c894511e21d9c37785cb0da6114422993fb085223543f9823901f213242ee86fd0b5e3c0237ec5590dfa255a478c8f909aa268a45dc58b0aad22662099379033919ae18a866a87f304441fc47678f321bbe004865313bd1b06aa793fa8cff194c2a5c79913bd14e625984b11db9002600485390cfe273229cc0090d821144015802108a6113c29c85d90dde152c48f8911041213242be85770ae2) (q (ReplayFast.packedGroup 6 0x1934125830922fa0d167ee865b0dfe133a034c2051fa6000c7c382bf1e6e00fc31d846f0ff9000e1028fd31e6e000c000803900663b8c756834505a601d4856883b23de3f047ec867b1fba19946c888ac800708147e980031d5a14bc1698075215a47bc7e0867b00d23f74925884510863b8c454883b0cca3f62297c0031d5a08147e983459f3234fc4028847090e0d12001c2051fa63cdc09782cb08da075c0e68fab1eba000c7cc8d3f100a11be3e484da80070b44981807f053647bc7e0832f0cb2000a236c2cb04990d164368fc0840b34f41a28f0900d23cdc09984690926123c7568fcb006608140ec8f99011a1f0c3e090e3223a11bc2368601077e01fc87b85291f563e1c15d92d6868b3cdc1a2807900e201f403d8f5d1d5a3f047cc80330562158c33f43458cfe12147e083451f0e124c75685291f320ac479b81d9006601848e843458cfe17d47cc85591e6e1f3401f8493090a3ab47e082bd02760764031933f12f214bc3e18fdd1fb2438c80183450e260b648288fab13d227c41aa8d928f9b00fc3238127091e3f2c24984851d5a3f0415e81d900c625e42978fdd0f9a3f6233fc48f1f95199e2438fc08beb19fc75685f51f82199c2438fb48ccf34e478485f51f82350469c8f090cfe3ab42fa8fc1054e199c382896b1dc6486451c4d4189863f7269cc67f1d5a17d47e08619147312347e948678c861b3a33fcd391fa6219c7da864100c20a9c09d867f147238ac7ee84b10612487c7ec4d3990ce3ed432080350761219e03085f51f820a9c6a08fd30cc234e44338d3f1fba35162618f089a7341b469c4d418bea34f62428fc08beb34f42fa8eac9a7b00d469dc13b040934e601a86350f821fdc44a808f04ca0d8434545f5854e34e42fa8fd29a730a9c8fa8f091a763b8c02292bd027a1fdc1838d389a770a9c4b58d3989263ed2407c70f101d19fe09d867e84430af401a82211e1202fc6e98dd504aa01ec016815112f222847e0467f8cfe2e9e89f8b9e913f1bfc32d8255027625e444f868b1f82017c44e8f5d0f9228dc0498f370396076480085471f9523fe5d388fe804312dc0108ee3146e3cda698c1d903a63cdc51b8f5c9a5b123c24a8fb51d5a12c431c803700c604ec6f44d2b873a4b42693c5171cc5348e00a80110389203e15f880e9a3f083c4948470988713cc8558cb493af1adc299421f843e310a148c06b052108d637082348b2f165c4eb42178b6e085a68ec0611e792e7e0308b9e9067011c4194d1b882654123c9c4330f2515160f48544929b174c4a643fd87de0ff2451c64911450ffe3ce83fe9a2f08349884291856e0a42353ce5b0d4d26462ee899095b310cc6d749cf8832273a2d2c98b0b490e261e5838893d7190ca92431d80ce0c724bec2c115b10e5e03383968acb10849a343fd87fa15924b3c5df196e1e3a19bc4e70ada314a00fc96713d6104c5e7825704a60c8c68b80e90c4a185c363897d04aa0cdc216801f1a361c546834d1b9f360cd4785425984ae09643b6842f0801345e12b825308260c8c0658bcf0d6214cc496495b81a614ca19bc6b10286420c12a8dad1bae0cdc38a895a93d7259c12a801913d6265c2098cf90e2a375a68ac4330801344e2e0939a9117106c445416586e20592687cd1529e133e6312861719f1342e1b894409a0f55a478283371df92eee2be85fc961b342c01249eb8856342a4ebc59d097215324e4c013053126e620389ea936311d45dd499f8ae244624c3c6d5150907be5e788df03dd25be3cc8d0092cb15cc8ce495b84ae09646e68dcf080123d606593669037096412992248f3f17643cf43178ae217f218ac9651dba0c5c18a8ed085ef0dc417b468da9e2539c9fd43bd8b961e1a1d3c56113ad08ee24c82e3092d0096012823b08560e9c1e983bc874f094c01283e3047609641d28159074e1ccc21786170c521d0c0c585190d1a1e542fe86538ca62722346d27b125908ee012823b08560ef64be895506a2259a199c8cd10460ccc3c3423b931a0094215897d12b625bc2e98025083a261c4b3837104120d4c47a95290d1a1fbc40d890b033e0f2c1de8335047525be012842f13b5257e3cb8dc292b7009421689408d1b02bc346491385e2230239cc75913710096ac4802512ce267c35f8dca8ca71e644ed41ef84aa094c0f786531bcd1bbe2f790ab098900964b380250d7e267a076c0ed130d1b266838912804b050c841895b082200944c3861f054a185c129825513de1a8412b896704ba3e043898351069225f2076c73b136100963648955082a10440128b0d125900963128255002e095c3148253004a1ce4221895f2a0e1bbc076813d1f4a3e047c98fd7068e3c0c1c1833512dd2c3620a8411002e00a421c82e307b2455c4c386170c521d14129919b12ce095412988f51216057c7938f251e5e0c4c3868ecb1bb604f477946c9882a104430b8255002e00a4314825312aa0b94174868d22ae1d14496890b130e189430b825504a646640af8f271e62018436487130dea3b1c799495b8286420c4ad8415002e009409380ed2ad91a3612a82530d19256e586895a92bf18944af495b92b62552586c415002e009409380ed0822185c014862904a6343c39c91570e8a2c347658ee128d63b42687c415002e009409380ed08221894171895f88861bbc31482531dba) (ReplayFast.packedGroup 6 0x3b8c0188f3705b63ab4046808306720daa02fc0311e6e000c7da802105b63ab401b82d91f560b547c382a504aa136c25d8f091eba28dc4b58ee28063000c7da802105b63ab416c8fab05aa3e1c046897c80434b1c75680031f6a008479b808d00be3eac4be8f87006201ec2944031a58e023402f8fab1d5a0b1c0108f3700063ed44be8f870062051c4f28dd903f5023609d8eac80bf4b1c75690f71eba017c0018fb50062008479b8041011a1f0c8578d651fc2031c7718ebf1f0e52ac08f8fd91f9606bc2448fdd0c3a3f02063c0031f6a12cc6c4845b1f0e13d41ce86cc80634b1c75680211e6e075c0e68fab21ee3d72010c67500424e0c756402180063ed4043803700423d7402f80311f0e4bcc29493131f5601ec7f081d1142218f404687c3215e117425884b31fb221f47714031857a00847ae805f0cea00c40018fb5006e19d4098808f1c561f0c3e087c5061242bc88e885129563f6446f921f1fca3f7438091f309ba3f042f684891f95020e0018fb5006e1904132830929563f6490f8fdd009a3c2418380bf024e088407a40218cea09540018fb5029a43dc03f92311f5614a419782c71f0e00847e084891f9607740418f09146e0634771408380063ed401b805d026212dc0488ee30f8201343e7922f0059008603f85291f0e43dc7d582c7029a000c7da8037010e09542348063096e00847718a11009a023c24c87c303d62572018d0a31e11000e0018fd30062124c756403f85c2024a001c0831f8200fc7c38003108e22741574003818e00fc7c380311d5a12447e580831f82197c0018efb10da3d747848833027a04ba063c03f1f0e00c475684911f96020c7e0865f0006031c44a911d1df621b47ae8f090bea3e6412a8a37025f203c77140c7854a00fc7c38635010646547e0403f800600fc3d48fe0807f020c7e0865f00623ab42488fcb007e3d7477d8847113a1c3c1d7403f8caa00c475680831f82197c00180551ba637540a6807303ce439c05c803f1f320b4c05b827f05020e840938921072a100411e8e531e120cbc6ce403f80623ab4001814d03ce031c7f0863100e6020c7e0832d054a0adc01f8faa818f14743ff40838062121c756403181063f4c69e800301063f4c0e98f8725e63eac6e98055040a3d746ec8f99056a05342478fcb03ba094c6ea812f1e1201e451b80091dc6031c01891270a56072411f850d261d04be0e98f8701063f4c00182051eba37647cc848f1f964bcc7d582b503ba2a7c09793371009081600180831fa6123c7e581d31f0e4bcc7d581dd010e066c10082051f82154c1df88931f320b541638a9c840b020c2428fd283a701a400180831fa6123c7e584851f821ea47f082051f5643dc7ae83bf057a074c031921b11f1081631f80350dba0e0c1609318810708147cc80830d0a021c001849f0496145c9878f86849708147cc80831f821c3c3134205840a1f2444e82b900061ea47f08631264d08160498d1d1dc6094c001820507360f147ec862f0e120a3c78482b9261e145c7e58d31049908167d582cd0d0a021c00182051dc6092c7cc82eb0cc2247c68e8f870f924c4c151424b81063f040318ddd1f0e11ac03f8f5d03a211b2102c0030522092c041c08304090a4634280871f563e64175891f1f0e094c989883b1fc23f64318870905220a3c7ae8a371e11092e7e08fab049611ac03f8f5d03a20d142378fca84973f047d5825504963f7432f82cd0d0a021c7c382ed006a400c4888f0888d70814235446f8596197c0018d271fb21ee499f446b80060d147e58517261d0d1604386851d090a8e44e92551fc1092e165865f00060a8c7e581dd21ea225444e911d0f923bec8f9932f1eba092c78442a380c6000c28b925d25d618bc7718e631fb1092e51b8ee2840b08142418fcb0d020b2c1268255000601540ee81d31f563d740a68d63005a0a8c868811728a108162418fcb0d02000c165824d03ba074c7d58f5d1ac612fc151933320d1024e2fa8f8680d317d47cc403f8caa1bda019c86d1e11000e1028fd3007e3e1c01980691f82197c001852b0e1e11ac423889d075e3f8422288071f55000e0198491007e3e1c98782051fa600cc38780691f823f2c32f80031e1200fc7c3865500ae3cdc04982dd088a09fc7f083090c621a1c44a911d1df63d7491d81ed024e413c7cc82b30e1e4b3c1978e5303b7452c7cc409389ea3f4c3878fcb1f560b240ed868f112a226c438856901262f0c55084d51e35024e16992bd1f3101a6243803380063c241028f371d5a00cc03480931f823ab47cc80611fa60b2c09d808f0f8241b44108d4081273ab40348f991e6e00cc69d4069807e3e1c0018f09040a3f4c79b80691fba400c1688fab03ae11b2034c2051fa60b2c37f92c1040a3f4c01f8f871e6e0b2c019813b12f2024c7e081d726063eaa01fc0031e1208147e98f37007e17d431a82bf1f3201a4756846f1fb219341a2889721c635641258ee3061245f4267c89f1fb90d167e98345055e3f021a2cfd3057e130c1a2446f8bea3e647e982bf007e1c2431d90e3112e133c32d93331fb901a67e9806921c6225c15f8635232a199a034c2bf1ab2092c90a8ee2800708147e980031f0e18d415f80691d5a121c7e0886d237e4652034c0031f0e08147e982bf1e6e00fc26d80690f861f247ec90e3113a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32da11fc017195d08f600b894e8463005c65f422f802e1852110c0170a6d002600b8008840b005c4e941ef802e273a0f5c0170b49077600b89ae83b7005c4d541d5802e268a0e9c0171335074600b8990831b005c4c5416b802e260a098c01712fd04be00b8d16823f005c4b8411b802e255a08bc017022d040e00b894481e3005c49f40ed802e24d2063c017126102ee00b8928811b005c08d406b802e21fa016c0170c55009600b802c803f01ac8eb401784aa007c129808d0ece005c3128617017600945e787190d8d02ee1f183eb1619023600b801f054a187c012841303de005c21b8b0c80bf162c8834017803e185c12a862904a600942098bcf0d6205ac12c808d002e110c1ea86530e8a02ec36480ed0af217f200bc08d004a104c00f8bcf0d6205ac12c8653004a104c67c938d002d00a64a382b1057a3c3200bc025003e110c15283db2282185c00b80290c52017a05dc1f90bf902e62fe90bb012b122c93840938b8248b202ec69f25d1007e4aa801f0c3e005c0148629004a017467d809307b20f4c3b1808d0f2a2634000865326de065440b873913b5024e0128413179e09541299418811b024c012401f92aa0094184801f004a104c5e786b10286096404680cb0f2a4d84220842d125a28743f0890b131a2504831934313b5017e0c8805e81270c2400f40918f423062046c25704a6485c01240838a723b5a034c5390d650186400901b1ffa0aac761405f8e86206a02ec20b082a0962021c19b297d00fe2be9118806734d40298524804324d48664005a15a2cf2001c06501761ec2000c03f00023ab40018fb5006e00cc44e87c909b63c2444b90af000a3e640108fd30c66126c93f84c3099e3b8a01ec803220d00ce0108fd30e1e00cc7e5803f00423f4c0018fb5247e3f740008ead006e18cc345865f1f8204ec01e808f0f861f1485788511b0e13d426e85e909e2072c236403d80ba3512019c0210006000477f400580063ed40008ead006e00847e98633076100060008fd9000a3e642fa8f8700423f4c330803f00063ed43878ff70c323b8c7848321234d00060108fd3000a3e64330803f00063ed431987090d160a3c44b88951e1242bc95e8fc11e26000445e8d40800b00fc0018fb500ea001432c80331fb212c43358f8705a647ba019c0211fa6001432f8fc10e1e122c7e5865b1fba00fc0018fb50d4a1a3c44b90af21c649fc77180331f0e010c1e891b706123f84325926d0d961c54221403385a620ea002c0211fa61c3c002803f00063ed40108fd30c661a2c96e8895223a12c47fb8fd91dc600cc2458fc110da3c2490c91a706423e1a019c0031f6a00fc0108fd3000a18cc3458ff71dc64b742568897215e117c2d990e300ea3f2c24b847309ee36143408fe11e6e020c7c383d104ce23c490c831106163d7478488b7026600cc05880b503e6282c7d5837d045d00ce1e88309008a484407880b3215900160018fb5007a010c7718f8705a620ec7ec84b1007e000c7da80211fa618cc01e8ee300863e1c169883b1fb21c243458895223a225c85780411e6e4c4c7f08005088e116427c87351f961a8c2458fdd1f82400c019403f80c23ab40108fd300be00fc7ec808d1f3201d40348fdd054a00847e98dd31076193c02495871dc60a048f782c90d023eac7e0831d108a394c1a18f08811b00841598fd280d300847e982cb05660b247568f9924da3eaa01fc0211fa60b2c15982bf05921c247568f991f0e3eac2228fe100423f4c0018fb524da3f7432d80691f82122c01f406980423f4c32d800311fe3ed2030c02105963f4a02fc2bf1f0d00fe28a8fca806318447ec402180423e6404980311d5a00fc24a8fca807f00c4756803f091a3f04699825300423e640018fb50ab201a479b92f32626017c7f0852b0aa618f427c8ed300e605344198841125242bc030406980623ab42468fc100423e640018fb5229621048578ef5096212cc7ec88a51dc501865748ee280bf3eac0108f9900623ab401f848d1f8219b40018fb526263f8427c81d512923d7201fc0311d5a008401f8f98806300847cc82b100be3eac0018fb500423e6403480911e6e02547c382df006201841188639011902560308641055608c2048c05f1f5600847cc92f3012502360d78fd8806300847cc82b11fba01a402f8fab00423e6403080311f0e4bcc79b8ba7249101a602f8fab1f9600847cc84891f8201a40188f8705be0ac45cf8fdd035e34b47ec40699f9612247e080210aaa3e6202fc0211f32000c7da803700d220143e488471bbe3f2c244805e8107000c7da845d1b0a12c42598f371fb20e8c771406980423e640018fb5006e020c78480691bc63d72034c0211f32018415a80031f6a00dc041808700d23f04508808f0f821f3c78480311f0e12240408fcb011a3cdc1188601110d023612980211f32014c0a6802d01720cd4081408380d23f040108f9909862e7c7ee406980623e1c12980211f320ad403080031f6a00dc4188d6f1eba0cbc03488490f9620fc048808f1e6e072c0938053029a020c4ab8b828107021c50840698042076a02fd14b1f8100c6034802180063ed401082db1d5a00dc16c8fab05aa3e1c152805f0f861f1485790e31022252c04a83d125da13d47ec83091fc2330490f8fe51fba1c0c01082d51f0e0a940018fb525b6) (ReplayFast.packedGroup 6 0x1b347e443df87a60f7a2aac799195514fe3cc879d195114362868ca48a7305644094537882a269a29acc0b0a5f29846484529a11e220a286c50d14d914763ce8ca68a2f3a3c9a18c1e8a1b13546484507833e31e227ccc0b06ba2f3227bd401053601fc95144e9919a4c6a26dcc81221512fe219819c88b31e8c0e343b98852082483188cd0772208a226c7ef29e500ce13d827d0065112e3d28456889314942749506836f0884aa04007836e001c61f84f8860f1f8445f8682800f250c003840f000e136c2d885cd08961134103830710562324686800709b616c42e6844b089a081c2c487eb043612d44d041b7836e2772223c55926b506de26d85cb060e001c2d8844d0896081c41588c9036e1fac2078a1d2682268219ac6e904ad0c1e18384db0f3a2742183c4db0f322db44ee41b7800e136c2d88207089a112c2e585888313139ca97417789da461a003c307000e272a0b4c42d0bc214344264007800e24ba006c481114d001e22c8007001a170c2d78559089a112c956890d0abe26ec0bb89430412173441487ef2216263a006c4f71219001e0038d371365001e22c8189134216bc226844b09ea0cd4003800d13ba262448a873b128637442e6882b09a623244e88d5d0fb225a2006c4f502fa0ecc98786f8800f116427a83351342072c2d78559088e113422587330d9a0dec20c93f7097e001c0068db3036e212a006c05122d1001e22c855b09ea06242d78447001a001c22688590a0e134c0b4860b088e182430287d30faa22d444b875b0d0e000422487270a2e19147d745178ca2119c1c0874a8893111c2248fbf1f6612147e841b78b9a250a0c4c459031226ec0db8d37066b26ec2ad89b2836f157c4864189831234dc0c484590ab226cc19a81b72892107423a87990b961134224844b0aa61d3c3c288d11b72339225fd44b036e05f49fb8a1303fa02fc12943358396172c2d785590a3a145c0be83d503fe066c25f8429066912fe46e84d5097d14762ac85290a2f14743cc85cb0b5e1134225884b0a2d14a60be8a1327ee08840dc809703f9147610489428a2f22fc6b5898883131164486818909ef15844d9434591a20b4e3c287870e9e1b4c1a241898312250c2f0823c83131e64a1c41778bc2139c0bb818904861614078802508fa0b4a121c5e109ce170c105824320d2286c07883f32481116627b845909b51456829858f283d11662d787990b96111c2268449089611647c4450d84aa441a27bc9dd09b613dc2e685af041211342258f890f3a2db44e844f789ee250c61f88f68a0710bc3d090b689ef13dc26d44f989b623dc27bc4d5134113762168130848310c408b8240847b1054216823c88b311646df44db860e272a268c2870785133e92f819c897f24e46948904897714d468844b78e76448a22dc77f08b512b63b2800088e7215c281446f82de0752235c47521d9117e2e0841b20ae0954829445b8eca1d6400044599b72120c6d9438388ea229c97b933909da13bc38b9539031a119408d436b8b1a314a183c30711ee334c235430787060c1c1b5922a860f30b43a787a30bb20c1c36885fd0ab215c42be845b0336472c49d893908b241bc430445b889a112422d8459132a26a429f88650fc6521222dc44d0892216443088630fd614fca42899888b316f4223844d0a0605844864383824e117c103840f08d611bc22d85fd22c61e543d2858d0b1e0e0c22c85cf13a2135c4cc919f283e091c2a1445b8ae215f44ee85bd0426081c4dd890d0b9e116a237c46b0bb61b444d9446d8f4a0672235c3071285117e1838943046224ba22dc44d0896212c3f08d05125d0cd6104844d089616243fa8236860f0c1c19a437d81f208e46d387f30e9e2354a69834588ea2562183c7a3060e174c4ee4307868a1e8c1be83070412113422585bd109620a43f087ef28da442c22d94f31325116e2238449039e07347d68fb9090e3a8a1e8c5c10bed0ebe12585230ca2514a1a2c307281e175c1a283d108b6117c1838209089a112c2fb86d10b5217044258829075e22fc468846b0812103c48d892711fa24cc9f98dc3122d11ae1c18e0b1359117e183845d8f4617f222dc3070bfa1e8c18385c70bee163c2c685d10ba617f44df8475233e507c876811523850f461a283070bae446436885fd0b5217041e885d30f4611664d289d509ae23ea1e8c209089a112c42587e1117e0ebc1e888d909ae249a1e8c40f290a382c47743af932a24742078383889a112c2da884b117e0e0a1d1c0b103f90e86065844e872b507c3c5919e8707274470589a086fb0c1c88c836b8b8224ba1a2c30727990d0e35b8d0c866b0c1c2fe432d88ea335218ec7a30bf10c1e2be830712190c4643587f50ed50c1e2b88577060e26ec2e889b3041211342258ce4860f15c418385d113750c1e43285591376113422481a10a750b4e2f093a2859b0c6c1cb42cba0c6233468742c784d64db2160cd99273e297215cc5611ad6241c464858310be0e9a041cbf717c2421c583406980d2020a15bc16f044109265cc8c5e832301341248190856b50bca7842af85620af47f942a3875634cc1014291804a063c0ca80e32a890a3e20d822884cf1a94268426583e20f6a010c13d28e5005e00b802084b3005c68f4257802e259a12ac017146d094e00b8bc0849b005c5ee424b802e)) (q (ReplayFast.packedGroup 6 0x1cbc2ab92ad0f4e1e2c8b8438387b203bc1e98413221e1cac056848b070616862ee84c909521cda1c1c28f0416177426592710d56414c8bf855704cf19dc8ac424385ba210419340ef81de139c121843707b2168443f872b01421cfc629423b91b6148a077c0ef048610dc2ee869f0b4211d424f8497015a0e0a077c0ef09ce090c21b83d90826168443f872b05ba177423a8267047520c62ee91070376046a077c5e901de1e9a2d0c4130bc2213488381bb110e2134ab680bf040a014497a40ef87b2090c21b876d0bbe21d40778b8310fe11d4418855309da45aa077c3d308261cac05080ad01de168427789210b3d03be39580ad221e17a42e280ef22be490243ac413109a441c0dd8875110f02b416e873501e202fc1914875909a104cab680bf040a4bd4136887484870f64209888709ce170c8ba82430452098443f889381421caa443c3d307b20a3c303869f07a60f6423a8c53093e02b408c917f10fe49c4956416b8bba441c0dd816a90ff2e0c629487d8bbe224485c8b8a901f4284407832490f301ec03882ea90ef0bec20993ad2141099e43a91650c9a099a43ac05108ca218a438c60f1e7d21b62d0859e90d7130c67541998fde418c3f190651102066227fc93d1f9213fc7d6452788560bec20990a10652149c3634865841e437a431d359064d218604494ce90af215c5ad426784ce1b1a397d53d0cd20652194c3290c9e0c8a2cfc59f0e5e100242cc5a3283d215e5aa87b71519214634d9520909715d46294849a2ce549a1c6c37102be0e32423d4430205211624b804b093d210e13c86991d0121060229164907f11d40099273023120c623a92f69057139c2a6808123651cfe45581bf004603bc887447f8bba139c2a6847f0e7e07aa410c4d515a9206e26a8c2e90271564169480389aa2ca23facc651006328a39ec5dd0ab21ed450b8a730fea334439e480f809e4582401d50f167519862ba866087272e045b587b715350e0e98784670d8a49f419394971005046623a85dd070603c408c8392900f281ca878a4a900b012c02a81fc9007030c2644801893e126432384668fff1db417d8d148feb156433047d588360984490817b04551f4e5338a4b0f6e27ca0dec079219905ae0de816a8cc311d433047cf8dfe2dfa303c4d90c0d1f3626a87cb98aa2b543db8c8a8f8b27d42b08a688f87163496647c194ce1cec52547b58f6a299a15cc9f514d229340b182b88f73292c63a8a66857327d453482b914991ed62b089f2893b544c93a849c8973038c3da41d189de0ddc3d885a70aae12e40e847b782c60ae23dac0eb01e103262c780c88e6313b439847b19142155a3cdc0e30df306e437c426181c609823b3caf10ac2328a3adc5dd085217342f4828f0eb617bc4478e3b11021d3c0cd8d25235a155a3adc55908ea1d123a5c88f1e0238ec4b9874f0da6066c07c847524b51d162ee94368e871d3c36980f924b51cf62a9874f1b4e03e499c428f88361634277828f20a603ac0ca473989aa3262121c41b22ea346408d82428e6b0fbca3d89208e4f16ac2d68b728e1315d49c8470383724ea2380d45911bd1bfe39d8b688df306cc01246e981c60c8a36ec79d14e11b6e3ce8b908d9f1e6453946cb8f322e4a359c47d09311a2e41c8a5e8d0f35ac5264683836605bc0ff467f88ea1272332c5750cc9199e49084008ccb009412994148cc3465c0dc92f68cbf0c8c193864326ad15a639d8adc85ef0f2c17b42439a32090a0dec11b037a03c4490856888a3106c22845898ac2327228bc79b195513e6ab88ca488630574300426181d6009212fc25f04c2145a035c06b14da1434218858923a60f6427c460587b2474a218c50d00d629b420987810eca10c4215940508da00043028363179910c6286806b14da197c3d293610861197e3c08765000230ec1ad860599524e1463b443198760d5c5e6424185f6181208bc72d29c100f621882fb0836183401e8241022e074ca459068807b06c40b7803c8cb7101c10d465980e60722329ca6118110be620982f886db15e41b646518b6a16e46434641a11635aa31ec0e30b1a07540e98156897f1e8425f463998ba1cec64d46318f425072317c5cd170d18163788ad90031129625286048a2f145c302462ba1524422314c7e311c5189e21689808c4b216c30fd1dd289918762c58f668c3344246054617a936521230ac17d03fd18360bd80eb20bd169637385a50e3d182639186db115218222d9c637000f1cf445985b28007001c001400f800e003a0aec00702b9182e00387b68c13001c43a4605800e21e2300c0070c1916ce00388768a2f001c3da406b95ca16cc648806b0a1a2ccc28b8a6d290a1f8483182470f3e10ac3d286e70e3e1c743218b870b4a1b3c29380f929e232aa2d2cd1b217e006416c95108a2f324453694850fc2418c2d28b6d0a2e2e1a2d2ca6d01a61e942168fc70336067407987a5081e42eca0785bf0ab2326c0b090251d960f1c9f381928a2f145c63d8c3d08423852035c60114da2ccc28685a51922034c61691050cee1e54374951d0c2203cc76e80690ee601ac770460196663244536950d194d17e62da873b2a4d17d6210819f0b8f05845a345b38a1a4e342c445a5994e1e5c655458994da329c26b8c908b0b04e476445838b7a36622b4c4a9290d071694181c48ac7) (q (ReplayFast.packedGroup 6 0xa5e14b82fb05a20a54ac78def04c2166c08143358f322bc2082c5530b0a03bc082910309aa0cd45e1458581de16140828413088210b42ee86608b0b03bc2098441085a154ca5093e9289d154e0778105299a181a276c799188d0cd63cc8baa86431e645ec42678eb6154a121c6f9109508ae490832283bf1a6c016410583be03bc20981051a5219a49b0822b00e244ec8bd8243065223b4140422b81de077c08293611a5219a426184130aea099c24f92f5035e1a64233943d03720cda096c6a50cde1c4c379410583be03bc209812d045601c405b81050cd10b1e32583ac845703bc22180ef03be12f48f8812d2a3a400c26185dd0da6104c2f483db0c0e1b7c22083ef085a2e0c19b85af045606bc34c8325031a52341ce84ed25ea461c2ac874f09aa2f0c2d188330d962b540cf8357183908ae24d87210d8a040c233876f09da19a42d390750b8904b60ef84c30bba03e436980ef082604b403880ad2a3a08ac36f869f0e42040c27682e72a7a06fc12183370aae0b743a782c7087a1b2c20e85cd047213543f988d50f123262173c42d1061090e88886768457110c0b68071082650f483a8242825b03bc22181df082603bc99984c3025a19bc16f869d04560b9c34f86f2825b127c24d812d05d10bfe3ce8aee84cf15d413341df83be03bc395844303da07e4a7441e5885e095a0efc1df0e56079488742e785fe4722115c42f066907962ee873709522fa20efc1df03ca443c3959473092a01cca7441e5a21e03bc83a86070f22079436585cd03be1b7c8f886d308261c84081831f0d8a1dbc27684d515aa08ac23a87f305ce2354a8083210e9e1cb4200841d0f1230c41ab8bc485cf126c24f856d291908ae2e6887483cb077c30386df01de41d407785850f2217748f884130e424f04081831f28e61dbc276847500e6155c99c874f0e5a16bc2ac8401083a223c26a87cc83bf181c07781df0e26226416f844283bf03bc30381e505ce03bc83a86070f2208ac36585cd03ca104c36f91f10da652dc1e9889902060c7c3b7872b010e165c3a7872d0802107426a85ed15aa0e0c0ef92ac8b2f13b419083770d9a15b44d843218bba0984a2f84810aad0b9e1908720845703bca5041e581de181c8f8858503ca1c4c09b8327260e228a0f2d0750f221b2c2e684130dbe1b4c3908103026e021c0f2826b05ba10f41f6841d0b2e1d3c26a85ed15aa0e0c11581df82b221d43f887f30fbe23540ef8789033e31b20f2c137200a021c2e6841305ce0f1c26a85ed070608ac0ac8ad503ca1f6c83188759912442c60e48518f321d9a2cbc76f0e621b342e194b5045614642cb458582661612420c79d188920d63ce8ca08cf71e745ea437987b20baa077c0ef23e20de42f4867b0b3f104ca02928b27e60bec215859f0bba20d43738019215a43842ab81f10a9920d6209940504821e9a33dc413280a42fc41b867b27061caa407c2fb0826203a28ac079219d0de6077824706f217a48f887a7024311d42ee842b05f6104c3739171283e42fc00c88590b3a048420090cf0a2a1cb43d84515a19e43542ab437981de10ac17d84130eda333487c86f104821d7400c928b198e0b446f7958f0d62050c2008379266a005428a916090673a4c1588f4e8477139c11d919e8caf0e5c19145a1aa7e27ba264c36306ae31121f9c3f502ae2482133c49f0932191c88f40ef81de099ca00860707e601c426480212a7e0c9c38c89ef0cad0fce30380ef04ce500423a84130bd22724ab6822f0cd254f48bd8079066e525c32b84530e2e45c41f981952559132e1ad8bd484cf11d42ee80ef0f2a0e0c2659243109a1b4c13387a1221e1cac2d092ad106653a442585570ab216bc3a784d50b4720d43e6426788ea03bc13385750e56168c0399473221d168e23a85a2906b3c04406842916b11f3656b8b7b199e31b232bc4d5178513262ee84131a52198438a943c87e71774694866084e711d42ee849f25ea51648fd422f885a34a41ed843a83df184c84941d1a2ea0982077c41301de10ec21683ef0f2a177423a82730d3e0744a9e8879045e1c548cb41d18d3e11d42ee8413087610b41f983f1221e1cac1c184c90b4202d405086570952414c06382610c2607bc86686cd058e0742139c41301de10ec21782728eb713b43b1473f96be333c61345218096011c290472f80e601dc9d146ab808a00441368891064e550c43142c7858e1f3232bc4cb200a21440c645a38bba132c92191c50aad0e0e23a927084cf177426584c923d6129c133416b93d648e2077c0ef0ada05aa147c2e920b643420b5c3d90bd203bc0b5869f086e104c1c185a31062195c05082dd051d19de8bd83228caf1a7cab684f122f601ec98782e88b4702b4ab6805109e10e0e1ec80ef08ea17741e9816b0d9a1a7c20992290ab21e54426910f0e56132c2648f6324e2028405682dd092216842d787150b46414c130865709aa45fc0e8874f070619dc3ad880d10ad19de62b87b715ad0e0e646875b16e505ae1c18437082605ac05080ad05ba20c4147d17b22760c8a0b5c5e901de0e0c0b5956d292e55b423a85dd086e104c1069107037620c42a4826d00a2126c34b869d051e0c9441a840126a60de2147c3d307ea0bfc01686cd0e6105ae1e983d9051e10dc2ee84750cee441c0b584b9015a55b233bc5dd1706) (ReplayFast.packedGroup 6 0xb4a102c187040a09341a98a5e849b02b45ff4205830e30bc2d78cd3030e2de40c38ad5030e0ae41028c97084a173466985dd0702156464c85610eda10bc645847509ce0cdc2a6819b0e9e1d743af8237115631ac3f784db20ca31541ff8bff049a042c0878515001209644e684610e821492126c5dd08ea139c2a6875d25ca0e0c12684610e82147a1c0cccf030e31aa15ccb6d030e3264102c18715aa334c5bc94390b5e322c2b08ccf18d5061e2d684d309aa081418485eb030e27c45168a410c2221642ee847514c2103417888bf11922814831885f082a12ac50a842d295208f45328f67220e371c2b0917119064ccc7e2841f1f26152441183b70001061e2f5820509aa16b40c389e914c244242ee8b6d13fa23248328a4510be155c2e58a0f074e08f453341878bd6081418484d50b5a17a41c985dd16da20fc53088bf119211d4504906310be10542558a19085a52a411e82b91ece20c4aac858d22e2061c1c0908d031a01142a6869909e117ae26985eb188a08142f591091192217c45f906319a6134c2d684ab172117ae2f587d30bd6081466983090b5a2d7c42585568bd708141c98b6d19a616b488488bf1192418c42f8b93095717342128239046e17bc07c87cc87270814213834486fb21fc3a543458b96103488486bf117e00ac4668812840b135443584d3040a311410287d3040a334c5af8cd30b5a10a42ab868916220d141c94205840a334c269837d1826334c26985ad1a9603a494a905f0b1a05140a480f90216043c02381db001212acaaa8a9716fa1edc5b344ab8ab2314a1bec4d31722134c2128aef0b9a134c1be856116722244650437d89a616b46678c82868b352c94a858f06f908161a2820516da30521a2c2050b5a109c1a2839399a610541c9855910ea2d442738e8d22ea1d14240822087271d2c5a842058b5a081466985eb0a0603a494a905f028a05243b380f900e2555425583928bd717ac4434891866e1a240cd94648bd717ac43c86890fde2db45c98767084a17162e28236910f16b443c8689110617bc2e68b6d172521e65b68b3a840b16b421383451a9603a494a858f20be05140a4804706fa041c102437d8b961dfc1be8f010da6507a1a2c87919a6156421385cb10fe2c04344834490ff172c3bf943906f921e62e585ad0bde220c3448cd30b5a172c2f78881075e2c0243acaad0ac23012435c0ad146521668848a3090974194421d10917bd09de13b87b4907f442451a4833a2122d4a406ca330fb72984503475ba2122d3a021c4750085154e2d685cd045a154c885875b06862c2a3e6c19b0f991f4e5b68c468f9b1564a7447c59642333c54447b9881e102457a47b1a39e1e9a2cecb211a422fd21bec5590ece5584196842906f90ab6349871e8087233483185dd055a53cc688859d00851e465028d2114611d6e5ae8ccf18451d0e26984d513e11cf63cb8c928d17181c34541b7802a06da237c17b08dd074620d81d08e6b1b144214717841652d21c6c407071916963d285a48c2b0f5430a46f3882e4f52228c3d708a11a6e2ad8cba88b714ac22d43bb8aba0eea337c4230cdd00fe2e0803e8d0f02b4035402180e2008233bc3d30d99195e94582fb085611c42098656870b103c1c2466f834a33da015c799005517160cd83368b47134c57745578b9a111e46887ef110634449fd94f329e217bc3a786d3033603e422343af8852155a00bc4750bba0cdc2b68079002e0ebc2a6459f82be2d1a2abc4750bba418c4668239046e03e40cd92e524861b4c9c985568b2f052c00145878d7e3f6a2a9ca7906862ada078c0f1220d12ae08581da860b1cec1e5837102c6161a0c3c419030e088a064d06907de032450d412189560c12056c0ad02424e92006c42b05f60034453886b291d04862e280ad024217a41f886e70b3e42fa090c5c5015a0fc43d090cb024114862b691b287e3050c8f68470837702d434f837881df42e42a988a6815b0fc405685c5037603bc3c886cf04ed0fc60d180ad815a0fc208cd0650b4502b605681bb0b8a15b42738013107e046423a87170a4102b605683f18b8a1e843ca81bb01de09de5399439142d02b6209822f0bc252a421681bb0ada20c4056846325e906ee0dd827711da03bc33782771a522d5c52d8a670d9e19da13bc0ef0f6a06ec0ce842d083a0fc433785e914b61b3c13b8f01111e3f34369874f0eb506ee0dd80ef0cde34a43438a1708ea165a343c0ef14e519de33b85ef110641943dc86868cef11d439e4597885206ec69480ef14b61e54337873d1c763c04447897303361d0a0ddc0ef0b8a296c3ca866f0bd21ed4379869b03762d5c2f78881119a290c13b8677101a004c99d86d30e9e4fa49ef8d530eb637b213bc597143106ee34d86f30b8a03bc209820d0bc210b4426910728f610eca0081bb144e168438c89971c7e1cd413b801328e60c9a2d0c5a108a51d6e2ee91ad232e2164a0f92e522e201e42ce87b08de71714209869b07a609ac82e83ef02aa0c94355d5630e3252da34dc0ef0f2a1f4a33bcf0127f6109c507466f8fb21712333cf1f0a9919864f88a55199e2852325c04b08cd18a60c98f348a4345c429045c581de1a2a2d1d3a70c51166e36a88ce8b2f29644fa87c5199d16168b686668aa742e4927410584da1e9c8e386ab05c903be07793a50209)))) (q (q (ReplayFast.packedGroup 6 0x442c83184d3060e2cc2284cb870b5a333c1fcc4d318ed0a463298b30822304447888cd883c7001c284853503c604441fc8cd90b164ab4852814d044201cc0a341e3885626041e382970b5a04a430c855f0bde2204441888520c641943ef883f106606846d581e301f20a4241fc5ad10a11866094883f1106419414b86188a6b14240038cd30b5a17a429a855f10960df42d681290abe17bc441906510a31fa4aab484ba52a15fc0e188e71ead14d609485ad0a6a162441fc5ad0bd217bc27c87cd068b043c1a245899106419430c4535825217a494a84f90bde22042c48c3b05962e1a284c509000e14d46698b3b025216b43058b330abe1fa42f7862b15e514d66698509000e04a429a8cb5107e220c832860b0b3a20ca41fccb511061f8c6908881119a16b43f48d010c162d2229ac0070c1614d23f4c42919c116262c487e8901b34045b845098b5a001c2848cd316222ccc1a68b008a13001c66985ad025214241be47e998f6333c5c4437d86fa2e4a284c509196a220483188cd12de1dac5b8450998f22e1c8859063060d0df66238cab069b109467040cfa0ca0ffa003c00704ee2b52044c089079a078a003c0cf048e001c1be8277192e1364284400784ee033c00383b71931001e067837d085617a43bf834d000d0df61be880d019d0df606782470f3216bc13b837d16f1142613b8a5e800f1e640678277000d0df6214837c800f16bc2158b79109620fc3f4837b17fe10344ce8b2918d6214ca68819f117e468468685090eae1d4c31b86b5000d212e9c48b28907f1f8c2ab480d88fe2032418cc4909e62c6a409caf91b322d82406c27719311fa62d783af9652366462a4277819e091c13b432d8166052213bc277065a2a621a2c09b028d0cb613b83450e860ebc19647458fc61ed21d7c3b7019d0d1613b874509aa27ca196c32d04ee0cd2196c34504ee1d0c57885cd065a0ebc44047b5955a3484543434d8f4e42da196c5cd0b5a033c2f78559022a0cb21a2c74504ee0d1426a89f4868b02b42148345155909de13b8795019e071c1a643e18f320f821a6c4d506990e0e3cc83828f271e6460a434d84ee0d3436744db8d7e2d3a13bc4d50fd2135413b834d019e134c53885cd0bbe02b42d6879314ae1d3c66784db0f6a292c6a1880c8fd30d3450b468d919a418ca79868d03364b8a13bc34d04ee1fa44419065069a02b4aab47e99102418c1a685cd2216135452b427784ee13545ab42778b5a17bc26a82768fcf042408680248d1337943f588cb2aad149e0a2814709521a221a6c0cf069a1d142f4842b216e1e9c1dbc6f10fcd0a46043814684db10ac85b87a7082a082c17d80e90cae1ffc44583b70a4e417c0a7826d021a0a423a2c745019d0a5e17d8657076e10ac4c090b7082a254414b871500311f9e08a92e48fa72d1412e8b508f9b105474691750441195e07486568f6f10546a18e8d22ea0f6c6da82208ecf2204831910b19051676440888320c61f8c885859c8ebf134c5c84745822a1b9c9724307881e0c1a2cfc19f0842167a3a0c8811106418c3f1910b1b323132318c4d3182511fe2ef8630869b033c215834d0f2a1e649b984110e820f8436d85df0f1e1d3c23f47418f2a4e943a0434d819e1d14215811521f21bc41a7834d07ce454c93481468e97032c32b4745819e17a43a287a7274a18447ed86b70d7e304a3a2c0cf0c161d0621581150dce5144392c145028e1a2602280f48c1710ac17d94208bd7140c5c88b7116d20bdc5bf929506aa2d42169c40f0e790ab621182d2830f2b2c1b88ac0819f0ab40c380cf16da2102156c18709da033e2d78187055a033c2e2cb6d0ac1033e0c380cf055a13545b686dc855b0ab464c8187019e0ae626a86ce819f061c06782b90ac31e7464b42b9819e0ab415c437f881a1afc69080db0fc21f9ca3f882310160dfa255c19b168d033e0c380cf0956145666986da89cb1e7460944ab830e0ab406783e10bbe1e54217878f0e9e0bfc23f84110b9a1e543ce8c832216067c3f8843d103a0f1c1e983c3050e2f5223fc5cd0f3a320c26d8c6287c31e7465940cf830e033c5b68cd30d95033e0c380cf05132db419a40cf830e0ab4067879505120f84281892506a20c821f0cb6d070717346428b3b2536442a144c2f1084a17341048b6d18ca3214202910b02b70dc43f983e0819f061c3ca80cf066a547455640cf830e0ab43ca84ab0822056c0678289216e03a41f78aed08850a2620892290b9a2cec642910b0fde1f8c6828ca2819f4a54067415b882217343ca8bf3182a442c0cf85df085e1e3c9e487f10e9e0f1c1e9881d07860a1c5ce40cf90f22db42128c85033e173488587f1103a1fbc3f18411081e2d1c50e81590072056c06789d90e6a15b483284e709ea1734104822d0a5612d4257877d10520cdc23f87330e4a1d3c29184e50706182c28a8289075213c61e383c289571e542788c65182a104c25588510ac22cec85b80e907de110c1db832305ba05222b0c5cd02be3e8464244aba52a12aa278c5cd0f2a177c217878f2a3a1d3c5f984db17d512ae59d8c65084a17346cc87e120c61712230c207286a102c3f443b7882a03a44458c1720bd0e9e1e684d08727109caa5438181aa034c58442ad8f32061a102c18d0559061e0c38205185d0ae65b68c9884b337fc594424d91aa) (ReplayFast.packedGroup 6 0x334c184c5af000e007c648855f18d6333c5bc41e3800e078c184806b04da007c1d785e7047a0d021d7c00703c601ac00f855f16f231ac2d78cce83c7078c61f826c83c7078c00381c304da007c64885c90abe2de40d083af0b86140c6a592ad0c2205647ad88891f4231aa0f1c01f000e16bc0f1855f020a220c3f18813199e20c20f1cc67164a2dd40f18c5086830d0462a43af803e1f2a1cfc39f1626058c591439f82be058462743098b5e001c00f830919210e0e68081a50a1109b62d7826c869b206433743418776322a148c8cd068109b6148801f04da041444088cd19320d066808c6a8613041444187e3075d0a4600f8799193109b6003801f192109a602684c082b712cc2578472820f1f840ad87e4803f07ac083801f09aa334c36e41eb820e07ac134801f0db6007c003851d0342157c2e68415085e1e542f181c70f1e210421f874f084a0f1c54a8bfd0a7220d2134c1eb020e09a4003801f0a3a1e5427286db09a6071c420842519ce1fbc3f18d21167109a62098007003e147421787950b5a1b6c0d084d3087a0f1c13487ef0fe2207413683d30cf6320c2f181c70f1e31143a784d084db1f8c59c8d9918c509a63ca8ce7084a08160e3884083d7041c1f0801e820f2db408341e38b9a167a0e2c1a50eb241ea0adc85d040e1602083c107003e001c0e2815a83c31e6459d41c589aa334c367415b8aaa157c2f487930d9606840f081c50f2607843cc8c65080a1b2c2aa82090f2a42dc22b841d09da339c64282f102b507861c186ca820f041c00f87950345041e0038107003d05ae3f988d52a65041e09486cb0bd215543cc810710f2157c26a884b0d9d041e3cc84d50d9e041c3058c46820f16b43cc8555081e06841048795084a25b46738b4718ca1fbc0b087e320ca328c3b2821b0e6a12d4257877d10521ccc2709187040a07aa082c5c9198500ee20f83c0803f1354082801f0076078c0b5855f000e17a40838b6d1a8618442bf8fc519a628b2083c1e302d6157c2e48007020e2db42d685ef11061f8c2698790820f179c1068411085e1db44bd9131239651ec0838d23136e390c1a085a082d7001c6698a6c8077007c0b5803a838b350c2bf81c31ead05ae0b585ad0abe17242f7888320ca4424318416b96da078a01dc105003e078c2d680070076350c5c395710b9a05aa01dcb6d0075041600f810503c6001c2f481c50bce2db411e86112ae215fc7e28c3f145907160f1874b082a078c2d680070bd2140c30881c50b92157c2f7888320ca07848a986f1022a0d2c9f683db0f9a0b642bf93b90ece1d6a0f0c50309a616b42e4855f0bde220c832875b069a210a0e2c00703c618bc28185350b5a05ae2c485ee820b007c2d6800703c62db401d855f0b9217bc44190650fc604142698b38820b36644448d0c8077134c148401f83c2105c0f1876d000e17a42178105003e29b42af803b0bce44c46a19477239651ec2bf8e5b001207144da8223238e0c6c7c78f7d20ba0a9c513403b8b5a29b42af85c90bde2204831803b12a653b41e9824080770d3450b401f885e105c1bd8309000e17a432b859d01d2140c6a189810386417411195710afe0e6c1cf8ed91efa3f247ab88630cbe00ec31f860f1cfa3f0c134829d00020afc3fb8f8f20da007a082c1e3000e09b41ee90c1000e078c1368b6d07ba16b4536855f0b9217bc4419065110220642f484bf034a04144928cbd0aa61d3c1e683f9078504168e385e7085e105c29e83d304d604148b289eb0d8e05ac2d0d4e51c6d14f62a985e7085e14f4a3d85a08aa728941a189f88a7b105ca2c88df263a1a8225fca01068629521fcc28714850f762d68a6d0abe1f6425f426d99a6078c9e8826d0b5a157c2e485ef110641941ee855316020d0c5c843dd8fb2078a136ccd303c6001c5b683f9170d07860f185e903c217ac1ee826d2182157c2d68b1d097f134c330426d8fb209b21eec5eb03c60f742d685c90abe17bc44190650fc612fc29e43dd83c625ec3ec85ad0abe0f7466784d3190517ae0f180070f7107860f180070c321cfc3a585ad0abe17242f788850fbe104c21789810b3a03a46a583c70446170c0ac81e10bd6215a30cc00703c61cfc32986188a7b14f4524834313fd194e00381e30e7e1f642a98cd307bb16b42af85c90bde220c83287e30ca60f722a9c5ad0abe17242f7888320ca2204831834d0aa51cfe2f48a6d0f8a352c2e1873e8f8b1f641fc8cd3170a2bec5b188e10ca50fe62e683f88f734f44536474b96da20e23a0c34d14851cfe27c857f0d9a18e47e446198b5a17242af85ef110641943f1853d13fe0d0c5b68a488a7b13cc50343dd95fe36645b341e383c60f7429e4089834a022229ec4d514e50f760f183dc8a131d6429e43dd89aa001c035855f00d616b42e585ef110223346808a5686fb001c03541e383c60f742848cd3000e10542f489a706f907862af81e086fb16b41be459d885a03a46a5905f0b162604a3d91e7220d14260f18cd3000e134c2d68c83084614242af8759111d14262d68b850fae333a1eeccd303c6001c284861902522e4c2d6855f0bde220c3f18ce1069a1f142ce874107ba1cfc3a5821a8c33134c6544509800e04a40f186190a11194e3dc8e0a8c3316b43f4855f0bde22044668d0109a62dba284c5090a6b134c3eb43f987f2)) (q (ReplayFast.packedGroup 6 0x564255820081f716bc2e684d5085208242ad84e30056223c4b98f890d7a1ad43a8875501f61292223d08507da0f5422184110a4e52ca08cc53d07aa10442d781b516be17342f5862f0c161b848428b11085e046462384470bcd182e3178bdf0c36182a317c79511d9186e5ef840d20e616342c58c2f0d7e134c4768c450f2a1e844218c47117e00ac2f385591a4918662ba88ea8c172c445308c2e8bd7206c5214065988a134c617400f80ca003c10c45e798761d940008c470eb230922e2c61b2a1506d666981b48b431d942c480008b3b000463285898eb2312a0dac589036a292a2c4c1b50a7110d63cc8c64836b06d40488435210902460da8c3f036a007c4f9801f012214d22c3c35306b6304a0dad49f0369160622d8a568abf156c59741d58eb2295a0daccd3036906de1368334836b09b441089f2836327d426a8ad68227044c2f28cdb19ba0f8c0d881b5044206dc06481d48aa734845544527815e004a266c6d30a4e133229ec01f157114e626a8c548a6b136426a8ad28a471d646808869199114365348d0114a114262ad8c8c861b08242108e0f0fde1f8c3d9830d14390cc620a833086931e84372878d086648a41f393bb21a60d22282c7a704dd0e3e6b5873b02ce0e3a27cc371050e383c0d694da89d3005400881c8838b0714434953289c3094401244d18396484c27c44c1812e15d435944bf816207ea25ac371166902165098085012e02ea042c0e114261be499d8085017507162e781c4895f07ec05794e288f702c42bd820288e73444469881d0ac9112e1c988d0887f32c43b294c7000110662ae9024878715d424c41d383a6028c1e1411d816204721fcc0ed03f90fd609f825107bb043c01243cd822a27020e9ccdb19ba0fbc0d881b503a602ec9e243c399ba044c0d881b5017604fa1e0c4e90d190bf61778348810b043c042417182e206040124177849605da128c2fd2789093e127825110450eee3ac8aca875f11d48b8899e86ff10242078a7a868341843014339a85a4422163c6d50d8103c61b893bf06722d92060c5e101e102e607c81468127030457580930b4a2b5405c938d058d0ca685d918303190b763d281a2858f1e9416382dd03462a6216ec5d3150e2ae44f9948523ba216a163cb6d15e102e63d281a31532104c3d285fd0346474c0ce83ed07de42ec2c682dd01964e34163841d0ba62a1c50e87e120c608e407c80b885bb0c8c0a4814506524f14024807105ba1bdc0128571218d0b1e3c08af081272b545568aeb0182024c1638341048e2a621a0c09308961e945438d210fc2418ca7880f90bae1b9c266871f0e3a129c43342c795d60304163809395aa024c55689f306a62ae2049c7a523a60d040499287088210b454c409381260d043d2837f23a60f4c3d283ae86ff170411885fb151e175422d8a928683024c9c684290ba61e9405c80f904721d143f740b98172051a049d1d307760d040498af123a60f4c914922b080616fc33b819307822b0410385691e6a059c5538ab3158e0bc420f837e878329dc53c8a7b14fa1d1c178841f06e237444608d5c8127024c1188a9a87774a1c9bb8aaf15760d445514341a3a60f4c1dd83c116da0d021e0cb6d15110eee0498af0875f45043668193150e2b042b48f3502ce2b721d6c71f091245c21a0c209155e2aec56182f1084a0dfa195c5bf0a4505ae0b58e0e863f1cec28242c78f3e2bc215ac4191bee05d41108228843715c497a4105a3ca086a06cc0b323bd03562508673093103065758ad5056a18441958aef056a184406c80d50b824d2c20a82312016030418f8105058d0c7e3ca87a315e210ac1639109117e435c54c42c789ae279a06ac6b701a904161aa8ab881b31e543d180d915e208c45569109117e233454c870527f503661a080d914ee103488488bf119a041453c93fd063d0416215936514ea534453e40d98d6e0d0c530853301b222fc46490630f7e51b408282c719a62a2a082c901024e0cbc9b2810515150d065578a6115110cae5778711068103560798edd065603540698a768683395c2c38aaa8657278406d89e68613091c54842b595aa2bbc15a84d713e50b1ea86832a856b1e049d882c715a62b5c53f879706122ac415a8cd315210ad63cb93fd11a223543f187f3056a2872184d3b114fe1e0456b936527122a42163caef058e0c2218fccd314e90c266698a98858f0c243ca831f2762049c1638a870657174c35b840f068614cc39e88bf1192036448190630f7e53cca78859728d90b1e1848795063e1adc9d8878115122aec1a18533084a22fc46480cb20c61efca36814502b203e411c85d115ce4a3456f816715860b1c1ac8aa2863f4ec43c0936515322bc49c48a8686131e049d28aef08861adc184879715760d6485943099fb605b43828fde858f105c135907f260e078e43183f5058d003e0a5800e820b53cc2cb94f0803f007c13685c50113078c208826d085e17a400383410a1a157c3b6801f0612179c04491311a86472ca3d857f1cb6348c00489b5137a417c353831b20ba0c7c1d68f7d253e3f148b4847b0cd63eb2044c01f1652007c13681e3068217a4003850d06120ebc2d781051106419483887331a1a1ac43f1946d02b22874065808906564152044c55f0b5e041444287df14be02245e143af949e13640488c688683) (q (ReplayFast.packedGroup 6 0x34a40da8cd300d6112e3c1869a867f1a6c44187e3012a201a0bccd29095e112c6698179067e01ac25f845b17dd12fea2687e1119a3404638433f993a301c2e4833f288d05e612381b5095e081c2258cd3147629b40bc8a2e895f2cbc225ccd3089606d4a8787e311061a6c255cd2900d5112e69485ab19a62cec2e5853f0bde2204466806b03d7340458f41b7816e2cea0bcca6914a2112c28641198ab6243a05bc759163d025e0d68522812b025405b809706f606d42a9837b012e189205bccef0121025e1bd80b7023210940488095030a021429581b508220f540db85590b5e07ac2f581ff015e025c0bc81c883d702541bd8091016e021408c8d370c1207ac58f8a0727a6136443c8b3883d714d429741b78b5e0dec04883d50822025405b8119084a061471d819b036e12bc1f6843a836f0dec05b80850232024404a8d3709ea072c2128e3b035a37c40f588e5001d02561bd80b7036a02142e480950e4e14acaaf85ef11022334048880d234a2e4a04ac1b706f602dc042852b01220f5404a84ab0ab214fc0be88ea895702541bd80910b5e02dc08c8425036e021471d819b035a12fc0be8b1e812b0dec2d780b7010a025429595650ab6093626a8c8a812b0dec04883d5016e046421281b712e637c471d80f9140e066c0be90730c2a02542f541eb884a38ec6f881ad140106de1bd8091016e021429581b5036e557c67e8881119a172440688ed17261e840f541b7836e0dec05b80850b9204640488425049a15641ea84aa849b09341bd80b7023210940db85b1010a024467e8e3b1106066c3f1850f02b212fa126c37b016e046421285b1010a14ac1268e3b035a2fca25fc3d5097d06de1bd80b7010a172429581b5036e557c305862e836f0dec05b8085036a06dc08c45358c3e386a0dbc4250b6214ac30d8535036e559471d81ad14ad14d62958534836f16c42958df116da06da317c37b0c4b06d45a845358c4a14d452b46258b6214ac2f481ad1c7614d4807461b884a14ac1268df11c7606b4515460ba88e285a304ca3309aa2ffa2f5c20303f61564ac8455f8b9a17bc44090631c7653cc2108c7283d716bc0f585ee8aaf2ce42698b288aa72c045308b78800753cc00194f08a7f157c5994535a89a1f8426c9063194e383c641424d849a302a297ca6114bd0cf65b68ca0849b156c6024241a15a47bc33a849e836f0cfcaaf855b27a631c205bd3f3012302441bd827702524f4405b833d000e02dc572412981221a1c05b837b04ee53b41e98241067902de297808881230dec13b824d163a06dc126837b04ee2c740038535003e02444e28ad514c2350c5434091800e024409485350b5e17bc44187e31a86007c05b4535849a0dec13b8b1d049a007c1bd8277065e024437a80072ae216bc54c8129041217bc578888308524194780888f0cc62ab4206802b0ef21d2435a86370c1114be3ca837b27ca09da270c42908422b320eec089000e0774270424d803e0bfc2d780910a5e093444190651102418c29a8e0f158a4424552453595224424545452f803e001c56784d30bd509362e480070499145e19e8ae4888f001c1b78553150110763ce8b38877b1e7464142a18542051a1ddd30b11050cf6295876500020c661dd8af0816f1ed456a407580ea02da10cc40b0b620862165c6970d3a00b215cc7430a6a27b2133c2670a9d09de00f8277066a2db417f424d849a17ba13bc1b5010a007c13b8a9915964f4c578427796da007c042852b0a4e06d42d78a99084a2b2c0d68e3b049b1f5c2698ad483d7220c8328b9107fe2d420eecac527a62b5a042c1eb010a10440da82770d0e09341ea861b0fb216bc094855508760fb420e8b87166634243f78883046e08e42f7819b01f21564100814503fe025c07081dc84ef07ac042824d00d623b43ca8c0b088e14bc599424d810a007c57241eb836a02142f4824d15a207ac64784e10f2a547428b41eb83d62b92126c527036a02145c384250412104412682b907aa09dc2698c0905e22984598817d27ee032c18c42b983d6134c571424d8a4e021412642778f2a215429f424d991e0d545fc4085849a09dc29381b50cae182c15c88ed010a09dc1ea88ed0f2a52bc337833d182a2c241658306867b0bc419e8a612212103445f83b9163d0cf65308878857306d4293860b015a2db415c855716da02b421285cd09aa18944fd8a35081e0c1c83188cd04720ef419e83b91455189626a87da85732db415c80ad09aa28cc29381b50c1609dc9fb80cb02fa109410483d508220bc418cd109081a1afc18c460b8c6209dc1ea955b11da182c042ca130026028c04b80af0109182e13b866f0d110936003862f0499155e2e681e10f261894367424d800e0f5430584110cae0934a57866f210a0fb42d78b29193234242ab424d8cae001c293860b295e16bc64c8a5f084a173442d8df10fe615641264657800e46942f486568cdf284c0be93f701be039411086f9012e07ea335c799190919863cc8ca28caf1e9c47646538aea1864058844f028e18fe12a82008c632db4365436f803e2b3a18cc8bf118e208c405836f24de0c62270c089159d021604284e0801f103c2e689731c7617bc855800e8c371b84343460b836a2de20ccc40f033117ae0448ae2858f1ae420682c68a7b022457245278232306a255c8eb0162) (ReplayFast.packedGroup 6 0x421c5034061a4523192001c095000615640678061016227040a4811907b20cc40d4821880c3018406780030ab202542ad80b1138209040a48c5d02320f6419881a903322f32067c0030ab2025406780b11382052408c83d9035222bc10ccc5b03322f22067c0030ab2016404a80b11382052407c8119078e0f640d488af019e06645828cf11771066612e8e9b05623dd208cc0b10c7e23aa067cb1916d217340cc82390842312a04bc0b11382052405f80f5009a01440fe92f509d1018604a85af00c20f1c1ec80971906328464b8c6317aa10141b8873b0d7e09744244097812e025403083d900061b34067835f1791033e04a83d9066218442ad8119019e1ae439d901104ba0d545d441198bd214dc1db810586be2f32067c09509a63152030c097012a105402c915300c22e44650820918c631142028d6b05e210940674061812e1054a0580030ab202c41008097082a454c04a85af00b217a43d3936106624d7c0308b4517520b1c5ec40cfa2ee320a04bc0030ab2033c04b811904be2cbc10c83d9020a02c4651842f04e508660588219084231c2082cca101621014269810506aa30a2082c5b107821f8408242198b6217342f5820102b2066c593821884bf046404b80cf012a16ac84385cd16720ffc45f906304be0f641d1425f8162047430c819b0366065c58f804d0842506c09f411980b22dfc0898097019e01643298405078e0f645b887d30969025e06780030a7e421c04b8ca0819f025458c8c63012f1ae41d085328007000c5b6809500061b34217809713861844198811904be325c6508bd50d7e033a12fc6b909a62f0c64580cf84ba1cec8084097812e033c1ec8652823316bc02c80950231033e04a805904be16bc15b85cd019e16bc1d142b797220d7c5a2425f8b5e046625b8b688007025c0018119048302c42ba89c1029202fc07286f903fa0adc260847d08ce1a6424f41a980f609020d3c5cd077617ba08cc4630b9a0e3c05783d90b5e04640d385ef210e157c441819b0fc619f40fd41a788c604641c785af18fa03e420287470ef2231440a88bf20c6082458f839312562cec21083710eae1d4c4a688230352069c1da82f305ea097c1c541198232118e1c78059012a2da402c8b0116fe35ac46487bf11ea50a21c9c747167623a43bc438f80b20e3c23185af098a173410483a30bde421c4418c71186a0e4c65144c5885610142e683a30bde421c4408c7129a2328a1d1c4050e8e2c7c58283a3212e1de2231c059071e046604a8b190a1e3152001c059012a17a400185370c221e9c9b08331023217342808463098a2f52231c25d20261afc23145018bd21e9c308809511123f6a08cc5e90f4e04645bc86bf19fe2d12262c3ff09a622fc5e28ba1119a257a001c0950bd21e9c26285010d9a049c7f180030e8d14062d784b6898b17a43d3936100b20e3e04a8b0116d2102c5a2825d254a0e3c5bf411996ce134c5b04097812e16b4262811882ff138c0bf41198a02025c02c80950232140c88488bf119a148e5c9880d170d140604b85ad012a184429185310a0208242e6859b085e270c36683310a6a328435f873b02fe4044271825d1795166e28085cd0a62148c04b85ad0bd214dc29a8ca1221222fc104840502fe138c6548c3908520bc4411837118ed14d626980968a03025c02c9553012a1b3430885ad09a61d6c5c288bf118a1afc42e8b7d0dfe138c73c85008a63025c04a84d318c5148e04b8059012a148c29882090b9a143c2cd84d30a69166e2698b2c8a6b16b40bf84e3166105fe88488bf1e3205fa298c53109a62bfa298d36909a62df2291c5230a1e134c58b452389a62d9a287c5cd0b5a036c377409780b2143c291850316f2324404b8c8a8a47325c1aa835f185e30ac5e140979932025c635450f80b202542d781190b9a143c59485ef210e220464d90631c1e31c2287c09518a9033e2f790871106033c65044b78b9a318c3dd83fe82332da45bf8b8702322c02224c0f90da64dc208cc1670231000e2e685af0bde220c3f187f52a1e000c65043a3880a0974224417f896e442206fc17f0ade36ec907805101be1be41d144c58b9a18ac2f744bb8ab6322a255d3d314ad118e35c8c9681af035c884444987920e2a13ec20103f615ec0cb414b91a21fbc441827d0bdd035e35f88bf067a00aa001c5cd0b6217bc2cd888120c653cc44187e30b62102c10c84c501ae052c83182090852093c00143eb89a62ffa1f1c7e1067b418c466827d897653ca0c1c09517d5044e5808059812a044c6698d3709ba03cc19e818308c602ac02c827d09410cf62bd811284fb080c16f84630a4a09f402c4291a1d62e52097ccd309560a440899423044e0f942ff83eb07c605fc2e18095025e01442bd87d1089214c2148ccd305220cf429184d508b62fb219eca3509aa3002148c33d0a6a143ca2684d505221f8229ac73919a629ca19ecb3b03d62344832833c8a47334c519450f99a629cc0da8cd3140e295c1038cd31a0223441c9850d848e290a257c09516310cf659491091611044e19e811316da1a2a19ec113067a299c2578353180912be19e8247022612bc53344bfa66645c2257c4d518510cf6089833d095606d425784d51ad60a4445f44af94ae1904680433d822605e639c8a728227044c6698179095e299c26c833c895f))))) (q (q (q (ReplayFast.packedGroup 6 0x641f881170ffd032600f8089019103862d7801f0e81032604280c916da0ae2064c0c916da181a064c0c9003e004c2698a5e8193007c0098b6d14e1021600f80d680674dac45f401f810a0f84019842f003e1e54a018128803f021400f81a6810b1e54042803311da04a2042cb6d086a007e042801f07c1006e070816f08de032400d826081c3183409883ed0836088c31e9052819317940bd816f08de046c0644085810a53dc0704085803e0214070801f0f2a1e4c37394cd06ba0c820c3c1b71665038600f84ed01c2007c067879526c20cd2070c0e1003e0d5c190411183aa29ca070c01f010b00cc367401f8f2a071c3ca801f20ea2db420e80330dba21041de80852a3a1392042c407040e5134178936b0fc1007e5b68085003e0bfa042c03316da1b7436d80850d0e10bc3ca81c710823224070841d13860442070c7ef0fc600cc36e89b90ac102165b6879509ca081401983530db900ee457934f044900ce3ca80e1010a061c0d3818707c200cc3ca842f216e4d840c381e105fe10742ef83bd09e61e3c1b883cb0fc21d3c40c85650db60d9c8e58841033600ea0c3cb6d0f2a061c9b080e1000e15520c3c03301c21e540428b6d086902169f28084806733d41bd83db030e0f1c1bd879507c219ec1de842f06e2547485b84e5083a09740f08219106a15bc019823483c3038428e4187830e001c0c38d2916da1b2c2e6866b084216bc0f882c703c108d62f68f7c83e31e54190823508ae1e4c1a884ec830f03845b6855482031be4a04802481f73e8c4bb40e181c20f84725818701f6038408082ff083a21040d385b112da14520d3c79d18c5061e3ce80e107c203846698c450f2a10bca01936101c2318c088c67b0db60ef41e4818681c3069c3ca93a5003e04040d3842b0b921e5407081e1066a19ac2d8936111da4dcc21a83e702221b2c21082c681c304040d38795257607c45438a99155a0384565840706e20c320f8d3610691069e3ca81f1003e069a0f8c8ed01f5069e1448b6d0f2a110c1e393610a5610d4335832119a61b2c2f38187884a13e20b8c4e3063d040608083e10f2a2b82080c1010f2a140c83a80cf08861b2c19a83d507b219ac69b8235086a0cc419081ad0cc21e4c12e855b02e207c47a641719eca4d7c0f68eb08227162c11441018f2a115a070c0911581035e044801315aa004c04485a316da004c12881010856035c07080130bd21e9c22b811281af004c048808915820404009808901c205c414b8ad515e22ab420480d682e3040421580e10026044e044817115aa2bc417d90d7060e2a1a080c01301220224560818701c2004c048808902262ae456a8af112122a1c1bf830720c6233419e94f127f6344401581a7020203fc36c86d70ea21aec21841878026022418c80e109c203ec104800704da4a545788ab9155a061c6888409105909b618c87650bd21b34ab8857f0ad2410212bc08915a905c60448ad515e22a1c55681710f690946003853c82e30f8c28740e1802603840098089000e30fc28b40e181122a6205bd0650fc6103c686821d0d62032c9354013879a004a032d39d0dd6095a009c01300ca109405b80b1138203e4179406580ca000c04b87d904a209b42f340138162000c04b81d316be09441a280e1002605c45c8835916890386001809704a20054121844f0196074c5bc8345016e16c407082b70fb21d7a15bcb7106e2101c5c380b11726148c46887e326ce08745bf815908f60adc1e3838685e7173411c87ef0fc646ec0a442c7816227040a480f9019608e48ee865a84db005412141b58f161542070c1b516d102de001825f000609b43ec80030162052407380e104a2090c0e989c101f22cec5808b33016e369a009c01311d90ade2bd83f882e30f5c0b886f2855b109c19942778dce045463e93fe846b4d8485b83ef046909ce04b83dc848713bc121426d8aae000c12fc0e90836088c0b7860d12460fd2128c44f068a02ea126c797058d08ee003836e8433101c59a41a98b9e0e0a0ccc79d0f5d060e9d584d082ef184c0bb417f882a454a089c5af012503ee1bd8276810b0dec04240cf839609b2044c1cb0111025e0708250803f072c00f401789ce005a02cc4090609010e2b6823a8007000c02c804309aa28ca021cbff0007010c001840b012e1364a2684d50fc2418c6448c97185e2db42158c9929a231aa04bc0590a5e000e00180591a6e01864018a0680b3000c2bd8d3700b2025a021c0031a6e01642a94003800630140018061019e02540c186cd0e7635ac45f8fe308961e8460580431829033e0018c1300060faa030c05916a2000e030824d0006299c030c09503321b3403080cf01f614e439d8d6b117e233408984d51fc61e840218c988227105402c8b71022648a45c941138b9615d415640fb819e025400180591496101439d8a17041235ac4628815117e03ec52182f1084a208c1b88a5681f7101420a9153280a0f1c51393e114ad033e0308199019e03ec6b588bf11921efca268113008621e207dc5ab00b2025407d8b19286a1f845b6804318c903ee57a86ff24cd01860cc800300b2025403581a902fe112c206841516d2261407d806082ff000c035855b0b9202542d580591496285c104817f14bd06a6001806b067e112c2e4855b288e12ba0ccc0030d15033e04a80031496) (ReplayFast.packedGroup 6 0x126c2bb930e834f4dbc3d3415b817e04f439b410782c216dc2ae84e30ba20824083815b042d06163b78771005905be2e982d28203000c12486cd0201052e20983d9217a4d8421788b907da0fbc0a5826b02aa0e9482c81850d561e9a0a5c14b05f242f421788b926c21e540b780cb00062bf459b8c4118be2e3463f8cb1081228741b885d3055a1f820b7c0b52ad905760018b368297049c006801b07ae11440be806b06e64fdc30680e304c21be404e81fa825f0efc1b480008147028c05d814882431e2c090824a82533aac7e88fc923623e5a080ceab026a3b8204fc00306750036306801b00d6106c04f82fb08565014436887701c61be40d3800c81c3177c0da409f803601ac6898003029605740d3812f0c1a006c0358d370836308499881ef08ce0a0412481ab013e06741f683ef0646038c0708100813f06b41e3860d08361e5421b809f025206c40b781b30a260fcc42383248363106c4908261064506b6306841b0d06260433283ef0dd106ae00185048297000c0ae81a7025e34dc3668249003601ac2ef842f2a121db4306841b041654744c08795078e027c2c280230485027e00181b90296027c0fe86c902b22efc5da8baf0b724f0a0aec1a7025e006c03589c326c21c0c217917303761e9a097c60d003601ac69b841b02ba1b340d3812f02de06ac0d68261124242943e181e9275a49aa0d6c1a700364e4403541ab803601ac097816f13860f649b083ed0f4e1cc43818261214a49ac2c6858b04ea040a0d3c01b0aea01aa0bcc1b903ea01dc829858d1175057600d806b085e15d43848129233d052e23e809f093904c63208d10825f183420d905304461e6c3e141298836163427787d510d903fe2e0801b273601aa070c481013e0f0a00dc03f00361054a0280e10192004c1ae80ce81c3006c295811701af000c21f40cf80062f42066c00318fd03260018c0e815b000c5c6401b807e006a04ac52b0eca1672048d42d0ef1006e00d803d0113000c14c8a6e807b000c62f401b807e000c6208003003614ac21f401b96da000c204803d06f6004c01787951a6e1b34124808900362fec30887771cf222fca91936a8113000c1a9801b17e100f6044938d0079022601e8003082a14ac914843e810b000ca7c406189ae326201ec03f00062e340018c411a6e004c00180fd005e1e5464f8d6b117e418c3018c7e8057000c620401f8006327a009c00314dd003e001826e800f32c4001c00f048e000c04880e1003e02540078417000e004c015908f11a22032015c0cd0027007c00180950122003c01e85af000e038420b93d301fe423c58f40078006024400f801301ad000e04280c9019e00ac26a8003000e2af2001c0070192007c00180e1015a168406b402b9496001e042802b000e003c00f80030826018406b80e1211e2344680815d14ad018601e8060800f007c04480071042144206bc0c902f100ae00f80d70055033601e8b008057007c0d3802b0b9603342d885ef11061f8c279814b026227ca066c02b019a172c00f85af0bde220c3f18128819b00ac2d7801f0b9617bc44088cd034e00f44b78a7d0fd2033457b402b834e04bc01541a7803e000c0a580e10b92007c01e802b0b5e17bc44088cd03d5052e007801f0d0e104c2948cfc8263511c556412f86fa032400f8c4315e100ae01e802a8253007c044803d01c21a1c223403d8192033c09484d5007a003c064801f03ba0c22066c247001d00f6066812f001e007c001803d01c2116c5b8412f819a003c00f8003007a069a066c129019a038400f81aa819b003c06493f31a6e319400f80e101920332094c08513e6003c00f8003007a03840e38a1681c3007c00180130d0d003e06480cf01c2003c064801f0252334c3438007025e2ad2094c52b01c203242f340e18192033c07088210251038600f800302520384093868708b60572094c00f19a627cc0078cd301c2007c00185810d0d038606480cf03c20384007801f00060be4064835717b1038600f8013026103362258ca28057032459d400f810a5574015800f03aa003c01584d504760384015800f036232243f988d50b9a109400f87870dae03f46d386630fde135410487510b5e37c43f4852d1052033453f400f9486038401581ad036204a400f8a0309ea1fa44f0800f13d900ae01581f10295033683287e3081e28748388d0d0e9203320f8c01f00061a1c0d5d3d302bb1354635414b89aa032464c402b948603840d6802b026103fe2e6801f0295003e20784250412007c183824f001d00ae501801f00061a1c0e584f5140e23cc52f800f881e10942e68209003e0c1c83188cd067a53cca7887870f0a33f4015800f035603fc36c86d70ea2220c35d815d0c010386070812883c3032457840e1835a34dc07084d5003e095a070c0e113e5071e2558130819b033431b84a4835b06b4003806b03c2071c0f0801f27a630920e3c00700d610a40e341e18b5e032400f81e10a4e112c61b41e18192007c26a85091be106b600f800700d612ac003806b14b6032400f8a69148a156c2128e3b035a29620eac01f0112135455841b1803e022406481b0838f007c26a80fd097616bc4b941a781922e4a0aec7e3080e25dc3a4815c82f71c5c0354131819229ca094c00700d5046e0a88194800f007c00380ad0005045e20990f90de2)) (q (ReplayFast.packedGroup 6 0x31541248cd3149615f4a0784d718c508f63d28bba8473318c39d8ca0845f00ac1a980c881bf037c120405f80be02b2114c05f01ad088e84e838c81b3036417d822882a71eb400c410982a64e5c215810907ce1edc21d4153844604262df9395251a042421582310f4a08a4663822f26ca070c04986110166054c22a88890796320c35b8c6a846f32cc9c28c82844f0294994418f8e163f62084d2770b7e10ac02682270f9a03d40118109291e331c9ca818e844f10ac0868eb9068e350c20a8981044e4fb2118c4430856110411883e707b208a2118c42b022610ac22083e7088608be08a862323bd08a62158115054108960c9850b26c5088e18081150e4904c65a18bd702622f1a08cc57d089e02c408c81468423442414b420d82c2316a103cbc90e762ec201cc4290071078e204840d17d5077e13d88af009205220edc1930d9a000c79a41d783ae1ae435b8b9683af325c35f8b9a839b073415d82c92011073681782bf1ff5048e631815f0245071e2df9178837309645ff40fb8d2a077a078d1712175017e02c80f1052e07346948093019a160c3f28815071a150407d879500be00bc60c81b9256200ac12482d309ce0cdc2b6819b233e1d3c16040fb80be0734694809302be1974a868a610d6206ec0e68d29012603342c18371079610242a0815f01f6096c3f08207256200ac06481c726d5074e0b08250839b06e401e41c788264a5a0dcccd3011103060b180c0836b105c19381e3064506960af865c80731e5c20781410ba600e206ac0d50d4105d60b0865c82e7163495541699eb63a9c0e68f308283174c39e40a38c9a028a03bd477082e03a4111817504e6050420b80971a96088c0ed807724e1050e5ec8bcd08b62ee2095c58f255d048e63181631659047e2ec831c823b1e9c35441138d522e3a01cc2070d6e00e2080c1b302e6501a078c05902b903be30794d481d71adc35c8b4a818b136c5bb407d841e01f4062811e811706840d28b6e80fb01f4107820d0fce043441e808b009a024ca588d5f198a07346bf407d87d210ac21d811507b20f540a186b1041e084412983fb07d2082c062802500f601f407580ef064a46440958a0c81df0f641ea820f0422094c24e857d019d03aea389513143e337c1598cca818b050c35880111cea022a060c3cb06e21cec9c0405980b208c402fccd30025016621680590bc2441c11e947b1a521054093805f0972088c0609475008e0912060c05901d6017e02f8231018203bc5b680c481df0d4c0da40c586b60d4c11240c180b2213411881230055017e02c884d00be011c173405f882a0164093884d01e23d9c2c885e1047a10b4a3d82310c4e017c0b481010416076c062839880bf016420a823100be0a64117405f80b22134078812720be1da4028842d0bc2441c31380ef00be151c3bf9479018103be21680590bc2441c11e884d0a8a4a3c82f405f8efe0304077869f00b2105402f822e81df03c420a8059024e21347b3858d1a52024c21685e1220e08c4089841500b2049c42680f11ece16342f080ee8227001443080ce81df0ba412380ee8183030483a40f180b203ae21685e1220e12e4ab64047808e011482f40c184621e9a02fc23105310166669806b003654d472d8059037210542f286a7023a088a02cccd300d6006c216841500b2348c0758113220d01662168415087610b490e8415085a017c0718cd300d6006c049824704621a4412a8079255a030413081d10b520ae415b80f104ea107c177831b0aba016413383d309ee51d40e3857f1d6106e6669806b003610b420a8d2325461874883405f8452017c2c5947a82a73e9475381d71e61017e111822923ce017a08ec42d2952002488340c181c610b407580c1255a170c093806b0036024c14c857f030609242b140f1885a105410580f12952441c0a980090802164495640f1885a10542c5859910ca4ab205bc6470c9a1c82051c05508cd00e620783430cba14cc45f803920c6093c11b85970471024604b8091016e06e437c81b3014502de078811d0123104c078843b085e0fb4221879504be454c66980850eca074c152932d02ba02b4015829704da033400385bb081e0a1c68880912032234439983c9016e4e6401e41d3819a104c078843b085e110c042879519a602b413680cf000e31f468880f9068103c6121832103a609dc1ea83d916da033c1e380ad005609b4066803d01e2001a13bc27706430f641ea833b0666496400793bd06410cee9e881aa86670ccc08a8836866b1c2c382870f20890cce06781bb06b200aa190c7a70bc644ca18fc6752146051a121c0b1012e05240a380e7021e090c012407585ae01d218cc5d10342171a001c00323510c3600194c68127000c049430980062462124c00304910c1e0018ac8805f000c017430580062bf217fc00317cd0bd60018bfa8533000c14c42f380063fd2169c00329490b1e00187748573000c52942b7800628fa156c003138d0a5e0018c948513000c2b342818006137a13ac00314c509be0018ada84db000c65242678006291a12bc003157d09460018c588477000c541423580062baa112c003181908660018ba4840b000c5a041f180062c520f5c003165507860018bd283bb000c58141d580062efa0e3c003144506ee0018cac836b000c60841b184ce1b7c97b41ad893e) (q (ReplayFast.packedGroup 6 0x56410f912d0f9e08e41b08b09020e08543f090d71829041e1c0808280fb03fc017842b210a0cbc04483d9012a041c209878105f611b40a981710baa21b408f86cd00fa07f40028453040e04a479a407d88260bec215886d07b207a487f8551291e4cd4145807d01b9047e083802f08560f643c0846d0315041e0178089020e16fc08f928d005e0f6411e8170820f0f6404a80ff085642143668107024e3aac09a81db81e63b820c5d28d02e3049c035876504bd041e1ec9085040e0d8c07b823881ff00bc09380fe805f041c0dd8361005d041e09381db001a03240b8802b08560f644c0815d001a07b40c580d11c0e041c3f087950f4214cc187800707720332083c3d9024e05c4015842b087a0f9c4c0818b1c0e1f84831810708fe01ac70780cc820f1f8483187e3001a059417f8107000e0954a79874f236a0c3212ac5d311a21fbc3c4844929e1062e0b280ac82e30d4c0174089824e15f42ba801b02ba15f40938089007a15f42bd81270aea01ac2ac8171003d041e0c5812701120574064801f007a02b4066810705fe0dc412a42618bce0d6c11b425f800222c41b182368037006c03541f9849207e2061c0c32279095e1eb809482cb059412f82570bb610b4977416582ca095c3d285fd04ad097e12b91d302cb091c0b282598b0e31141b08bde82cb095c7e3819b024e34a4035842d293e091c17c84130f0210ec22083c70f2a05941158363188905961ab835b18c62edc0b28bd684af0034123822e84ab0c3c23041db819e076c009424d816a02520fcc6cd1d5507ce52f8a0714ce4da451941ed881e103458440eb865e46f204ac1ed03d63f1c1ea823d049a02546318ca717222f546418c610e9e30b411b409583d607e42fe824d01620f540f981eb03da3f1c0fc83c703961e543d1806b0eca095c04a8fc701d60d8c50b40eba6de03ac685836314e503ae58f908701d609546384257878e42cc5d88b451a162ee212ac487256d09461d984fe849b07ac0f681f906d644620f5c1eb0162004a0f5c0cf03b700340ed4037806e399a0bbc62102ed06662048848831716d42de81ea825f103c4899078821306640dd410582ba02b400385d3019a167c01e40eb825e213a06ec2fb082610ac2004027804e116c0354027804e20bc2e08d4b27d61d949b787a50c220414084818b01d603743ac8c0b0ca2093461d40eb8f4a17046a593eb198e03aa084cc13192e0ce465341058c221d94082847311123f62082c759270a302c6488c5d081a0bdc0a08c9b021230ea075c76501d61d640828c0a81d7184406ec0dd1fb1031607580c4849f235c4cf424382663a22120c49b09861c7a11dc1331d0d08ae5d484cb144d02960528099004907ee05d822a81ab035425041f18d0219d424d41d99d823d0c0ec902c83cb32840b08b3883bb12c464b41998dea1e540078795033210bc35441db86ba03220e9c24903b506be14c803c8347057c0b08be28223044453641799b32057c3ee414b819a08d41e5803c8007000c11d825702ce09ba001c00303a607c2071c70f209102460a3872b002500be064800d801a05e40a5802f0122068c05640918122038c00983570055054e2099515035e190c0a9414b9a52038c0488013005e035c3d083630375038e07181790296078400681dd0122004c0178795040a07ec19781e483f74e2410c41e5815a00ac74787ef0fc60574a42829683471e54003938902b9052e048814b002505e6006802f0f4202440dd80130f2a0574a86829681c70be4067407181561372006c0910c1a34dc0178413001a006c0be93f720e60f5403580e30b1e284c37c80250c2a07ec0bc80712a360dd48b59424805f090401781a3274a00aa0d1c1a30fb2079400380ad0c2e0a5a0f2c1e50483024400941e5824e0a64006815c82df1c8c35187570b65041ea8790910bf103de07b873b0492041c9c68b2e820f041c56e812701ee092410985bd02be36640c987e120c62db4651816f0f9e4d0c638416f85ba0902083c23d049103de0f28795049220bc07b816f158103de0e5819318b62c640b080f7049207943ca85fd18aa041c3e782dd19a6090614880f31d95041e62d81070ae218e20f2c0f7049205bc9c68b19049203dc3d28c5b049e2b0207bc24918c6079452580f7163209143cb8c6508b20d6c60d40f783ca03dc3e78c6318b616d412493eb18ca1e5c120801b001a18e45f581e30d721b0436983ae848309249f585c10486267c31c41e581ee1f3c6318c5b0b6a09240f293eb276231940f1888918aa1e5c0a086c118361b4c0b791df02fe04541a582d707b5079612480f70f9e318c58c816f158231542078c5b29221fac4658107068618e43ca831681ef09045608c5b04921b3402c8fc71632064c0cd840f02c209543d18cbd01ee09443b98f310d4a079431c8419078e110a0f2c1e50a92193449e425598c6334c5258059163231943cb824484a32b0462d80591632093e0c9953084873194631879704861f3c02c8cd31632292c122d50d18a9090e63187971582316c2ae84e30b9e092410481a10bae091467284a3062214ec234824301f225343f988d523124fea122c4290fde339a121cc5b19ca128c89e416f8492090c63282450f4a318c62a82410f9e092426b87c1007e02c48ef8b1902de306a122cbbb0491090e2be845c8483) (ReplayFast.packedGroup 6 0x8d403c82f3019a006405686b101f202840438733073a02a40ae840f0b7a1fb40ed40a9802e004c6a1888b23710286066823500f21e549f2802b050e0064056819f037a3d3a043c795002e004c9f2802b050e0a9411a8fa704b620ec0a4808703b60b3c40487f0813f33d40214079854a1e545c7407596da010c00c80ad05fe0824066801700261e5438e86b10e3e23b49b0800d007a02bc0648147029210241b895110196033c1a8825d0056209421582fc80872db40038017002601d400680d70bba010c03c8411210a0f541f6866f02ba342446887ef023d01e6021807500f2057406b800d007a421c00f856f031222fc10880c880f3005c00980df01ad01d6021823500ea057400b801301ae033414b9343033e1fbc54290650da64424a1980c90f9a01dc00f8d6b007901d62e98019042604141bd82ad019a4d0c0cf85f50fde1fcc542906511aa41c4686816f1a2101be0af803c80bf02e49f1404793de28a41664043815a006600c8228805f012c0f54019802e30fc0094017802e010c00c87d90451006600c815d002e010c2de8299005e08d40d7822f0296545c00380cd0192258c21183710151010e0178235003206bc021815d000e02b40f680cc80872db400b4019805e006400b84152452049c06b80431d1a53d42e192ad00b2433419b4043802e105491480d70532052c09d8059024e092436680468033005c14c8415245204ec02c81270296035c2ee801900860924023c1f91f5244b4023807508ea04cc1ed8f971f7e3c1c15280a100dd010e00b84152452035c2ee8e8d03a2120402181b10e5e01e43954043802e1054914856d01ad006636685c51b42170c74681d1105614649564017805e08d409380170376035c1b0835b0192045c015401780be0a640e581bb061210bc021813b13020f6c00b81f906c20d6c16b802b0de2006200bc1cb053208b41848043085e26041ed8415024e027c316852b02f6170c25484a720a6031c00b889280870c24093809f039608b414c81af03a6139c19b856d11560e543a6858f0085006600c80c88417037430841f78ba6001a0f9c61105ea3f5a0e3c64d0c95059e98783270c9a48e207dc03916da29ca01cc0130efe00e453887a501f6474c1ea85fd0ae615e40fb81110eca1f043668f4b1496059c53340fb807229c42078a5f012603ec00987a514be16ec1098a1714ae10b416e86a90522292c0af81f3043a205c3f0834d14d903ee00987a50efe08b42e98a570bea167c9a1819f14ce292c3f787f10fe6205c3f1881d11aa29b40e181110eca348450e95331a06393c51980cb0da6071c38e871f14861b0c1d380fb144d00e62078a5f0b761adc3cb8e0b117e233401c86c1042a297c2dd840f0f2e1adc360820b14ae1e5c0098a17085a34a4049928d14ce0bdc525905d06b2289a10ac79714da4d54105403980721b54105c50d142d00e601c8a5e83eb540c3be41ed8ba6167a0f5c0510291076e2108e12838f104c17d94ed08560e5cac741b3816a09f20d1c4290631062e2be8092815f02bc0f5417f828e398c120416b830608d2018ca2d006105562359539075d050620883d320ba09ac0aa88c326f503ae07580130b82267c2c0806a81d7004c9f58a7281cb33a493c81c080df02fc336806f01d6049205ec035057a023a01fc6b71915009e9f58cab02d605fc01f8cd30b82352c0138bf917ca2d345ed84090281009e0bf85c11a9600fc37a861127de175c85280e519a64ab49f5820b26a2009c09e810f044205441af80bd0eca0ddc0a7818b2a5a0b2a0c5c28f0669053e0338d2f2826228424d40bd967e2ef45d68ba3080a0502013c1470136170495693ef028e07d4049817f1a9600fc37a8611105e105466990a5041608840a79579092a122c1988335017a21ec8d189e3080210dc37e8b3f004e2eca0bfd3ef0b824ab48ef817f022a07d41a2957902ca0f6a01fcca7007e4fac2e08cab19c62e1c0138c7882e3130c24d403f807e2b920b5c34502cb170415a41538eca00041628c32826b08dc256413183462c22094c3151465047ea7893fb01f21332083c10719a602b2083c19f01990346074865e8007000c12481930d9a3cd2054c30b08c1027609d870b006d022607982fb19d901f60988c6280a702741ec80532326014c017809d07b2022403e80a90002181422187a304c24a3498780b50cfd014e017807d013a18141ec84430f460224054800104c2014c381896107b25042029c02f0112027403e860507b2110c3d180a9000209843818a6b00ce0b8410082030366014c01284a9038e4c3c10d40a987b2110c3d186050a860ebc3b2409d805e0224a07807d0107049c264822a80fb00bc03e91d308861e8c04185bf013a4e6c0b8409d810600bc03e84430f461e5494591d301fe0594093809d02b2259403587650002061c11b865d06c21bec5f98c1502d62d4204ec02f010616fc215807d08861e8c94591d301fe4214044816503fe080c0cd809d015203442e294271b4200040838361273608da083c79516122fac60a8b51070a1132068c56b1b060caa041c02f085601f494580ff210a022409386cd020e020c0ed80f31daa3b6476584fd214d020e8e9808306c2034459c4083a5160e0422187950105041e017842b210a1b3421d83e70806110c3d187952516474c07f8165024e)))) (q (q (ReplayFast.packedGroup 6 0x19e2f8800280cb15dc001405b8ae6000a023c571000501162eb8002808716fc00140418afa000a01ec7a5000500ce3d18002806317f4001402b8bf6000a010c5f7000500762f9800280331704001401780063f3c3878fb102b2005c7e2817309f63c5c650401780063ec402081591f9e1c3c31981cb0ae2005c0b48ea7093604ec1d88a711f2640040a34017800618cc022848b1f7a0b1c781813d00420a948ca87ab00da45843b4845f1eb5004e08880308023169c285811a801f4464001400d82aa000a004d0bb0005001e41780038012000c00381aa8013003c2179089000e06ec004800d0d6e0a5a006c003000e0424006815d00de1972004c003001a072c1ed800f002e004c074832c8007001c0048003023a007421b800d000e042400b80750025000e001819b001200440038109037600640218219040a261c0f0401d80ee003a001c01d001e105c0018017002609ac1ef83d3263e0292004c011001e000c00381090376005c009842f239e00ac03b935f0012032c074815d008e275c0ea4009805600340e58019002e004c455801d001e001c01981b500124334039813e8067003c2388019000e10bc8e7802b00ee00340e581c30bbe22ac354841704f234ac1c88177250200b412586ed226500ae00b8013000e06ec00681070e1e000c7ac401d801e005c04b80128023003c00b801327a20042007c00705ea000c00381090376003c3d3861101c5004621580070239003e05080170026045421990f9069e0a143a78007001a04240dd8019015a032414b80cd081a2984705819f02ba22fc4c0881909e100360078093000e0034842817d085e069c476400d800e003c049800d1a6e1b3412481f2801f08d40ae8019060a001c00682f5001e0f549f980870022033a007c019015a033421080070212003406481bb20f222fc207803d06e204bc411802b05de001c00b8013001e4f3c3d3400f800e003a008c003000e007414e829b0c1e03bc008827f039900760018017002602c4a4040038066019c16c82d500320074032800303860c1c03f80070126052c7b082db1d2a00d400b842f1302057433a82a5021201e404287fb0ffa20443e48365011e0cbc02d90d0810b18ec0d2826280cb00cc03382d90131000e00380330cea01fc033869d030a0b6c16c801d003210bc4c080030ada139c43e829500ca54dc0df90cd041e037404982f50c22052c0ec406580ce1a742178007006619d400e807f05b22604001856d09ce21f403285df030a14849d180e10eba092c8c7848507fa149428f8e2f266a164c10586ae80ff00cc03382d9010d01d60838f5e803b00cc3e380070cea019c00b801300ea1e9c217908505b2270c00e91df21a1007600e801100fe06ca03ac017002600cc3e39361063d019e01987c72a220242019c0af013e00cc0038019002e004c03a8067114601243248417001a021421790892416447c350945b07224bcc2a5809b23ee16540e183f3080102160198075013e00342468649015e001c03b8f1f0926447c24a844525e614944ac80070f4e0424042816b208501d600380a70356029c04f80af000e047403a8cf2814f027c0068413015e00cc0038019002e004c217951d211212541ed848d014e026c0fd80b90bbe13bc380854f0a9a4334906937e81730064049830703863d5c2758182815f005c00980b30065027e0198017002602cc00381bb019e0d7c0644079800e04240dd86b9062614ca021c02b000e0d640dd4033800e005c009804300f2027c01580af082a033c16f80d107a6001c0848019015a032401e80cd03c60a5c10482f100664422057c043019e057403c840f013e0284006802b078e006400b801307a602b401e8235019a041c1b8858304661f82050c02b0192001c1aa81ba80cb10cc032409f802e477c0094099800e41da03cc07905ca010c0674087800e1ec422140798c92001c00b801300ee110c3d3842f087610449a68227050501de0038a21211101d6003805f90e23692021c2a5000e06ec0218e9d054e3a6c324911f0e0a3aa2021c2a5000e06ec15e82b11eea192488f87051f29007e9929532800f01d4371807900be005c009800700ee0572003c04300ea1b9c0158079019a0064056879500be23b411a819f003e027c1e980cf010e393c3a783a7103e1fcca798006810f1b7c081818d0d321c8203cc0430f2a017c03c8925019d007e0668019015a001c2e985f5003d01e602180c90f2a017c9f283510055017e0218019015a0bfc10480cd00ea1b4c3ca8017002600f41b8807902ba16f4050823526c2110c00680af019e0f1c06481df028e05241a8825d266602fc0159373021a0f9404380ed01321ccc003805f04da15bc080852500a21f9a054ceb305623fba04cc409104e0c3c0cc408784921b34364407980861e5422b802b00f24d8400680cf06a2032203cc0430f2a005c0098443052e16e401e8409019a01d411a83db0d3e1c843588079028e02643e680c1003d01e600b8013266602cc14682e880eb010c3ca80170026006438f8b6d015a033410482ff00ea08d40cf8079019e021c01e83710142057485b845707de110c01582e305be051c44580f9019254a43f7894d000d02860fb859e810f1e544924079808601d43ca871f0d0a1c741528079013e4f94015935d1a0e0a943ca811307de) (q (ReplayFast.packedGroup 6 0x14074876500e608040408203029a00c400281c9048e008a039c031090a19cc08d83d911be03548568649015a0014000811b046e30cc38580a880b7063c11c86c900f9003600980f32ad9001608d800500b60f64006810701bd016e002811b001a016c047400580b600148ed407198d61d6464c40238212006c011888d085a10ec20980f3002601c4ab64013807a02b4009402380e601043488023040605340e4808100f101ce084801b00e602040868691039202b493c910f00710436084801b007a02b4446842d0876104c12c803880e70424020884500f2137444640238386042402080730cb2008c092848d00f1041e88f864701b9040e0328e62818b00f4390817f029102f6032800e816b239c2838b86815716f40fa40a7808a01ba04ac03d0e3d023e1018475093e126402a812a811b006401e81068117138c0b082170b6e1ca203bc08b18ee067c5c24003800601aa01ac0f9006900e601c8a7280c712c47b6404d808a131a01cc039140d00ee3738668806b04f4086401180221c2c01a8495012a047401a80b318c600ec1e78bd4807701940208035016608e4366849100220f6c0ee902a806b010403b80930022011c0328149028e00d4031808f0326013404680190006021401d870b008201940c9805926a208e40eb80c503420af47b4408f80c600d402080770022019404780a117aa024c15e86cd014e08e493a8f84811f1c2c0084063808201dc049801100ca018c385808e80c7051c0a4804100ee024c008804700ca064c026808d0006021402c870b26a208e406281a11d2d00d60a3814900ee00440238065008200d4026808d0e1608e40314035802201dc01a870b0082024c032808f8142048c7484035808201dc049801100ca00d4113808f0156123ca0980850e16029a055c04100ca00d4113808f028e01dc05080e10082024c00880650906130c19a80a782461b3411c809d1e89023e0a38193032a054465c8019010a053a01ac08f054a051c0a480770022011c0208035009a02343858063808201940c980470006024c9a880a701ae022c11b87651ee500d602080770126004403280ab0e16019409386cd1f0a00dc01a8f4500c6120c7a440ab8e16318c0918163010a300a047c077002201943858238806b00d431d87f9017901de020803d013645bc1ed4067827e3a6c2588128802301940208067032600640048067011e01dc008408f8082019405c819280cf047403b80470082334c033407780ca1254248808f09161b340558076811f04f4366808f01573f3c04a870f0471025601e8720811f049c82390371de21c3c78e4077a07a411c1638f208023019436680410126011c6698fd704721f3c0088067838605a2008c1470292372400e8067009a064c8bf80030342365c0088705097a3dc203ac115052501b650c803913ed005e3088093032605a47988f5b039e0e7c7e284950922005c034404b8a8e070a024c43910c5009e8b8808e800b046c00680ab000a11a402d80e900da0084077849700ea07bc2a6400d816a0014234805b00da03bc0748666800b02d401380050d0a0032013c005004e3ebc03b8049009501de246805b00da03bc0028077012a15342a790291ffe4a2432281e7203a40cc1d582a9040d009e02d806d000a009c07780770a56072c006848d0a9a19147dc8fbd025e3efa025c1212a25001602580050caa040a002c4871ef6001424380951f3d001624984871f760554249806d00b6121c04a852b039618d4161811703fe0a240778873000a2274993814a822f016c243811682ab016c24381551e8e045e0f3811682ab016c243849320720b0c88a90e3112e009c81d87070d1d052e8118f411fd244544378288825f04bc897413f9d423e341558f78825f427c144412985024aa46b940a981520af41538eba824311d403b802700b601b4077854d0c8a0484249930f025600bc02883032ada04a2090c05b025e0484a75825709310486036805b01de15340188a13004e04fc0908253093104fe03b806d00b603bc2a686450ce204bc01387630e5a04fc24c809507560ea420b9344827f0f5c58782a2825f016c036818101de153c0f384990257191c081411781de229a013c05b0062045c0958077004e028c97a411780ee009c051800d80b60032013c02700b600c403b803d1185009e013805b00ee071c05886b1022e00c43ca807704a22cbc645895b14cd04ae38c8871016a3692013c05b23b6009c326805b040600c4077806d090a1c642a683d92415009e02d92f48007009c001411f82ca000a08ec18b0005046e11e80028187030c001411988d6000a08bcd130005044e1128002821b44f400141098232000a078c0f10005041e9ee8002820b0f440014103849e000a080c317000503e6095800281df05cc00140ed86da000a074c45d0005038e5dd800281c306b400140df875e000a06ec21b0005035e9f5800281a30ca400140cf85ba000a066c5a50005032622c8002818f503c00140c1933e000a05cd38d000502be8a08002815b30b400140a7847e000a005c00b000502963c0800281434dbc001409f99c6000a04dd1d3000502669158002812f4d2c0014091902e000a047d2230005021e9bb8002810b4ec4001407fa356000a03cd0ed000501de946800280eb235c001406f8da2000a036c5d50005) (ReplayFast.packedGroup 6 0x36643f588cb08120dec3bd80ab003e135c11c4015965e004e39d816306f61b3400286288023004406680110dce025401e80110dce1c7400980210029004e00886e7012a002400886e7163a02e401e80cd0072009c079848d2ad900460088059019e027c01e842d00861aa45b680090d9a03cc01c80f72259004600e802d0dc600f420980c7005e04b42448011099e002405c8013009e030a008c009005e031c008801d004a02e401686e3025a011c035811b01260c9c0098ce901ca0a7c014806d144e068400487650222014a014c00900d600a43b288e71866277c77c4029826600a2017c009003a00f439086c5018e019401686e301720044019849b0206119c01d8137005d00ce01684c319ae031c023803d0e421b8c05c811b012600440178137107621840a1402f801200e2016c03d012a031c24480f0804b002436f860f0022518c34994ef08ee19a42338065093d008636f803d1e1e1c7200ec009003a28cc51383511485007600480b901e60044ab64015808a5254321802d09124992008c00902364fa4008848b008a49c400e40118012046c008847928e64fa4887800902360044243847928e600c49f4807f0012297c38a80688023002408d93e900f100260088795006a051c6698008802300840088015004a00d401881470482010401b871322e1009601e801480430054022801d807a00aa008c015008a01bc1a2802f261e28f4233864704e2193438d801d0042124400881470292047c08584bd004a03d44cb851b26fd007600a802f008a01bc23380b7003a031a00accd30092012c01980148097011c080847501be04640779227022a471200accd3002a012601a8147001300240a440419d5e3edc04e8fda802b001466981c30f2a012c00a804100a204d43b280b3000a024c022806f19a6063c02481871866006c06580db24ee0c9c1ac8bde80a301040028093008a01bc669930f00a20114037930f0eca00140498cd3031e01240658069003501463b28c9700ee08dc0318fd8802b012c05980050126334c3088871271e017c06c876102da02d40008015046d012e0208795026a05240658005008a01bc6698765000201260c380930a661adc00d4041868a011400c8085020a0ad43088010806f00d42418489048100d6018848b006a01240208037000a024c0188491008e02cc11886a9028a5004217842d0eca000400281c30e1a049c61980b505663b3478e8f6a809302cc0028b8e808301040188495092200dc00f8faf09663b6a020c031091600d201bc031091600d424884951faa3b947db870f02723c72011c7950201005e0f28aee802b1c143878f6e8013110c00483e507da1102004c041001200640ad8043000a02fc01b8411082625d40798eb901ea0054028804f002e04040e040178012010c36680171e723a447938f251e6a1c44155823900ba081a00bc009008600640188005012604c41cf86bf02d2005c01183ac806f0104004801902b6010c0188005017e012407980f504d201440278441010e00dc01183ad0c2100de00288ab006200dc1e98010806f024c0b481270012010c1ed8fa72996558c02586f501ba0004619813f006e019a025c1d721b6114a024c041001200640ad804300624e94a4b810f0176039c22083ef0092040c9878324809311041f780a5001200642c9858d00620014022804907b6015426183ad0096055c1cd8cf300be04040a9405580121634018917109360fdc03a832525e619246958157240a0342024c0f9001600141e9811302ae04040e14041801200640ad80bf00f601040ce80f301ea08c402881f121a1010649b84be80470fdc0b8401f803e1c4464b401f8f2a008c024801f00ae297c02a804080af02bc0624055812a0a948018721000a024c430883b2ad9010601181470e56297a00fc049012a1b4c3ca872100462db4002809319322f0c02b828500aa0bb41e3933318d61a440a3801f14be01040354057800a024c17482eb04b6193c1e9917d078a315463580cf012e2de41c48b2880ab038432782d1126e42d48be40498f2a012421686a9088654d434f8265006101263ca80070091014e1578e988093031c0238795015e2db4002801b0125010609b8127000a024c046804701220644674927929f604ec11d81cf037e090a011cb6d0f2a031c0578047092a025436980050126322c64c8c91038a31aa00dcb29191632645bc81a31921004e05c80f3019a525a002c0410009003626b8b28800b00340588053000a09342218033003600e2006c0130046003424f938700a9008e00287650066038a006c013093e008c00681fd0f522014a9a801306f201541ea9275015a0114002811b0062003c07687950032028c02b8196801b008c009837900aa0f5493a8005023607a4050805b19a613740288031001a1194024405b80aa07a405080810046004c1bc83d524ea02b402280050236072427480e301da1e5487286cd00af015c2618335046e016a02bc04501da038c01180050236270403f927902ce003202ac023000a080c1008055029a020426e81c880471284009c07d000a00c402b83d9021208040358071002622e40114071800a02b408d8001046e135c0384057811e046c039807d0062001402f800f0032010c40080d5005e014402b83270019023e03991fc80fb0014074876480e7))) (q (ReplayFast.packedGroup 4 0x2c26b81b88017000400e80030012006402180050126004c0058141048a0032005c01d0d6e0d8c5e14009803a00040018019008600140498013192e2ce4631895b14c21ac460981410016002421590a1101e0222001c0010022003c0328c8b0182324404c80050126000c5948c97081e326400d9491048e1f84a518c2e80230024002802501260304007806500d6007400080d309ae328433c8010804b0074000800309ae2ce2010c4d70039000e05e80c1000200740018ca109ae322a001c01d001e00842ac800301fe024c271805901ae2e4c0d48b708043000400e85590006008406b80611965008600e80ff0126174410484e303421dac54287ef0fe21b4c3de853b08d201342518ce4803b002400e877f01d600e200ec00914e6000400480c9148629c41aa80a514650056000813480231574045400b8022020a000c009007a0004080806a8003011408d803d0056024c008809b07a6006401885590b520f1c00a800b0a562db43b28001036e00742c48c4c803b04ec0bc400b808a046c01e802b0126004404d80430cee002c2c9801907a603e408985a9002a03dc00e8b2f1632058c79a401d9e6a088c1064015808a002401e802b003203ec5034013802600542de815f003a008493d801f0d6e088c637402186f600fc11c401d8b7a) (q (ReplayFast.packedGroup 2 0x4c004800f00161ab420883c72815004e0018021003d0046011800280030004009801c801f000400b400d80022e42005c00118c500260008b38800b0074000800515de0324622948501fa1f8483181db1905000e00180050126010c00c800b00122ca40ba8c8a8013007426b80088017007400480030032) (ReplayFast.packedGroup 1 0xc3ca80e300061e5400380110006000400f8021002900060018001003e008400480050019000604980a72a6a03a40cd85590002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36097 : (runProg 6 (evenMask 217) (s36097,get4 s36097 0) p36097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h40 h60 h62 h80 h88 h91 h96 h100 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7525,(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R Z4756 u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5480 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6424,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z933,Z4915,Z933,Z933⟩,⟨(R u103 Z1809 103),(R Z5701 u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6694,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z4061,Z317,Z317⟩,⟨(R u93 Z1082 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2157,(R (R Z6042 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u40 Z2848 40),(R (R Z7075 u16 16) u80 80),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z499,(R Z4436 u102 102),Z499,Z499⟩,⟨Z1321,Z5297,Z1321,Z1321⟩,⟨(R u45 Z2299 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3216,(R (R Z7406 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,Z7594,(R u65 Z27 65)⟩,⟨Z715,Z4793,Z715,Z715⟩,⟨(R u29 Z1565 29),(R Z5527 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3811,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z986 u91 91),(R (R Z4949 u60 60) u124 124),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5847 u60 60) u124 124),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2676 u124 124),(R (R Z6783 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4164,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1140,(R Z5137 u91 91),Z1140,Z1140⟩,⟨Z2184,Z6086,Z2184,Z2184⟩,⟨(R (R Z2892 u88 88) u104 104),Z7164,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z519,(R (R (R Z4611 u60 60) u102 102) u124 124),Z519,Z519⟩,⟨Z1350,(R Z5331 u102 102),Z1350,Z1350⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u96 Z3299 96),(R (R Z7437 u16 16) u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7830,(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4822,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R (R Z5578 u60 60) u124 124),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u49 Z2532 49),Z6560,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1003,(R (R Z4988 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u103 Z2021 103),Z5966,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2757,Z6834,Z2757,Z2757⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4242 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1190,Z5203,Z1190,Z1190⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨Z2992,Z7218,Z2992,Z2992⟩⟩,⟨⟨Z560,Z4692,Z560,Z560⟩,⟨Z1383,(R Z5386 u102 102),Z1383,Z1383⟩,⟨(R u109 Z2359 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3351,(R (R Z7459 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z901,(R Z4875 u102 102),Z901,Z901⟩,⟨(R u100 Z1752 100),Z5646,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2579 49),Z6636,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3992,Z276,Z276⟩,⟨Z1031,Z5042,Z1031,Z1031⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨Z2820,(R (R Z6943 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z472,(R Z4334 u102 102),Z472,Z472⟩,⟨(R u24 Z1217 24),(R Z5238 u102 102),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2255,(R (R Z6176 u16 16) u80 80),Z2255,Z2255⟩,⟨(R Z3046 u124 124),Z7309,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4733,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5434 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2421 109),Z6368,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R (R Z7486 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3510,Z7552,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4767,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5495,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2497 49),Z6432,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z158,Z3763,Z158,Z158⟩,⟨Z953,Z4920,Z953,Z953⟩,⟨(R u100 Z1852 100),(R Z5798 u102 102),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2650 u60 60),Z6732,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z329,(R (R Z4109 u60 60) u124 124),Z329,Z329⟩,⟨Z1095,(R (R Z5099 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2165,Z6058,Z2165,Z2165⟩,⟨(R u24 Z2853 24),(R (R Z7080 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z503,(R (R Z4459 u60 60) u124 124),Z503,Z503⟩,⟨Z1328,Z5302,Z1328,Z1328⟩,⟨(R (R u45 Z2312 45) u61 61),Z6254,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3237 u61 61),(R (R Z7410 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7688,(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4799,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5552 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6524,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3821,Z181,Z181⟩,⟨Z991,Z4960,Z991,Z991⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5859,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,Z4176,Z354,Z354⟩,⟨(R Z1145 u88 88),(R (R (R Z5162 u60 60) u102 102) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2188,Z6094,Z2188,Z2188⟩,⟨(R u113 Z2927 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4651,Z529,Z529⟩,⟨Z1356,(R (R Z5337 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2329,(R (R Z6296 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3317,(R (R Z7441 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z7836,(R u65 Z64 65)⟩,⟨Z776,Z4834,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5589 u91 91) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6576,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨(R u24 Z1007 24),(R Z4997 u91 91),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5974,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2782 u126 126),Z6900,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4256,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R Z1196 u88 88),(R Z5210 u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,Z6144,Z2225,Z2225⟩,⟨(R Z2996 u124 124),Z7262,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4698 u60 60) u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1415,(R (R Z5400 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u45 Z2383 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3357,(R (R Z7471 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z908,Z4888,Z908,Z908⟩,⟨Z1765,(R (R Z5676 u91 91) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,(R Z4016 u102 102),Z287,Z287⟩,⟨(R Z1038 u88 88),Z5047,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2115 109),Z6016,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2827 103),Z6962,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z480,(R (R Z4359 u60 60) u124 124),Z480,Z480⟩,⟨(R u24 Z1224 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6192,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7317,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z594,Z4737,Z594,Z594⟩,⟨(R u93 Z1487 93),Z5439,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6382,Z2435,Z2435⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7558,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4772 u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5502,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3773,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z960,(R Z4928 u102 102),Z960,Z960⟩,⟨(R u100 Z1859 100),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2654 u36 36) u60 60),(R (R Z6749 u16 16) u80 80),(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,⟨(R u24 Z1106 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2174,Z6066,Z2174,Z2174⟩,⟨(R u40 (R u24 Z2860 24) 40),Z7085,(R u40 (R u24 Z2860 24) 40),(R u40 (R u24 Z2860 24) 40)⟩⟩,⟨⟨Z507,(R (R (R Z4504 u60 60) u91 91) u124 124),Z507,Z507⟩,⟨Z1335,(R (R Z5307 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2316 109),Z6268,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,(R (R Z7417 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7735,(R u1 Z36 1)⟩,⟨Z742,Z4809,Z742,Z742⟩,⟨(R u93 Z1593 93),(R Z5558 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6544,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3843,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z995 24),(R Z4970 u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u40 Z1936 40),(R (R Z5867 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2734,Z6799,Z2734,Z2734⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4180 u60 60) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u24 Z1149 24),Z5179,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2197,Z6108,Z2197,Z2197⟩,⟨Z2942,(R (R Z7197 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z539,(R (R Z4662 u60 60) u124 124),Z539,Z539⟩,⟨Z1368,(R (R Z5349 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u45 Z2333 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3321,(R (R Z7448 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4842 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5619 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6584,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨Z1017,(R Z5024 u102 102),Z1017,Z1017⟩,⟨(R u103 Z2029 103),Z5988,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z6932 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4288,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1202 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2238,Z6152,Z2238,Z2238⟩,⟨Z3011,(R (R Z7296 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z573,(R (R Z4711 u60 60) u124 124),Z573,Z573⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R Z5409 u60 60) u124 124),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u45 Z2395 45),(R (R Z6337 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3385,(R (R Z7476 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,(R (R Z4898 u60 60) u124 124),Z923,Z923⟩,⟨(R Z1789 u36 36),(R (R (R Z5690 u60 60) u91 91) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2603 113),Z6668,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4036,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1044 29),(R (R Z5055 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2128 109),Z6024,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z7028,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z488,(R Z4386 u102 102),Z488,Z488⟩,⟨(R u29 Z1255 29),(R (R (R Z5255 u60 60) u91 91) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2273 100),Z6200,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7388,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z601,Z4747,Z601,Z601⟩,⟨(R u93 Z1491 93),(R Z5449 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,Z6398,Z2467,Z2467⟩,⟨Z3463,Z7498,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7586,(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4783,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5517,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z173,Z3795,Z173,Z173⟩,⟨Z981,(R (R Z4934 u60 60) u124 124),Z981,Z981⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z5815 u60 60) u102 102) u124 124),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u100 Z2666 100),Z6777,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u103 Z341 103),Z4136,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1120,(R (R Z5124 u60 60) u124 124),Z1120,Z1120⟩,⟨Z2178,Z6078,Z2178,Z2178⟩,⟨Z2877,Z7091,Z2877,Z2877⟩⟩,⟨⟨Z511,(R Z4599 u102 102),Z511,Z511⟩,⟨Z1345,Z5322,Z1345,Z1345⟩,⟨(R u109 Z2320 109),Z6278,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 Z3267 62),(R (R Z7421 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7776,(R u1 Z40 1)⟩,⟨(R Z748 u16 16),(R Z4817 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 Z1645 96),Z5573,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z999,(R (R Z4976 u60 60) u124 124),Z999,Z999⟩,⟨(R u103 Z2015 103),Z5958,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2749 62),Z6811,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),(R Z4219 u102 102),(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R u24 Z1158 24),(R (R Z5187 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨(R u62 Z2964 62),(R (R Z7201 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z547,(R (R Z4682 u60 60) u124 124),Z547,Z547⟩,⟨Z1376,(R (R (R Z5360 u60 60) u91 91) u124 124),Z1376,Z1376⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6313 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3328,(R (R Z7454 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4848 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u36 36),Z5633,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2575,Z6592,Z2575,Z2575⟩⟩,⟨⟨Z265,Z3979,Z265,Z265⟩,⟨Z1024,Z5036,Z1024,Z1024⟩,⟨(R u40 Z2050 40),Z5996,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2805,(R (R Z6939 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨(R u24 Z1208 24),(R Z5226 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨Z3018,(R (R Z7301 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z580,(R (R Z4725 u60 60) u124 124),Z580,Z580⟩,⟨(R u96 Z1456 96),(R (R Z5416 u60 60) u124 124),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 Z2411 109),Z6350,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,(R (R Z7481 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z4907,Z927,Z927⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R (R Z5695 u60 60) u91 91) u124 124),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2613 113),Z6677,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,(R (R Z4040 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 Z1057 29),(R Z5064 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨(R u40 Z2843 40),Z7066,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z495,Z4407,Z495,Z495⟩,⟨(R Z1304 u91 91),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2281,Z6218,Z2281,Z2281⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7401 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z611,Z4752,Z611,Z611⟩,⟨(R u93 Z1495 93),(R Z5475 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),Z6412,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3489,Z7516,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7532,(R u1 Z4 1)⟩,⟨(R Z617 u80 80),(R Z4759 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,Z5490,Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z6426,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,Z4916,Z934,Z934⟩,⟨(R u100 Z1846 100),(R (R (R Z5702 u60 60) u91 91) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2626,Z6696,Z2626,Z2626⟩⟩,⟨⟨(R Z323 u39 39),Z4065,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1083 93),Z5083,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2158,Z6046,Z2158,Z2158⟩,⟨(R u24 Z2849 24),(R (R Z7077 u16 16) u80 80),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z500,Z4452,Z500,Z500⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨(R u45 Z2302 45),Z6238,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3232 u61 61),(R (R Z7407 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7599,(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4794,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5528 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6516,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3813,Z178,Z178⟩,⟨(R Z988 u91 91),Z4951,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1871,(R (R Z5851 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4168,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1142 u88 88),(R Z5158 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2185,Z6088,Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z520,(R (R (R Z4612 u60 60) u102 102) u124 124),Z520,Z520⟩,⟨Z1353,Z5334,Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u96 Z3300 96),(R (R Z7438 u16 16) u80 80),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7832,(R u1 Z45 1)⟩,⟨(R Z772 u80 80),(R (R Z4823 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z5580,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2549 113),Z6562,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1004,Z4990,Z1004,Z1004⟩,⟨(R u103 Z2022 103),Z5968,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2764,Z6838,Z2764,Z2764⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4243 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1191,Z5204,Z1191,Z1191⟩,⟨Z2222,Z6134,Z2222,Z2222⟩,⟨(R (R Z2993 u124 124) u126 126),Z7243,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z561 u91 91),Z4694,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1384,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2362 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,(R (R Z7468 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z904,Z4884,Z904,Z904⟩,⟨(R u100 Z1753 100),(R (R Z5647 u60 60) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2586 49),Z6638,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z3994,Z281,Z281⟩,⟨Z1035,Z5043,Z1035,Z1035⟩,⟨(R u45 Z2084 45),Z6010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2821 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z475,(R Z4336 u102 102),Z475,Z475⟩,⟨(R u24 Z1220 24),Z5241,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6178,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7311,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4734,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),Z5436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6374,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3452,(R (R Z7487 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,Z7553,(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4768,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),Z6434,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z162,Z3767,Z162,Z162⟩,⟨Z957,Z4922,Z957,Z957⟩,⟨(R u100 Z1853 100),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2651 u36 36),(R (R Z6733 u16 16) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4110 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1096 24),(R Z5103 u91 91),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2166,Z6060,Z2166,Z2166⟩,⟨(R u40 (R u24 Z2856 24) 40),(R (R Z7081 u16 16) u80 80),(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨Z504,(R (R Z4460 u60 60) u124 124),Z504,Z504⟩,⟨Z1329,Z5303,Z1329,Z1329⟩,⟨(R u109 Z2313 109),Z6256,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R (R Z7412 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7694,(R u65 Z32 65)⟩,⟨Z722,(R Z4801 u91 91),Z722,Z722⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5553 u102 102),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2521 113),Z6534,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3823,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z992,Z4962,Z992,Z992⟩,⟨(R u109 Z1917 109),(R (R Z5861 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4177 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1146,Z5173,Z1146,Z1146⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,Z4656,Z530,Z530⟩,⟨Z1357,Z5339,Z1357,Z1357⟩,⟨(R u45 Z2330 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R (R Z7442 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z7849,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4835 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5595 u60 60) u91 91) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6578,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R u24 Z1008 24),(R (R (R Z4999 u60 60) u91 91) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5978,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2783 u102 102),(R (R Z6902 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4258,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1197 u88 88),(R Z5213 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R Z2997 u126 126),Z7290,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z565,(R (R Z4699 u60 60) u124 124),Z565,Z565⟩,⟨Z1416,Z5404,Z1416,Z1416⟩,⟨(R u45 Z2385 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,(R (R Z7472 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z920,Z4890,Z920,Z920⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,⟨(R Z1040 u88 88),(R (R Z5048 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2116 109),Z6018,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2828,Z6965,Z2828,Z2828⟩⟩,⟨⟨Z481,(R (R Z4360 u60 60) u124 124),Z481,Z481⟩,⟨(R (R u24 Z1226 24) u32 32),Z5246,(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨Z2269,Z6194,Z2269,Z2269⟩,⟨(R Z3051 u91 91),Z7322,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z595,(R Z4739 u91 91),Z595,Z595⟩,⟨(R u93 Z1488 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u40 Z2440 40),Z6386,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7560,(R u65 Z20 65)⟩,⟨Z671,(R Z4775 u102 102),Z671,Z671⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5503 u60 60) u124 124),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2508 113),Z6442,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3774,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z962,Z4931,Z962,Z962⟩,⟨(R u100 Z1860 100),(R Z5807 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2660 100),(R (R Z6764 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u103 Z335 103),Z4130,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1107 24),(R Z5118 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2175,Z6068,Z2175,Z2175⟩,⟨Z2867,Z7086,Z2867,Z2867⟩⟩,⟨⟨Z508,(R Z4511 u91 91),Z508,Z508⟩,⟨Z1336,(R (R Z5311 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u109 Z2317 109),Z6270,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,(R (R Z7418 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7738,(R u1 Z37 1)⟩,⟨(R Z745 u16 16),(R (R Z4810 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),Z5568,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3847,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z996 24),Z4972,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u40 Z1937 40),(R (R Z5870 u60 60) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2742 62),Z6801,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4187,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R u24 Z1152 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2198,(R (R Z6110 u16 16) u80 80),Z2198,Z2198⟩,⟨Z2946,(R (R Z7198 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z542,(R (R Z4663 u60 60) u124 124),Z542,Z542⟩,⟨Z1369,(R Z5357 u91 91),Z1369,Z1369⟩,⟨(R u45 Z2334 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,(R (R Z7450 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4844 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5621 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6586,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨Z1018,(R Z5025 u102 102),Z1018,Z1018⟩,⟨(R u40 Z2044 40),Z5990,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2787,(R (R Z6933 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4290,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1204 24),Z5221,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2239,Z6154,Z2239,Z2239⟩,⟨Z3012,(R (R Z7297 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z574,(R (R Z4712 u60 60) u124 124),Z574,Z574⟩,⟨(R u96 Z1450 96),Z5411,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2398 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3412,(R (R Z7477 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3730,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,(R (R Z4902 u60 60) u124 124),Z924,Z924⟩,⟨(R Z1791 u39 39),(R Z5692 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),Z6672,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4037 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1050 29),Z5058,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2133,Z6026,Z2133,Z2133⟩,⟨Z2835,(R (R Z7038 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z489,(R Z4388 u102 102),Z489,Z489⟩,⟨(R u93 Z1286 93),(R Z5278 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2275,Z6210,Z2275,Z2275⟩,⟨(R u62 Z3169 62),Z7395,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z605,(R (R Z4748 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1492 93),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,Z6406,Z2473,Z2473⟩,⟨Z3465,Z7499,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7587,(R u65 Z24 65)⟩,⟨(R Z695 u16 16),Z4784,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6506,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3797,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z983 u91 91),Z4936,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5840 u60 60) u124 124),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2667,(R (R Z6779 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z342 103),Z4139,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1127,(R (R Z5129 u91 91) u102 102),Z1127,Z1127⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨(R (R Z2889 u88 88) u104 104),Z7092,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R Z4608 u102 102),Z512,Z512⟩,⟨Z1347,Z5323,Z1347,Z1347⟩,⟨(R u109 Z2321 109),Z6280,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3272,(R (R Z7422 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7777,(R u1 Z41 1)⟩,⟨Z750,Z4819,Z750,Z750⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R (R Z5574 u60 60) u124 124),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1000 24),Z4978,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z2016 103),Z5960,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2751 62),Z6813,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4227,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1160,(R (R Z5191 u60 60) u124 124),Z1160,Z1160⟩,⟨Z2211,Z6126,Z2211,Z2211⟩,⟨(R u62 Z2965 62),Z7206,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z551,(R (R Z4683 u60 60) u124 124),Z551,Z551⟩,⟨Z1380,(R Z5383 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2338 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3331,(R (R Z7455 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨Z883,(R Z4869 u102 102),Z883,Z883⟩,⟨(R Z1734 u36 36),(R (R Z5635 u60 60) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2576 49),Z6594,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z3980,Z267,Z267⟩,⟨Z1025,Z5037,Z1025,Z1025⟩,⟨(R u40 (R (R Z2053 u36 36) u39 39) 40),Z6002,(R u40 (R (R Z2053 u36 36) u39 39) 40),(R u40 (R (R Z2053 u36 36) u39 39) 40)⟩,⟨(R Z2810 u39 39),(R (R Z6940 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z460,Z4314,Z460,Z460⟩,⟨(R u24 Z1211 24),Z5228,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2243,Z6164,Z2243,Z2243⟩,⟨(R Z3020 u60 60),(R (R Z7302 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z581,(R (R Z4726 u60 60) u124 124),Z581,Z581⟩,⟨(R (R Z1463 u91 91) u124 124),Z5425,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2412 109),Z6358,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3432,(R (R Z7482 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,Z4908,Z930,Z930⟩,⟨(R u100 Z1799 100),(R Z5697 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z302,Z4047,Z302,Z302⟩,⟨(R u93 Z1070 93),Z5067,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R u24 Z2844 24),(R (R Z7068 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z496,Z4408,Z496,Z496⟩,⟨Z1307,(R Z5284 u102 102),Z1307,Z1307⟩,⟨(R u100 Z2283 100),Z6220,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4753,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5476 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6414,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7533,(R u1 Z6 1)⟩,⟨Z618,Z4764,Z618,Z618⟩,⟨(R u29 Z1505 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z139,Z3760,Z139,Z139⟩,⟨Z936,Z4917,Z936,Z936⟩,⟨(R u100 Z1847 100),(R (R (R Z5706 u60 60) u91 91) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2628,(R (R Z6716 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z325 u39 39),(R Z4087 u102 102),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1088 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2159,Z6050,Z2159,Z2159⟩,⟨(R u40 (R u24 Z2850 24) 40),(R (R Z7078 u16 16) u80 80),(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨Z501,(R (R Z4457 u60 60) u124 124),Z501,Z501⟩,⟨Z1323,Z5299,Z1323,Z1323⟩,⟨(R u45 Z2306 45),Z6242,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3234 u61 61),(R (R Z7408 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7612,(R u65 Z29 65)⟩,⟨(R Z719 u80 80),Z4795,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5529 u60 60) u91 91) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6518,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3816,Z179,Z179⟩,⟨Z989,(R Z4954 u91 91),Z989,Z989⟩,⟨(R Z1894 u39 39),(R (R Z5854 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4172,Z347,Z347⟩,⟨(R Z1143 u88 88),(R Z5159 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2186,Z6090,Z2186,Z2186⟩,⟨(R u49 Z2901 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z522,(R Z4619 u102 102),Z522,Z522⟩,⟨Z1354,Z5335,Z1354,Z1354⟩,⟨(R u109 Z2326 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u96 Z3310 96),(R (R Z7439 u16 16) u80 80),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,Z7833,(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z4825,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R (R Z5581 u60 60) u124 124),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2550 113),Z6564,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1005,(R (R Z4993 u91 91) u102 102),Z1005,Z1005⟩,⟨(R u103 Z2023 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2773,Z6863,Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4244 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1193,(R (R Z5205 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨(R (R Z2994 u124 124) u126 126),Z7254,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z562 u91 91),Z4696,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1385,(R Z5389 u102 102),Z1385,Z1385⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6328 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3353,(R (R Z7469 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z906,Z4885,Z906,Z906⟩,⟨(R u100 Z1754 100),(R (R Z5651 u60 60) u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2587 49),Z6640,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z284,(R Z4001 u91 91),Z284,Z284⟩,⟨(R Z1036 u88 88),(R (R Z5044 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2107,Z6012,Z2107,Z2107⟩,⟨Z2822,(R (R Z6945 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z476,Z4354,Z476,Z476⟩,⟨(R (R u24 Z1222 24) u32 32),Z5242,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6182,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R (R Z3048 u91 91) u124 124),Z7313,(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4735,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6378,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3454,(R (R Z7488 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,Z7555,(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4769,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5499,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3769,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z958,Z4923,Z958,Z958⟩,⟨(R u100 Z1854 100),(R Z5801 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6734,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z332,(R (R Z4111 u60 60) u124 124),Z332,Z332⟩,⟨(R u24 Z1098 24),Z5110,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2171,Z6062,Z2171,Z2171⟩,⟨(R u24 Z2858 24),Z7082,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z505,(R (R (R Z4502 u60 60) u91 91) u124 124),Z505,Z505⟩,⟨Z1330,(R (R Z5304 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3259,(R (R Z7413 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7713,(R u65 Z34 65)⟩,⟨Z724,(R Z4804 u102 102),Z724,Z724⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5555 u102 102),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2522,Z6536,Z2522,Z2522⟩⟩,⟨⟨(R u100 Z183 100),Z3824,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z993,(R (R Z4963 u60 60) u124 124),Z993,Z993⟩,⟨(R u40 Z1925 40),(R (R Z5863 u60 60) u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2720 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4178 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1147 u88 88),Z5174,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2192,Z6098,Z2192,Z2192⟩,⟨(R u113 Z2934 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4659,Z531,Z531⟩,⟨Z1358,Z5346,Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R (R Z7446 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4837,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5597 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6580,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z249,Z3880,Z249,Z249⟩,⟨Z1009,(R Z5001 u91 91),Z1009,Z1009⟩,⟨(R (R u103 Z2027 103) u104 104),Z5980,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6919,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4266 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1198 u88 88),Z5216,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2236,Z6148,Z2236,Z2236⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7293 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z567,(R (R Z4700 u60 60) u124 124),Z567,Z567⟩,⟨Z1421,(R (R Z5405 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u45 Z2386 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,(R (R Z7473 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3725,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z921,(R (R Z4891 u60 60) u124 124),Z921,Z921⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5679 u91 91) u102 102),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z294,Z4032,Z294,Z294⟩,⟨(R Z1041 u88 88),Z5050,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2121 109),Z6020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6992,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z483,Z4368,Z483,Z483⟩,⟨(R (R u24 Z1227 24) u32 32),(R Z5253 u91 91),(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨(R u100 Z2270 100),Z6196,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7360,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z599,(R Z4742 u102 102),Z599,Z599⟩,⟨(R u93 Z1489 93),(R (R Z5445 u91 91) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u40 Z2452 40),Z6390,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3460,Z7495,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7564,(R u65 Z21 65)⟩,⟨(R Z692 u16 16),Z4780,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5507 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2509 113),Z6494,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3793,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z968,Z4932,Z968,Z968⟩,⟨(R u100 Z1864 100),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2661,Z6768,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z336 103),Z4134,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1108 24),Z5122,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2176,Z6074,Z2176,Z2176⟩,⟨Z2868,Z7088,Z2868,Z2868⟩⟩,⟨⟨Z509,(R Z4595 u102 102),Z509,Z509⟩,⟨Z1341,Z5313,Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z6272,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3264,(R (R Z7419 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7740,(R u1 Z38 1)⟩,⟨(R Z746 u16 16),Z4812,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3850,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z997,Z4973,Z997,Z997⟩,⟨(R u40 Z1940 40),Z5954,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u62 Z2743 62),Z6803,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u24 Z365 24),Z4188,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1154 24),Z5183,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2199,Z6114,Z2199,Z2199⟩,⟨(R u62 Z2952 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z543,(R (R Z4664 u60 60) u124 124),Z543,Z543⟩,⟨Z1370,(R Z5358 u91 91),Z1370,Z1370⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6310 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3325,(R (R Z7451 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4845 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6588,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3885,Z263,Z263⟩,⟨Z1019,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1019,Z1019⟩,⟨(R u40 Z2045 40),Z5992,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2796,(R (R Z6935 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4302 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1205 24),Z5222,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2240,Z6156,Z2240,Z2240⟩,⟨Z3016,(R (R Z7298 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z575,Z4719,Z575,Z575⟩,⟨(R u96 Z1451 96),(R (R Z5412 u60 60) u124 124),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2409 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,(R (R Z7478 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z925,Z4904,Z925,Z925⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z5693 u91 91),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2605 113),Z6674,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4038 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1051 29),Z5060,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z2840,Z7039,Z2840,Z2840⟩⟩,⟨⟨Z491,Z4405,Z491,Z491⟩,⟨(R u93 Z1287 93),(R Z5279 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u100 Z2277 100),Z6212,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z606,Z4750,Z606,Z606⟩,⟨(R u93 Z1493 93),(R Z5453 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u104 104),Z6408,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3467,Z7500,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7588,(R u65 Z25 65)⟩,⟨Z696,Z4785,Z696,Z696⟩,⟨Z1553,(R (R Z5523 u91 91) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6508,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3799,Z175,Z175⟩,⟨(R Z984 u91 91),Z4946,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1868 100),Z5842,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2670 100),(R (R Z6780 u16 16) u80 80),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z343,(R Z4155 u102 102),Z343,Z343⟩,⟨Z1128,(R Z5133 u91 91),Z1128,Z1128⟩,⟨Z2182,Z6082,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u104 104),Z7093,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z515,(R (R (R Z4609 u60 60) u102 102) u124 124),Z515,Z515⟩,⟨Z1348,(R (R Z5324 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2322 109),Z6282,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3278 62),(R (R Z7434 u16 16) u80 80),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7788,(R u1 Z42 1)⟩,⟨Z767,Z4820,Z767,Z767⟩,⟨(R u96 (R Z1654 u88 88) 96),Z5576,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u49 Z2530 49),Z6556,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1001 24),(R Z4982 u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z2019 103),Z5962,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2752 62),Z6815,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z380,Z4232,Z380,Z380⟩,⟨Z1164,Z5201,Z1164,Z1164⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨(R Z2970 u60 60),Z7209,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z556,(R (R Z4684 u60 60) u124 124),Z556,Z556⟩,⟨Z1381,(R Z5384 u102 102),Z1381,Z1381⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6316 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3333,(R (R Z7456 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z894,(R Z4872 u102 102),Z894,Z894⟩,⟨(R Z1735 u36 36),(R (R Z5640 u60 60) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z3983,Z270,Z270⟩,⟨Z1029,(R (R Z5039 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u40 (R (R Z2055 u36 36) u39 39) 40),Z6004,(R u40 (R (R Z2055 u36 36) u39 39) 40),(R u40 (R (R Z2055 u36 36) u39 39) 40)⟩,⟨(R u103 Z2816 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z465,Z4316,Z465,Z465⟩,⟨(R u24 Z1213 24),Z5231,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2246,Z6170,Z2246,Z2246⟩,⟨Z3037,(R (R Z7305 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z585,(R (R Z4727 u60 60) u124 124),Z585,Z585⟩,⟨(R u29 Z1468 29),Z5426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6362,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3433,(R (R Z7484 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,(R Z4909 u91 91),Z931,Z931⟩,⟨(R u100 Z1800 100),(R Z5698 u91 91),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2615 113),Z6690,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z4051,Z308,Z308⟩,⟨(R u93 Z1076 93),Z5068,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2152,Z6038,Z2152,Z2152⟩,⟨(R u40 Z2846 40),(R (R Z7069 u16 16) u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z497,(R (R Z4410 u60 60) u124 124),Z497,Z497⟩,⟨Z1309,Z5294,Z1309,Z1309⟩,⟨(R u100 Z2286 100),Z6228,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7404 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4754,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5477 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6416,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3495,Z7521,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7546,(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4765 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5493,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),Z6430,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z941,(R (R Z4918 u60 60) u124 124),Z941,Z941⟩,⟨(R u100 Z1848 100),(R Z5796 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6731,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z328,Z4108,Z328,Z328⟩,⟨Z1091,(R Z5093 u102 102),Z1091,Z1091⟩,⟨Z2161,Z6052,Z2161,Z2161⟩,⟨(R u40 Z2852 40),(R (R Z7079 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z502,(R (R Z4458 u60 60) u124 124),Z502,Z502⟩,⟨Z1327,(R (R Z5300 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2308 45),Z6252,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3235 u61 61),(R (R Z7409 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7630,(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R (R Z4796 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5531 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z6520,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3818,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z990 24),Z4959,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5857 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z4175,Z353,Z353⟩,⟨(R Z1144 u88 88),(R Z5160 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,⟨(R u113 Z2921 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,(R Z4620 u102 102),Z524,Z524⟩,⟨Z1355,Z5336,Z1355,Z1355⟩,⟨(R u109 Z2328 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7440 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z7834,(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z4833,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5585 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6566,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1006 24),(R Z4995 u91 91),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5972 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6886 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4254,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1195 u88 88),Z5207,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨(R (R Z2995 u124 124) u126 126),Z7258,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4697 u60 60) u124 124),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1413,Z5399,Z1413,Z1413⟩,⟨Z2382,(R (R Z6329 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3355,(R (R Z7470 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,(R (R Z4886 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1763 u102 102),(R (R Z5674 u91 91) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,(R Z4013 u102 102),Z285,Z285⟩,⟨(R Z1037 u88 88),Z5046,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2110 109),Z6014,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),Z6961,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z478,(R (R Z4358 u60 60) u124 124),Z478,Z478⟩,⟨(R (R u24 Z1223 24) u32 32),Z5243,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6184,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R (R Z3049 u91 91) u124 124),Z7314,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z593,Z4736,Z593,Z593⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z6380,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3455,Z7490,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7556,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4770,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5500 u60 60) u124 124),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2506 113),Z6438,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3771,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z959,(R Z4925 u91 91),Z959,Z959⟩,⟨(R u100 Z1858 100),(R Z5803 u102 102),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2653 u36 36) u60 60),Z6735,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4112 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1099 24),Z5111,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2173,Z6064,Z2173,Z2173⟩,⟨(R u40 (R u24 Z2859 24) 40),Z7084,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨Z506,(R (R (R Z4503 u60 60) u91 91) u124 124),Z506,Z506⟩,⟨Z1333,Z5306,Z1333,Z1333⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,(R (R Z7416 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7718,Z35⟩,⟨Z741,Z4806,Z741,Z741⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2523 49),Z6542,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,⟨(R u24 Z994 24),Z4965,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u40 Z1928 40),Z5865,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2731,(R (R Z6792 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4179 u60 60) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1148,(R (R Z5175 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2193,Z6106,Z2193,Z2193⟩,⟨(R u113 Z2939 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z536,Z4660,Z536,Z536⟩,⟨Z1359,Z5347,Z1359,Z1359⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6306 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3320,(R (R Z7447 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4840 u91 91) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5618 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3881,Z256,Z256⟩,⟨Z1013,(R Z5023 u102 102),Z1013,Z1013⟩,⟨(R (R u103 Z2028 103) u104 104),Z5986,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6923,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1199 u88 88),Z5218,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,⟨Z2999,(R (R Z7294 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z569,Z4708,Z569,Z569⟩,⟨Z1427,Z5408,Z1427,Z1427⟩,⟨(R u45 Z2394 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3382,(R (R Z7474 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,(R (R Z4895 u60 60) u124 124),Z922,Z922⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5689 u91 91),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2602 113),Z6664,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4035,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1042,(R (R Z5051 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 Z2122 109),Z6022,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z7007,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z486,Z4370,Z486,Z486⟩,⟨Z1254,(R Z5254 u91 91),Z1254,Z1254⟩,⟨Z2272,Z6198,Z2272,Z2272⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7384,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z600,Z4745,Z600,Z600⟩,⟨(R u93 Z1490 93),(R Z5447 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2458 u16 16),Z6394,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3462,Z7496,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z7582,(R u65 Z22 65)⟩,⟨(R Z693 u16 16),(R (R Z4781 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6496,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z3794,Z172,Z172⟩,⟨Z969,Z4933,Z969,Z969⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R (R Z5811 u60 60) u102 102) u124 124),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u100 Z2664 100),Z6776,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z340,Z4135,Z340,Z340⟩,⟨(R u24 Z1111 24),Z5123,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2177,Z6076,Z2177,Z2177⟩,⟨Z2871,Z7089,Z2871,Z2871⟩⟩,⟨⟨Z510,(R Z4596 u102 102),Z510,Z510⟩,⟨Z1344,(R Z5318 u102 102),Z1344,Z1344⟩,⟨(R u109 Z2319 109),Z6276,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 Z3266 62),(R (R Z7420 u16 16) u80 80),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7760,(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R Z4814 u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1639 96),Z5571,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2527 49),Z6550,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z188,Z3854,Z188,Z188⟩,⟨Z998,Z4975,Z998,Z998⟩,⟨Z1943,Z5956,Z1943,Z1943⟩,⟨(R u62 Z2748 62),Z6805,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u40 Z366 40),Z4190,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u24 Z1155 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2209,Z6118,Z2209,Z2209⟩,⟨(R u62 Z2953 62),(R (R Z7200 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z545,Z4680,Z545,Z545⟩,⟨Z1375,(R Z5359 u91 91),Z1375,Z1375⟩,⟨(R u45 Z2336 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3327,(R (R Z7452 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4846 u60 60) u91 91) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5624 u102 102),Z1712,Z1712⟩,⟨Z2574,Z6590,Z2574,Z2574⟩⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1023,(R Z5028 u102 102),Z1023,Z1023⟩,⟨(R u40 Z2046 40),Z5994,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2802,(R (R Z6936 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z455,(R (R Z4304 u60 60) u124 124),Z455,Z455⟩,⟨(R u24 Z1207 24),(R Z5223 u91 91),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2241,Z6160,Z2241,Z2241⟩,⟨Z3017,(R (R Z7300 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z579,Z4720,Z579,Z579⟩,⟨Z1453,Z5414,Z1453,Z1453⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6348 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3417,(R (R Z7480 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z4906,Z926,Z926⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z5694 u91 91),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2612 113),Z6676,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4039 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u29 Z1056 29),(R Z5061 u91 91),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2138,Z6032,Z2138,Z2138⟩,⟨Z2841,Z7054,Z2841,Z2841⟩⟩,⟨⟨Z492,Z4406,Z492,Z492⟩,⟨(R u93 Z1299 93),(R Z5281 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u100 Z2279 100),Z6216,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7400 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z607,Z4751,Z607,Z607⟩,⟨(R u93 Z1494 93),(R Z5474 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6410,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3488,Z7513,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7591,(R u65 Z26 65)⟩,⟨Z714,(R Z4790 u102 102),Z714,Z714⟩,⟨(R u29 Z1564 29),(R Z5526 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3800,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z985,Z4948,Z985,Z985⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5844 u60 60) u124 124),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u100 Z2673 100),(R (R Z6782 u16 16) u80 80),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4156 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1131,(R (R (R Z5135 u60 60) u91 91) u124 124),Z1131,Z1131⟩,⟨Z2183,Z6084,Z2183,Z2183⟩,⟨(R (R Z2891 u88 88) u104 104),Z7094,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z518,(R (R (R Z4610 u60 60) u102 102) u124 124),Z518,Z518⟩,⟨Z1349,(R Z5328 u91 91),Z1349,Z1349⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3298,(R (R Z7435 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7794,(R u1 Z43 1)⟩,⟨Z768,Z4821,Z768,Z768⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5577,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2531 49),Z6558,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1002 24),Z4986,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2020 103),Z5964,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u62 Z2754 62),Z6817,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4240,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1186,Z5202,Z1186,Z1186⟩,⟨Z2213,Z6130,Z2213,Z2213⟩,⟨Z2982,Z7210,Z2982,Z2982⟩⟩,⟨⟨(R Z559 u91 91),Z4691,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1382,(R Z5385 u102 102),Z1382,Z1382⟩,⟨(R u109 Z2356 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,(R (R Z7458 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z900,(R (R (R Z4873 u60 60) u102 102) u124 124),Z900,Z900⟩,⟨(R Z1736 u36 36),(R (R Z5644 u60 60) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z3990,Z275,Z275⟩,⟨Z1030,Z5041,Z1030,Z1030⟩,⟨(R u40 (R Z2056 u36 36) 40),Z6006,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u103 Z2819 103),(R (R Z6942 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨(R u24 Z1214 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2249,(R (R Z6174 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3042,(R (R Z7306 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4728 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),Z6366,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R (R Z7485 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,(R Z4912 u102 102),Z932,Z932⟩,⟨(R u103 Z1808 103),(R (R (R Z5699 u60 60) u91 91) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z6692,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z4052,Z314,Z314⟩,⟨(R u93 Z1077 93),Z5069,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2156,Z6040,Z2156,Z2156⟩,⟨(R u24 Z2847 24),(R (R Z7071 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z498,(R (R Z4412 u60 60) u124 124),Z498,Z498⟩,⟨Z1316,(R (R Z5295 u60 60) u124 124),Z1316,Z1316⟩,⟨(R Z2291 u124 124),(R (R Z6234 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3211,(R (R Z7405 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z614 u80 80),Z4755,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6422,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3496,Z7522,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36097 ok36097)
